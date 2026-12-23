/-
The hermitian line of a principal bundle over a closed oriented manifold: the transgression line of
the proofs and the official line.
-/
import Canon.Lemmas.FiniteGauge.BundleLineFunctor
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PulledCocycle
import Canon.Other.Proofs.TQFT.FiniteGauge.StateSpace

/-!
# The hermitian line of a principal bundle

For a circle-valued cocycle of degree `d + 1` of a discrete group, a principal bundle over a closed
oriented manifold of dimension `d` has a hermitian line.  In the proofs its elements are functions
of an equivariant labelling of the total space and of a fundamental cycle, and officially they are
functions of a choice of a point in every fibre and of a fundamental cycle.  The labellings are the
choices of points, the two transition factors agree, and so do the lines, their inner products and
the maps that the isomorphisms of bundles induce on them.

## Main definitions

* `Published2.Links.FiniteGauge.choiceEquiv`: the choices that trivialise the line.
* `Published2.Links.FiniteGauge.lineEquiv`: the isomorphism of the lines.

## Main results

* `Published2.Links.FiniteGauge.labellingPrism_eq`: the cochains of the prisms between two choices.
* `Published2.Links.FiniteGauge.inner_lineEquiv`: the inner products of the lines.
* `Published2.Links.FiniteGauge.lineEquiv_lineMap`: the maps induced by isomorphisms of bundles.
-/

open AlgebraicTopology CategoryTheory ComplexConjugate MulOpposite Simplicial groupCohomology
open BordismB (ClosedOrientedManifold FundamentalCycle)

noncomputable section

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {G : Type} [Group G] {n : ℕ}

/-! ### The prism -/

/-- The vertices of a simplex of the prism between two tuples. -/
theorem prismVertices_eq_prismTuple {A : Type*} (a b : Fin (n + 1) → A) (i : Fin (n + 1)) :
    Canon.FiniteGauge.prismVertices a b i = prismTuple a b i := by
  funext j
  unfold Canon.FiniteGauge.prismVertices prismTuple
  by_cases h : (j : ℕ) ≤ i
  · have h' : j ≤ i.castSucc := h
    rw [dif_pos h, if_pos h', Fin.predAbove_of_le_castSucc _ _ h']
    rfl
  · have h' : ¬ j ≤ i.castSucc := h
    rw [dif_neg h, if_neg h', Fin.predAbove_of_castSucc_lt _ _ (not_le.1 h')]
    rfl

/-- The alternating sum over the simplices of the prism between two tuples. -/
theorem prismSum_eq_tuplePrism {A B : Type*} [AddCommGroup B] (F : (Fin (n + 2) → A) → B)
    (a b : Fin (n + 1) → A) : Canon.FiniteGauge.prismSum F a b = tuplePrism F a b := by
  unfold Canon.FiniteGauge.prismSum tuplePrism
  simp only [prismVertices_eq_prismTuple]

variable {X : Type} [TopologicalSpace X] (P : Canon.FiniteGauge.PrincipalBundle G X)

/-- The labels of a point for two choices of points differ by the change of choice. -/
theorem gaugeDiff_mul_label (S S' : ∀ x, P.proj ⁻¹' {x}) {x : X} {p : P.TotalSpace}
    (h : P.proj p = x) : (official P).gaugeDiff S S' x * label P S' p = label P S p := by
  symm
  rw [label_eq_iff P S h, op_mul, mul_smul]
  have h' := (official P).op_gaugeDiff_smul S S' x
  rw [h', op_label_smul P S' h]

/-- **The prisms between two choices agree**: the cochain that a function of `n + 1` group elements
gives on the prism between two equivariant labellings is the official cochain of the prism between
the two choices of points. -/
theorem labellingPrism_eq (α : (Fin (n + 1) → G) → Circle) (S S' : ∀ x, P.proj ⁻¹' {x})
    (σ : Canon.SingularSimplex X n) :
    P.labellingPrism (fun g => Additive.ofMul (α g)) (label P S) (label P S') σ =
      ((official P).toPathTransport S).prism α ((official P).gaugeDiff S S')
        (SingularSimplex.ofMap σ) := by
  rw [Canon.FiniteGauge.PrincipalBundle.labellingPrism, prismSum_eq_tuplePrism,
    PathTransport.prism_apply_eq_tuplePrism]
  have hv : ∀ i, ((official P).toPathTransport S).vertexLabel (SingularSimplex.ofMap σ) i =
      P.vertexLabels (label P S) σ 0 * (P.vertexLabels (label P S) σ i)⁻¹ := fun i => by
    have h := transport_eq_label_mul P S
      (SingularSimplex.vertexPath (SingularSimplex.ofMap σ) 0 i)
      (Γ := fun t => P.lift σ (SingularSimplex.stdVertexPath 0 i t))
      ((P.lift σ).continuous.comp (SingularSimplex.stdVertexPath 0 i).continuous)
      fun t => P.proj_lift σ _
    rw [Path.source, Path.target] at h
    exact h
  have hv' : ∀ i, ((official P).toPathTransport S).vertexLabel (SingularSimplex.ofMap σ) i *
      (official P).gaugeDiff S S' (SingularSimplex.toMap (SingularSimplex.ofMap σ)
        (stdSimplex.vertex i)) =
      P.vertexLabels (label P S) σ 0 * (P.vertexLabels (label P S') σ i)⁻¹ := fun i => by
    have h := gaugeDiff_mul_label P S S' (P.proj_lift σ (stdSimplex.vertex i))
    rw [hv, mul_assoc, SingularSimplex.toMap_ofMap]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
    exact h
  rw [funext hv', funext hv]
  refine (tuplePrism_comp (fun g => P.vertexLabels (label P S) σ 0 * g⁻¹) (fun z => ?_) _ _).symm
  simp only [homogeneous, Function.comp_apply, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left]
  rfl

/-! ### The line -/

variable {d : ℕ} {Y : ClosedOrientedManifold d}
  {P Q : Canon.FiniteGauge.PrincipalBundle G Y.carrier}

variable (P) in
/-- The choices that trivialise the line of a bundle: a choice of a point in every fibre and a
fundamental cycle are the same as an equivariant labelling and a fundamental cycle of the proofs. -/
def choiceEquiv : (∀ x, P.proj ⁻¹' {x}) × FundamentalCycle Y ≃
    P.LineChoice d Y.orientation.toOther where
  toFun c := ⟨label P c.1, isLabelling_label P c.1, otherChainEquiv Y.carrier d c.2.chain,
    Manifold.IsFundamentalCycle.toOther c.2.isFundamentalCycle⟩
  invFun t := ((labelEquiv P).symm ⟨t.label, t.isLabelling⟩,
    ⟨(otherChainEquiv Y.carrier d).symm t.cycle,
      Manifold.IsFundamentalCycle.ofOther finrank_euclideanSpace_fin t.isFundamentalCycle⟩)
  left_inv c := by
    refine Prod.ext ((labelEquiv P).symm_apply_apply c.1) ?_
    obtain ⟨S, y, hy⟩ := c
    simp
  right_inv t := by
    obtain ⟨ψ, hψ, c, hc⟩ := t
    have h := congrArg Subtype.val ((labelEquiv P).apply_symm_apply ⟨ψ, hψ⟩)
    change label P _ = ψ at h
    simp [h]

variable {α : (Fin (d + 1) → G) → Circle}

/-- The transition factor between two choices along a chain `a` is the value of the official cocycle
on `a` times the value of the official cochain of the prism on the fundamental cycle. -/
theorem transitionFactor_choiceEquiv (S S' : ∀ x, P.proj ⁻¹' {x}) (y y' : FundamentalCycle Y)
    (a : singularChain Y.carrier (d + 1)) :
    P.transitionFactor (fun g => Additive.ofMul (α g)) (choiceEquiv P (S, y))
        (choiceEquiv P (S', y')) (otherChainEquiv Y.carrier (d + 1) a) =
      (chainPhase ((official P).transportCochain S α) a : ℂ) *
        (chainPhase (((official P).toPathTransport S).prism α ((official P).gaugeDiff S S'))
          y'.chain : ℂ) := by
  rw [← Circle.coe_mul]
  unfold Canon.FiniteGauge.PrincipalBundle.transitionFactor
  congr 1
  change Additive.toMul (P.pullbackEval (fun g => Additive.ofMul (α g)) (label P S) _ +
    Canon.evalChain (P.labellingPrism (fun g => Additive.ofMul (α g)) (label P S) (label P S'))
      (otherChainEquiv Y.carrier d y'.chain)) = _
  rw [pullbackEval_eq, funext (labellingPrism_eq P α S S'), evalChain_otherChainEquiv]
  rfl

/-- A function of the choices of the proofs is invariant under all transition factors exactly when
the function of the points and of the fundamental cycles that belongs to it satisfies the two laws
of the official line. -/
theorem mem_lineSections_iff (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (s : P.LineChoice d Y.orientation.toOther → ℂ) :
    s ∈ P.lineSections Y.orientation.toOther (fun g => Additive.ofMul (α g)) ↔
      (fun S y => s (choiceEquiv P (S, y))) ∈ (official P).cycleLine α := by
  have hadd : ∀ (y y' : FundamentalCycle Y) (a : singularChain Y.carrier (d + 1)),
      y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
        (singularChainBoundary Y.carrier (d + 1) a) ↔
      otherChainEquiv Y.carrier d y'.chain = otherChainEquiv Y.carrier d y.chain +
        Canon.singularBoundary Y.carrier d (otherChainEquiv Y.carrier (d + 1) a) := by
    intro y y' a
    rw [← otherChainEquiv_boundary, ← map_add]
    exact (otherChainEquiv Y.carrier d).injective.eq_iff.symm
  constructor
  · intro h
    have h' : ∀ (S S' : ∀ x, P.proj ⁻¹' {x}) (y y' : FundamentalCycle Y)
        (a : singularChain Y.carrier (d + 1)), y'.chain =
          HAdd.hAdd (β := singularChain Y.carrier d) y.chain
            (singularChainBoundary Y.carrier (d + 1) a) →
        s (choiceEquiv P (S', y')) = (chainPhase ((official P).transportCochain S α) a : ℂ) *
          (chainPhase (((official P).toPathTransport S).prism α ((official P).gaugeDiff S S'))
            y'.chain : ℂ) * s (choiceEquiv P (S, y)) := fun S S' y y' a ha => by
      rw [← transitionFactor_choiceEquiv]
      exact h _ _ _ ((hadd y y' a).1 ha)
    refine ⟨fun S y y' a ha => ?_, fun S S' y => ?_⟩
    · have h1 := h' S S y y' a ha
      rwa [(official P).chainPhase_prism_self hα S
        (Manifold.IsFundamentalCycle.boundary_eq_zero y'.isFundamentalCycle), Circle.coe_one,
        mul_one] at h1
    · have h1 := h' S S' y y 0 (by rw [map_zero]; exact (add_zero _).symm)
      rwa [chainPhase_zero_right, Circle.coe_one, one_mul] at h1
  · rintro ⟨h1, h2⟩ t t' a ha
    obtain ⟨⟨S, y⟩, rfl⟩ := (choiceEquiv P).surjective t
    obtain ⟨⟨S', y'⟩, rfl⟩ := (choiceEquiv P).surjective t'
    obtain ⟨a, rfl⟩ := (otherChainEquiv Y.carrier (d + 1)).surjective a
    rw [transitionFactor_choiceEquiv, mul_comm (chainPhase _ a : ℂ), mul_assoc,
      ← h1 S y y' a ((hadd y y' a).2 ha)]
    exact h2 S S' y'

/-- **The lines agree**: the transgression line of a bundle in the proofs is the official hermitian
line of the bundle.  An element is sent to the same function, read on the choices of points. -/
def lineEquiv (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (P : Canon.FiniteGauge.PrincipalBundle G Y.carrier) :
    (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (α g)).1 ≃ₗ[ℂ]
      nerveBundleLine α hα (official P) where
  toFun s := (⟨fun S y => s.1 (choiceEquiv P (S, y)), (mem_lineSections_iff hα s.1).1 s.2⟩ :
    (official P).cycleLine α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun l := ⟨fun t => l ((choiceEquiv P).symm t).1 ((choiceEquiv P).symm t).2,
    (mem_lineSections_iff hα _).2 (by
      simp only [Equiv.symm_apply_apply]
      exact Subtype.prop (p := fun t => t ∈ (official P).cycleLine α) l)⟩
  left_inv s := by
    refine Subtype.ext (funext fun t => ?_)
    exact congrArg s.1 ((choiceEquiv P).apply_symm_apply t)
  right_inv l := by
    ext S y
    change l ((choiceEquiv P).symm (choiceEquiv P (S, y))).1 _ = _
    rw [Equiv.symm_apply_apply]

variable (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)

/-- The identification of the lines keeps the values. -/
@[simp]
theorem lineEquiv_apply
    (s : (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (α g)).1)
    (S : ∀ x, P.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    lineEquiv hα P s S y = s.1 (choiceEquiv P (S, y)) :=
  rfl

/-- **The inner products agree.** -/
theorem inner_lineEquiv
    (s s' : (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (α g)).1) :
    inner ℂ (lineEquiv hα P s) (lineEquiv hα P s') =
      (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (α g)).2 s.1 s'.1 := by
  have h : Nonempty (P.LineChoice d Y.orientation.toOther) :=
    ⟨choiceEquiv P ((official P).nonempty_points.some,
      ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩)⟩
  obtain ⟨⟨S, y⟩, hS⟩ := (choiceEquiv P).surjective h.some
  rw [nerveBundleLine.inner_eq _ _ S y, lineEquiv_apply, lineEquiv_apply, hS]
  unfold Canon.FiniteGauge.PrincipalBundle.transgressionLine
  rw [dif_pos h]
  rfl

/-- The official morphism of an isomorphism of bundles. -/
abbrev isoHom (φ : P.Iso Q) : official P ⟶ official Q :=
  isoEquivHom φ

/-- An isomorphism of bundles carries labels to labels. -/
theorem label_comp_iso (φ : P.Iso Q) (S : ∀ x, Q.proj ⁻¹' {x}) :
    label Q S ∘ φ = label P ((inv (isoHom φ)).mapPoints S) := by
  funext p
  refine ((label_eq_iff P _ rfl _).2 (φ.toHomeomorph.injective ?_)).symm
  have h : φ ((inv (isoHom φ)).toFun (S (P.proj p))) = S (P.proj p) :=
    congrArg (fun k : official Q ⟶ official Q => k.toFun (S (P.proj p)))
      (IsIso.inv_hom_id (isoHom φ))
  rw [φ.map_smul']
  change op (label Q S (φ p)) • φ ((inv (isoHom φ)).toFun (S (P.proj p))) = φ p
  rw [h, op_label_smul Q S (φ.proj_apply p)]

/-- **The maps of the lines agree**: the identification of the lines carries the map that an
isomorphism of bundles induces in the proofs to the official one. -/
theorem lineEquiv_lineMap (φ : P.Iso Q)
    (s : (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (α g)).1) :
    lineEquiv hα Q (φ.lineMap Y.orientation.toOther (fun g => Additive.ofMul (α g)) s) =
      nerveBundleLine.map (isoHom φ) (lineEquiv hα P s) := by
  ext S y
  rw [nerveBundleLine.map_apply, lineEquiv_apply, lineEquiv_apply]
  refine congrArg s.1 ?_
  unfold Canon.FiniteGauge.PrincipalBundle.LineChoice.comap
  congr 1
  exact label_comp_iso φ S

end Published2.Links.FiniteGauge
