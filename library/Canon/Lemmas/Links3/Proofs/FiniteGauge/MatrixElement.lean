import Canon.FiniteGauge.MatrixElement
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.FiniteGauge.RelativeBundleIntegral
import Canon.Lemmas.Links3.Proofs.Bordism.FundamentalChain
import Canon.Lemmas.Links3.Proofs.FiniteGauge.BoundaryField
import Canon.Lemmas.Links3.Proofs.FiniteGauge.StateSpace

/-!
# Matrix elements of a bordism in finite gauge theory

The matrix element of a bordism between bundles on its two ends is, in the proofs, the sum of the
actions of the bundles on the bordism with these boundary values, each class weighted by its mass.
Officially it is the integral of the same phase over the path transports on the bordism which
restrict to the path transports of the two bundles.  Both are read in the trivialisations of the
boundary lines given by points in the fibres and by fundamental cycles, and they are equal.

The half line is the first factor of the collars of an official bordism and the last factor in the
proofs, so in odd dimension the bordism has the opposite orientation; there the matrix elements of a
cocycle are those of its inverse.

## Main results

* `isAction_iff`: the action of a field is the phase of its path transport.
* `isMatrixElement_iff`: the matrix elements are equal.
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB AlgebraicTopology groupCohomology
open Canon.FiniteGauge (BoundaryField CircleCochain IsCircleCocycle inInclusion outInclusion)
open Published3.Links.OrientedBordism (official)
open scoped Manifold

noncomputable section

namespace Published3.Links.GaugeBundle

variable {G : Type} [Group G]

/-- A bundle map carries the labelling of its source to that of its target exactly when it carries
the points with the label `1` to points with the label `1`. -/
theorem forall_label_eq_iff {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {Q : Canon.FiniteGauge.PrincipalBundle G X} {P : Canon.FiniteGauge.PrincipalBundle G Z}
    {j : X → Z} (φ : Q.Map P j) (ψ : {ψ : Q.TotalSpace → G // Q.IsLabelling ψ})
    (ψ' : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) :
    (∀ q, ψ'.1 (φ q) = ψ.1 q) ↔
      ∀ x, φ (unitPoints ψ x : Q.TotalSpace) = (unitPoints ψ' (j x) : P.TotalSpace) := by
  constructor
  · intro h x
    exact eq_unitPoints ψ' ((φ.proj_apply' _).trans (congrArg j (unitPoints ψ x).2))
      ((h _).trans (apply_unitPoints ψ x))
  · intro h q
    have h1 : φ q = MulOpposite.op (ψ.1 q) • (unitPoints ψ' (j (Q.proj q)) : P.TotalSpace) := by
      conv_lhs => rw [← op_smul_unitPoints ψ (p := q) rfl]
      exact (φ.map_smul' _ _).trans (congrArg _ (h _))
    rw [h1, ψ'.2, apply_unitPoints, one_mul]

section Sum

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : FiniteGauge.PrincipalBundleB G X} {Q : FiniteGauge.PrincipalBundleB G Y}

/-- The choice of points in the fibres of a disjoint union of bundles given by choices for both. -/
def sumPoints (S : ∀ x, P.proj ⁻¹' {x}) (T : ∀ y, Q.proj ⁻¹' {y}) :
    ∀ z, (P.sum Q).proj ⁻¹' {z} :=
  Sum.rec (fun x => ⟨Sum.inl (S x : P.TotalSpace), congrArg Sum.inl (S x).2⟩)
    fun y => ⟨Sum.inr (T y : Q.TotalSpace), congrArg Sum.inr (T y).2⟩

/-- The path transport of a disjoint union of bundles. -/
theorem toPathTransport_sumPoints (S : ∀ x, P.proj ⁻¹' {x}) (T : ∀ y, Q.proj ⁻¹' {y}) :
    (P.sum Q).toPathTransport (sumPoints S T) =
      PathTransport.sum (P.toPathTransport S) (Q.toPathTransport T) := by
  rw [PathTransport.eq_sum_comap ((P.sum Q).toPathTransport (sumPoints S T)),
    ← toPathTransport_eq_comap (P.sum Q) P ⟨Sum.inl, continuous_inl⟩ continuous_inl
      (fun _ _ => rfl) (fun _ => rfl) _ S fun _ => rfl,
    ← toPathTransport_eq_comap (P.sum Q) Q ⟨Sum.inr, continuous_inr⟩ continuous_inr
      (fun _ _ => rfl) (fun _ => rfl) _ T fun _ => rfl]

end Sum

variable {d : ℕ} {X Y : Canon.ClosedOrientedManifold d} {V : Canon.Bordism X Y}
  {Qin : Canon.FiniteGauge.PrincipalBundle G X.carrier}
  {Qout : Canon.FiniteGauge.PrincipalBundle G Y.carrier}

/-- The identification of the restriction to both ends carries the points over them to the given
points exactly when the two bundle maps carry the given points to the points over the ends. -/
theorem mapPoints_inv_boundaryHom_iff (A : BoundaryField V Qin Qout)
    (S : ∀ x, (toOfficial A.bundle).proj ⁻¹' {x}) (Sin : ∀ x, (toOfficial Qin).proj ⁻¹' {x})
    (Sout : ∀ y, (toOfficial Qout).proj ⁻¹' {y}) :
    Hom.mapPoints (inv (boundaryHom A)) ((toOfficial A.bundle).pullbackPoints (ends V) S) =
        sumPoints Sin Sout ↔
      (∀ x, A.inMap (Sin x : Qin.TotalSpace) = (S (inInclusion V x) : A.bundle.TotalSpace)) ∧
        ∀ y, A.outMap (Sout y : Qout.TotalSpace) =
          (S (outInclusion V y) : A.bundle.TotalSpace) := by
  have h1 : Hom.mapPoints (inv (boundaryHom A)) ((toOfficial A.bundle).pullbackPoints (ends V) S) =
        sumPoints Sin Sout ↔ Hom.mapPoints (boundaryHom A) (sumPoints Sin Sout) =
          (toOfficial A.bundle).pullbackPoints (ends V) S :=
    ⟨fun h => by rw [← h, mapPoints_mapPoints_inv], fun h => by rw [← h, mapPoints_inv_mapPoints]⟩
  rw [h1]
  constructor
  · intro h
    have h' (z) := congrArg (fun t => t.1.1.2) (congrFun h z)
    exact ⟨fun x => h' (Sum.inl x), fun y => h' (Sum.inr y)⟩
  · rintro ⟨h, h'⟩
    funext z
    rcases z with x | y
    exacts [Subtype.ext (Subtype.ext (Prod.ext (congrArg Sum.inl (Sin x).2) (h x))),
      Subtype.ext (Subtype.ext (Prod.ext (congrArg Sum.inr (Sout y).2) (h' y)))]

/-- The signs of a cochain and of a chain cancel. -/
theorem pullbackEval_zsmul_zsmul {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (P : Canon.FiniteGauge.PrincipalBundle G Z) (f : CircleCochain G n) (ψ : P.TotalSpace → G)
    (c : Canon.singularChains Z n) :
    P.pullbackEval ((-1 : ℤ) ^ d • f) ψ ((-1 : ℤ) ^ d • c) = P.pullbackEval f ψ c := by
  have h : P.pullbackEval ((-1 : ℤ) ^ d • f) ψ = (-1 : ℤ) ^ d • P.pullbackEval f ψ :=
    Canon.singularChains_addHom_ext fun σ => by
      simp [Canon.FiniteGauge.PrincipalBundle.pullbackEval,
        Canon.FiniteGauge.PrincipalBundle.pullbackCochain]
  rw [h, AddMonoidHom.smul_apply, map_zsmul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

/-- The action of a bundle on a bordism with given boundary values does not depend on the
fundamental chain and on the points in the fibres away from the two ends. -/
theorem chainPhase_gauge_eq {M N : BordismB.ClosedOrientedManifold d} {W : BordismB M N}
    {y : BordismB.FundamentalCycle M} {y' : BordismB.FundamentalCycle N}
    {α : (Fin (d + 1) → G) → Circle} (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (w w' : W.FundamentalChain y y') (ρ : PathTransport W.carrier G) {k : W.carrier → G}
    (hin : k ∘ W.inEnd = fun _ => 1) (hout : k ∘ W.outEnd = fun _ => 1) :
    chainPhase ((ρ.gauge k).cochain α) w'.chain = chainPhase (ρ.cochain α) w.chain := by
  obtain ⟨b, hb⟩ := W.exists_boundary_eq_sub w.isFundamentalCycle w'.isFundamentalCycle
    (w.boundary_eq.trans w'.boundary_eq.symm)
  have hw' : w'.chain = HAdd.hAdd (β := singularChain W.carrier (d + 1)) w.chain
      (singularChainBoundary W.carrier (d + 2) b) := by
    rw [hb]
    exact (add_sub_cancel _ _).symm
  have hw : singularChainBoundary W.carrier (d + 1) w.chain =
      singularChainPush d W.outEnd y'.chain - singularChainPush d W.inEnd y.chain :=
    w.boundary_eq
  have h₁ : ρ.prism α k ∘ singularSimplexMap d W.inEnd = (ρ.comap W.inEnd).prism α fun _ => 1 := by
    rw [← hin]
    rfl
  have h₂ : ρ.prism α k ∘ singularSimplexMap d W.outEnd =
      (ρ.comap W.outEnd).prism α fun _ => 1 := by
    rw [← hout]
    rfl
  have h₃ : chainPhase ((ρ.gauge k).cochain α) w.chain = chainPhase (ρ.cochain α) w.chain := by
    rw [ρ.cochain_gauge hα k, chainPhase_add_left, chainPhase_singularCoboundary, hw,
      chainPhase_sub_right, chainPhase_singularChainPush, chainPhase_singularChainPush, h₁, h₂,
      chainPhase_prism_fun_one hα _ y'.isFundamentalCycle.boundary_eq_zero,
      chainPhase_prism_fun_one hα _ y.isFundamentalCycle.boundary_eq_zero, div_one, mul_one]
  rw [hw', chainPhase_add_right, chainPhase_cochain_boundary hα, mul_one, h₃]

/-- The points in the fibres of a bundle of a choice that trivialises its line. -/
abbrev choicePoints {X : Canon.ClosedOrientedManifold d}
    {Q : Canon.FiniteGauge.PrincipalBundle G X.carrier} (t : Q.LineChoice d X.orientation) :
    ∀ x, (toOfficial Q).proj ⁻¹' {x} :=
  (lineChoiceEquiv (Y := .ofOther X) Q t).1

/-- The official fundamental cycle of a choice that trivialises the line of a bundle. -/
abbrev choiceCycle {X : Canon.ClosedOrientedManifold d}
    {Q : Canon.FiniteGauge.PrincipalBundle G X.carrier} (t : Q.LineChoice d X.orientation) :
    BordismB.FundamentalCycle (.ofOther X) :=
  (lineChoiceEquiv (Y := .ofOther X) Q t).2

/-- The official fundamental cycle of a choice is its cycle. -/
theorem otherChainEquiv_choiceCycle {X : Canon.ClosedOrientedManifold d}
    {Q : Canon.FiniteGauge.PrincipalBundle G X.carrier} (t : Q.LineChoice d X.orientation) :
    otherChainEquiv X.carrier d (choiceCycle t).chain = t.cycle :=
  AddEquiv.apply_symm_apply _ _

variable {f : CircleCochain G (d + 1)} {tin : Qin.LineChoice d X.orientation}
  {tout : Qout.LineChoice d Y.orientation}

/-- **The action of a field** is the phase of its path transport on a fundamental chain of the
official bordism, for points in the fibres which the boundary identifications carry to the given
points. -/
theorem isAction_iff (A : BoundaryField V Qin Qout) (u : Circle) :
    A.IsAction ((-1 : ℤ) ^ d • f) tin tout u ↔
      ∃ (S : ∀ x, (toOfficial A.bundle).proj ⁻¹' {x})
        (w : (official V).FundamentalChain (choiceCycle tin) (choiceCycle tout)),
        Hom.mapPoints (inv (boundaryHom A)) ((toOfficial A.bundle).pullbackPoints (ends V) S) =
          sumPoints (choicePoints tin) (choicePoints tout) ∧
        u = chainPhase (((toOfficial A.bundle).toPathTransport S).cochain fun g => (f g).toMul)
          w.chain := by
  have key (ψ : {ψ : A.bundle.TotalSpace → G // A.bundle.IsLabelling ψ}) :
      Hom.mapPoints (inv (boundaryHom A))
            ((toOfficial A.bundle).pullbackPoints (ends V) (unitPoints ψ)) =
          sumPoints (choicePoints tin) (choicePoints tout) ↔
        (∀ q, ψ.1 (A.inMap q) = tin.label q) ∧ ∀ q, ψ.1 (A.outMap q) = tout.label q :=
    (mapPoints_inv_boundaryHom_iff A _ _ _).trans
      (and_congr (forall_label_eq_iff A.inMap ⟨tin.label, tin.isLabelling⟩ ψ).symm
        (forall_label_eq_iff A.outMap ⟨tout.label, tout.isLabelling⟩ ψ).symm)
  have hc := OrientedBordism.exists_fundamentalChain_iff V (choiceCycle tin) (choiceCycle tout)
  simp only [otherChainEquiv_choiceCycle] at hc
  constructor
  · rintro ⟨ψ, c, hψ, h₁, h₂, h₃, h₄, rfl⟩
    obtain ⟨w, rfl⟩ := (hc c).2 ⟨h₃, h₄⟩
    refine ⟨unitPoints ⟨ψ, hψ⟩, w, (key ⟨ψ, hψ⟩).2 ⟨h₁, h₂⟩, ?_⟩
    rw [pullbackEval_zsmul_zsmul]
    exact pullbackEval_eq_chainPhase ⟨ψ, hψ⟩ f w.chain
  · rintro ⟨S, w, hS, rfl⟩
    obtain ⟨ψ, rfl⟩ := (labellingEquiv A.bundle).surjective S
    obtain ⟨h₁, h₂⟩ := (key ψ).1 hS
    obtain ⟨h₃, h₄⟩ := (hc _).1 ⟨w, rfl⟩
    refine ⟨ψ.1, _, ψ.2, h₁, h₂, h₃, h₄, ?_⟩
    rw [pullbackEval_zsmul_zsmul]
    exact (pullbackEval_eq_chainPhase ψ f w.chain).symm

/-- The inclusion of both ends is injective. -/
theorem injective_ends (V : Canon.Bordism X Y) : Function.Injective (ends V) :=
  Function.Injective.sumElim
    (fun _ _ h => (Prod.ext_iff.1 (V.isOpenEmbedding_inCollar.injective h)).1)
    (fun _ _ h => (Prod.ext_iff.1 (V.isOpenEmbedding_outCollar.injective h)).1)
    fun _ _ h => Set.disjoint_left.1 V.disjoint_collars ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- The official matrix element as an integral over the bundles with a given restriction to both
ends. -/
theorem matrixElement_eq_bundleIntegral [Finite G] {α : (Fin (d + 1) → G) → Circle}
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (w : (official V).FundamentalChain (choiceCycle tin) (choiceCycle tout)) :
    matrixElement α hα w ((toOfficial Qin).toPathTransport (choicePoints tin))
        ((toOfficial Qout).toPathTransport (choicePoints tout)) =
      bundleIntegral (Set.range (ends V)) {ρ | ρ.comap (ends V) =
        ((toOfficial Qin).sum (toOfficial Qout)).toPathTransport
          (sumPoints (choicePoints tin) (choicePoints tout))}
        fun ρ => (chainPhase (ρ.cochain α) w.chain : ℂ) := by
  have hin : (official V).inEnd = inInclusion V :=
    ContinuousMap.ext (OrientedBordism.inEnd_official V)
  have hout : (official V).outEnd = outInclusion V :=
    ContinuousMap.ext (OrientedBordism.outEnd_official V)
  have key (ρ : PathTransport V.carrier G) : ρ.comap (ends V) =
        ((toOfficial Qin).sum (toOfficial Qout)).toPathTransport
          (sumPoints (choicePoints tin) (choicePoints tout)) ↔
      ρ.comap (inInclusion V) = (toOfficial Qin).toPathTransport (choicePoints tin) ∧
        ρ.comap (outInclusion V) = (toOfficial Qout).toPathTransport (choicePoints tout) := by
    rw [toPathTransport_sumPoints, PathTransport.eq_sum_comap (ρ.comap (ends V)),
      PathTransport.sum_eq_sum_iff]
    rfl
  have h₁ : Set.range (official V).inEnd ∪ Set.range (official V).outEnd = Set.range (ends V) := by
    rw [hin, hout]
    exact (Set.Sum.elim_range _ _).symm
  have h₂ : {ρ : PathTransport (official V).carrier G |
        ρ.comap (official V).inEnd = (toOfficial Qin).toPathTransport (choicePoints tin) ∧
          ρ.comap (official V).outEnd = (toOfficial Qout).toPathTransport (choicePoints tout)} =
      {ρ : PathTransport V.carrier G | ρ.comap (ends V) =
        ((toOfficial Qin).sum (toOfficial Qout)).toPathTransport
          (sumPoints (choicePoints tin) (choicePoints tout))} := by
    rw [hin, hout]
    exact Set.ext fun ρ => (key ρ).symm
  exact congrArg₂ (fun (B : Set V.carrier) C => bundleIntegral B C
    fun ρ => (chainPhase (ρ.cochain α) w.chain : ℂ)) h₁ h₂

/-- **Matrix elements agree.**  The matrix element of a bordism of the proofs between two bundles on
its ends is that of the official bordism on the same points, for every choice of points in the
fibres and of fundamental cycles of the ends; in odd dimension the cocycle is replaced by its
inverse, because the official bordism has the opposite orientation there. -/
theorem isMatrixElement_iff [Finite G] (hf : IsCircleCocycle f)
    (w : (official V).FundamentalChain (choiceCycle tin) (choiceCycle tout)) (z : ℂ) :
    Canon.FiniteGauge.IsMatrixElement V ((-1 : ℤ) ^ d • f) tin tout z ↔
      z = matrixElement (fun g => (f g).toMul) ((isCircleCocycle_iff f).1 hf) w
        ((toOfficial Qin).toPathTransport (choicePoints tin))
        ((toOfficial Qout).toPathTransport (choicePoints tout)) := by
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (Canon.collarModel d)
    V.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (Canon.collarModel d) V.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) X.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) Y.carrier
  have hα := (isCircleCocycle_iff f).1 hf
  let Q := (toOfficial Qin).sum (toOfficial Qout)
  let Sec := sumPoints (P := toOfficial Qin) (Q := toOfficial Qout) (choicePoints tin)
    (choicePoints tout)
  choose S hS using fun a : CostructuredArrow (pullbackFunctor G (ends V)) Q =>
    exists_mapPoints_pullbackPoints_eq (injective_ends V) a Sec
  -- the action of a relative bundle
  let u (a : CostructuredArrow (pullbackFunctor G (ends V)) Q) : Circle :=
    chainPhase ((a.left.toPathTransport (S a)).cochain fun g => (f g).toMul) w.chain
  have hu (a : CostructuredArrow (pullbackFunctor G (ends V)) Q) (S' : ∀ x, a.left.proj ⁻¹' {x})
      (hS' : Hom.mapPoints a.hom (a.left.pullbackPoints (ends V) S') = Sec)
      (w' : (official V).FundamentalChain (choiceCycle tin) (choiceCycle tout)) :
      chainPhase ((a.left.toPathTransport S').cochain fun g => (f g).toMul) w'.chain = u a := by
    obtain ⟨k, hk, h⟩ := exists_gauge_of_mapPoints_eq a (hS a) hS'
    rw [h]
    exact chainPhase_gauge_eq (W := official V) hα w w' (a.left.toPathTransport (S a))
      (funext fun x => hk _ ⟨Sum.inl x, (OrientedBordism.inEnd_official V x).symm⟩)
      (funext fun y => hk _ ⟨Sum.inr y, (OrientedBordism.outEnd_official V y).symm⟩)
  have hiso (a b : CostructuredArrow (pullbackFunctor G (ends V)) Q) (h : IsIsomorphic a b) :
      u a = u b := by
    obtain ⟨e⟩ := h
    rw [← hu b _ (mapPoints_left_mapPoints_eq e.hom (hS a)) w, toPathTransport_mapPoints]
  -- the same action as a function of the classes of fields
  let F := CostructuredArrow.ofCore (pullbackFunctor G (ends V)) Q
  let v (q : BoundaryField.Classes V Qin Qout) : Circle :=
    u (F.obj (fieldClassEquiv V Qin Qout q).out)
  have hv (A : BoundaryField V Qin Qout) (c : Circle) :
      A.IsAction ((-1 : ℤ) ^ d • f) tin tout c ↔ c = v (Quot.mk _ A) := by
    have h : IsIsomorphic (fieldClassEquiv V Qin Qout (Quot.mk _ A)).out
      (fieldEquiv V Qin Qout A) := Quotient.mk_out (s := isIsomorphicSetoid _) _
    have hA : v (Quot.mk _ A) = u (F.obj (fieldEquiv V Qin Qout A)) := hiso _ _ (h.map F.mapIso)
    rw [isAction_iff, hA]
    exact ⟨fun ⟨S', w', h', hc⟩ => hc.trans (hu (F.obj (fieldEquiv V Qin Qout A)) S' h' w'),
      fun hc => ⟨S (F.obj (fieldEquiv V Qin Qout A)), w, hS (F.obj (fieldEquiv V Qin Qout A)), hc⟩⟩
  have hsum : ∑ᶠ q : BoundaryField.Classes V Qin Qout, (q.mass : ℂ) * (v q : ℂ) =
      matrixElement (fun g => (f g).toMul) hα w
        ((toOfficial Qin).toPathTransport (choicePoints tin))
        ((toOfficial Qout).toPathTransport (choicePoints tout)) := by
    let K (a : CostructuredArrow (pullbackFunctor G (ends V)) Q) : ℂ :=
      (Nat.card (Aut a) : ℂ)⁻¹ * u a
    have hK (a b) (h : IsIsomorphic a b) : K a = K b := by
      obtain ⟨e⟩ := h
      exact congrArg₂ (fun (n : ℕ) (t : Circle) => (n : ℂ)⁻¹ * (t : ℂ))
        (Nat.card_congr e.conjAut.toEquiv) (hiso a b ⟨e⟩)
    have hF (a : CostructuredArrow (pullbackFunctor G (ends V)).core (Core.mk Q)) :
        Nat.card (Aut a) = Nat.card (Aut (F.obj a)) :=
      Nat.card_congr (CostructuredArrow.autMulEquivOfCore _ _ a).toEquiv
    have h₁ : ∑ᶠ q : BoundaryField.Classes V Qin Qout, (q.mass : ℂ) * (v q : ℂ) =
        ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle (ends V) Q)), K (F.obj c.out) := by
      rw [← finsum_comp_equiv (fieldClassEquiv V Qin Qout)]
      refine finsum_congr fun q => congrArg (· * (v q : ℂ)) ?_
      have hq : Nat.card (Aut (fieldClassEquiv V Qin Qout q).out) =
          Nat.card (Aut (F.obj (fieldClassEquiv V Qin Qout q).out)) := hF _
      rw [← inv_card_aut_out_fieldClassEquiv, hq, Rat.cast_inv, Rat.cast_natCast]
    rw [h₁, matrixElement_eq_bundleIntegral hα w]
    refine (CostructuredArrow.finsum_isoClass_ofCore _ _ K hK).trans ?_
    refine finsum_isoClass_costructuredArrow_eq_bundleIntegral hX (injective_ends V) Q Sec _ ?_
      (fun a => (u a : ℂ)) ?_
    · exact fun ρ k _ hk => congrArg ((↑) : Circle → ℂ)
        (chainPhase_gauge_eq (W := official V) hα w w ρ
          (funext fun x => hk _ ⟨Sum.inl x, (OrientedBordism.inEnd_official V x).symm⟩)
          (funext fun y => hk _ ⟨Sum.inr y, (OrientedBordism.outEnd_official V y).symm⟩))
    · exact fun a S' h => congrArg ((↑) : Circle → ℂ) (hu a S' h w).symm
  rw [← hsum]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain rfl : a = v := funext fun q => by
      obtain ⟨A, rfl⟩ := Quot.exists_rep q
      exact (hv A _).1 (ha A)
    rfl
  · rintro rfl
    exact ⟨v, fun A => (hv A _).2 rfl, rfl⟩

end Published3.Links.GaugeBundle
