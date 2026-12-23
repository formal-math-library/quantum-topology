/-
The Chern–Simons line of a connection as the line of invariant sections.
-/
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Sections

/-!
# The Chern–Simons line from the sections of the bundle

For a compact simply connected group there are two constructions of the Chern–Simons line of a
connection `η` on a bundle `Q` over a closed oriented surface: the functions of the classifying maps
of `η`, and the functions of the sections of `Q` that are invariant under the Wess–Zumino–Witten
cocycle. This file proves that the two lines are isometric. The value of an invariant section at `q`
is the value of an element of the line at a classifying map `F` and a fundamental cycle `y`, times
the phase of `∫_c α - h(π_*c)`. Here `α` is the Chern–Simons form of the universal connection, and
`c` is a three-chain of the universal bundle with `∂c = (F ∘ q)_* y`.

## Main definitions

* `FurtherNotions.ChernSimonsLine.lineEquiv`: the isomorphism.

## Main results

* `FurtherNotions.ChernSimonsLine.lineEquiv_apply`: the values of the isomorphism.
* `FurtherNotions.ChernSimonsLine.inner_lineEquiv`: it is an isometry.
-/

open CategoryTheory Bundle MulOpposite Manifold LieGroup ChernSimons FurtherTheory.WessZuminoWitten
open FiniteGauge ChernSimons.UniversalData FurtherTheory
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ChernSimonsLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {Q : SurfaceBundle I G} {η : Q.Connection}
  {β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}

/-- The value of an element of the line at a section does not depend on the classifying map and the
fundamental cycle. -/
theorem apply_mul_eq (hβ : D.IsPotential β) (σ : D.line Q.surface.orientation η.1)
    (q : SmoothSection Q) (F F' : PrincipalBundle.connectionMaps D.connection η.1)
    (y y' : SmoothFundamentalCycle Q.surface.orientation 2) :
    AddCircle.toCircle (-β (pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain)) * σ.1 F y =
      AddCircle.toCircle (-β (pushChain (F'.2.1.comp q.contMDiff_toFun) 2 y'.chain)) *
        σ.1 F' y' := by
  choose u hu using D.exists_generator hβ
  obtain ⟨e, he⟩ := exists_closed_equiv hu (Q.field η)
  obtain ⟨c, rfl⟩ := e.surjective σ
  obtain ⟨i, rfl⟩ := BorderedField.exists_index_of_surface (Q.field η).toBordered y
  obtain ⟨i', rfl⟩ := BorderedField.exists_index_of_surface (Q.field η).toBordered y'
  rw [he c F _ i rfl, he c F' _ i' rfl, mul_left_comm, mul_left_comm _ c]
  have h := generator_mul_eq hβ (hu (Q.field η).toBordered) q.contMDiff_toFun q.proj_toFun
    (fun x => isEmptyElim x) (F', i') (F, i)
  rw [mul_comm, mul_comm (u _ (F', i'))] at h
  exact congrArg (fun z : Circle => c * (z : ℂ)) h

/-- A section of the bundle gives a coordinate on the line. -/
theorem exists_coordinate (hβ : D.IsPotential β) (q : SmoothSection Q) :
    ∃ e : D.line Q.surface.orientation η.1 ≃ₗ[ℂ] ℂ, ∀ σ F y, e σ =
      AddCircle.toCircle (-β (pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain)) * σ.1 F y := by
  choose u hu using D.exists_generator hβ
  obtain ⟨e, he⟩ := exists_closed_equiv hu (Q.field η)
  obtain ⟨⟨F₀, i₀⟩⟩ := D.nonempty_point (Q.field η).toBordered
  refine ⟨e.symm.trans (AddCircle.toCircle (-β (pushChain (F₀.2.1.comp q.contMDiff_toFun) 2
    i₀.surface.chain)) * u (Q.field η).toBordered (F₀, i₀)).scalarIsometry.toLinearEquiv,
    fun σ F y => ?_⟩
  have h := he (e.symm σ) F₀ i₀.surface i₀ rfl
  rw [e.apply_symm_apply] at h
  refine Eq.trans ?_ (apply_mul_eq hβ σ q F₀ F i₀.surface y)
  refine Eq.trans ?_ (congrArg (fun z : ℂ => _ * z) h.symm)
  exact (mul_assoc _ _ _).trans (congrArg (fun z : ℂ => _ * z) (mul_comm _ _))

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- The potential at the image of the section `q · g`. -/
theorem toCircle_neg_potential (hβ : D.IsPotential β) {q q' : SmoothSection Q} (ψ : q ⟶ q')
    (F : PrincipalBundle.connectionMaps D.connection η.1)
    (y : SmoothFundamentalCycle Q.surface.orientation 2) :
    AddCircle.toCircle (-β (pushChain (F.2.1.comp q'.contMDiff_toFun) 2 y.chain)) =
      cocycle D.form (q.form η) (quotientMap ψ) *
        AddCircle.toCircle (-β (pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain)) := by
  obtain ⟨i, rfl⟩ := BorderedField.exists_index_of_surface (Q.field η).toBordered y
  let g := quotientMap ψ
  obtain ⟨c₀, hc₀⟩ := exists_chainBoundary_eq_pushChain (I := I) (G := G) 1 i.surface
  obtain ⟨c₁, hc₁⟩ := exists_chainBoundary_eq_pushChain g i.surface
  have := (Q.field η).toBordered.secondCountableTopology_carrier
  have hF := F.2.1.comp q.contMDiff_toFun
  have hs : ∀ k : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯, ContMDiff (𝓡 2) D.IP ∞ fun y =>
      op (k y) • F.1 (q y) := fun k => D.isSmooth.contMDiff_smul.comp (hF.prodMk k.contMDiff)
  have key := hβ.smul_sub_smul finrank_euclideanSpace_fin hF
    (1 : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯).contMDiff g.contMDiff (hs 1) (hs g)
    (Q.field η).toBordered.contMDiff_incl i.chainBoundary_surface (funext fun x => isEmptyElim x)
    (c := c₀ - c₁) (by rw [map_sub, hc₀, hc₁])
  have hform : (oneForm fun x => D.connection ((F.1 ∘ q) x) ∘L mfderiv (𝓡 2) D.IP (F.1 ∘ q) x) =
      oneForm (q.form η) :=
    congrArg oneForm (funext fun y => (comp_mfderiv_comp (F.2.1.mdifferentiable (by simp))
      (q.contMDiff_toFun.mdifferentiable (by simp)) D.connection y).trans
        (congrArg (fun L : TangentSpace Q.IQ (q y) →L[ℝ] GroupLieAlgebra I G =>
          L ∘L mfderiv (𝓡 2) Q.IQ q y) (F.2.2.2 (q y))))
  have hg1 : gaugeForm D.form (oneForm (q.form η)) (1 : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯) = 0 :=
    gaugeForm_const D.form _ 1
  have e0 : pushChain (hs 1) 2 i.surface.chain = pushChain hF 2 i.surface.chain :=
    pushChain_congr _ _ (fun y => (congrArg (· • F.1 (q y)) op_one).trans (one_smul _ _)) _ _
  have e1 : pushChain (hs g) 2 i.surface.chain =
      pushChain (F.2.1.comp q'.contMDiff_toFun) 2 i.surface.chain :=
    pushChain_congr _ _ (fun y => (F.2.2.1 _ _).symm.trans
      (congrArg F.1 (quotientMap_smul ψ y))) _ _
  rw [hform, hg1, chainIntegral_zero, e0, e1, zero_sub, map_sub, AddCircle.coe_add,
    AddCircle.coe_sub, ← wessZumino_eq hc₀, ← wessZumino_eq hc₁, wessZumino_one, zero_sub,
    AddCircle.coe_neg, neg_add, neg_neg, neg_neg] at key
  rw [cocycle_eq i.surface (isSmoothForm_gaugeForm _ (q.isSmoothForm_form η) g.contMDiff),
    ← AddCircle.toCircle_add]
  refine congrArg AddCircle.toCircle ?_
  rw [← sub_eq_iff_eq_add, neg_sub_neg]
  exact key

/-- The isomorphism in terms of a potential. -/
theorem exists_lineEquiv_of_isPotential (hβ : D.IsPotential β) :
    ∃ e : D.line Q.surface.orientation η.1 ≃ₗ[ℂ] sectionLine D.form η,
      ∀ σ (q : SmoothSection Q) (F : PrincipalBundle.connectionMaps D.connection η.1)
        (y : SmoothFundamentalCycle Q.surface.orientation 2), e σ q =
          AddCircle.toCircle (-β (pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain)) *
            σ.1 F y := by
  let q₀ : SmoothSection Q := Classical.arbitrary _
  obtain ⟨f, hf⟩ := exists_coordinate (η := η) hβ q₀
  refine ⟨f.trans (sectionLine.trivialization q₀).symm.toLinearEquiv, fun σ q F y => ?_⟩
  have h1 : (sectionLine.trivialization (P := D.form) (η := η) q₀).symm (f σ) q₀ = f σ :=
    (sectionLine.trivialization q₀).apply_symm_apply (f σ)
  have h2 := isInvariantSection_iff.1 (sectionLine.isInvariantSection
    ((sectionLine.trivialization (P := D.form) (η := η) q₀).symm (f σ))) q₀ q default
  refine h2.symm.trans ?_
  rw [h1, hf σ F y, toCircle_neg_potential hβ (default : q₀ ⟶ q) F y]
  exact (mul_assoc _ _ _).symm

omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] in
/-- A potential at a boundary. -/
theorem cochainPhase_mul_eq (hβ : D.IsPotential β) {c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ}
    {z : SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ} (hc : chainBoundary 2 c = z) {s t : ℂ}
    (h : s = AddCircle.toCircle (-β z) * t) :
    D.cochainPhase (pushChain D.isSmooth.contMDiff_proj 3 c) * s =
      phase (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩) c) * t := by
  rw [h, ← mul_assoc, ← hc, hβ c, UniversalData.cochainPhase, phase, ← Circle.coe_mul,
    ← AddCircle.toCircle_add, neg_sub, add_sub_cancel]

variable (D η) in
/-- The Chern–Simons line is isomorphic to the line of invariant sections. -/
theorem exists_lineEquiv : ∃ e : D.line Q.surface.orientation η.1 ≃ₗ[ℂ] sectionLine D.form η,
    ∀ σ (q : SmoothSection Q) (F : PrincipalBundle.connectionMaps D.connection η.1)
      (y : SmoothFundamentalCycle Q.surface.orientation 2)
      (c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ),
      chainBoundary 2 c = pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain →
        D.cochainPhase (pushChain D.isSmooth.contMDiff_proj 3 c) * e σ q =
          phase (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
            ⟨D.connection, D.isConnection⟩) c) * σ.1 F y :=
  have h := D.exists_potential fun _ hc => D.cochain_pushChain_proj_eq_chernSimonsForm hc
  (exists_lineEquiv_of_isPotential h.choose_spec).imp fun _ he σ q F y _ hc =>
    cochainPhase_mul_eq h.choose_spec hc (he σ q F y)

variable (D η) in
omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] in
/-- The inner product of the line is that of the values at a classifying map and a cycle. -/
theorem exists_inner_line_eq : ∃ (F : PrincipalBundle.connectionMaps D.connection η.1)
    (y : SmoothFundamentalCycle Q.surface.orientation 2),
    ∀ ρ σ : D.line Q.surface.orientation η.1, inner ℂ ρ σ = conj (ρ.1 F y) * σ.1 F y := by
  have hF : Nonempty (PrincipalBundle.connectionMaps D.connection η.1) :=
    (exists_classifying_cycle D (Q.field η)).1
  have hy := SmoothFundamentalCycle.nonempty_surface Q.surface.orientation
  have h : ∀ {X V : Type} [AddCommGroup V] [Module ℂ V] (h : Nonempty X) (f : X → V),
      someValue X V f = f h.some := fun h f => by simp [someValue, h]
  refine ⟨hF.some, hy.some, fun ρ σ => ?_⟩
  show conj (someValue _ ℂ (someValue _ _ ρ.1)) * someValue _ ℂ (someValue _ _ σ.1) = _
  rw [h hF, h hF, h hy, h hy]

variable (D η) in
/-- **The Chern–Simons line is the line of invariant sections.** -/
def lineEquiv : D.line Q.surface.orientation η.1 ≃ₗ[ℂ] sectionLine D.form η :=
  (exists_lineEquiv D η).choose

/-- The values of the isomorphism. -/
theorem lineEquiv_apply (σ : D.line Q.surface.orientation η.1) (q : SmoothSection Q)
    {F : PrincipalBundle.connectionMaps D.connection η.1}
    {y : SmoothFundamentalCycle Q.surface.orientation 2}
    {c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ}
    (hc : chainBoundary 2 c = pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain) :
    D.cochainPhase (pushChain D.isSmooth.contMDiff_proj 3 c) * lineEquiv D η σ q =
      phase (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩) c) * σ.1 F y :=
  (exists_lineEquiv D η).choose_spec σ q F y c hc

/-- Numbers that differ by numbers of modulus one have the same inner products. -/
theorem inner_eq_of_mul_eq {a b : Circle} {x y s t : ℂ} (hx : a * x = b * s) (hy : a * y = b * t) :
    inner ℂ x y = conj s * t := by
  have h := a.scalarIsometry.inner_map_map x y
  have h' := b.scalarIsometry.inner_map_map s t
  rw [mul_comm, ← RCLike.inner_apply, ← h, ← h']
  exact congrArg₂ (inner ℂ) hx hy

set_option maxHeartbeats 400000 in
/-- **The isomorphism is an isometry.** -/
theorem inner_lineEquiv (ρ σ : D.line Q.surface.orientation η.1) :
    inner ℂ (lineEquiv D η ρ) (lineEquiv D η σ) = inner ℂ ρ σ := by
  obtain ⟨F, y, h⟩ := exists_inner_line_eq D η
  let q : SmoothSection Q := Classical.arbitrary _
  obtain ⟨c, hc⟩ := D.exists_chainBoundary_eq_two
    (c := pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain) (by
      rw [chainBoundary_pushChain, y.chainBoundary_eq_zero, map_zero])
  exact (sectionLine.inner_eq _ _ q).trans
    ((inner_eq_of_mul_eq (lineEquiv_apply ρ q hc) (lineEquiv_apply σ q hc)).trans (h ρ σ).symm)

end FurtherNotions.ChernSimonsLine
