/-
Two subspaces of the first real cohomology of two tori.
-/
import Canon.Lemmas.Bordism.ComponentLagrangian

/-!
# Two tori

The classes of two tori that vanish on the second one fill half of the first real cohomology, but
they are not isotropic.  The pairs of classes with the same first and opposite second periods form
a Lagrangian subspace which is no direct sum of two lines.

## Main definitions

* `FurtherTheory.firstTorusClasses`, `FurtherTheory.mirrorClasses`: the two subspaces.

## Main results

* `FurtherTheory.two_mul_finrank_firstTorusClasses`,
  `FurtherTheory.not_isLagrangianB_firstTorusClasses`.
* `FurtherTheory.isLagrangianB_mirrorClasses`.
-/

open AlgebraicTopology Manifold Manifold.FlatTorus Module

noncomputable section

namespace FurtherTheory

/-- The restriction to the first of two tori. -/
abbrev onFirst : singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1 →ₗ[ℝ]
    singularCohomologyB ℝ (FlatTorus 2) ℝ 1 :=
  singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))

/-- The restriction to the second of two tori. -/
abbrev onSecond : singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1 →ₗ[ℝ]
    singularCohomologyB ℝ (FlatTorus 2) ℝ 1 :=
  singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))

/-- The classes of two tori that vanish on the second. -/
def firstTorusClasses : Submodule ℝ (singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1) :=
  LinearMap.ker onSecond

/-- The classes of two tori with the same first and opposite second periods. -/
def mirrorClasses : Submodule ℝ (singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1) :=
  LinearMap.ker (periodOne ℝ ∘ₗ onFirst - periodOne ℝ ∘ₗ onSecond) ⊓
    LinearMap.ker (periodTwo ℝ ∘ₗ onFirst + periodTwo ℝ ∘ₗ onSecond)

/-- The first cohomology of the torus is a plane. -/
def periodEquiv : singularCohomologyB ℝ (FlatTorus 2) ℝ 1 ≃ₗ[ℝ] ℝ × ℝ :=
  LinearEquiv.ofBijective ((periodOne ℝ).prod (periodTwo ℝ))
    ⟨fun _ _ h => eq_of_periodOne_eq_of_periodTwo_eq ℝ (congrArg Prod.fst h) (congrArg Prod.snd h),
      fun p => by
        obtain ⟨v, h₁, h₂⟩ := exists_periodOne_eq_and_periodTwo_eq ℝ p.1 p.2
        exact ⟨v, Prod.ext h₁ h₂⟩⟩

/-- The first cohomology of two tori is the product of those of the tori. -/
def onBothEquiv : singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1 ≃ₗ[ℝ]
    singularCohomologyB ℝ (FlatTorus 2) ℝ 1 × singularCohomologyB ℝ (FlatTorus 2) ℝ 1 :=
  LinearEquiv.ofBijective (onFirst.prod onSecond)
    ⟨(injective_iff_map_eq_zero _).2 fun c h =>
        singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 c
          (congrArg Prod.fst h) (congrArg Prod.snd h),
      fun p => by
        obtain ⟨c, h₁, h₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
          (X := FlatTorus 2) (Y := FlatTorus 2) ℝ ℝ 1 p.1 p.2
        exact ⟨c, Prod.ext h₁ h₂⟩⟩

/-- The classes that vanish on the second torus fill half of the first cohomology. -/
theorem two_mul_finrank_firstTorusClasses :
    2 * finrank ℝ firstTorusClasses =
      finrank ℝ (singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1) := by
  have h1 : finrank ℝ (singularCohomologyB ℝ (FlatTorus 2) ℝ 1) = 2 := by
    rw [periodEquiv.finrank_eq, finrank_prod, finrank_self]
  have : FiniteDimensional ℝ (singularCohomologyB ℝ (FlatTorus 2) ℝ 1) :=
    periodEquiv.symm.finiteDimensional
  have : FiniteDimensional ℝ (singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1) :=
    onBothEquiv.symm.finiteDimensional
  have h2 : finrank ℝ (singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1) = 4 := by
    rw [onBothEquiv.finrank_eq, finrank_prod, h1]
  have h3 := onSecond.finrank_range_add_finrank_ker
  have h4 : LinearMap.range onSecond = ⊤ := LinearMap.range_eq_top.2 fun v => by
    obtain ⟨c, -, h⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := FlatTorus 2) (Y := FlatTorus 2) ℝ ℝ 1 v v
    exact ⟨c, h⟩
  rw [h4, finrank_top, h1, h2] at h3
  rw [h2]
  unfold firstTorusClasses
  omega

/-- The classes that vanish on the second torus do not form a Lagrangian subspace. -/
theorem not_isLagrangianB_firstTorusClasses :
    ¬ (singularCohomologyB.sumForm (periodForm ℝ) (periodForm ℝ)).IsLagrangianB
      firstTorusClasses := by
  intro hL
  obtain ⟨c, hc, hc'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
    (Y := FlatTorus 2) ℝ ℝ 1 (windingClassOne ℝ)
  obtain ⟨d, hd, hd'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
    (Y := FlatTorus 2) ℝ ℝ 1 (windingClassTwo ℝ)
  have h0 := hL.1 c (LinearMap.mem_ker.2 hc') d (LinearMap.mem_ker.2 hd')
  rw [singularCohomologyB.sumForm_apply, hc, hd, hc', map_zero, LinearMap.zero_apply, add_zero,
    periodForm_windingClassOne_windingClassTwo] at h0
  exact one_ne_zero h0

/-- The mirror classes in terms of their periods. -/
theorem mem_mirrorClasses {c : singularCohomologyB ℝ (FlatTorus 2 ⊕ FlatTorus 2) ℝ 1} :
    c ∈ mirrorClasses ↔ periodOne ℝ (onFirst c) = periodOne ℝ (onSecond c) ∧
      periodTwo ℝ (onFirst c) = -periodTwo ℝ (onSecond c) := by
  rw [mirrorClasses, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The pairs of classes with the same first and opposite second periods form a Lagrangian
subspace. -/
theorem isLagrangianB_mirrorClasses :
    (singularCohomologyB.sumForm (periodForm ℝ) (periodForm ℝ)).IsLagrangianB mirrorClasses := by
  refine LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun a =>
    ⟨fun ha b hb => ?_, fun ha => ?_⟩
  · obtain ⟨ha1, ha2⟩ := mem_mirrorClasses.1 ha
    obtain ⟨hb1, hb2⟩ := mem_mirrorClasses.1 hb
    rw [singularCohomologyB.sumForm_apply, periodForm_apply, periodForm_apply, ha1, ha2, hb1, hb2]
    ring
  · obtain ⟨e₁, he11, he12⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := FlatTorus 2) (Y := FlatTorus 2) ℝ ℝ 1 (windingClassOne ℝ) (windingClassOne ℝ)
    obtain ⟨e₂, he21, he22⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := FlatTorus 2) (Y := FlatTorus 2) ℝ ℝ 1 (windingClassTwo ℝ) (-windingClassTwo ℝ)
    have h1 := ha e₁ (mem_mirrorClasses.2 (by
      rw [he11, he12, periodTwo_windingClassOne, neg_zero]
      exact ⟨rfl, rfl⟩))
    have h2 := ha e₂ (mem_mirrorClasses.2 (by
      rw [he21, he22, map_neg, map_neg, periodOne_windingClassTwo, neg_zero, neg_neg]
      exact ⟨rfl, rfl⟩))
    rw [singularCohomologyB.sumForm_apply, he11, he12, periodForm_apply, periodForm_apply,
      periodOne_windingClassOne, periodTwo_windingClassOne] at h1
    rw [singularCohomologyB.sumForm_apply, he21, he22, periodForm_apply, periodForm_apply,
      map_neg, map_neg, periodOne_windingClassTwo, periodTwo_windingClassTwo] at h2
    exact mem_mirrorClasses.2 ⟨by linarith, by linarith⟩

end FurtherTheory

end
