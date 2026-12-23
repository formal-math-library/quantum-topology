/-
The integral pairing of forms with values in an adjoint bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Homotopy
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.WedgePairing
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.HodgeStarInverse
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The integral pairing of forms with values in an adjoint bundle

An invariant bilinear form pairs two forms with values in the adjoint bundle to a scalar form.
Stokes' theorem moves the twisted derivative across its integral and the Hodge star shows that two
codifferentials are orthogonal, so `d* Δ⁻¹` is self-adjoint up to sign for the integral pairing.

## Main definitions

* `Gauge.AxelrodSinger.adjointPairing`: the scalar form.

## Main results

* `Gauge.AxelrodSinger.integral_adjointPairing_twistedDeriv_one_one` and its variant in degrees
  zero and two: Stokes' theorem.
* `Gauge.AxelrodSinger.integral_adjointPairing_codiff_eq_zero`: codifferentials are orthogonal.
* `Gauge.AxelrodSinger.integral_adjointPairing_propagator_zero`,
  `Gauge.AxelrodSinger.integral_adjointPairing_propagator_one`: self-adjointness of `d* Δ⁻¹`.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E} {j l : ℕ}

/-- **The scalar form `B (η ∧ ζ)`** of two forms with values in the adjoint bundle, read at one
point of the bundle over each point of the base. -/
def adjointPairing (B : LinearMap.BilinForm ℝ E)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin (j + l)]→L[ℝ] ℝ :=
  fun x => pairAt B (η (Function.surjInv P.surjective_proj x))
    (ζ (Function.surjInv P.surjective_proj x))

variable {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E}
  {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E}

omit [IsManifold (𝓡 3) ∞ M] [T2Space G] [CompactSpace G] in
/-- The scalar form does not depend on the point over the base. -/
theorem adjointPairing_eq (hB : IsInvariantUnderAdjointAction I G B)
    (hη : IsEquivariantFamily I η) (hζ : IsEquivariantFamily I ζ) {p : P.E} {x : M}
    (hp : P.proj p = x) : adjointPairing B η ζ x = pairAt B (η p) (ζ p) := by
  obtain ⟨a, ha⟩ := P.exists_smul_eq
    ((Function.surjInv_eq P.surjective_proj x).trans hp.symm)
  show pairAt B (η (Function.surjInv P.surjective_proj x))
    (ζ (Function.surjInv P.surjective_proj x)) = _
  rw [← ha, show η (op a • Function.surjInv P.surjective_proj x) =
      (adjointMap I a⁻¹).compContinuousAlternatingMap
        (η (Function.surjInv P.surjective_proj x)) from
    ContinuousAlternatingMap.ext fun v => hη a _ v,
    show ζ (op a • Function.surjInv P.surjective_proj x) =
      (adjointMap I a⁻¹).compContinuousAlternatingMap
        (ζ (Function.surjInv P.surjective_proj x)) from
    ContinuousAlternatingMap.ext fun v => hζ a _ v]
  exact (pairAt_comp_values B (A := adjointMap I a⁻¹) (fun v w => hB a⁻¹ v w) _ _).symm

omit [T2Space G] [CompactSpace G] in
/-- The scalar form read in a chart and a section. -/
theorem formInChartB_adjointPairing (hB : IsInvariantUnderAdjointAction I G B)
    (hη : IsEquivariantFamily I η) (hζ : IsEquivariantFamily I ζ) {s : M → P.E} {x₀ : M}
    {z : EuclideanSpace ℝ (Fin 3)}
    (hz : P.proj (s ((extChartAt (𝓡 3) x₀).symm z)) = (extChartAt (𝓡 3) x₀).symm z) :
    Manifold.formInChartB (𝓡 3) x₀ (adjointPairing B η ζ) z =
      pairAt B (Manifold.formInChartB (𝓡 3) x₀ (sectionForm η s) z)
        (Manifold.formInChartB (𝓡 3) x₀ (sectionForm ζ s) z) := by
  show (adjointPairing B η ζ ((extChartAt (𝓡 3) x₀).symm z)).compContinuousLinearMap _ = _
  rw [adjointPairing_eq hB hη hζ hz]
  exact (pairAt_compContinuousLinearMap B _ _ _).symm

omit [T2Space G] [CompactSpace G] in
/-- Near a point the scalar form reads as the product of the readings. -/
theorem eventually_formInChartB_adjointPairing (hB : IsInvariantUnderAdjointAction I G B)
    (hη : IsEquivariantFamily I η) (hζ : IsEquivariantFamily I ζ) {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) :
    Manifold.formInChartB (𝓡 3) x (adjointPairing B η ζ) =ᶠ[𝓝[range (𝓡 3)] extChartAt (𝓡 3) x x]
      fun z => pairAt B (Manifold.formInChartB (𝓡 3) x (sectionForm η s) z)
        (Manifold.formInChartB (𝓡 3) x (sectionForm ζ s) z) :=
  eventually_of_mem (chart_target_inter_mem_nhdsWithin hs.1 hx)
    fun _ hz => formInChartB_adjointPairing hB hη hζ (hs.2.2 _ hz.2).1

/-- **The scalar form of two smooth forms is smooth.** -/
theorem isSmoothForm_adjointPairing (hB : IsInvariantUnderAdjointAction I G B)
    (hη : IsAdjointForm Θ η) (hζ : IsAdjointForm Θ ζ) :
    Manifold.IsSmoothForm (𝓡 3) (adjointPairing B η ζ) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨U, s, -, hxU, hs, -⟩ :=
    exists_isParallelSection (Θ := Θ) (Function.surjInv P.surjective_proj x) isOpen_univ trivial
  rw [Function.surjInv_eq P.surjective_proj x] at hxU
  have hev := eventually_formInChartB_adjointPairing hB hη.1 hζ.1 hs hxU
  exact ((contDiff_pairAt B).comp_contDiffWithinAt
    ((isSmoothFormOn_sectionForm hη hs x hxU).prodMk
      (isSmoothFormOn_sectionForm hζ hs x hxU))).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin (mem_range_self _))

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The twisted derivative is the derivative of the reading. -/
theorem twistedDeriv_eq_extDeriv_formInChartB (hη : IsAdjointForm Θ η) {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) :
    twistedDeriv Θ η (s x) = _root_.extDeriv (Manifold.formInChartB (𝓡 3) x (sectionForm η s))
      (extChartAt (𝓡 3) x x) := by
  rw [twistedDeriv_apply hη hs hx]
  show extDerivWithin (Manifold.formInChartB (𝓡 3) x (sectionForm η s)) (range (𝓡 3)) _ = _
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]

/-- **The Leibniz rule** for the scalar form. -/
theorem extDeriv_adjointPairing_apply (hB : IsInvariantUnderAdjointAction I G B)
    (hη : IsAdjointForm Θ η) (hζ : IsAdjointForm Θ ζ) (x : M)
    (v : Fin (j + l + 1) → EuclideanSpace ℝ (Fin 3)) :
    Manifold.extDeriv (𝓡 3) (adjointPairing B η ζ) x v =
      adjointPairing B (twistedDeriv Θ η) ζ x (v ∘ ⇑(finCongr (Nat.add_right_comm j 1 l))) +
        (-1 : ℝ) ^ j * adjointPairing B η (twistedDeriv Θ ζ) x v := by
  obtain ⟨U, s, -, hxU, hs, -⟩ :=
    exists_isParallelSection (Θ := Θ) (Function.surjInv P.surjective_proj x) isOpen_univ trivial
  rw [Function.surjInv_eq P.surjective_proj x] at hxU
  have hev := eventually_formInChartB_adjointPairing hB hη.1 hζ.1 hs hxU
  have hd : ∀ {k : ℕ} {φ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E},
      IsAdjointForm Θ φ → DifferentiableAt ℝ
        (Manifold.formInChartB (𝓡 3) x (sectionForm φ s)) (extChartAt (𝓡 3) x x) := fun hφ => by
    have h := (isSmoothFormOn_sectionForm hφ hs x hxU).differentiableWithinAt (by simp)
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at h
  show extDerivWithin (Manifold.formInChartB (𝓡 3) x (adjointPairing B η ζ)) (range (𝓡 3))
    (extChartAt (𝓡 3) x x) v = _
  rw [hev.extDerivWithin_eq_of_mem (mem_range_self _), ModelWithCorners.range_eq_univ,
    extDerivWithin_univ, extDeriv_pairAt B (hd hη) (hd hζ),
    ← twistedDeriv_eq_extDeriv_formInChartB hη hs hxU,
    ← twistedDeriv_eq_extDeriv_formInChartB hζ hs hxU, Manifold.formInChart_extChartAt_self,
    Manifold.formInChart_extChartAt_self,
    adjointPairing_eq hB (isAdjointForm_twistedDeriv hη).1 hζ.1 (hs.2.2 x hxU).1,
    adjointPairing_eq hB hη.1 (isAdjointForm_twistedDeriv hζ).1 (hs.2.2 x hxU).1]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space G] [CompactSpace G] in
/-- The scalar form is symmetric in degrees two and one for symmetric `B`. -/
theorem adjointPairing_comm (hB : LinearMap.IsSymm B)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E)
    (ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E) :
    (adjointPairing B η ζ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) =
      adjointPairing B ζ η :=
  funext fun _ => pairAt_comm B hB _ _

omit [T2Space G] [CompactSpace G] in
/-- The star of a two-form and of a one-form have the product of the forms. -/
theorem adjointPairing_starAdjoint (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E)
    (ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E) :
    (adjointPairing B (starAdjoint g o 1 η) (starAdjoint g o 2 ζ) :
        (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = adjointPairing B η ζ := by
  funext x
  set p := Function.surjInv P.surjective_proj x
  obtain ⟨b, hb, hbo⟩ :=
    Manifold.exists_orthonormal_oriented_basis g o finrank_euclideanSpace_fin (P.proj p)
  show pairAt B (Manifold.hodgeStar g o 1 (fun _ : M => η p) (P.proj p))
    (Manifold.hodgeStar g o 2 (fun _ : M => ζ p) (P.proj p)) = pairAt B (η p) (ζ p)
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  refine (AlternatingMap.eq_smul_basis_det b _).trans
    (Eq.trans ?_ (AlternatingMap.eq_smul_basis_det b _).symm)
  refine congrArg (fun r : ℝ => r • b.det) ?_
  refine (pairAt_one_two B _ _ b).trans (Eq.trans ?_ (pairAt_two_one B _ _ b).symm)
  have h2 := fun i => Manifold.hodgeStar_two_form_apply_orthonormal_basis g o
    finrank_euclideanSpace_fin b hb hbo (fun _ : M => η p) i
  have h1 := fun i => Manifold.hodgeStar_one_form_apply_orthonormal_basis g o
    finrank_euclideanSpace_fin b hb hbo (fun _ : M => ζ p) i
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact congrArg₂ (fun a c => B a c) (h2 0) (h1 0)
  · exact congrArg₂ (fun a c => B a c) (h2 1) (h1 1)
  · exact congrArg₂ (fun a c => B a c) (h2 2) (h1 2)

variable [T2Space M] [CompactSpace M]

/-- **Stokes' theorem** in degrees zero and two. -/
theorem integral_adjointPairing_twistedDeriv_zero_two (hB : IsInvariantUnderAdjointAction I G B)
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E}
    {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) (hζ : IsAdjointForm Θ ζ) :
    Manifold.integral (𝓡 3) o (adjointPairing B (twistedDeriv Θ η) ζ) =
      -Manifold.integral (𝓡 3) o (adjointPairing B η (twistedDeriv Θ ζ)) := by
  let α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    adjointPairing B (twistedDeriv Θ η) ζ
  let β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    adjointPairing B η (twistedDeriv Θ ζ)
  have hd : Manifold.extDeriv (𝓡 3) (adjointPairing B η ζ) = α + β := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (extDeriv_adjointPairing_apply hB hη hζ x v).trans ?_
    rw [pow_zero, one_mul]
    rfl
  have h0 := Manifold.integral_extDeriv_eq_zero (F := ℝ) o (k := 0 + 2)
    finrank_euclideanSpace_fin.symm
    (isSmoothForm_adjointPairing hB hη hζ)
  rw [hd] at h0
  have hadd : Manifold.integral (𝓡 3) o (α + β) =
      Manifold.integral (𝓡 3) o α + Manifold.integral (𝓡 3) o β :=
    CechDeRham.integral_add o (isSmoothForm_adjointPairing hB (isAdjointForm_twistedDeriv hη) hζ)
      (isSmoothForm_adjointPairing hB hη (isAdjointForm_twistedDeriv hζ))
  exact eq_neg_of_add_eq_zero_left (hadd.symm.trans h0)

/-- **Stokes' theorem** in degrees one and one. -/
theorem integral_adjointPairing_twistedDeriv_one_one (hB : IsInvariantUnderAdjointAction I G B)
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E}
    {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) (hζ : IsAdjointForm Θ ζ) :
    Manifold.integral (𝓡 3) o (adjointPairing B (twistedDeriv Θ η) ζ) =
      Manifold.integral (𝓡 3) o (adjointPairing B η (twistedDeriv Θ ζ)) := by
  let α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    adjointPairing B (twistedDeriv Θ η) ζ
  let β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    adjointPairing B η (twistedDeriv Θ ζ)
  have hd : Manifold.extDeriv (𝓡 3) (adjointPairing B η ζ) = α + (-1 : ℝ) • β := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (extDeriv_adjointPairing_apply hB hη hζ x v).trans ?_
    rw [pow_one]
    rfl
  have h0 := Manifold.integral_extDeriv_eq_zero (F := ℝ) o (k := 1 + 1)
    finrank_euclideanSpace_fin.symm
    (isSmoothForm_adjointPairing hB hη hζ)
  rw [hd] at h0
  have hadd : Manifold.integral (𝓡 3) o (α + (-1 : ℝ) • β) =
      Manifold.integral (𝓡 3) o α + (-1) * Manifold.integral (𝓡 3) o β :=
    CechDeRham.integral_add_smul o
      (isSmoothForm_adjointPairing hB (isAdjointForm_twistedDeriv hη) hζ)
      (isSmoothForm_adjointPairing hB hη (isAdjointForm_twistedDeriv hζ)) _
  have := hadd.symm.trans h0
  linarith

/-- **A codifferential of a two-form is orthogonal to that of a three-form.** -/
theorem integral_adjointPairing_codiff_eq_zero (hB : IsInvariantUnderAdjointAction I G B)
    {φ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (1 + 1)]→L[ℝ] E}
    {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (2 + 1)]→L[ℝ] E}
    (hφ : IsAdjointForm Θ φ) (hψ : IsAdjointForm Θ ψ) :
    Manifold.integral (𝓡 3) o
      (adjointPairing B (twistedCodiff g o Θ φ) (twistedCodiff g o Θ ψ)) = 0 := by
  let A : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E := starAdjoint g o 1 φ
  let C : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E := starAdjoint g o 0 ψ
  have hA : IsAdjointForm Θ A := isAdjointForm_starAdjoint g o hφ 1
  have hC : IsAdjointForm Θ C := isAdjointForm_starAdjoint g o hψ 0
  have hdC := isAdjointForm_twistedDeriv hC
  let α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    adjointPairing B (twistedDeriv Θ A) (twistedDeriv Θ C)
  have he : (adjointPairing B (twistedCodiff g o Θ φ) (twistedCodiff g o Θ ψ) :
      (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = (-1 : ℝ) • α := by
    funext x
    refine Eq.trans ?_ (congrArg ((-1 : ℝ) • ·)
      (congrFun (adjointPairing_starAdjoint (g := g) (o := o) (B := B) (twistedDeriv Θ A)
        (twistedDeriv Θ C)) x))
    refine (pairAt_smul_smul B ((-1 : ℝ) ^ (1 + 1)) ((-1 : ℝ) ^ (2 + 1)) _ _).trans ?_
    rw [show (-1 : ℝ) ^ (1 + 1) * (-1) ^ (2 + 1) = -1 by norm_num]
    rfl
  have hα : Manifold.integral (𝓡 3) o α = 0 := by
    refine (integral_adjointPairing_twistedDeriv_one_one hB hA hdC).trans ?_
    have hz : (adjointPairing B A (twistedDeriv Θ (twistedDeriv Θ C)) :
        (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
      rw [twistedDeriv_twistedDeriv hC]
      exact funext fun _ => pairAt_zero_right B _
    exact (congrArg (Manifold.integral (𝓡 3) o) hz).trans (CechDeRham.integral_zero o)
  refine (congrArg (Manifold.integral (𝓡 3) o) he).trans ?_
  rw [CechDeRham.integral_smul o
    (isSmoothForm_adjointPairing hB (isAdjointForm_twistedDeriv hA) hdC :
      Manifold.IsSmoothForm (𝓡 3) α), hα, mul_zero]

/-- **`d* Δ⁻¹` is antisymmetric** between one-forms and three-forms. -/
theorem integral_adjointPairing_propagator_zero (hB : IsInvariantUnderAdjointAction I G B)
    {φ α : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (0 + 1)]→L[ℝ] E}
    {χ β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (2 + 1)]→L[ℝ] E}
    (hφ : IsAdjointForm Θ φ) (hχ : IsAdjointForm Θ χ)
    (hα : IsTwistedLaplacian Θ g o φ α) (hβ : IsTwistedLaplacian Θ g o χ β) :
    Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ φ) β) =
      -Manifold.integral (𝓡 3) o (adjointPairing B α (twistedCodiff g o Θ χ)) := by
  have ha := isAdjointForm_twistedCodiff g o hφ
  have hb := isAdjointForm_twistedCodiff g o hχ
  have hdφ := isAdjointForm_twistedDeriv hφ
  have h4 : twistedDeriv Θ χ = 0 := funext fun p => eq_zero_of_three_lt (by norm_num) _
  have hβ' : β = twistedDeriv Θ (twistedCodiff g o Θ χ) := by
    rw [eq_homotopy hχ hβ, h4, twistedCodiff_zero, add_zero]
  let γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    adjointPairing B (twistedDeriv Θ (twistedCodiff g o Θ φ)) (twistedCodiff g o Θ χ)
  let δ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    adjointPairing B (twistedCodiff g o Θ (twistedDeriv Θ φ)) (twistedCodiff g o Θ χ)
  have hα' : (adjointPairing B α (twistedCodiff g o Θ χ) :
      (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = γ + δ := by
    rw [eq_homotopy hφ hα]
    exact funext fun _ => pairAt_add_left B _ _ _
  have hsum : Manifold.integral (𝓡 3) o (γ + δ) =
      Manifold.integral (𝓡 3) o γ + Manifold.integral (𝓡 3) o δ :=
    CechDeRham.integral_add o
      (isSmoothForm_adjointPairing hB (isAdjointForm_twistedDeriv ha) hb)
      (isSmoothForm_adjointPairing hB (isAdjointForm_twistedCodiff g o hdφ) hb)
  have hδ : Manifold.integral (𝓡 3) o δ = 0 :=
    integral_adjointPairing_codiff_eq_zero hB hdφ hχ
  have hγ : Manifold.integral (𝓡 3) o γ = -Manifold.integral (𝓡 3) o
      (adjointPairing B (twistedCodiff g o Θ φ) (twistedDeriv Θ (twistedCodiff g o Θ χ))) :=
    integral_adjointPairing_twistedDeriv_zero_two hB ha hb
  rw [hβ']
  refine Eq.trans ?_ (congrArg Neg.neg (congrArg (Manifold.integral (𝓡 3) o) hα')).symm
  rw [hsum, hδ, add_zero, hγ, neg_neg]

/-- **`d* Δ⁻¹` is symmetric** on two-forms. -/
theorem integral_adjointPairing_propagator_one (hB : IsInvariantUnderAdjointAction I G B)
    (hsymm : LinearMap.IsSymm B) {φ α χ β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (1 + 1)]→L[ℝ] E}
    (hφ : IsAdjointForm Θ φ) (hχ : IsAdjointForm Θ χ)
    (hα : IsTwistedLaplacian Θ g o φ α) (hβ : IsTwistedLaplacian Θ g o χ β) :
    Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ φ) β) =
      Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ χ) α) := by
  have ha := isAdjointForm_twistedCodiff g o hφ
  have hb := isAdjointForm_twistedCodiff g o hχ
  have hdφ := isAdjointForm_twistedDeriv hφ
  have hdχ := isAdjointForm_twistedDeriv hχ
  have key : ∀ {φ χ β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (1 + 1)]→L[ℝ] E},
      IsAdjointForm Θ φ → IsAdjointForm Θ χ → IsTwistedLaplacian Θ g o χ β →
      Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ φ) β) =
        Manifold.integral (𝓡 3) o (adjointPairing B (twistedCodiff g o Θ φ)
          (twistedDeriv Θ (twistedCodiff g o Θ χ))) := by
    intro φ χ β hφ hχ hβ
    let γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
      adjointPairing B (twistedCodiff g o Θ φ) (twistedDeriv Θ (twistedCodiff g o Θ χ))
    let δ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
      adjointPairing B (twistedCodiff g o Θ φ) (twistedCodiff g o Θ (twistedDeriv Θ χ))
    have hs : (adjointPairing B (twistedCodiff g o Θ φ) β :
        (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = γ + δ := by
      rw [eq_homotopy hχ hβ]
      exact funext fun _ => pairAt_add_right B _ _ _
    have ha := isAdjointForm_twistedCodiff g o hφ
    have hsum : Manifold.integral (𝓡 3) o (γ + δ) =
        Manifold.integral (𝓡 3) o γ + Manifold.integral (𝓡 3) o δ :=
      CechDeRham.integral_add o
        (isSmoothForm_adjointPairing hB ha
          (isAdjointForm_twistedDeriv (isAdjointForm_twistedCodiff g o hχ)))
        (isSmoothForm_adjointPairing hB ha
          (isAdjointForm_twistedCodiff g o (isAdjointForm_twistedDeriv hχ)))
    have hδ : Manifold.integral (𝓡 3) o δ = 0 :=
      integral_adjointPairing_codiff_eq_zero hB hφ (isAdjointForm_twistedDeriv hχ)
    refine (congrArg (Manifold.integral (𝓡 3) o) hs).trans ?_
    rw [hsum, hδ, add_zero]
  refine (key hφ hχ hβ).trans (Eq.trans ?_ (key hχ hφ hα).symm)
  refine (integral_adjointPairing_twistedDeriv_one_one hB ha hb).symm.trans ?_
  exact congrArg (Manifold.integral (𝓡 3) o)
    (adjointPairing_comm hsymm (twistedDeriv Θ (twistedCodiff g o Θ φ)) (twistedCodiff g o Θ χ))

end Gauge.AxelrodSinger

end
