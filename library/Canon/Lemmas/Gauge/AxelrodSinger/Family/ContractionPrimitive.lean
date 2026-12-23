/-
A primitive that removes the contraction with the bracket of a form on the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Components
import Canon.Lemmas.Gauge.AxelrodSinger.Family.DiagonalValue
import Canon.Lemmas.Gauge.GraphForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Removing the contraction with the bracket

For an invariant inner product `B` on the Lie algebra, the contraction of a bilinear form with the
bracket is equivariant and has an equivariant quasi-inverse, built from its transpose.  So the
contraction of a one-form `β` with values in `ad P ⊗ ad P` whose derivative has zero contraction
is a closed form with values in `ad P`; for an acyclic connection it is a derivative, and `β`
minus a derivative has zero contraction.

## Main definitions and results

* `Gauge.AxelrodSinger.diagSectionForm`: a family read along a section.
* `Gauge.AxelrodSinger.exists_bracketContraction`: the contraction and a quasi-inverse.
* `Gauge.AxelrodSinger.exists_contraction_primitive`: the correction of a one-form.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : LinearMap.BilinForm ℝ E}

/-- A positive symmetric form has an orthonormal basis. -/
theorem exists_basis_orthonormal (hB : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  have hp : ∀ i, 0 < B (v i) (v i) := fun i => hpos _ (v.ne_zero i)
  refine ⟨v.isUnitSMul (w := fun i => (Real.sqrt (B (v i) (v i)))⁻¹) fun i =>
    (inv_ne_zero (Real.sqrt_ne_zero'.2 (hp i))).isUnit, fun i j => ?_⟩
  simp only [Basis.isUnitSMul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | h
  · have h1 := Real.mul_self_sqrt (hp i).le
    have h2 := Real.sqrt_ne_zero'.2 (hp i)
    rw [if_pos rfl]
    field_simp
    linarith
  · rw [if_neg h, show B (v i) (v j) = 0 from hv h]
    simp

omit [FiniteDimensional ℝ E] in
/-- The trace of the product of two linear maps is the same in two orthonormal frames. -/
theorem sum_smul_eq_sum_smul {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    (hsymm : ∀ x y, B x y = B y x) {b e : κ → E}
    (hb : ∀ x, ∑ i, B x (b i) • b i = x) (he : ∀ x, ∑ i, B x (e i) • e i = x)
    (f : E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] V) : ∑ c, f (b c) • g (b c) = ∑ i, f (e i) • g (e i) := by
  have hf : ∀ c, f (b c) = ∑ i, f (e i) * B (e i) (b c) := fun c => by
    conv_lhs => rw [← he (b c), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, hsymm (b c), mul_comm]
  have hg : ∀ i, g (e i) = ∑ c, B (e i) (b c) • g (b c) := fun i => by
    conv_lhs => rw [← hb (e i), map_sum]
    simp only [map_smul]
  calc ∑ c, f (b c) • g (b c)
      = ∑ c, ∑ i, (f (e i) * B (e i) (b c)) • g (b c) :=
        Finset.sum_congr rfl fun c _ => by rw [hf c, Finset.sum_smul]
    _ = ∑ i, f (e i) • g (e i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hg i, Finset.smul_sum]
        simp only [smul_smul]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The contraction with the bracket has an equivariant quasi-inverse.**  For an invariant inner
product there are linear maps `π`, from bilinear forms to the Lie algebra, and `S`, back, both
equivariant, with `π S π = π`, such that the forms killed by `π` are those whose contraction
with the bracket is zero in every orthonormal basis. -/
theorem exists_bracketContraction
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) :
    ∃ (π : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E) (S : E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
      (∀ (a : G) A, π (twist I a a A) = adjointMap I a⁻¹ (π A)) ∧
      (∀ (a : G) x, S (adjointMap I a⁻¹ x) = twist I a a (S x)) ∧
      (∀ A, π (S (π A)) = π A) ∧
      ∀ A : E →L[ℝ] E →L[ℝ] ℝ, π A = 0 ↔
        ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
          ∀ a, ∑ c, ∑ d, structureConstant I (G := G) B b a c d * A (b c) (b d) = 0 := by
  classical
  obtain ⟨hsy, hpos, hinv⟩ := hB
  have hsymm : ∀ x y, B x y = B y x := hsy.eq
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨b, hb⟩ := exists_basis_orthonormal hsy hpos
  let κ := Fin (finrank ℝ E)
  let Φ : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ (modelBracket I G)
    (fun x x' y => (modelBracket_linear I G x x' y 1).1)
    (fun c x y => (modelBracket_linear I G x x y c).2.1)
    (fun x y y' => (modelBracket_linear I G y y' x 1).2.2.1)
    (fun c x y => (modelBracket_linear I G y y x c).2.2.2.1)
  have hΦ : ∀ (g : G) (y z : E),
      Φ (adjointMap I g y) (adjointMap I g z) = adjointMap I g (Φ y z) :=
    fun g y z => (LieGroup.adjoint_lie I g y z).symm
  -- the contraction, the same in every orthonormal frame
  let π₀ : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun A => ∑ c, ∑ d, A (b c) (b d) • Φ (b c) (b d)
      map_add' := fun A A' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r A => by simp [Finset.smul_sum, smul_smul] }
  let π := LinearMap.toContinuousLinearMap π₀
  have hexp : ∀ e : κ → E, (∀ i j, B (e i) (e j) = if i = j then 1 else 0) →
      ∀ x, ∑ i, B x (e i) • e i = x :=
    fun e he => sum_smul_eq_of_orthonormal he (Fintype.card_fin _)
  have hframe : ∀ e : κ → E, (∀ i j, B (e i) (e j) = if i = j then 1 else 0) →
      ∀ A : E →L[ℝ] E →L[ℝ] ℝ, π A = ∑ c, ∑ d, A (e c) (e d) • Φ (e c) (e d) := fun e he A => by
    calc π A = ∑ c, ∑ d, A (b c) (b d) • Φ (b c) (b d) := rfl
      _ = ∑ c, ∑ j, A (b c) (e j) • Φ (b c) (e j) := Finset.sum_congr rfl fun c _ =>
          sum_smul_eq_sum_smul hsymm (hexp _ hb) (hexp _ he) (A (b c)).toLinearMap (Φ (b c))
      _ = ∑ j, ∑ c, A (b c) (e j) • Φ (b c) (e j) := Finset.sum_comm
      _ = ∑ j, ∑ c, A (e c) (e j) • Φ (e c) (e j) := Finset.sum_congr rfl fun j _ =>
          sum_smul_eq_sum_smul hsymm (hexp _ hb) (hexp _ he) (A.flip (e j)).toLinearMap
            (Φ.flip (e j))
      _ = _ := Finset.sum_comm
  have hπ : ∀ (a : G) A, π (twist I a a A) = adjointMap I a⁻¹ (π A) := fun a A => by
    have he : ∀ i j, B (adjointMap I a (b i)) (adjointMap I a (b j)) = if i = j then 1 else 0 :=
      fun i j => (hinv a _ _).trans (hb i j)
    rw [hframe _ he A, hframe _ hb (twist I a a A)]
    simp only [map_sum, map_smul, twist_apply, hΦ, ← adjointMap_mul, inv_mul_cancel,
      adjointMap_one_apply]
  -- its transpose
  let T₀ : E →ₗ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    { toFun := fun x => LinearMap.toContinuousLinearMap
        (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Φ.compr₂ (B x))
      map_add' := fun x y => by ext ξ ζ; simp
      map_smul' := fun r x => by ext ξ ζ; simp }
  have hT : ∀ x ξ ζ, T₀ x ξ ζ = B x (Φ ξ ζ) := fun _ _ _ => rfl
  have hTeq : ∀ (a : G) x, T₀ (adjointMap I a⁻¹ x) = twist I a a (T₀ x) := fun a x => by
    ext ξ ζ
    have key : B (adjointMap I a (adjointMap I a⁻¹ x)) (adjointMap I a (Φ ξ ζ)) =
        B (adjointMap I a⁻¹ x) (Φ ξ ζ) := hinv a _ _
    rw [twist_apply, hT, hT, hΦ, ← key, ← adjointMap_mul, mul_inv_cancel, adjointMap_one_apply]
  let R := LinearMap.range π₀
  let C : E →ₗ[ℝ] E := π₀ ∘ₗ T₀
  have hCR : ∀ x, C x ∈ R := fun x => ⟨T₀ x, rfl⟩
  have hCeq : ∀ (a : G) x, C (adjointMap I a⁻¹ x) = adjointMap I a⁻¹ (C x) := fun a x => by
    show π (T₀ (adjointMap I a⁻¹ x)) = _
    rw [hTeq, hπ]
    rfl
  have hinj : ∀ y ∈ R, C y = 0 → y = 0 := fun y hy h0 => by
    have hsum : ∑ c, ∑ d, B y (Φ (b c) (b d)) ^ 2 = 0 := by
      have h1 : B y (C y) = 0 := by rw [h0, map_zero]
      rw [← h1]
      show _ = B y (∑ c, ∑ d, T₀ y (b c) (b d) • Φ (b c) (b d))
      simp [hT, sq]
    have hz : ∀ c d, B y (Φ (b c) (b d)) = 0 := fun c d => pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun d _ => sq_nonneg _).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
          Finset.sum_nonneg fun d _ => sq_nonneg _).1 hsum c (Finset.mem_univ c)) d
        (Finset.mem_univ d))
    obtain ⟨A, hA⟩ := hy
    by_contra hne
    refine (hpos y hne).ne' ?_
    nth_rewrite 2 [← hA]
    show B y (∑ c, ∑ d, A (b c) (b d) • Φ (b c) (b d)) = 0
    simp [hz]
  let L : R →ₗ[ℝ] R := C.restrict fun x _ => hCR x
  have hLinj : Function.Injective L := fun x y hxy => Subtype.ext <| sub_eq_zero.1 <|
    hinj _ (R.sub_mem x.2 y.2) (by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy)
  let Le := LinearEquiv.ofInjectiveEndo L hLinj
  let K : E →ₗ[ℝ] E :=
    R.subtype ∘ₗ Le.symm.toLinearMap ∘ₗ Le.symm.toLinearMap ∘ₗ C.codRestrict R hCR
  have hKR : ∀ x, K x ∈ R := fun x => Subtype.coe_prop _
  have hK : ∀ x, C (C (K x)) = C x := fun x => by
    have h := congrArg Subtype.val
      ((congrArg Le (Le.apply_symm_apply (Le.symm (C.codRestrict R hCR x)))).trans
        (Le.apply_symm_apply (C.codRestrict R hCR x)))
    exact h
  have hcancel : ∀ y ∈ R, ∀ z ∈ R, C y = C z → y = z := fun y hy z hz h =>
    sub_eq_zero.1 (hinj _ (R.sub_mem hy hz) (by rw [map_sub, h, sub_self]))
  have hRinv : ∀ (a : G) y, y ∈ R → adjointMap I a⁻¹ y ∈ R := by
    rintro a _ ⟨A, rfl⟩
    exact ⟨twist I a a A, hπ a A⟩
  have hKeq : ∀ (a : G) x, K (adjointMap I a⁻¹ x) = adjointMap I a⁻¹ (K x) := fun a x =>
    hcancel _ (hKR _) _ (hRinv a _ (hKR x))
      (hcancel _ (hCR _) _ (hCR _) (by rw [hK, hCeq, hCeq, hCeq, hK]))
  let S := LinearMap.toContinuousLinearMap (T₀ ∘ₗ K)
  refine ⟨π, S, hπ, fun a x => ?_, fun A => ?_, fun A => ⟨fun h e he a => ?_, fun h => ?_⟩⟩
  · show T₀ (K (adjointMap I a⁻¹ x)) = twist I a a (T₀ (K x))
    rw [hKeq, hTeq]
  · show C (K (π₀ A)) = π₀ A
    exact hcancel _ (hCR _) _ ⟨A, rfl⟩ (hK _)
  · have h1 : B (e a) (π A) = 0 := by rw [h, map_zero]
    rw [hframe _ he] at h1
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [structureConstant_eq, mul_comm]
    rfl
  · rw [← hexp _ hb (π A)]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : B (b a) (π A) = 0 := by
      rw [hframe _ hb]
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [← h b hb a]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [structureConstant_eq, mul_comm]
      rfl
    rw [hsymm, h1, zero_smul]

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {k : ℕ}
  {B : LinearMap.BilinForm ℝ E}

/-- A family read along a section, as a form with values in bilinear forms. -/
def diagSectionForm (σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s : M → P.E) : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  fun y => σ (s y)

/-- A diagonal form is smooth along a parallel section as a form with values in bilinear forms. -/
theorem IsDiagonalForm.contDiffWithinAt_formInChart
    {σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (h : IsDiagonalForm Θ σ) {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) {x : M}
    (hx : x ∈ U) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) x (diagSectionForm σ s))
      (range (𝓡 3)) (extChartAt (𝓡 3) x x) := by
  set b := finBasis ℝ E
  let f : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun c => LinearMap.toContinuousLinearMap (b.coord c)
  let ι : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fun c d =>
    ContinuousLinearMap.toSpanSingleton ℝ ((f c).smulRight (f d) : E →L[ℝ] E →L[ℝ] ℝ)
  have hsum := ContDiffWithinAt.sum (s := Finset.univ) fun c _ =>
    ContDiffWithinAt.sum (s := Finset.univ) fun d _ =>
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E₃ ℝ (E →L[ℝ] E →L[ℝ] ℝ) (Fin k)
        (ι c d)).contDiff.comp_contDiffWithinAt (h.smooth U s hs (b c) (b d) x hx)
  have heq : ∀ z, Manifold.formInChartB (𝓡 3) x (diagSectionForm σ s) z =
      ∑ c, ∑ d, ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E₃ ℝ (E →L[ℝ] E →L[ℝ] ℝ)
        (Fin k) (ι c d)
        (Manifold.formInChartB (𝓡 3) x (diagComponent σ s (b c) (b d)) z) := fun z => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.sum_apply]
    set w := σ (s ((extChartAt (𝓡 3) x).symm z)) fun i =>
      tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm z) ((extChartAt (𝓡 3) x).symm z) (v i)
    show w = ∑ c, ∑ d, ι c d (w (b c) (b d))
    ext ξ ζ
    conv_lhs => rw [← b.sum_repr ξ, ← b.sum_repr ζ]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, ι, f, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  exact hsum.congr (fun z _ => (heq z).trans (by simp)) ((heq _).trans (by simp))

omit [FiniteDimensional ℝ E] in
/-- An equivariant linear map makes a diagonal form of a form with values in `ad P`. -/
theorem isDiagonalForm_comp_adjointForm {S : E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hS : ∀ (a : G) x, S (adjointMap I a⁻¹ x) = twist I a a (S x))
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsDiagonalForm Θ fun p => S.compContinuousAlternatingMap (η p) := by
  refine ⟨fun a p v ξ ζ => ?_, fun U s hs ξ ζ x hx => ?_⟩
  · show S (η (op a • p) v) ξ ζ = S (η p v) (adjointMap I a ξ) (adjointMap I a ζ)
    rw [hη.1 a p v]
    show S (adjointMap I a⁻¹ (η p v)) ξ ζ = _
    rw [hS, twist_apply]
  · have h := isSmoothFormOn_sectionForm hη hs x hx
    have he : diagComponent (fun p => S.compContinuousAlternatingMap (η p)) s ξ ζ =
        fun y => ((componentAt ξ ζ).comp S).compContinuousAlternatingMap (sectionForm η s y) :=
      rfl
    rw [he, Manifold.formInChartB_comp_continuousLinearMap]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E₃ E ℝ (Fin k)
      ((componentAt ξ ζ).comp S)).contDiff.comp_contDiffWithinAt h

/-- **A correction of the contraction with the bracket.**  For an acyclic connection and a
one-form `β` on `M` with values in `ad P ⊗ ad P` whose derivative has zero contraction there is a
derivative `δ` with the contraction of `β - δ` zero in every orthonormal basis. -/
theorem exists_contraction_primitive (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hβ : IsDiagonalForm Θ β) (hd : IsDiagonalDeriv Θ β σ) (hz : HasZeroContraction I G B σ) :
    ∃ (γ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
      (δ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
      IsDiagonalForm Θ γ ∧ IsDiagonalForm Θ δ ∧ IsDiagonalDeriv Θ γ δ ∧
        ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
          ∀ (p : P.E) (v : Fin 1 → EuclideanSpace ℝ (Fin 3)) (a : Fin (finrank ℝ E)),
            ∑ c, ∑ d, structureConstant I (G := G) B b a c d * (β - δ) p v (b c) (b d) = 0 := by
  obtain ⟨π, S, hπ, hS, hπS, hπ0⟩ := exists_bracketContraction (I := I) hB
  set η : P.E → E₃ [⋀^Fin 1]→L[ℝ] E := fun p => π.compContinuousAlternatingMap (β p) with hηdef
  have hη : IsAdjointForm Θ η := by
    refine isAdjointForm_of_cover (fun a p v => ?_) fun W t ht x hx => ⟨W, t, ht, hx, ?_⟩
    · have h : β (op a • p) v = twist I a a (β p v) :=
        ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => hβ.equivariant a p v ξ ζ
      show π (β (op a • p) v) = adjointMap I a⁻¹ (π (β p v))
      rw [h, hπ]
    · have he : sectionForm η t = fun y => π.compContinuousAlternatingMap
          (diagSectionForm β t y) := rfl
      rw [he, Manifold.formInChartB_comp_continuousLinearMap]
      exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E₃ (E →L[ℝ] E →L[ℝ] ℝ) E (Fin 1)
        π).contDiff.comp_contDiffWithinAt (hβ.contDiffWithinAt_formInChart ht hx)
  have hclosed : IsTwistedDeriv Θ η 0 := fun U s hs x hx => by
    have hdiff := (hβ.contDiffWithinAt_formInChart hs hx).differentiableWithinAt (by simp)
    have he : sectionForm η s = fun y => π.compContinuousAlternatingMap
        (diagSectionForm β s y) := rfl
    rw [he, Manifold.extDeriv_comp_apply π hdiff]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show (0 : E) = π _
    refine ((hπ0 _).2 fun b hb a => ?_).symm
    rw [← hz b hb (s x) v a]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg (_ * ·) ?_
    have h := hd U s hs (b c) (b d) x hx
    have he' : diagComponent β s (b c) (b d) = fun y =>
        (componentAt (b c) (b d)).compContinuousAlternatingMap
          (diagSectionForm β s y) := rfl
    rw [he', Manifold.extDeriv_comp_apply _ hdiff] at h
    exact congrArg (fun A => A v) h
  obtain ⟨γ₀, hγ₀, hdγ₀⟩ := hΘ.2 0 η hη hclosed
  refine ⟨fun p => S.compContinuousAlternatingMap (γ₀ p),
    fun p => S.compContinuousAlternatingMap (η p), isDiagonalForm_comp_adjointForm hS hγ₀,
    isDiagonalForm_comp_adjointForm hS hη, fun U s hs ξ ζ y hy => ?_, fun b hb p v a => ?_⟩
  · have he : diagComponent (fun p => S.compContinuousAlternatingMap (γ₀ p)) s ξ ζ =
        fun y => ((componentAt ξ ζ).comp S).compContinuousAlternatingMap (sectionForm γ₀ s y) :=
      rfl
    rw [he, Manifold.extDeriv_comp_apply _
      ((isSmoothFormOn_sectionForm hγ₀ hs y hy).differentiableWithinAt (by simp)),
      ← hdγ₀ U s hs y hy]
    rfl
  · refine (hπ0 ((β - fun p => S.compContinuousAlternatingMap (η p)) p v)).1 ?_ b hb a
    show π (β p v - S (π (β p v))) = 0
    rw [map_sub, hπS, sub_self]

end Gauge.AxelrodSinger

end
