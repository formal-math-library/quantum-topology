import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.TubeVector
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Port.Topology.CircleMapLoop
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Positive complex structures on a tube about a loop

A positive complex structure `M` of `ℝ³ × ℝ` sends `(0, 1)` to `(-r e, α)` with `r > 0` and a
unit vector `e`.  Positivity makes `M + μ standardStructure e` injective for `μ ≥ 0`, so
conjugating `M` by `1 - t M (standardStructure e)` joins it to `standardStructure e`.  Along
`ℝ³ × S¹` the vectors `e` are homotopic to a constant, the two-sphere being simply connected.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.exists_path_to_standardStructure`: a
  continuous family of positive structures over `ℝ³ × S¹` is homotopic through structures to a
  constant standard one. -/

open Set Metric Module Matrix

open scoped RealInnerProductSpace unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open _root_.FloerAnalysis.LoopSurgery

@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : TubeVector →L[ℝ] TubeVector}

/-- The coordinates in the standard basis of a tube. -/
theorem tubeBasis_repr (v : TubeVector) (i : Fin 4) :
    tubeBasis.repr v i = ![v.1 0, v.1 1, v.1 2, v.2] i := by
  rw [tubeBasis, Basis.repr_reindex_apply]
  fin_cases i
  iterate 3 rfl
  show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod (Basis.singleton (Fin 1) ℝ)).repr v
    (Sum.inr 0) = v.2
  simp

/-- The quadruples `(0, 1), (x, a), (q, 0), (y, b)` in coordinates. -/
theorem tubeBasis_det_upright (x q y : E3) (a b : ℝ) :
    tubeBasis.det ![((0 : E3), (1 : ℝ)), (x, a), (q, 0), (y, b)] = -⟪x, crossBilin q y⟫ := by
  rw [Basis.det_apply, Matrix.det_succ_column_zero]
  simp [Basis.toMatrix_apply, tubeBasis_repr, Fin.sum_univ_four, det_fin_three,
    inner_eq_dotProduct, cross_apply, dotProduct, Fin.sum_univ_three, Fin.succAbove]
  ring

/-- The first component of the image of `(0, 1)`, with the opposite sign. -/
def upright (M : TubeVector →L[ℝ] TubeVector) : E3 := -(M (0, 1)).1

theorem upright_ne_zero (hsq : ∀ v, M (M v) = -v) : upright M ≠ 0 := by
  intro h
  have hM : M (0, 1) = (M (0, 1)).2 • ((0 : E3), (1 : ℝ)) :=
    Prod.ext (by simpa [upright] using h) (by simp)
  have h2 := hsq (0, 1)
  rw [hM, map_smul, hM] at h2
  have h3 : (M (0, 1)).2 * (M (0, 1)).2 = -1 := by simpa using congrArg Prod.snd h2
  nlinarith [mul_self_nonneg (M (0, 1)).2]

/-- The unit vector of a structure. -/
def direction (M : TubeVector →L[ℝ] TubeVector) : E3 := ‖upright M‖⁻¹ • upright M

theorem norm_direction (hsq : ∀ v, M (M v) = -v) : ‖direction M‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (upright_ne_zero hsq)

/-- **A positive structure and a nonnegative multiple of the structure of its vector have an
injective sum.** -/
theorem eq_zero_of_add_smul_standardStructure (hsq : ∀ v, M (M v) = -v)
    (hpos : IsPositiveTubeMap M) {μ : ℝ} (hμ : 0 ≤ μ) {v : TubeVector}
    (h : M v + μ • standardStructure (direction M) v = 0) : v = 0 := by
  rcases hμ.eq_or_lt with rfl | hμ
  · have h0 := hsq v
    rw [show M v = 0 by simpa using h, map_zero] at h0
    exact neg_eq_zero.1 h0.symm
  set e := direction M with he
  have hne : ‖e‖ = 1 := norm_direction hsq
  set r := ‖upright M‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (upright_ne_zero hsq)
  set α := (M (0, 1)).2 with hα
  have h01 : M (0, 1) = (-(r • e), α) := by
    refine Prod.ext ?_ rfl
    show (M (0, 1)).1 = -(r • e)
    rw [he, direction, hr, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    simp [upright]
  have he0 : r • M (e, 0) = (-(α * r) • e, α * α + 1) := by
    have hsplit : ((-(r • e), α) : TubeVector) = α • ((0 : E3), (1 : ℝ)) - r • (e, 0) :=
      Prod.ext (by simp) (by simp)
    have h2 := hsq (0, 1)
    rw [h01, hsplit, map_sub, map_smul, map_smul, h01, sub_eq_iff_eq_add] at h2
    refine Prod.ext ?_ ?_
    · have h3 := congrArg Prod.fst h2
      simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_neg, neg_zero, zero_add] at h3
      rw [Prod.smul_fst, ← h3]
      module
    · have h3 := congrArg Prod.snd h2
      simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_neg, smul_eq_mul] at h3
      simp only [Prod.smul_snd, smul_eq_mul]
      linarith
  set c := ⟪e, v.1⟫ with hcdef
  set q := v.1 - c • e with hq
  have hvsplit : v = (q, (0 : ℝ)) + c • ((e, 0) : TubeVector) + v.2 • ((0 : E3), (1 : ℝ)) :=
    Prod.ext (by simp [hq]) (by simp)
  have hMv : M v = M (q, 0) + c • M (e, 0) + v.2 • M (0, 1) := by
    conv_lhs => rw [hvsplit]
    simp only [map_add, map_smul]
  have hKv : standardStructure e v = (crossBilin e q - v.2 • e, c) := by
    rw [standardStructure_apply, hq, map_sub, map_smul, crossBilin_self, smul_zero, sub_zero]
  have hqe : ⟪e, q⟫ = 0 := by
    rw [hq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hne, hcdef]
    ring
  have he1 : M (e, 0) = (-α • e, (α * α + 1) / r) := by
    refine Prod.ext ?_ ?_
    · have h3 : r • (M (e, 0)).1 = r • (-α • e) := by
        rw [← Prod.smul_fst, he0]
        module
      exact smul_right_injective _ hr0.ne' h3
    · rw [eq_div_iff hr0.ne', mul_comm]
      exact congrArg Prod.snd he0
  rw [hMv, hKv, he1, h01] at h
  have hfst : (M (q, 0)).1 = (c * α + v.2 * r + μ * v.2) • e - μ • crossBilin e q := by
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
    rw [← sub_eq_zero, ← h1]
    module
  have hq0 : q = 0 := by
    have hd : 0 ≤ -⟪-(r • e), crossBilin q (M (q, 0)).1⟫ := by
      have := hpos (0, 1) (q, 0)
      rw [h01, ← tubeBasis_det_upright _ _ _ α (M (q, 0)).2] at *
      exact this
    have hqq : crossBilin q (crossBilin e q) = ⟪q, q⟫ • e - ⟪q, e⟫ • q := by
      ext i
      rw [inner_eq_dotProduct, inner_eq_dotProduct]
      fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    have hperp : ⟪e, crossBilin q e⟫ = 0 := by
      rw [inner_eq_dotProduct, crossBilin_ofLp, dot_cross_self]
    have hqe' : ⟪q, e⟫ = 0 := by rw [real_inner_comm]; exact hqe
    rw [hfst] at hd
    simp only [map_sub, map_smul, hqq, hqe', zero_smul, sub_zero, inner_neg_left,
      real_inner_smul_left, inner_sub_right, real_inner_smul_right, hperp, mul_zero,
      real_inner_self_eq_norm_sq e, hne] at hd
    have hle : ⟪q, q⟫ ≤ 0 := by nlinarith [mul_pos hr0 hμ]
    exact inner_self_eq_zero.1 (le_antisymm hle real_inner_self_nonneg)
  have hq0' : M (q, 0) = 0 := by rw [hq0, Prod.mk_zero_zero, map_zero]
  rw [hq0', hq0, map_zero] at h
  have h1 : -(c * α) - v.2 * r - μ * v.2 = 0 := by
    have h1 := congrArg (fun w : TubeVector => ⟪e, w.1⟫) h
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, inner_add_right, inner_sub_right,
      inner_neg_right, real_inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
      hne] at h1
    linarith
  have h2 : c * ((α * α + 1) / r) + v.2 * α + μ * c = 0 := by
    simpa using congrArg Prod.snd h
  have h2' : c * (α * α + 1) + v.2 * α * r + μ * c * r = 0 := by
    field_simp at h2
    linarith
  have hcz : c = 0 := by
    have hkey : c * (r + μ * (α * α + 1) + μ * r * r + μ * μ * r) = 0 := by
      linear_combination (r + μ) * h2' + r * α * h1
    have hα2 := mul_self_nonneg α
    exact (mul_eq_zero.1 hkey).resolve_right (ne_of_gt (by positivity))
  have ht0 : v.2 = 0 := by
    have : v.2 * (r + μ) = 0 := by linear_combination -h1 - α * hcz
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  exact Prod.ext (by simpa [hq, hcz] using hq0) ht0

/-- The conjugating map from a structure to the standard one of its vector. -/
def conjugator (t : ℝ) (M : TubeVector →L[ℝ] TubeVector) : TubeVector →L[ℝ] TubeVector :=
  1 - t • (M * standardStructure (direction M))

theorem isUnit_conjugator (hsq : ∀ v, M (M v) = -v) (hpos : IsPositiveTubeMap M) {t : ℝ}
    (ht : 0 ≤ t) : IsUnit (conjugator t M) := by
  have hinj : Function.Injective (conjugator t M) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    refine eq_zero_of_add_smul_standardStructure hsq hpos ht ?_
    simpa [conjugator, map_sub, hsq] using congrArg M hv
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.injective_iff_surjective (f := (conjugator t M).toLinearMap).1 hinj⟩

/-- The complex structures of `ℝ³ × ℝ`. -/
@[reducible] def TubeStructure : Type := {J : TubeVector →L[ℝ] TubeVector // J * J = -1}

/-- The standard structure of a point of the sphere. -/
def sphereStructure : C(sphere (0 : E3) 1, TubeStructure) :=
  ⟨fun e => ⟨standardStructure e, ContinuousLinearMap.ext fun v => by
    simp [standardStructure_sq (mem_sphere_zero_iff_norm.1 e.2)]⟩,
    (continuous_standardStructure.comp continuous_subtype_val).subtype_mk _⟩

/-- **A family of positive structures is homotopic to the standard structures of their
directions**, by conjugation. -/
theorem homotopic_standardStructure_direction {Z : Type*} [TopologicalSpace Z]
    {M : C(Z, TubeStructure)} (hpos : ∀ p, IsPositiveTubeMap (M p).1)
    {e : C(Z, sphere (0 : E3) 1)} (he : ∀ p, (e p : E3) = direction (M p).1) :
    M.Homotopic (sphereStructure.comp e) := by
  have hsq : ∀ p v, (M p).1 ((M p).1 v) = -v := fun p v => by
    simpa using congrArg (fun J : TubeVector →L[ℝ] TubeVector => J v) (M p).2
  have hdir : Continuous fun p => direction (M p).1 :=
    ((continuous_subtype_val.comp e.continuous).congr he)
  have hM : Continuous fun p => (M p).1 := continuous_subtype_val.comp M.continuous
  let P : I × Z → (TubeVector →L[ℝ] TubeVector) := fun w => conjugator w.1 (M w.2).1
  have hP : Continuous P := continuous_const.sub ((continuous_subtype_val.comp continuous_fst).smul
    ((hM.comp continuous_snd).mul
      (continuous_standardStructure.comp (hdir.comp continuous_snd))))
  have hPu : ∀ w, IsUnit (P w) := fun w => isUnit_conjugator (hsq _) (hpos _) w.1.2.1
  refine ⟨⟨⟨fun w => ⟨Ring.inverse (P w) * (M w.2).1 * P w, ?_⟩, ?_⟩, fun p => ?_, fun p => ?_⟩⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    have hleft : ∀ x, Ring.inverse (P w) (P w x) = x := fun x =>
      congrArg (fun f => f x) (Ring.inverse_mul_cancel _ (hPu w))
    have hright : ∀ x, P w (Ring.inverse (P w) x) = x := fun x =>
      congrArg (fun f => f x) (Ring.mul_inverse_cancel _ (hPu w))
    simp [hleft, hright, hsq]
  · refine Continuous.subtype_mk (((continuous_iff_continuousAt.2 fun w => ?_).mul
      (hM.comp continuous_snd)).mul hP) _
    exact ContinuousAt.comp (g := Ring.inverse)
      (by simpa using NormedRing.inverse_continuousAt (hPu w).unit) hP.continuousAt
  · refine Subtype.ext ?_
    have h0 : P (0, p) = 1 :=
      (congrArg (1 - ·) (zero_smul ℝ ((M p).1 * standardStructure (direction (M p).1)))).trans
        (sub_zero _)
    show Ring.inverse (P (0, p)) * (M p).1 * P (0, p) = (M p).1
    rw [h0, Ring.inverse_one, one_mul, mul_one]
  · refine Subtype.ext ?_
    have hconj : (M p).1 * P (1, p) = P (1, p) * standardStructure (direction (M p).1) :=
      ContinuousLinearMap.ext fun v => by
        simp [P, conjugator, map_sub, hsq, standardStructure_sq (norm_direction (hsq p)),
          add_comm]
    show Ring.inverse (P (1, p)) * (M p).1 * P (1, p) = standardStructure (e p : E3)
    rw [mul_assoc, hconj, Ring.inverse_mul_cancel_left _ _ (hPu _), he]

/-- **Positive structures along a loop are homotopic to a constant standard one.** -/
theorem exists_path_to_standardStructure {M : LoopModel → (TubeVector →L[ℝ] TubeVector)}
    (hM : Continuous M) (hsq : ∀ p v, M p (M p v) = -v) (hpos : ∀ p, IsPositiveTubeMap (M p)) :
    ∃ e₀ : E3, ∃ G : ℝ → LoopModel → (TubeVector →L[ℝ] TubeVector), ‖e₀‖ = 1 ∧
      Continuous (Function.uncurry G) ∧ (∀ s p v, G s p (G s p v) = -v) ∧
      (∀ p, G 0 p = M p) ∧ ∀ p, G 1 p = standardStructure e₀ := by
  have hM2 : ∀ p, M p * M p = -1 := fun p => ContinuousLinearMap.ext fun v => by simp [hsq p v]
  have hup : Continuous fun p => upright (M p) :=
    ((hM.clm_apply continuous_const).fst).neg
  have hdir : Continuous fun p => direction (M p) :=
    ((hup.norm.inv₀ fun p => norm_ne_zero_iff.2 (upright_ne_zero (hsq p))).smul hup)
  let e : C(LoopModel, sphere (0 : E3) 1) :=
    ⟨fun p => ⟨direction (M p), mem_sphere_zero_iff_norm.2 (norm_direction (hsq p))⟩,
      hdir.subtype_mk _⟩
  have h₁ := homotopic_standardStructure_direction
    (M := (⟨fun p => ⟨M p, hM2 p⟩, hM.subtype_mk _⟩ : C(LoopModel, TubeStructure))) hpos (e := e)
    fun p => rfl
  let e₁ : C(Circle, sphere (0 : E3) 1) := e.comp ⟨fun θ => (0, θ), by fun_prop⟩
  have h₂ : e.Homotopic (e₁.comp ContinuousMap.snd) :=
    ⟨⟨e.comp ⟨fun w : I × LoopModel => ((1 - (w.1 : ℝ)) • w.2.1, w.2.2), by fun_prop⟩,
      fun p => by simp, fun p => by simp [e₁]⟩⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨e₀, h₃⟩ := Port.nullhomotopic_of_simplyConnectedSpace e₁
  obtain ⟨H⟩ := h₁.trans ((ContinuousMap.Homotopic.refl sphereStructure).comp
    (h₂.trans (h₃.comp (ContinuousMap.Homotopic.refl ContinuousMap.snd))))
  refine ⟨e₀, fun s p => (H (projIcc 0 1 zero_le_one s, p)).1, mem_sphere_zero_iff_norm.1 e₀.2,
    ?_, fun s p v => ?_, fun p => ?_, fun p => ?_⟩
  · exact continuous_subtype_val.comp (H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  · have := congrArg (fun J : TubeVector →L[ℝ] TubeVector => J v)
      (H (projIcc 0 1 zero_le_one s, p)).2
    simpa using this
  · show (H (projIcc 0 1 zero_le_one 0, p)).1 = M p
    rw [projIcc_left]
    exact congrArg Subtype.val (H.apply_zero p)
  · show (H (projIcc 0 1 zero_le_one 1, p)).1 = standardStructure e₀
    rw [projIcc_right]
    exact congrArg Subtype.val (H.apply_one p)

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
