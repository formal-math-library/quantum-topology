/-
The solutions of a quadratic system near zero: a kernel on which one component is positive.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LevelSphere
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Bifurcation from a kernel

The system `L a + B φ φ = t c`, `L' φ + C a φ = 0` is solved near zero, where `L'` has a kernel `W`
and the values of `L` are the vectors orthogonal to `c`.  If `B` is positive on `W` in the direction
of `c`, the solutions are a sphere around zero in `W` for small positive `t`, and there are none for
negative `t`.

## Main definition

* `FurtherProofs.InstantonKnot.IsBifurcation`: the hypotheses, with one bound for all constants.

## Main results

* `FurtherProofs.InstantonKnot.IsBifurcation.exists_sphere`: the solutions for positive `t`.
* `FurtherProofs.InstantonKnot.exists_sphere_of_ker`: the same if the linear part of the first
  equation has a kernel as well.
-/

open scoped RealInnerProductSpace ContDiff
open Set Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A linear map that is bounded below on a subspace has a partial inverse with values in it. -/
theorem exists_partial_inverse {A : X →L[ℝ] Y} {U : Submodule ℝ X} {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ x ∈ U, ‖x‖ ≤ K * ‖A x‖) {P : Y →L[ℝ] Y} (hP : ‖P‖ ≤ 1)
    (hex : ∀ y, ∃ x ∈ U, A x = P y) : ∃ S : Y →L[ℝ] X, ‖S‖ ≤ K ∧ ∀ y, S y ∈ U ∧ A (S y) = P y := by
  choose S hSU hS using hex
  have hinj {x x' : X} (hx : x ∈ U) (hx' : x' ∈ U) (h : A x = A x') : x = x' := by
    have h1 := hA _ (U.sub_mem hx hx')
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  let S' : Y →ₗ[ℝ] X :=
    { toFun := S
      map_add' := fun y y' => hinj (hSU _) (U.add_mem (hSU _) (hSU _)) (by simp [hS])
      map_smul' := fun s y => hinj (hSU _) (U.smul_mem _ (hSU _)) (by simp [hS]) }
  refine ⟨S'.mkContinuous K fun y => (hA _ (hSU y)).trans ?_, S'.mkContinuous_norm_le hK _,
    fun y => ⟨hSU y, hS y⟩⟩
  rw [hS]
  gcongr
  exact (P.le_of_opNorm_le hP y).trans_eq (one_mul _)

end

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- The linear map `L'` has the kernel `W`, the values of `L` are the vectors orthogonal to the unit
vector `c`, and `B` is positive on `W` in the direction of `c`.  The constant `K` bounds the two
inverses, the bilinear maps and the inverse of the positive form. -/
structure IsBifurcation (K : ℝ) (W : Submodule ℝ E') (c : V) (L : E →L[ℝ] V) (L' : E' →L[ℝ] V')
    (B : E' →L[ℝ] E' →L[ℝ] V) (C : E →L[ℝ] E' →L[ℝ] V') : Prop where
  norm_eq_one : ‖c‖ = 1
  norm_le (a : E) : ‖a‖ ≤ K * ‖L a‖
  range_eq : L.range = (ℝ ∙ c)ᗮ
  ker_eq : L'.ker = W
  norm_le' {φ : E'} (hφ : φ ∈ Wᗮ) : ‖φ‖ ≤ K * ‖L' φ‖
  surjective : Function.Surjective L'
  norm_bilin_le : ‖B‖ ≤ K
  norm_mixed_le : ‖C‖ ≤ K
  sq_norm_le {ψ : E'} (hψ : ψ ∈ W) : ‖ψ‖ ^ 2 ≤ K * ⟪B ψ ψ, c⟫

variable {K : ℝ} {W : Submodule ℝ E'} {c : V} {L : E →L[ℝ] V} {L' : E' →L[ℝ] V'}
  {B : E' →L[ℝ] E' →L[ℝ] V} {C : E →L[ℝ] E' →L[ℝ] V'}

/-- The component of `B` in the direction of `c`. -/
theorem IsBifurcation.exists_form (h : IsBifurcation K W c L L' B C) :
    ∃ b : E' →L[ℝ] E' →L[ℝ] ℝ, ‖b‖ ≤ K ∧ ∀ φ η, b φ η = ⟪B φ η, c⟫ := by
  refine ⟨ContinuousLinearMap.compL ℝ E' V ℝ (innerSL ℝ c) ∘L B, ?_, fun φ η => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ ((norm_nonneg B).trans h.norm_bilin_le)
      fun φ η => (norm_inner_le_norm c (B φ η)).trans ?_
    rw [h.norm_eq_one, one_mul]
    exact B.le_of_opNorm₂_le_of_le h.norm_bilin_le le_rfl le_rfl
  · simp [real_inner_comm]

variable [CompleteSpace E']

/-- The system is equivalent to an equation for `φ` alone: the map `N` sends `φ` to the vector
orthogonal to `W` that `L'` sends to `-C a φ`, where `a = -S (B φ φ)` solves the first equation. -/
theorem IsBifurcation.exists_reduction (h : IsBifurcation K W c L L' B C) (hK : 1 ≤ K) :
    ∃ (S : V →L[ℝ] E) (N : E' → E'), ‖S‖ ≤ K ∧ ContDiff ℝ ∞ N ∧ N 0 = 0 ∧
      (∀ φ ∈ ball 0 (1 / (6 * K ^ 3)), 12 * K ^ 2 * ‖fderiv ℝ N φ‖ ≤ 1) ∧ (∀ φ, N φ ∈ Wᗮ) ∧
      (∀ {a φ} {t : ℝ}, L a + B φ φ = t • c ∧ L' φ + C a φ = 0 ↔
        a = -S (B φ φ) ∧ ⟪B φ φ, c⟫ = t ∧ φ - N φ ∈ W) ∧
      ∀ φ v v', ∃ z, ∀ η, η - fderiv ℝ N φ η - z ∈ W → ⟪B φ η + B η φ, c⟫ = ⟪v, c⟫ →
        ∃ a, L a + B φ η + B η φ = v ∧ L' η + C (-S (B φ φ)) η + C a φ = v' := by
  have hK0 := zero_le_one.trans hK
  have : CompleteSpace W := (h.ker_eq ▸ L'.isClosed_ker).completeSpace_coe
  obtain ⟨S, hSK, hS⟩ := exists_partial_inverse hK0 (U := ⊤) (fun a _ => h.norm_le a)
    (P := (ℝ ∙ c)ᗮ.starProjection) (Submodule.starProjection_norm_le _) fun v =>
      (h.range_eq.ge ((ℝ ∙ c)ᗮ.starProjection_apply_mem v)).imp fun a ha => ⟨trivial, ha⟩
  obtain ⟨S', hSK', hS'⟩ := exists_partial_inverse hK0 (U := Wᗮ) (fun a => h.norm_le')
    (P := .id ℝ V') ContinuousLinearMap.norm_id_le fun v => by
      obtain ⟨φ, rfl⟩ := h.surjective v
      obtain ⟨w, hw, φ, hφ, rfl⟩ := W.exists_add_mem_mem_orthogonal φ
      rw [← h.ker_eq] at hw
      exact ⟨φ, hφ, by simpa using hw⟩
  have hLS {v : V} (hv : ⟪v, c⟫ = 0) : L (S v) = v := by
    rw [(hS v).2, Submodule.starProjection_eq_self_iff]
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hLc (a : E) : ⟪L a, c⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h.range_eq.le ⟨a, rfl⟩)
  have hinj {a a' : E} (ha : L a = L a') : a = a' := by
    have h1 := h.norm_le (a - a')
    rw [map_sub, ha, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have hSL (a : E) : S (L a) = a := hinj (hLS (hLc a))
  have hSc : S c = 0 := hinj (by
    rw [(hS c).2, map_zero, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton_self c)
  have hder (φ : E') : HasFDerivAt (fun φ => S' (C (S (B φ φ)) φ))
      (S' ∘L (C.flip φ ∘L S ∘L (B φ + B.flip φ) + C (S (B φ φ)))) φ := by
    have h1 := B.hasFDerivAt_of_bilinear (hasFDerivAt_id φ) (hasFDerivAt_id φ)
    have h2 := C.hasFDerivAt_of_bilinear (S.hasFDerivAt.comp φ h1) (hasFDerivAt_id φ)
    refine (S'.hasFDerivAt.comp φ h2).congr_fderiv ?_
    ext
    simp [add_comm]
  refine ⟨S, fun φ => S' (C (S (B φ φ)) φ), hSK, by fun_prop, by simp, fun φ hφ => ?_,
    fun φ => (hS' _).1, fun {a φ t} => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩, fun φ v v' => ?_⟩
  · have h1 : ‖fderiv ℝ (fun φ => S' (C (S (B φ φ)) φ)) φ‖ ≤ 3 * K ^ 4 * ‖φ‖ ^ 2 := by
      rw [(hder φ).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
      calc
        _ ≤ K * (K * (K * (K * ‖φ‖ * ‖η‖ + K * ‖η‖ * ‖φ‖)) * ‖φ‖ +
            K * (K * (K * ‖φ‖ * ‖φ‖)) * ‖η‖) := by
          refine S'.le_of_opNorm_le_of_le hSK' (norm_add_le_of_le
            (C.le_of_opNorm₂_le_of_le h.norm_mixed_le (S.le_of_opNorm_le_of_le hSK
              (norm_add_le_of_le ?_ ?_)) le_rfl)
            (C.le_of_opNorm₂_le_of_le h.norm_mixed_le (S.le_of_opNorm_le_of_le hSK ?_) le_rfl)) <;>
          exact B.le_of_opNorm₂_le_of_le h.norm_bilin_le le_rfl le_rfl
        _ = _ := by ring
    have h2 : 6 * K ^ 3 * ‖φ‖ ≤ 1 := by
      rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hφ
      linarith
    calc
      _ ≤ 12 * K ^ 2 * (3 * K ^ 4 * ‖φ‖ ^ 2) := by gcongr
      _ = (6 * K ^ 3 * ‖φ‖) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) h2
  · have h3 : a = -S (B φ φ) := by
      have := congrArg S h1
      rw [map_add, hSL, map_smul, hSc, smul_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    refine ⟨h3, ?_, ?_⟩
    · have := congrArg (⟪·, c⟫) h1
      simpa [inner_add_left, hLc, inner_smul_left, h.norm_eq_one] using this
    · rw [← h.ker_eq]
      change L' (φ - _) = 0
      rw [map_sub, (hS' _).2]
      simpa [h3, sub_eq_add_neg] using h2
  · rintro ⟨rfl, h1, h2⟩
    have h3 : L (S (B φ φ - t • c)) = B φ φ - t • c :=
      hLS (by rw [inner_sub_left, h1, inner_smul_left, real_inner_self_eq_norm_sq,
        h.norm_eq_one]; simp)
    rw [map_sub, map_smul, hSc, smul_zero, sub_zero] at h3
    rw [← h.ker_eq] at h2
    have h4 : L' (φ - S' (C (S (B φ φ)) φ)) = 0 := h2
    rw [map_sub, (hS' _).2] at h4
    exact ⟨by rw [map_neg, h3]; abel, by simpa [sub_eq_add_neg] using h4⟩
  · refine ⟨S' (v' - C (S v) φ), fun η hη h1 => ⟨S (v - (B φ η + B η φ)), ?_, ?_⟩⟩
    · rw [hLS (by rw [inner_sub_left, h1, sub_self])]
      abel
    · rw [(hder φ).fderiv, ← h.ker_eq] at hη
      have h4 : L' (η - S' (C (S (B φ η + B η φ)) φ + C (S (B φ φ)) η) - S' (v' - C (S v) φ)) = 0 :=
        hη
      rw [map_sub, map_sub, (hS' _).2, (hS' _).2, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply, sub_sub, sub_eq_zero] at h4
      rw [h4, map_sub, map_sub, map_neg, neg_apply, sub_apply]
      abel

/-- **Bifurcation from a kernel.**  For small positive `t` the small solutions are a sphere in `W`,
and the linearised equations can be solved. -/
theorem IsBifurcation.exists_sphere (h : IsBifurcation K W c L L' B C) (hK : 1 ≤ K) {r t : ℝ}
    (hr0 : 0 < r) (hr : 48 * K ^ 3 * r ≤ 1) (ht0 : 0 < t) (ht : 8 * K * t < r ^ 2) :
    ∃ u : W → E × E', ContDiffOn ℝ ∞ u {0}ᶜ ∧
      (∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) ∧
      (∀ ψ ≠ 0, ‖(u ψ).1‖ ≤ ‖(u ψ).2‖ ∧ ‖(u ψ).2‖ ^ 2 ≤ 8 * K * t ∧
        L (u ψ).1 + B (u ψ).2 (u ψ).2 = t • c ∧ L' (u ψ).2 + C (u ψ).1 (u ψ).2 = 0 ∧
        ∃ s : ℝ, 0 < s ∧ (u ψ).2 - s • (ψ : E') ∈ Wᗮ) ∧
      (∀ a φ, ‖φ‖ < r → L a + B φ φ = t • c → L' φ + C a φ = 0 → ∃ ψ ≠ 0, u ψ = (a, φ)) ∧
      ∀ ψ ≠ 0, Function.Surjective fun p : E × E' => (L p.1 + B (u ψ).2 p.2 + B p.2 (u ψ).2,
        L' p.2 + C (u ψ).1 p.2 + C p.1 (u ψ).2) := by
  obtain ⟨S, N, hS, hN, h0, hle, hNW, hiff, hlin⟩ := h.exists_reduction hK
  obtain ⟨b, hb, hbB⟩ := h.exists_form
  have hr8 : 8 * r ≤ 1 / (6 * K ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨v, hv, hvs, hvt, hvu⟩ := exists_contDiffOn_sphere (W := W) (t := t) (R := 8 * r)
    (h.ker_eq ▸ L'.isClosed_ker) hK hb (fun w hw => by rw [hbB]; exact h.sq_norm_le hw) hN h0
    (fun x hx => hle x (ball_subset_ball hr8 hx)) ht0 (by linarith) (by positivity)
  rw [mul_div_cancel_left₀ r (by norm_num)] at hvt hvu
  have hsol {ψ : W} (hψ : ψ ≠ 0) := hiff.2 ⟨rfl, (hbB _ _).symm.trans (hvt ψ hψ).2.1, by
    obtain ⟨s, -, hs⟩ := (hvt ψ hψ).2.2.1
    rw [hs]
    exact W.smul_mem _ ψ.2⟩
  refine ⟨fun ψ => (-S (B (v ψ) (v ψ)), v ψ), ?_, fun ψ s hs => by simp only [hvs ψ s hs],
    fun ψ hψ => ⟨?_, ?_, (hsol hψ).1, (hsol hψ).2, ?_⟩, fun a φ hφ h1 h2 => ?_,
    fun ψ hψ => ?_⟩
  · exact (ContDiff.comp_contDiffOn (by fun_prop :
      ContDiff ℝ ∞ fun φ : E' => (-S (B φ φ), φ)) hv)
  · have h1 := (hvt ψ hψ).1
    have h2 : K ^ 2 * r ≤ 1 := by
      nlinarith [pow_le_pow_right₀ hK (show 2 ≤ 3 by norm_num), pow_pos (one_pos.trans_le hK) 3]
    calc
      ‖-S (B (v ψ) (v ψ))‖ ≤ K * (K * ‖v ψ‖ * ‖v ψ‖) := by
        rw [norm_neg]
        exact S.le_of_opNorm_le_of_le hS (B.le_of_opNorm₂_le_of_le h.norm_bilin_le le_rfl le_rfl)
      _ = K ^ 2 * ‖v ψ‖ * ‖v ψ‖ := by ring
      _ ≤ K ^ 2 * r * ‖v ψ‖ := by gcongr
      _ ≤ ‖v ψ‖ := mul_le_of_le_one_left (norm_nonneg _) h2
  · obtain ⟨h1, h2, ⟨s, -, h3⟩, -⟩ := hvt ψ hψ
    have h4 : 12 * K ^ 2 * ‖v ψ - (v ψ - N (v ψ))‖ ≤ ‖v ψ‖ := by
      rw [sub_sub_cancel]
      exact norm_le_of_fderiv hK hN h0 hle (ball_subset_ball hr8
        (mem_ball_zero_iff.2 (h1.trans (by linarith))))
    have h5 := sq_norm_le_of_norm_sub_le hK hb (by
      rw [h3, hbB]
      exact h.sq_norm_le (W.smul_mem s ψ.2)) h4 h4
    have h6 := norm_le_norm_add_norm_sub' (v ψ) (v ψ - N (v ψ))
    have h7 : ‖v ψ‖ ≤ 2 * ‖v ψ - N (v ψ)‖ := by
      nlinarith [norm_nonneg (v ψ - (v ψ - N (v ψ))), one_le_pow₀ (n := 2) hK]
    rw [h2] at h5
    nlinarith [norm_nonneg (v ψ)]
  · obtain ⟨s, hs, hvs⟩ := (hvt ψ hψ).2.2.1
    refine ⟨s, hs, ?_⟩
    rw [← hvs, sub_sub_cancel]
    exact hNW _
  · obtain ⟨rfl, h3, h4⟩ := hiff.1 ⟨h1, h2⟩
    obtain ⟨ψ, hψ, rfl⟩ := hvu φ hφ h4 ((hbB _ _).trans h3)
    exact ⟨ψ, hψ, rfl⟩
  · rintro ⟨x, y⟩
    obtain ⟨z, hz⟩ := hlin (v ψ) x y
    obtain ⟨η, hη, hηb⟩ := (hvt ψ hψ).2.2.2 z ⟪x, c⟫
    obtain ⟨a, ha, ha'⟩ := hz η hη (by rw [inner_add_left, ← hbB, ← hbB, hηb])
    exact ⟨(a, η), Prod.ext ha ha'⟩

/-- **Bifurcation with kernels in both equations.**  The values of the linear part `D` of the first
equation are the vectors orthogonal to `e` and `c`, and the quadratic part is orthogonal to `e`. -/
theorem exists_sphere_of_ker [CompleteSpace E] {e : V} {D : E →L[ℝ] V} {Q : E' →L[ℝ] E' →L[ℝ] V}
    (hc : c ≠ 0) (he : ⟪c, e⟫ = 0) (hD : ∀ v, v ∈ D.range ↔ ⟪v, e⟫ = 0 ∧ ⟪v, c⟫ = 0)
    (hDK : ∀ a ∈ D.kerᗮ, ‖a‖ ≤ K * ‖D a‖) (hL' : Function.Surjective L')
    (hL'K : ∀ φ ∈ L'.kerᗮ, ‖φ‖ ≤ K * ‖L' φ‖) (hQ : ∀ φ, ⟪Q φ φ, e⟫ = 0) (hQK : ‖Q‖ ≤ K)
    (hCK : ‖C‖ ≤ K) (hpos : ∀ ψ ∈ L'.ker, ‖c‖ * ‖ψ‖ ^ 2 ≤ K * ⟪Q ψ ψ, c⟫) (hK : 1 ≤ K) {r t : ℝ}
    (hr0 : 0 < r) (hr : 48 * K ^ 3 * r ≤ 1) (ht0 : 0 < t) (ht : 16 * K * (t * ‖c‖) < r ^ 2) :
    ∃ u : L'.ker → WithLp 2 (E × E'), ContDiffOn ℝ ∞ u {0}ᶜ ∧
      (∀ ψ ≠ 0, ‖u ψ‖ < r ∧ ((u ψ).fst ∈ D.kerᗮ ∧ D (u ψ).fst + Q (u ψ).snd (u ψ).snd = t • c ∧
        L' (u ψ).snd + C (u ψ).fst (u ψ).snd = 0) ∧
          ∃ s > 0, ∀ χ : L'.ker, ⟪(u ψ).snd, (χ : E')⟫ = s * ⟪ψ, χ⟫) ∧
      (∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) ∧
      ∀ v, ‖v‖ < r → (v.fst ∈ D.kerᗮ ∧ D v.fst + Q v.snd v.snd = t • c ∧
        L' v.snd + C v.fst v.snd = 0) → ∃ ψ ≠ 0, u ψ = v := by
  have : CompleteSpace D.ker := D.isClosed_ker.completeSpace_coe
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  set V₀ := (ℝ ∙ e)ᗮ
  set P := V₀.orthogonalProjectionOnto
  have hV {v : V} : v ∈ V₀ ↔ ⟪v, e⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left
  have hP {v : V} (hv : ⟪v, e⟫ = 0) : P v = ⟨v, hV.2 hv⟩ :=
    V₀.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hV.2 hv⟩
  have hDe (a : E) : ⟪D a, e⟫ = 0 := ((hD _).1 ⟨a, rfl⟩).1
  have hPD (a : E) : P (D a) = ⟨D a, hV.2 (hDe a)⟩ := hP (hDe a)
  have hK0 := zero_le_one.trans hK
  have hinner (v : V₀) : ⟪v, ‖c‖⁻¹ • (⟨c, hV.2 he⟩ : V₀)⟫ = ‖c‖⁻¹ * ⟪(v : V), c⟫ :=
    real_inner_smul_right _ _ _
  have hB : IsBifurcation K L'.ker (‖c‖⁻¹ • (⟨c, hV.2 he⟩ : V₀)) (P ∘L D ∘L D.kerᗮ.subtypeL) L'
      (ContinuousLinearMap.compL ℝ E' V V₀ P ∘L Q) (C ∘L D.kerᗮ.subtypeL) := {
    norm_eq_one := (norm_smul _ _).trans ((congrArg (· * ‖c‖) (norm_inv ‖c‖)).trans (by
      rw [norm_norm, inv_mul_cancel₀ hc0.ne']))
    norm_le a := (hDK a a.2).trans_eq (congrArg (K * ‖·‖) (hPD a)).symm
    range_eq := by
      refine Submodule.ext fun v => Iff.trans ⟨?_, fun hv => ?_⟩
        Submodule.mem_orthogonal_singleton_iff_inner_left.symm
      · rintro ⟨a, rfl⟩
        exact (congrArg (⟪·, _⟫) (hPD a)).trans ((hinner _).trans
          (mul_eq_zero_of_right _ ((hD _).1 ⟨a, rfl⟩).2))
      · rw [hinner, mul_eq_zero_iff_left (inv_ne_zero hc0.ne')] at hv
        obtain ⟨a, ha⟩ := (hD v).2 ⟨hV.1 v.2, hv⟩
        obtain ⟨k, hk, b, hb, rfl⟩ := D.ker.exists_add_mem_mem_orthogonal a
        have h := (map_add D k b).symm.trans ha
        rw [show D k = 0 from hk, zero_add] at h
        exact ⟨⟨b, hb⟩, (hPD b).trans (Subtype.ext h)⟩
    ker_eq := rfl
    norm_le' := hL'K _
    surjective := hL'
    norm_bilin_le := ContinuousLinearMap.opNorm_le_bound₂ _ hK0 fun φ φ' =>
      (V₀.norm_orthogonalProjectionOnto_apply_le _).trans
        (Q.le_of_opNorm₂_le_of_le hQK le_rfl le_rfl)
    norm_mixed_le := ContinuousLinearMap.opNorm_le_bound₂ _ hK0 fun a φ =>
      C.le_of_opNorm₂_le_of_le hCK le_rfl le_rfl
    sq_norm_le {ψ} hψ := by
      refine le_trans ?_ (congrArg (fun v : V₀ => K * ⟪v, ‖c‖⁻¹ • (⟨c, hV.2 he⟩ : V₀)⟫)
        (hP (hQ ψ))).ge
      rw [hinner, mul_left_comm, le_inv_mul_iff₀ hc0]
      exact hpos ψ hψ }
  have hiff (a : E) (φ : E') : P (D a) + P (Q φ φ) =
      (t * ‖c‖) • ‖c‖⁻¹ • (⟨c, hV.2 he⟩ : V₀) ↔ D a + Q φ φ = t • c := by
    rw [smul_smul, mul_inv_cancel_right₀ hc0.ne', hPD, hP (hQ φ), Subtype.ext_iff]
    rfl
  have ht1 := mul_pos (zero_lt_one.trans_le hK) (mul_pos ht0 hc0)
  obtain ⟨u, hu, hus, hu1, hu2, -⟩ := hB.exists_sphere hK hr0 hr (mul_pos ht0 hc0) (by linarith)
  refine ⟨fun ψ => WithLp.toLp 2 ((u ψ).1, (u ψ).2), ?_, fun ψ hψ => ?_,
    fun ψ s hs => by simp only [hus ψ s hs], fun v hv ⟨h1, h2, h3⟩ => ?_⟩
  · exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
      D.kerᗮ.subtypeL.prodMap (.id ℝ E')).contDiff.comp_contDiffOn hu
  · obtain ⟨h1, h2, h3, h4, s, hs, h5⟩ := hu1 ψ hψ
    refine ⟨?_, ⟨(u ψ).1.2, (hiff _ _).1 h3, h4⟩, s, hs, fun χ => ?_⟩
    · refine (sq_lt_sq₀ (norm_nonneg _) hr0.le).1 (lt_of_le_of_lt ?_ ht)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h6 : ‖((u ψ).1 : E)‖ ^ 2 ≤ ‖(u ψ).2‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      show ‖((u ψ).1 : E)‖ ^ 2 + ‖(u ψ).2‖ ^ 2 ≤ _
      linarith
    · have h6 := h5 χ χ.2
      rw [inner_sub_right, sub_eq_zero, real_inner_smul_right] at h6
      exact (real_inner_comm _ _).trans (h6.trans (congrArg (s * ·) (real_inner_comm _ _)))
  · obtain ⟨ψ, hψ, h4⟩ := hu2 ⟨v.fst, h1⟩ v.snd ((WithLp.norm_snd_le _ v).trans_lt hv)
      ((hiff _ _).2 h2) h3
    exact ⟨ψ, hψ, by simp only [h4]; rfl⟩

end FurtherProofs.InstantonKnot
