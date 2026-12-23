/-
Closed sets that miss a point of the sphere can be moved into a hemisphere.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Basic
import Canon.Lemmas.SkeinStructure.Guts.SphereCaps

/-!
# Moving a closed part of the sphere into a hemisphere

A closed part of the unit sphere of `ℝ³` which is not everything is seen from a point of the ball
close to the sphere within a half space.  So radial projection from this point and a rotation carry
it into the open lower hemisphere.

## Main results

* `FurtherTheory.TameDisc.exists_homeomorph_lower`.
-/

open Set Metric RealInnerProductSpace

namespace FurtherTheory.TameDisc

/-- A ray from a point of the open ball meets the sphere once. -/
theorem eq_of_sub_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p x y : E}
    (hp : ‖p‖ < 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t : ℝ} (ht : 0 < t) (h : x - p = t • (y - p)) :
    x = y := by
  have h₁ : ‖x‖ ^ 2 = ‖p‖ ^ 2 + 2 * (t * ⟪p, y - p⟫) + t ^ 2 * ‖y - p‖ ^ 2 := by
    rw [show x = p + t • (y - p) by rw [← h]; abel, norm_add_sq_real, inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
  have h₂ : ‖y‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, y - p⟫ + ‖y - p‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  rw [hx] at h₁
  rw [hy] at h₂
  have h₃ : (t - 1) * (1 - ‖p‖ ^ 2 + t * ‖y - p‖ ^ 2) = 0 := by
    linear_combination t * h₂ - h₁
  have h₄ : 0 < 1 - ‖p‖ ^ 2 + t * ‖y - p‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (by nlinarith [norm_nonneg p]) (by positivity)
  have ht1 : t = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h₃).resolve_right h₄.ne')
  rwa [ht1, one_smul, sub_left_inj] at h

/-- **Moving into a hemisphere.**  A closed part of the sphere that misses a point is carried into
the open lower hemisphere by a homeomorphism of the sphere. -/
theorem exists_homeomorph_lower {K : Set Sphere} (hK : IsClosed K)
    {n : Sphere} (hn : n ∉ K) :
    ∃ F : Sphere ≃ₜ Sphere,
      ∀ x ∈ K, (F x).1 2 < 0 := by
  have hn1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.1 n.2
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ K, ⟪x.1, n.1⟫ < c := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, zero_lt_one, by simp⟩
    obtain ⟨x, hx, hmax⟩ := hK.isCompact.exists_isMaxOn hne
      (f := fun x => ⟪x.1, n.1⟫) (by fun_prop)
    have hlt : ⟪x.1, n.1⟫ < 1 := by
      have hx1 := mem_sphere_zero_iff_norm.1 x.2
      refine lt_of_le_of_ne ((real_inner_le_norm _ _).trans_eq (by rw [hx1, hn1, mul_one]))
        fun h => ?_
      exact hn (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one hx1 hn1).1 h) ▸ hx)
    obtain ⟨c, hc, hc1⟩ := exists_between (max_lt hlt (zero_lt_one' ℝ))
    exact ⟨c, (le_max_right _ _).trans hc.le, hc1, fun y hy =>
      (hmax hy).trans_lt ((le_max_left _ _).trans_lt hc)⟩
  have hp : ‖c • n.1‖ < 1 := by rwa [norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hne : ∀ x : Sphere, 0 < ‖x.1 - c • n.1‖ := fun x =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => (h ▸ hp).ne (mem_sphere_zero_iff_norm.1 x.2))
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he : ‖n.1‖ = ‖e‖ := by simp [e, hn1]
  let R := (ℝ ∙ (n.1 - e))ᗮ.reflection
  have hR : R n.1 = e := Submodule.reflection_sub he
  let g : Sphere → EuclideanSpace ℝ (Fin 3) := fun x =>
    ‖x.1 - c • n.1‖⁻¹ • (x.1 - c • n.1)
  have hg : Continuous g := by
    have h : Continuous fun x : Sphere => x.1 - c • n.1 :=
      continuous_subtype_val.sub continuous_const
    exact (h.norm.inv₀ fun x => (hne x).ne').smul h
  have hg1 : ∀ x, ‖R (g x)‖ = 1 := fun x => by
    rw [R.norm_map, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x).ne']
  let f : Sphere → Sphere := fun x =>
    ⟨R (g x), mem_sphere_zero_iff_norm.2 (hg1 x)⟩
  have hf : Continuous f := (R.continuous.comp hg).subtype_mk _
  have hinj : Function.Injective f := fun x y h => by
    have h₁ : g x = g y := R.injective (congrArg Subtype.val h)
    refine Subtype.ext (eq_of_sub_eq_smul hp (mem_sphere_zero_iff_norm.1 x.2)
      (mem_sphere_zero_iff_norm.1 y.2)
      (mul_pos (hne x) (inv_pos.2 (hne y))) ?_)
    rw [mul_smul]
    exact (smul_inv_smul₀ (hne x).ne' _).symm.trans (congrArg _ h₁)
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f
    ⟨hinj, SkeinStructure.Guts.surjective_of_injective_sphere hf hinj⟩), fun x hx => ?_⟩
  have h2 : ∀ y : EuclideanSpace ℝ (Fin 3), (R y) 2 = ⟪y, n.1⟫ := fun y => by
    rw [← R.inner_map_map, hR, EuclideanSpace.inner_single_right]
    simp
  show (R (‖x.1 - c • n.1‖⁻¹ • (x.1 - c • n.1))) 2 < 0
  rw [h2, inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn1]
  refine mul_neg_of_pos_of_neg (by simpa using hne x) ?_
  simpa using hc x hx

end FurtherTheory.TameDisc
