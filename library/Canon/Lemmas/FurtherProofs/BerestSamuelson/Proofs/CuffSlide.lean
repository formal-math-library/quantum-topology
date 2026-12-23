/-
Cuffs slide along the caps of a plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.CapAnnulus
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineSides

/-!
# Sliding cuffs along the caps of a plat

A cuff may slide along its cap beside a link that it does not meet. Links off the caps do not meet
the narrow cuffs, and an outline passes between a cap and its wider cuffs.

## Main results

* `Canon.PlatModel.spaceClass_union_scaledCuff_eq`: the slide.
* `Canon.PlatModel.isOffCircle_outline`, `Canon.PlatModel.isOffCircle_of_isLinkIn`: links that are
  not met.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {R : Type*} [CommRing R] {A : Rˣ} {K : Canon.Knot} {f g k : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
  {S T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} {y₀ : ℝ} {p p' : ℝ × ℝ}

/-! ### Cuffs beside a link -/

/-- A set of framed points is off the circle of radius `p.2` round the cap at the angle `p.1`. -/
def IsOffCircle (y₀ : ℝ) (T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
    (p : ℝ × ℝ) : Prop :=
  ∀ t, ∀ v ∈ T, v.proj ≠ straighten (axialPoint p.1 (1 + p.2 * cos t) (y₀ + p.2 * sin t))

theorem IsOffCircle.union (h : IsOffCircle y₀ S p) (h' : IsOffCircle y₀ T p) :
    IsOffCircle y₀ (S ∪ T) p :=
  fun t v hv => hv.elim (h t v) (h' t v)

theorem one_add_mul_cos_pos {r : ℝ} (hr : r ∈ Icc 0 (1 / 50)) (t : ℝ) : 0 < 1 + r * cos t := by
  nlinarith [hr.1, hr.2, neg_one_le_cos t]

/-- The circles round a cap are not much lower than the plane. -/
theorem neg_lt_mul_sin {φ r : ℝ} (hφ : φ ∈ Icc 0 (π + 1 / 5)) (hr : r ∈ Icc 0 (1 / 50)) (t : ℝ) :
    -(1 / 4) < (1 + r * cos t) * sin φ := by
  nlinarith [mul_nonneg (one_add_mul_cos_pos hr t).le (sub_nonneg.2 (neg_le_sin hφ)),
    hr.1, hr.2, cos_le_one t]

/-- The circles round a cap are off the plat. -/
theorem circle_notMem_platSet (hk : k '' endPoints = endPoints) (hy : y₀ ^ 2 = 1) {φ r : ℝ}
    (hφ : φ ∈ Icc 0 (π + 1 / 5)) (hr : r ∈ Ioc 0 (1 / 50)) (t : ℝ) :
    straighten (axialPoint φ (1 + r * cos t) (y₀ + r * sin t)) ∉ platSet k := by
  set q := axialPoint φ (1 + r * cos t) (y₀ + r * sin t) with hq
  have hz : -(1 / 4) < straighten q 2 := neg_lt_mul_sin hφ ⟨hr.1.le, hr.2⟩ t
  have hK : straighten q ∈ platSet k ↔ straighten q ∈ straighten '' cups := by
    rcases le_total 0 (straighten q 2) with h | h
    · exact mem_platSet_iff_of_nonneg hk h
    · rw [mem_platSet_iff_of_le hk (h.trans (by norm_num)),
        straighten_mem_image_iff hk (abs_le.2 ⟨hz.le, h.trans (by norm_num)⟩)]
  rw [hK, (show Injective straighten from straighten.injective).mem_set_image]
  rintro ⟨h1, h2⟩
  change ((1 + r * cos t) * cos φ) ^ 2 + ((1 + r * cos t) * sin φ) ^ 2 = 1 at h1
  change (y₀ + r * sin t) ^ 2 = 1 at h2
  have h3 := one_add_mul_cos_pos ⟨hr.1.le, hr.2⟩ t
  have h4 : r * cos t = 0 := (mul_eq_zero.1 (show r * cos t * (2 + r * cos t) = 0 by
    linear_combination h1 - (1 + r * cos t) ^ 2 * sin_sq_add_cos_sq φ)).resolve_right (by linarith)
  have h5 := (mul_eq_zero.1 h4).resolve_left hr.1.ne'
  have h6 := sin_sq_add_cos_sq t
  rw [h5] at h6
  have h7 : (2 * (y₀ * sin t) + r) * r = 0 := by
    linear_combination h2 - hy - r ^ 2 * h6
  have h8 := (mul_eq_zero.1 h7).resolve_right hr.1.ne'
  nlinarith [hr.1, hr.2]

theorem isSpaceKnot_scaledCuff (y₀ φ : ℝ) {r κ : ℝ} (hr : r ≠ 0) (hκ : κ ≠ 0) : IsSpaceKnot
    (fun t => straighten (axialPoint φ (1 + r * cos (2 * π * t)) (y₀ + r * sin (2 * π * t))))
    fun t => κ • fderiv ℝ straighten
      (axialPoint φ (1 + r * cos (2 * π * t)) (y₀ + r * sin (2 * π * t)))
      (axialPoint φ (cos (2 * π * t)) (sin (2 * π * t))) where
  __ := isSpaceKnot_cuff y₀ φ hr
  smooth_framing := (isSpaceKnot_cuff y₀ φ hr).smooth_framing.const_smul κ
  periodic t := by
    have h := (isSpaceKnot_cuff y₀ φ hr).periodic t
    exact ⟨h.1, congrArg (κ • ·) h.2⟩
  independent t := by
    have h := (isSpaceKnot_cuff y₀ φ hr).independent t
    rw [LinearIndependent.pair_iff] at h ⊢
    intro a b hab
    rw [smul_smul] at hab
    exact ⟨(h _ _ hab).1, (mul_eq_zero.1 (h _ _ hab).2).resolve_right hκ⟩

/-- A link off the plat with one more cuff. -/
theorem isLinkIn_union_scaledCuff (hk : k '' endPoints = endPoints) (hK : K.1.image = platSet k)
    (hT : IsLinkIn K.1.imageᶜ T) (hy : y₀ ^ 2 = 1) (hp : p ∈ Icc 0 (π + 1 / 5) ×ˢ Ioc 0 (1 / 50))
    (h : IsOffCircle y₀ T p) {κ : ℝ} (hκ : κ ≠ 0) :
    IsLinkIn K.1.imageᶜ (T ∪ scaledCuff y₀ p.1 p.2 κ) := by
  have hT' : IsLinkIn (Bundle.TotalSpace.proj '' T) T := by
    obtain ⟨X, rfl, -⟩ := hT
    exact ⟨X, rfl, Subset.rfl⟩
  refine (hT'.union ((isSpaceKnot_scaledCuff y₀ p.1 hp.2.1.ne' hκ).isLinkIn mem_range_self)
    (disjoint_left.2 ?_)).mono (union_subset ?_ ?_)
  · rintro _ ⟨v, hv, rfl⟩ ⟨t, e⟩
    exact h _ v hv e.symm
  · rintro _ ⟨v, hv, rfl⟩
    exact hT.proj_mem hv
  · rintro _ ⟨t, rfl⟩
    rw [hK]
    exact circle_notMem_platSet hk hy hp.1 hp.2 _

/-- **A cuff may slide along a cap, change its radius and the length of its framing** beside a link
that it does not meet. -/
theorem spaceClass_union_scaledCuff_eq (hk : k '' endPoints = endPoints)
    (hK : K.1.image = platSet k) (hT : IsLinkIn K.1.imageᶜ T) (hy : y₀ ^ 2 = 1) {D : Set (ℝ × ℝ)}
    (hD : Convex ℝ D) (hDm : D ⊆ Icc 0 (π + 1 / 5) ×ˢ Ioc 0 (1 / 50))
    (hd : ∀ p ∈ D, IsOffCircle y₀ T p) (hp : p ∈ D) (hp' : p' ∈ D) {κ κ' : ℝ} (hκ : 0 < κ)
    (hκ' : 0 < κ') :
    spaceClass K R A (T ∪ scaledCuff y₀ p.1 p.2 κ) =
      spaceClass K R A (T ∪ scaledCuff y₀ p'.1 p'.2 κ') := by
  let m (a b u : ℝ) : ℝ := (1 - u) * a + u * b
  have hmD (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (m p.1 p'.1 u, m p.2 p'.2 u) ∈ D :=
    show (1 - u) • p + u • p' ∈ D from hD hp hp' (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hmκ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < m κ κ' u :=
    convex_Ioi (0 : ℝ) hκ hκ' (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hG : ContDiff ℝ ∞ fun z : ℝ × ℝ => axialPoint (m p.1 p'.1 z.1)
      (1 + m p.2 p'.2 z.1 * cos (2 * π * z.2)) (y₀ + m p.2 p'.2 z.1 * sin (2 * π * z.2)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [axialPoint, m] <;> fun_prop
  have hV : ContDiff ℝ ∞ fun z : ℝ × ℝ => axialPoint (m p.1 p'.1 z.1) (cos (2 * π * z.2))
      (sin (2 * π * z.2)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [axialPoint, m] <;> fun_prop
  have hκs : ContDiff ℝ ∞ fun z : ℝ × ℝ => m κ κ' z.1 := by fun_prop
  have key := spaceClass_union_eq_of_family (R := R) (A := A) hT
    (P := fun z => straighten (axialPoint (m p.1 p'.1 z.1)
      (1 + m p.2 p'.2 z.1 * cos (2 * π * z.2)) (y₀ + m p.2 p'.2 z.1 * sin (2 * π * z.2))))
    (W := fun z => m κ κ' z.1 • fderiv ℝ straighten (axialPoint (m p.1 p'.1 z.1)
      (1 + m p.2 p'.2 z.1 * cos (2 * π * z.2)) (y₀ + m p.2 p'.2 z.1 * sin (2 * π * z.2)))
      (axialPoint (m p.1 p'.1 z.1) (cos (2 * π * z.2)) (sin (2 * π * z.2))))
    (straighten.contDiff.comp hG)
    (hκs.smul (((straighten.contDiff.fderiv_right (by simp)).comp hG).clm_apply hV))
    (fun u hu => isSpaceKnot_scaledCuff y₀ (m p.1 p'.1 u) (r := m p.2 p'.2 u) (κ := m κ κ' u)
      (hDm (hmD u hu)).2.1.ne' (hmκ u hu).ne')
    (fun u hu t => hK ▸ circle_notMem_platSet hk hy (hDm (hmD u hu)).1 (hDm (hmD u hu)).2 _)
    fun u hu t => hd _ (hmD u hu) _
  have h3 (a b : ℝ) : m a b 0 = a ∧ m a b 1 = b := by simp [m]
  simp only [h3] at key
  exact key

/-! ### Links off the circles round a cap -/

theorem abs_add_mul_sin (hy : y₀ ^ 2 = 1) {r : ℝ} (hr : r ∈ Icc 0 (1 / 50)) (t : ℝ) :
    |y₀ + r * sin t| = 1 + y₀ * (r * sin t) := by
  rcases sq_eq_one_iff.1 hy with rfl | rfl
  · rw [abs_of_pos (by nlinarith [hr.1, hr.2, neg_one_le_sin t]), one_mul]
  · rw [abs_of_neg (by nlinarith [hr.1, hr.2, sin_le_one t])]
    ring

/-- Cuffs at different angles do not meet. -/
theorem isOffCircle_scaledCuff {φ r κ : ℝ} (hφ : φ ∈ Icc 0 (π + 1 / 16)) (hr : r ∈ Icc 0 (1 / 50))
    (hp : p ∈ Icc 0 (π + 1 / 16) ×ˢ Icc 0 (1 / 50)) (h : φ ≠ p.1) :
    IsOffCircle y₀ (scaledCuff y₀ φ r κ) p := by
  rintro t _ ⟨s, rfl⟩ e
  exact h (axialPoint_inj (one_add_mul_cos_pos hr _) (one_add_mul_cos_pos hp.2 _)
    (abs_lt.2 ⟨by linarith [hφ.1, hp.1.2, pi_gt_three], by linarith [hφ.2, hp.1.1, pi_gt_three]⟩)
    (straighten.injective e)).1

theorem capDistSq_circle (hy : y₀ ^ 2 = 1) {r : ℝ} (hr : r ∈ Icc 0 (1 / 50)) (φ t : ℝ) :
    capDistSq (straighten (axialPoint φ (1 + r * cos t) (y₀ + r * sin t))) = r ^ 2 := by
  have h1 : ((1 + r * cos t) * cos φ) ^ 2 + ((1 + r * cos t) * sin φ) ^ 2 =
      (1 + r * cos t) ^ 2 := by
    linear_combination (1 + r * cos t) ^ 2 * sin_sq_add_cos_sq φ
  have h2 := one_add_mul_cos_pos hr t
  rw [capDistSq, Diffeomorph.symm_apply_apply]
  change (√(((1 + r * cos t) * cos φ) ^ 2 + ((1 + r * cos t) * sin φ) ^ 2) - 1) ^ 2 +
    (|y₀ + r * sin t| - 1) ^ 2 = r ^ 2
  rw [h1, sqrt_sq h2.le, abs_add_mul_sin hy hr]
  linear_combination r ^ 2 * sin_sq_add_cos_sq t + r ^ 2 * sin t ^ 2 * hy

/-- Links off the caps do not meet the circles that are close to them. -/
theorem isOffCircle_of_isLinkIn (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) (hy : y₀ ^ 2 = 1)
    (hp : p.2 ∈ Icc 0 (1 / 80)) : IsOffCircle y₀ S p := fun t v hv e => by
  have h : 1 / 6400 < capDistSq v.proj := (hS.proj_mem hv).elim (fun h => h.2.2) fun h => h.2
  rw [e, capDistSq_circle hy ⟨hp.1, by linarith [hp.2]⟩] at h
  nlinarith [hp.1, hp.2]

/-- The moved outline meets the circles round a cap as if it were not moved. -/
theorem eq_of_outlinePoint_eq (hf : IsFootFixing f) (hg : IsFootFixing g) (hy : y₀ ^ 2 = 1)
    {a s φ r t : ℝ} (ha : a ∈ Ioo 0 π) (hφ : φ ∈ Icc 0 (π + 1 / 5)) (hr : r ∈ Icc 0 (1 / 50))
    (h : outlinePoint f g a s = straighten (axialPoint φ (1 + r * cos t) (y₀ + r * sin t))) :
    rectangleAngle a s = φ ∧ r * cos t = 0 ∧ rectangleSide s = y₀ + r * sin t := by
  have h0 : (axialPoint φ (1 + r * cos t) (y₀ + r * sin t)) 0 ^ 2 +
      (axialPoint φ (1 + r * cos t) (y₀ + r * sin t)) 2 ^ 2 - 1 = r * cos t * (2 + r * cos t) := by
    change ((1 + r * cos t) * cos φ) ^ 2 + ((1 + r * cos t) * sin φ) ^ 2 - 1 = _
    linear_combination (1 + r * cos t) ^ 2 * sin_sq_add_cos_sq φ
  have key (x : ℝ) (hx : |x| ≤ 1) : |r * x| ≤ 1 / 50 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hx).trans hr.2
  have hc := abs_le.1 (key _ (abs_cos_le_one t))
  have h1 := liftBelow_straighten hf hg hy (q := axialPoint φ (1 + r * cos t) (y₀ + r * sin t))
    (by
      rw [h0, abs_lt]
      constructor <;> nlinarith)
    (by
      change |y₀ + r * sin t - y₀| < 1 / 20
      rw [add_sub_cancel_left]
      linarith [key _ (abs_sin_le_one t)])
    (neg_lt_mul_sin hφ hr t)
  have hm := rectangleAngle_mem ha.2.le s
  obtain ⟨h2, h3, h4⟩ := axialPoint_inj one_pos (one_add_mul_cos_pos hr t)
    (abs_lt.2 ⟨by linarith [ha.1, hm.1, hφ.2, pi_gt_three], by linarith [hm.2, hφ.1, pi_gt_three]⟩)
    (straighten.injective (injective_liftBelow (h.trans h1.symm)))
  exact ⟨h2, by linarith, h4⟩

/-- An outline passes between a cap and its cuffs. -/
theorem isOffCircle_outline (hf : IsFootFixing f) (hg : IsFootFixing g) (hy : y₀ ^ 2 = 1)
    (hp : p ∈ Icc (1 / 2) (π + 1 / 16) ×ˢ (Ico 0 (1 / 200) ∪ Icc (1 / 100) (1 / 50))) :
    IsOffCircle y₀ (outline f g (topAngle false)) p := by
  have hr : p.2 ∈ Icc 0 (1 / 50) := hp.2.elim (fun h => ⟨h.1, by linarith [h.2]⟩) fun h =>
    ⟨by linarith [h.1], h.2⟩
  intro t v hv e
  rw [outline_eq] at hv
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨h1, h2, h3⟩ := eq_of_outlinePoint_eq hf hg hy
    (Icc_subset_Ioo_zero_pi (topAngle_mem false)) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hr e
  have h4 : |rectangleSide s| = 1 + y₀ * (p.2 * sin t) := by rw [h3, abs_add_mul_sin hy hr]
  have h5 : (y₀ * (p.2 * sin t)) ^ 2 = p.2 ^ 2 := by
    linear_combination (p.2 * sin t) ^ 2 * hy + p.2 ^ 2 * sin_sq_add_cos_sq t - (p.2 * cos t) * h2
  have h6 : 99 / 100 < |rectangleSide s| ∧ |rectangleSide s| ≤ 199 / 200 := by
    refine (rectangle_cases (topAngle false) s).resolve_right fun h => ?_
    rw [h1] at h
    rcases h.2 with h | h
    · rw [topAngle] at h
      linarith [hp.1.1]
    · linarith [hp.1.2]
  rw [h4] at h6
  rcases hp.2 with h | h
  · nlinarith [h.1, h.2]
  · nlinarith [h.1, h.2]

end Canon.PlatModel

end
