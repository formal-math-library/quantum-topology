/-
The tip of the straightened fold, completed by the cap, as a round sphere moved radially.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapBall
import Canon.Lemmas.Lasagna.TwoHandle.Neck.DottedSphere
import Canon.Lemmas.Lasagna.TwoHandle.Neck.TipSlope
import Canon.Lemmas.Manifold.RadialFunction
import Canon.Lemmas.Manifold.RadialGraph

/-!
# The completed tip

The image of the flat disc of the cap and the tip of the straightened surface form a 2-sphere in
`x₃ = 0` that every ray from the centre of the ball around the tip meets once, transversely.  So a
radial family supported in that ball carries a round sphere about the centre onto it; it keeps
every plane through the centre, in particular that of a cocore, and the side of the hyperplane.

## Main definitions and results

* `Lasagna.FoldModel.completedTip`: the sphere.
* `Lasagna.FoldModel.exists_tipFamily`: the radial family.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.FoldModel

open FoldProfile

/-- The tip of the straightened surface completed by the flat disc of the cap. -/
def completedTip : Set Space :=
  capBall.toFun '' flatDisc ∪ {x | x ∈ surface ∧ seam ≤ x 0}

/-- The hyperplane `x₃ = 0` about the centre of the ball around the tip. -/
private def tipPoint (u : EuclideanSpace ℝ (Fin 3)) : Space :=
  tipCentre + !₂[u 0, u 1, u 2, 0]

private theorem tipPoint_apply (u : EuclideanSpace ℝ (Fin 3)) :
    tipPoint u 0 = 36 / 25 + u 0 ∧ tipPoint u 1 = u 1 ∧ tipPoint u 2 = u 2 ∧ tipPoint u 3 = 0 := by
  simp [tipPoint, tipCentre]

private theorem axisSq_tipPoint (u : EuclideanSpace ℝ (Fin 3)) :
    axisSq (tipPoint u) = u 1 ^ 2 + u 2 ^ 2 := by
  obtain ⟨-, h1, h2, -⟩ := tipPoint_apply u
  rw [axisSq, h1, h2]

private theorem norm_tipPoint_sub (u : EuclideanSpace ℝ (Fin 3)) :
    ‖tipPoint u - tipCentre‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [tipPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]

private theorem contDiff_tipPoint : ContDiff ℝ ∞ tipPoint := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [tipPoint, tipCentre]
  · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · exact contDiff_const

/-- The height of the cap over the radius `r`. -/
private def capHeight (r : ℝ) : ℝ := 1 / 2 + capProfile (4 * r) / 4

private theorem capHeight_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : capHeight r ≤ capHeight s := by
  unfold capHeight
  linarith [capProfile_mono (show 0 ≤ 4 * r by linarith) (show 4 * r ≤ 4 * s by linarith)]

private theorem capHeight_rim : capHeight (seamHeight / 2) = seam := by
  rw [capHeight, show 4 * (seamHeight / 2) = 2 * seamHeight by ring, capProfile_rim, seamHeight,
    seam]
  ring

private theorem capHeight_le {r : ℝ} (hr : 0 ≤ r) (h : r ≤ seamHeight / 2) :
    capHeight r ≤ seam := capHeight_rim ▸ capHeight_mono hr h

private theorem continuous_capHeight : Continuous fun r => capHeight |r| := by
  have e : (fun r => capHeight |r|) = fun r =>
      1 / 2 + capProfile (√(axisSq !₂[0, 4 * r, 0, 0])) / 4 := funext fun r => by
    simp [capHeight, axisSq, Real.sqrt_sq_eq_abs, mul_pow]
  rw [e]
  refine continuous_const.add ((contDiff_capProfile_sqrt_axisSq.continuous.comp ?_).div_const 4)
  fun_prop

private theorem tipWidth_seam : tipWidth seam = seamHeight / 2 := by
  obtain ⟨s1, s2⟩ := seam_bounds
  rw [tipWidth_straight (by linarith) (by linarith), seam, seamHeight]
  ring

/-- The membership in the completed tip by height and radius. -/
private theorem mem_completedTip {x : Space} : x ∈ completedTip ↔ x 3 = 0 ∧
    ((√(axisSq x) ≤ seamHeight / 2 ∧ x 0 = capHeight (√(axisSq x))) ∨
      (seam ≤ x 0 ∧ x 0 ≤ 13 / 5 ∧ √(axisSq x) = tipWidth (x 0))) := by
  rw [completedTip, mem_union, image_capBall_flatDisc]
  constructor
  · rintro (⟨h3, h0, hr⟩ | ⟨hs, hx⟩)
    · exact ⟨h3, Or.inl ⟨by linarith, h0⟩⟩
    · refine ⟨hs.1, Or.inr ⟨hx, le_of_mem_surface hs, ?_⟩⟩
      rw [show axisSq x = radiusSq (x 0) from hs.2, ← tipWidth_sq (le_of_mem_surface hs),
        Real.sqrt_sq (tipWidth_nonneg _)]
  · rintro ⟨h3, (⟨hr, h0⟩ | ⟨hx, hle, hr⟩)⟩
    · exact Or.inl ⟨h3, h0, by linarith⟩
    · refine Or.inr ⟨⟨h3, ?_⟩, hx⟩
      rw [← tipWidth_sq hle, ← hr, Real.sq_sqrt (axisSq_nonneg x), axisSq]

/-- The completed tip is compact. -/
theorem isCompact_completedTip : IsCompact completedTip := by
  obtain ⟨U, -, hKU, hU, -⟩ := capBall.exists_open'
  refine IsCompact.union ?_ ?_
  · refine ((isCompact_closedBall (0 : Space) 1).of_isClosed_subset ?_ fun y hy =>
      mem_closedBall_zero_iff.2 hy.1).image_of_continuousOn
        (hU.continuousOn.mono fun y hy => hKU (mem_closedBall_zero_iff.2 hy.1))
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq (EuclideanSpace.proj (2 : Fin 4)).continuous continuous_const).inter
        (isClosed_eq (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const))
  · refine (isCompact_closedBall tipCentre tipRadius).of_isClosed_subset ?_ fun x hx =>
      mem_closedBall_iff_norm.2 (dist_tipCentre_lt hx.1 hx.2).le
    exact ((isClosed_eq (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const).inter
      (isClosed_eq contDiff_axisSq.continuous (contDiff_radiusSq.continuous.comp
        (EuclideanSpace.proj (0 : Fin 4)).continuous))).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous)

/-- It lies in the ball around the tip and keeps away from its centre. -/
theorem dist_tipCentre_of_mem {x : Space} (h : x ∈ completedTip) :
    1 / 2 < ‖x - tipCentre‖ ∧ ‖x - tipCentre‖ < tipRadius := by
  obtain ⟨s1, s2⟩ := seam_bounds
  obtain ⟨h3, hor⟩ := mem_completedTip.1 h
  have hn : ‖x - tipCentre‖ ^ 2 = (x 0 - 36 / 25) ^ 2 + axisSq x := by
    rw [norm_sq]; simp [tipCentre, h3, axisSq]; ring
  have h0 := norm_nonneg (x - tipCentre)
  refine ⟨?_, ?_⟩
  · rcases hor with ⟨hr, hx⟩ | ⟨hx, hle, hr⟩
    · have := capHeight_le (Real.sqrt_nonneg _) hr
      rw [← hx] at this
      nlinarith [axisSq_nonneg x]
    · have hq : axisSq x = radiusSq (x 0) := by
        rw [← tipWidth_sq hle, ← hr, Real.sq_sqrt (axisSq_nonneg x)]
      rcases le_or_gt (87 / 100) (x 0) with h' | h'
      · rw [hq, radiusSq_of_ge (h'.trans (le_abs_self _))] at hn
        nlinarith [sq_nonneg (x 0 - 36 / 25 - 169 / 1000)]
      · nlinarith [axisSq_nonneg x]
  · rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := h
      refine dist_tipCentre_lt_of_ball (mem_closedBall_iff_norm.1 ?_)
      rw [← image_capBall]
      exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy.1)
    · exact dist_tipCentre_lt h.1 h.2

/-- The radius of a direction about the axis. -/
private def rayRadius (u : EuclideanSpace ℝ (Fin 3)) : ℝ := √(u 1 ^ 2 + u 2 ^ 2)

/-- A point of a ray in the completed tip, by height and radius. -/
private theorem ray_mem_iff (u : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 < s) :
    tipPoint (s • u) ∈ completedTip ↔
      (s * rayRadius u ≤ seamHeight / 2 ∧ 36 / 25 + s * u 0 = capHeight (s * rayRadius u)) ∨
      (seam ≤ 36 / 25 + s * u 0 ∧ 36 / 25 + s * u 0 ≤ 13 / 5 ∧
        s * rayRadius u = tipWidth (36 / 25 + s * u 0)) := by
  obtain ⟨a0, -, -, a3⟩ := tipPoint_apply (s • u)
  rw [mem_completedTip, a3, a0, axisSq_tipPoint]
  simp only [PiLp.smul_apply, smul_eq_mul, true_and]
  rw [show (s * u 1) ^ 2 + (s * u 2) ^ 2 = s ^ 2 * (u 1 ^ 2 + u 2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, rayRadius]

/-- A ray towards the apex meets the completed tip once. -/
private theorem existsUnique_ray_of_nonneg {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (he : 0 ≤ u 0) : ∃! s : ℝ, 0 < s ∧ tipPoint (s • u) ∈ completedTip := by
  obtain ⟨s1, s2⟩ := seam_bounds
  set m := rayRadius u with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmem := fun s hs => ray_mem_iff u (s := s) hs
  have hQ : ∀ s : ℝ, 0 ≤ s → 36 / 25 + s * u 0 ≤ 13 / 5 → tipWidth (36 / 25 + s * u 0) ^ 2 =
      169 / 500 * (29 / 25 - s * u 0) := fun s hs hle => by
    rw [tipWidth_sq hle, radiusSq_of_ge (le_trans (by nlinarith) (le_abs_self _))]; ring
  have hiff : ∀ s : ℝ, 0 < s → (tipPoint (s • u) ∈ completedTip ↔
      500 * s ^ 2 * m ^ 2 + 169 * s * u 0 = 169 * (29 / 25)) := fun s hs => by
    have hsu : 0 ≤ s * u 0 := mul_nonneg hs.le he
    rw [hmem s hs]
    constructor
    · rintro (⟨hr, hx⟩ | ⟨-, hle, hw⟩)
      · linarith [capHeight_le (mul_nonneg hs.le hm0) hr]
      · have := hQ s hs.le hle
        rw [← hw] at this
        linarith
    · intro e
      have hle : 36 / 25 + s * u 0 ≤ 13 / 5 := by nlinarith [mul_nonneg hs.le hm0]
      refine Or.inr ⟨by linarith, hle, ?_⟩
      refine (sq_eq_sq₀ (mul_nonneg hs.le hm0) (tipWidth_nonneg _)).1 ?_
      rw [hQ s hs.le hle]
      linarith
  have hpos : 0 < m ∨ 0 < u 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : u 0 = 0 := le_antisymm hcon.2 he
    have hm' : u 1 ^ 2 + u 2 ^ 2 ≤ 0 := Real.sqrt_le_left le_rfl |>.1 hcon.1 |>.trans_eq (by ring)
    refine hu ?_
    ext i
    fin_cases i <;> simp [h0] <;> nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  set f : ℝ → ℝ := fun s => 500 * s ^ 2 * m ^ 2 + 169 * s * u 0 with hf
  have hmono : StrictMonoOn f (Ici 0) := fun a ha b hb hab => by
    have ha' : (0 : ℝ) ≤ a := ha
    simp only [hf]
    rcases hpos with h | h
    · nlinarith [mul_pos h h, mul_pos (sub_pos.2 hab) (show 0 < a + b by linarith)]
    · nlinarith [mul_nonneg (mul_nonneg (sub_pos.2 hab).le (show 0 ≤ a + b by linarith))
        (sq_nonneg m), mul_pos (sub_pos.2 hab) h]
  obtain ⟨B, hB, hfB⟩ : ∃ B, 0 ≤ B ∧ 169 * (29 / 25) ≤ f B := by
    rcases hpos with h | h
    · refine ⟨1 / m, by positivity, ?_⟩
      simp only [hf]
      have e1 : (500 : ℝ) * (1 / m) ^ 2 * m ^ 2 = 500 := by field_simp
      have e2 : 0 ≤ 169 * (1 / m) * u 0 := by positivity
      linarith
    · refine ⟨2 / u 0, by positivity, ?_⟩
      simp only [hf]
      have e1 : 169 * (2 / u 0) * u 0 = 338 := by field_simp; ring
      have e2 : 0 ≤ 500 * (2 / u 0) ^ 2 * m ^ 2 := by positivity
      linarith
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hB
    (f := f) (by fun_prop) ⟨show f 0 ≤ 169 * (29 / 25) by simp [hf]; norm_num, hfB⟩
  have hs0 : 0 < s := hs.1.lt_of_ne fun e => by rw [← e] at hfs; simp [hf] at hfs
  refine ⟨s, ⟨hs0, (hiff s hs0).2 hfs⟩, fun t ⟨ht, htm⟩ => ?_⟩
  exact hmono.injOn ht.le hs.1 (((hiff t ht).1 htm).trans hfs.symm)

/-- At a point of the cap the radius is the slope times the distance along the axis. -/
private theorem ray_cap {u : EuclideanSpace ℝ (Fin 3)} (he : u 0 < 0) {s : ℝ} (hs : 0 < s)
    (hr : s * rayRadius u ≤ seamHeight / 2)
    (hx : 36 / 25 + s * u 0 = capHeight (s * rayRadius u)) :
    s * rayRadius u = rayRadius u / -u 0 * (36 / 25 - capHeight (s * rayRadius u)) ∧
      rayRadius u / -u 0 * (36 / 25 - seam) ≤ seamHeight / 2 := by
  have hm0 : 0 ≤ rayRadius u := Real.sqrt_nonneg _
  have hc := capHeight_le (mul_nonneg hs.le hm0) hr
  have hμ : 0 ≤ rayRadius u / -u 0 := div_nonneg hm0 (by linarith)
  have e : s * rayRadius u =
      rayRadius u / -u 0 * (36 / 25 - capHeight (s * rayRadius u)) := by
    rw [← hx]; field_simp [he.ne]; ring
  exact ⟨e, by nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hc (36 / 25)) hμ]⟩

/-- At a point of the surface the slope is that of the tip. -/
private theorem ray_surface {u : EuclideanSpace ℝ (Fin 3)} (he : u 0 < 0) {s : ℝ} (hs : 0 < s)
    (hx : seam ≤ 36 / 25 + s * u 0) (hw : s * rayRadius u = tipWidth (36 / 25 + s * u 0)) :
    36 / 25 + s * u 0 ∈ Ioo (29 / 50 : ℝ) (36 / 25) ∧
      rayRadius u / -u 0 =
        tipWidth (36 / 25 + s * u 0) / (36 / 25 - (36 / 25 + s * u 0)) := by
  refine ⟨⟨by linarith [seam_bounds.1], by nlinarith⟩, ?_⟩
  rw [← hw, show (36 / 25 : ℝ) - (36 / 25 + s * u 0) = s * -u 0 by ring,
    mul_div_mul_left _ _ hs.ne']

/-- A ray away from the apex meets the completed tip at most once. -/
private theorem ray_unique_of_neg {u : EuclideanSpace ℝ (Fin 3)} (he : u 0 < 0) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hsm : tipPoint (s • u) ∈ completedTip)
    (htm : tipPoint (t • u) ∈ completedTip) : s = t := by
  obtain ⟨s1, s2⟩ := seam_bounds
  set m := rayRadius u with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hμ0 : 0 ≤ m / -u 0 := div_nonneg hm0 (by linarith)
  have hk : (0 : ℝ) < 36 / 25 - seam := by linarith
  have hX' : ∀ s t : ℝ, 36 / 25 + s * u 0 = 36 / 25 + t * u 0 → s = t := fun s t e =>
    mul_right_cancel₀ he.ne (add_left_cancel e)
  have hmix : ∀ s t : ℝ, 0 < s → 0 < t → s * m ≤ seamHeight / 2 →
      36 / 25 + s * u 0 = capHeight (s * m) → seam ≤ 36 / 25 + t * u 0 →
      t * m = tipWidth (36 / 25 + t * u 0) → s = t := fun s t hs ht hr hx hy hw => by
    obtain ⟨e, hμle⟩ := ray_cap he hs hr hx
    obtain ⟨hI, hμt⟩ := ray_surface he ht hy hw
    rw [← hm] at e hμle hμt
    have hXt : 36 / 25 + t * u 0 = seam := by
      by_contra hne
      have hlt := strictMonoOn_tipSlope ⟨by linarith, by linarith⟩ hI
        (lt_of_le_of_ne hy (Ne.symm hne))
      simp only at hlt
      rw [← hμt, tipWidth_seam, div_lt_iff₀ hk] at hlt
      linarith
    rw [hXt, tipWidth_seam] at hμt
    have h1 : m / -u 0 * (36 / 25 - seam) = seamHeight / 2 := by
      rw [hμt, div_mul_cancel₀ _ hk.ne']
    have hc := capHeight_le (mul_nonneg hs.le hm0) hr
    refine hX' s t (hXt.symm ▸ le_antisymm (hx.trans_le hc) ?_)
    rw [hx, ← capHeight_rim]
    refine capHeight_mono (by linarith [seamHeight_bounds.1]) ?_
    rw [e, ← h1]
    exact mul_le_mul_of_nonneg_left (by linarith) hμ0
  rcases (ray_mem_iff u hs).1 hsm with ⟨hr, hx⟩ | ⟨hy, -, hw⟩ <;>
    rcases (ray_mem_iff u ht).1 htm with ⟨hr', hx'⟩ | ⟨hy', -, hw'⟩
  · refine hX' s t ?_
    obtain ⟨e, -⟩ := ray_cap he hs hr hx
    obtain ⟨e', -⟩ := ray_cap he ht hr' hx'
    rw [← hm] at e e' hx hx'
    have hst : s * m = t * m := by
      rcases le_total (s * m) (t * m) with h | h
      · nlinarith [mul_le_mul_of_nonneg_left (capHeight_mono (mul_nonneg hs.le hm0) h) hμ0]
      · nlinarith [mul_le_mul_of_nonneg_left (capHeight_mono (mul_nonneg ht.le hm0) h) hμ0]
    rw [hx, hx', hst]
  · exact hmix s t hs ht hr hx hy' hw'
  · exact (hmix t s ht hs hr' hx' hy hw).symm
  · obtain ⟨hI, h1⟩ := ray_surface he hs hy hw
    obtain ⟨hI', h2⟩ := ray_surface he ht hy' hw'
    exact hX' s t (strictMonoOn_tipSlope.injOn hI hI' (h1.symm.trans h2))

/-- A ray away from the apex meets the completed tip. -/
private theorem exists_ray_of_neg {u : EuclideanSpace ℝ (Fin 3)} (he : u 0 < 0) :
    ∃ s : ℝ, 0 < s ∧ tipPoint (s • u) ∈ completedTip := by
  obtain ⟨s1, s2⟩ := seam_bounds
  have hh : 0 < seamHeight := by linarith [seamHeight_bounds.1]
  set n : ℝ := -u 0 with hn
  have hn0 : 0 < n := by linarith
  set μ : ℝ := rayRadius u / n with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (Real.sqrt_nonneg _) hn0.le
  have hpt : ∀ X : ℝ, 36 / 25 + (36 / 25 - X) / n * u 0 = X ∧
      (36 / 25 - X) / n * rayRadius u = μ * (36 / 25 - X) := fun X =>
    ⟨by rw [show u 0 = -n by linarith]; field_simp; ring, by rw [hμ]; ring⟩
  rcases le_or_gt (μ * (36 / 25 - seam)) (seamHeight / 2) with hle | hlt
  · obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := seamHeight / 2)
      (by linarith) (f := fun r : ℝ => r - μ * (36 / 25 - capHeight |r|))
      (continuous_id.sub (continuous_const.mul
        (continuous_const.sub continuous_capHeight))).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ by
        constructor
        · simp only [abs_zero, zero_sub, neg_nonpos]
          refine mul_nonneg hμ0 ?_
          linarith [capHeight_le le_rfl (show (0 : ℝ) ≤ seamHeight / 2 by linarith)]
        · rw [abs_of_pos (by linarith : 0 < seamHeight / 2), capHeight_rim]
          linarith)
    simp only [abs_of_nonneg hr.1] at hr'
    have hX0 : capHeight r < 36 / 25 := by linarith [capHeight_le hr.1 hr.2]
    have hs : 0 < (36 / 25 - capHeight r) / n := div_pos (by linarith) hn0
    refine ⟨_, hs, (ray_mem_iff u hs).2 (Or.inl ?_)⟩
    obtain ⟨e1, e2⟩ := hpt (capHeight r)
    rw [e2, e1, show μ * (36 / 25 - capHeight r) = r by linarith]
    exact ⟨hr.2, rfl⟩
  · obtain ⟨X, hXI, hXe⟩ := intermediate_value_Icc (a := seam) (b := (36 / 25 : ℝ))
      (by linarith) (f := fun X : ℝ => tipWidth X - μ * (36 / 25 - X))
      (continuous_tipWidth.sub (by fun_prop)).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ by
        constructor
        · rw [tipWidth_seam]; linarith
        · simp only [sub_self, mul_zero, sub_zero]; exact tipWidth_nonneg _)
    simp only at hXe
    have hXlt : X < 36 / 25 := by
      rcases hXI.2.eq_or_lt with e | h
      · exfalso
        rw [e, sub_self, mul_zero, sub_zero] at hXe
        have := tipWidth_sq (x := 36 / 25) (by norm_num)
        rw [hXe] at this
        linarith [radiusSq_pos (x := 36 / 25) (by norm_num)]
      · exact h
    have hs : 0 < (36 / 25 - X) / n := div_pos (by linarith) hn0
    refine ⟨_, hs, (ray_mem_iff u hs).2 (Or.inr ?_)⟩
    obtain ⟨e1, e2⟩ := hpt X
    rw [e2, e1]
    exact ⟨hXI.1, by linarith, by linarith⟩

/-- **Every ray from the centre meets the completed tip exactly once.** -/
private theorem existsUnique_ray {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ tipPoint (s • u) ∈ completedTip := by
  rcases le_or_gt 0 (u 0) with he | he
  · exact existsUnique_ray_of_nonneg hu he
  · obtain ⟨s, hs, hsm⟩ := exists_ray_of_neg he
    exact ⟨s, ⟨hs, hsm⟩, fun t ⟨ht, htm⟩ => ray_unique_of_neg he ht hs htm hsm⟩

/-- Near each of its points the completed tip is in a zero set that the rays cross. -/
private theorem exists_equation {u : EuclideanSpace ℝ (Fin 3)} (hu : tipPoint u ∈ completedTip) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffAt ℝ ∞ Φ u ∧
      (∀ᶠ z in 𝓝 u, tipPoint z ∈ completedTip → Φ z = 0) ∧ fderiv ℝ Φ u u ≠ 0 := by
  obtain ⟨s1, s2⟩ := seam_bounds
  obtain ⟨a0, -, -, -⟩ := tipPoint_apply u
  have hline : HasDerivAt (fun t : ℝ => u + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add u
  have hder : ∀ {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {d : ℝ}, ContDiff ℝ ∞ Φ →
      HasDerivAt (fun t : ℝ => Φ (u + t • u)) d 0 → fderiv ℝ Φ u u = d := fun {Φ d} hΦ hd =>
    ((hΦ.differentiable (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (by simp)).unique hd
  rcases lt_or_ge (59 / 100) (36 / 25 + u 0) with hx | hx
  · -- the surface's equation
    set Φ := fun z => axisSq (tipPoint z) - radiusSq (tipPoint z 0) with hΦ
    have hΦs : ContDiff ℝ ∞ Φ := (contDiff_axisSq.comp contDiff_tipPoint).sub
      (contDiff_radiusSq.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp
        contDiff_tipPoint))
    have hzero : ∀ z : EuclideanSpace ℝ (Fin 3), 59 / 100 < tipPoint z 0 →
        tipPoint z ∈ completedTip → Φ z = 0 := fun z hz hmem => by
      obtain ⟨-, ⟨hr, he⟩ | ⟨-, hle, hr⟩⟩ := mem_completedTip.1 hmem
      · set r := √(axisSq (tipPoint z)) with hrd
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        have h47 : 7 / 10 ≤ 4 * r := by
          by_contra hcon
          have := capProfile_mono (show 0 ≤ 4 * r by linarith) (not_le.1 hcon).le
          rw [capProfile_of_ge le_rfl] at this
          rw [he, capHeight] at hz
          linarith
        rw [capHeight, capProfile_of_ge h47] at he
        have hI := capHeight_le hr0 hr
        rw [capHeight, capProfile_of_ge h47] at hI
        simp only [hΦ]
        rw [radiusSq_straight (by linarith [le_abs_self (tipPoint z 0)])
          (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith), he,
          ← Real.sq_sqrt (axisSq_nonneg (tipPoint z)), ← hrd]
        ring
      · simp only [hΦ]
        rw [← tipWidth_sq hle, ← hr, Real.sq_sqrt (axisSq_nonneg _), sub_self]
    refine ⟨Φ, hΦs.contDiffAt, ?_, ?_⟩
    · filter_upwards [(((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
        contDiff_tipPoint.continuous).tendsto u).eventually
          (eventually_gt_nhds (show 59 / 100 < tipPoint u 0 by rwa [a0]))] with z hz
      exact hzero z hz
    · have h0 := hzero u (by rwa [a0]) hu
      simp only [hΦ, axisSq_tipPoint, a0] at h0
      have hle : 36 / 25 + u 0 ≤ 13 / 5 :=
        le_of_radiusSq_nonneg (by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)])
      have e : (fun t : ℝ => Φ (u + t • u)) = fun t =>
          (1 + t) ^ 2 * (u 1 ^ 2 + u 2 ^ 2) - radiusSq (36 / 25 + (1 + t) * u 0) := by
        funext t
        simp only [hΦ, axisSq_tipPoint, (tipPoint_apply _).1]
        simp
        ring_nf
      have hQ := (contDiff_radiusSq.differentiable (by simp) (36 / 25 + u 0)).hasDerivAt
      have hd : HasDerivAt (fun t : ℝ => Φ (u + t • u))
          (2 * (u 1 ^ 2 + u 2 ^ 2) - deriv radiusSq (36 / 25 + u 0) * u 0) 0 := by
        rw [e]
        refine (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const _).sub
          (hQ.comp_of_eq 0 ((((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (u 0)).const_add
            (36 / 25)) (by simp))).congr_deriv ?_
        simp
      rw [hder hΦs hd]
      rcases lt_or_ge (u 0) 0 with he | he
      · obtain ⟨d, hd', hpos⟩ := exists_hasDerivAt_tipWidth (x := 36 / 25 + u 0) (by linarith)
          (by linarith)
        have hsq : radiusSq =ᶠ[𝓝 (36 / 25 + u 0)] fun y => tipWidth y ^ 2 := by
          filter_upwards [Iio_mem_nhds (show 36 / 25 + u 0 < 13 / 5 by linarith)] with y hy
          exact (tipWidth_sq (le_of_lt hy)).symm
        have h2 : HasDerivAt (fun y => tipWidth y ^ 2) _ (36 / 25 + u 0) := hd'.pow 2
        rw [hsq.deriv_eq, h2.deriv]
        have hw : 0 < tipWidth (36 / 25 + u 0) :=
          mul_pos (stretch_pos _) (paraboloidRadius_pos (by linarith))
        have hws := tipWidth_sq (x := 36 / 25 + u 0) hle
        simp only [show (36 / 25 : ℝ) - (36 / 25 + u 0) = -u 0 by ring] at hpos
        push_cast
        simp only [pow_one]
        nlinarith [mul_pos hw hpos]
      · have hsq : radiusSq =ᶠ[𝓝 (36 / 25 + u 0)] fun y => 169 / 500 * (13 / 5 - y) := by
          filter_upwards [Ioi_mem_nhds (show 87 / 100 < 36 / 25 + u 0 by linarith)] with y hy
          exact radiusSq_of_ge (hy.le.trans (le_abs_self y))
        have h2 : HasDerivAt (fun y : ℝ => (169 / 500 : ℝ) * (13 / 5 - y)) _ (36 / 25 + u 0) :=
          ((hasDerivAt_id (36 / 25 + u 0)).const_sub (13 / 5)).const_mul (169 / 500 : ℝ)
        rw [hsq.deriv_eq, h2.deriv]
        rw [hsq.eq_of_nhds] at h0
        intro hcon
        nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  · -- the graph of the cap
    set Φ := fun z => tipPoint z 0 - 1 / 2 - capProfile (√(axisSq ((4 : ℝ) • tipPoint z))) / 4
      with hΦ
    have hΦs : ContDiff ℝ ∞ Φ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp
      contDiff_tipPoint).sub contDiff_const).sub
        ((contDiff_capProfile_sqrt_axisSq.comp (contDiff_tipPoint.const_smul 4)).div_const 4)
    have hsc : ∀ z, √(axisSq ((4 : ℝ) • tipPoint z)) = 4 * √(axisSq (tipPoint z)) := fun z => by
      rw [show axisSq ((4 : ℝ) • tipPoint z) = 4 ^ 2 * axisSq (tipPoint z) by
        simp [axisSq]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    refine ⟨Φ, hΦs.contDiffAt, ?_, ?_⟩
    · filter_upwards [(((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
        contDiff_tipPoint.continuous).tendsto u).eventually
          (eventually_lt_nhds (show tipPoint u 0 < 61 / 100 by rw [a0]; linarith))] with z hz hmem
      obtain ⟨-, ⟨hr, he⟩ | ⟨hs, -, -⟩⟩ := mem_completedTip.1 hmem
      · simp only [hΦ, hsc]
        rw [he, capHeight]; ring
      · simp at hz; linarith
    · set r := √(u 1 ^ 2 + u 2 ^ 2) with hr
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hev : (fun t : ℝ => Φ (u + t • u)) =ᶠ[𝓝 0] fun t =>
          36 / 25 + (1 + t) * u 0 - 1 / 2 - capProfile (4 * ((1 + t) * r)) / 4 := by
        filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
        simp only [hΦ, hsc, axisSq_tipPoint, (tipPoint_apply _).1]
        simp
        rw [show (u 1 + t * u 1) ^ 2 + (u 2 + t * u 2) ^ 2 = (1 + t) ^ 2 * (u 1 ^ 2 + u 2 ^ 2) by
          ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), ← hr]
        ring
      -- the profile rises along the ray
      set g := fun t : ℝ => capProfile (4 * (|1 + t| * r)) with hg
      have hgd : DifferentiableAt ℝ g 0 := by
        have e : g = fun t => capProfile (√(axisSq (!₂[0, 4 * ((1 + t) * r), 0, 0] : Space))) :=
          funext fun t => by
            simp [hg, axisSq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hr0]
        rw [e]
        refine (contDiff_capProfile_sqrt_axisSq.comp (contDiff_euclidean.2 fun i => ?_)
          ).differentiable (by simp) 0
        fin_cases i <;> simp <;> fun_prop
      have hg0 : 0 ≤ deriv g 0 := by
        have hmono : Monotone fun t : ℝ => capProfile (4 * (max 0 (1 + t) * r)) := fun a b hab =>
          capProfile_mono (by positivity) (by gcongr)
        have e : g =ᶠ[𝓝 0] fun t => capProfile (4 * (max 0 (1 + t) * r)) := by
          filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
          simp only [hg]
          rw [max_eq_right (by linarith), abs_of_pos (by linarith)]
        rw [e.deriv_eq]
        exact hmono.deriv_nonneg
      have hev' : (fun t : ℝ => Φ (u + t • u)) =ᶠ[𝓝 0] fun t =>
          36 / 25 + (1 + t) * u 0 - 1 / 2 - g t / 4 := by
        filter_upwards [hev, eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht h1
        simp only [hg]
        rw [ht, abs_of_pos (by linarith)]
      rw [hder hΦs ((((((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (u 0)).const_add
        (36 / 25)).sub_const (1 / 2)).fun_sub (hgd.hasDerivAt.div_const 4)
          |>.congr_of_eventuallyEq hev')]
      simp only [one_mul]
      intro hcon
      linarith

/-- The radial function of the completed tip in the slice, made constant off it. -/
private def tipBlend (y : Space) : ℝ :=
  Real.smoothTransition (4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / ‖y‖ ^ 2 - 1)

/-- **The completed tip is a round sphere moved radially**, inside the ball around the tip and
evenly in `x₃`. -/
theorem exists_tipFamily : ∃ Θ : ℝ → Space → Space,
    Manifold.IsSupportedFamily (ball tipCentre tipRadius) Θ ∧
    (∀ t x, ∃ c : ℝ, 0 < c ∧ Θ t x - tipCentre = c • (x - tipCentre)) ∧
    Θ 1 '' roundSphere tipCentre (1 / 2) = completedTip ∧
    ∀ t x, Θ t (!₂[x 0, x 1, x 2, -x 3]) = !₂[Θ t x 0, Θ t x 1, Θ t x 2, -Θ t x 3] := by
  let P : Space → EuclideanSpace ℝ (Fin 3) := fun y => !₂[y 0, y 1, y 2]
  have hP : ContDiff ℝ ∞ P := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [P]
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  obtain ⟨τ₃, hτs, hτh, hτT, hτn, -⟩ := Manifold.exists_radialFunction
    (T := tipPoint ⁻¹' completedTip)
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) tipRadius).of_isClosed_subset
      (isCompact_completedTip.isClosed.preimage contDiff_tipPoint.continuous) fun u hu =>
        mem_closedBall_zero_iff.2 (norm_tipPoint_sub u ▸ (dist_tipCentre_of_mem hu).2.le))
    (fun h => by
      have := (dist_tipCentre_of_mem h).1
      rw [norm_tipPoint_sub, norm_zero] at this
      linarith)
    (fun u hu => existsUnique_ray hu) (fun u hu => exists_equation hu)
  have hrange3 : ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → τ₃ u ∈ Ioo (1 / 2) tipRadius :=
    fun u hu => by
      have hm := (hτT u hu).2
      rw [← hτh u (τ₃ u / ‖u‖) (div_pos (hτT u hu).1 (norm_pos_iff.2 hu)), hτn _ hm,
        ← norm_tipPoint_sub]
      exact dist_tipCentre_of_mem hm
  set τ : Space → ℝ := fun y => tipBlend y * τ₃ (P y) + (1 - tipBlend y) * (3 / 4) with hτ
  have hblend : ∀ y : Space, y ≠ 0 → ContDiffAt ℝ ∞ tipBlend y := fun y hy => by
    have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact Real.smoothTransition.contDiff.contDiffAt.comp y
      (((contDiff_const.mul ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2))).contDiffAt.div
        (contDiff_norm_sq ℝ).contDiffAt (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))).sub
          contDiffAt_const)
  have hPh : ∀ (y : Space) (c : ℝ), P (c • y) = c • P y := fun y c => by
    ext i; fin_cases i <;> simp [P]
  have hbh : ∀ (y : Space) (c : ℝ), 0 < c → tipBlend (c • y) = tipBlend y := fun y c hc => by
    simp only [tipBlend, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc.le]
    rw [show 4 * ((c * y 0) ^ 2 + (c * y 1) ^ 2 + (c * y 2) ^ 2) =
      c ^ 2 * (4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) by ring, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  have hτsmooth : ∀ y : Space, y ≠ 0 → ContDiffAt ℝ ∞ τ y := fun y hy => by
    by_cases h : P y = 0
    · refine (contDiffAt_const (c := (3 : ℝ) / 4)).congr_of_eventuallyEq ?_
      have hlt : 4 * ‖P y‖ ^ 2 < ‖y‖ ^ 2 := by
        rw [h, norm_zero]; simpa using pow_pos (norm_pos_iff.2 hy) 2
      filter_upwards [((continuous_const.mul (hP.continuous.norm.pow 2)).continuousAt
        (x := y)).eventually_lt (continuous_norm.pow 2).continuousAt hlt,
        isOpen_ne.mem_nhds hy] with z hz hz0
      have hn : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz0) 2
      have hb : tipBlend z = 0 := by
        refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hn).2 ?_))
        simpa [P, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] using hz.le
      simp [hτ, hb]
    · exact ((hblend y hy).mul ((hτs (P y) h).comp y hP.contDiffAt)).add
        ((contDiffAt_const.sub (hblend y hy)).mul contDiffAt_const)
  have hτhom : ∀ (y : Space) (c : ℝ), 0 < c → τ (c • y) = τ y := fun y c hc => by
    simp only [hτ, hbh y c hc, hPh, hτh _ c hc]
  have hτrange : ∀ y : Space, y ≠ 0 → τ y ∈ Ioo (1 / 2) tipRadius := fun y hy => by
    by_cases h : P y = 0
    · have hb : tipBlend y = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        have h0 : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 :=
          ⟨by simpa [P] using congrArg (· (0 : Fin 3)) h,
            by simpa [P] using congrArg (· (1 : Fin 3)) h,
            by simpa [P] using congrArg (· (2 : Fin 3)) h⟩
        simp [h0.1, h0.2.1, h0.2.2]
      simp only [hτ, hb, zero_mul, sub_zero, one_mul, zero_add, tipRadius]
      norm_num
    · exact (convex_Ioo _ _) (hrange3 _ h) (by constructor <;> norm_num [tipRadius])
        (Real.smoothTransition.nonneg _)
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (add_sub_cancel _ _)
  obtain ⟨Θ, hΘ, hrad, hsphere, hsym⟩ := Manifold.exists_supportedFamily_radialGraph
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num [tipRadius]) hτsmooth hτhom hτrange
  have hslice : ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
      τ (!₂[u 0, u 1, u 2, 0] : Space) = τ₃ u := fun u hu => by
    have hP' : P (!₂[u 0, u 1, u 2, 0] : Space) = u := by
      ext i; fin_cases i <;> simp [P]
    have hb : tipBlend (!₂[u 0, u 1, u 2, 0] : Space) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have hn : ‖(!₂[u 0, u 1, u 2, 0] : Space)‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h3 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≠ 0 := by
        have := pow_pos (norm_pos_iff.2 hu) 2
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        exact this.ne'
      rw [hn]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_div_assoc, div_self h3]
      norm_num
    simp only [hτ, hb, hP']
    ring
  refine ⟨fun t x => tipCentre + Θ t (x - tipCentre), ?_, fun t x => ?_, ?_, fun t x => ?_⟩
  · obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hfix⟩ := hΘ
    refine ⟨contDiff_const.add (h1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))),
      fun x => by simp [h2], ⟨fun t x => tipCentre + Θ' t (x - tipCentre),
        contDiff_const.add (h3.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))),
        fun t x => ⟨by simp [(h4 t _).1], by simp [(h4 t _).2]⟩⟩,
      (fun y => tipCentre + y) '' C, hC.image (continuous_const.add continuous_id), ?_,
      fun t x hx => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      simpa using hCO hy
    · have hn : x - tipCentre ∉ C := fun hc => hx ⟨_, hc, by simp⟩
      simp [hfix t _ hn]
  · obtain ⟨c, hc, e⟩ := hrad t (x - tipCentre)
    exact ⟨c, hc, by rw [add_sub_cancel_left, e]⟩
  · ext x
    constructor
    · rintro ⟨y, ⟨hy, hy3⟩, rfl⟩
      set u := P (y - tipCentre) with hu
      have he : (!₂[u 0, u 1, u 2, 0] : Space) = y - tipCentre := by
        ext i; fin_cases i <;> simp [hu, P, hy3]
      have hu0 : u ≠ 0 := fun e => by
        rw [← he, e] at hy
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_four] at hy
      have hn : ‖u‖ = 1 / 2 := by
        rw [← norm_tipPoint_sub, tipPoint, add_sub_cancel_left, he, hy]
      show tipCentre + Θ 1 (y - tipCentre) ∈ completedTip
      rw [hsphere _ hy, ← he, hslice u hu0]
      have hm : tipPoint ((τ₃ u / ‖u‖) • u) ∈ completedTip := (hτT u hu0).2
      rw [hn] at hm
      convert hm using 1
      rw [tipPoint]
      congr 1
      ext i; fin_cases i <;> simp
    · intro hx
      set u := P (x - tipCentre) with hu
      have h3 : x 3 = 0 := (mem_completedTip.1 hx).1
      have he : tipPoint u = x := by
        ext i; fin_cases i <;> simp [tipPoint, hu, P, h3, tipCentre]
      have hm : τ₃ u = ‖u‖ := hτn u (show tipPoint u ∈ completedTip from he.symm ▸ hx)
      have hd := (dist_tipCentre_of_mem hx).1
      rw [← he, norm_tipPoint_sub] at hd
      have hu0 : u ≠ 0 := fun e => by rw [e, norm_zero] at hd; linarith
      set v := (1 / 2 / ‖u‖) • u with hv
      refine ⟨tipPoint v, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_tipPoint_sub, hv, norm_smul, norm_div, norm_div, norm_one, Real.norm_two,
          norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu0)]
      · simp [tipPoint, tipCentre]
      · have hn : ‖(!₂[v 0, v 1, v 2, 0] : Space)‖ = 1 / 2 := by
          have := norm_tipPoint_sub v
          rw [tipPoint, add_sub_cancel_left] at this
          rw [this, hv, norm_smul, norm_div, norm_div, norm_one, Real.norm_two, norm_norm,
            div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu0)]
        have hv0 : v ≠ 0 := smul_ne_zero (by simp [hu0]) hu0
        show tipCentre + Θ 1 (tipPoint v - tipCentre) = x
        rw [tipPoint, add_sub_cancel_left, hsphere _ hn, hslice v hv0, hv,
          hτh u _ (by positivity), hm, ← he, tipPoint]
        congr 1
        ext i; fin_cases i <;> simp <;> field_simp
  · let S : Space ≃ₗᵢ[ℝ] Space :=
      { toFun := fun y => !₂[y 0, y 1, y 2, -y 3]
        invFun := fun y => !₂[y 0, y 1, y 2, -y 3]
        map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp
        left_inv := fun a => by ext i; fin_cases i <;> simp
        right_inv := fun a => by ext i; fin_cases i <;> simp
        norm_map' := fun a => by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_four] }
    have hS : ∀ y, τ (S y) = τ y := fun y => by
      have hPS : P (S y) = P y := by
        ext i; fin_cases i <;> simp [P, S]
      have hbS : tipBlend (S y) = tipBlend y := by
        rw [tipBlend, tipBlend, S.norm_map]
        simp [S]
      simp only [hτ, hPS, hbS]
    have hc : (!₂[x 0, x 1, x 2, -x 3] : Space) - tipCentre = S (x - tipCentre) := by
      ext i; fin_cases i <;> simp [S, tipCentre]
    show tipCentre + Θ t (_ - tipCentre) = _
    rw [hc, hsym S hS t]
    ext i; fin_cases i <;> simp [S, tipCentre]

end Lasagna.FoldModel

end
