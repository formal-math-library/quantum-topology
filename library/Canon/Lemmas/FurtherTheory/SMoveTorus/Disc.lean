/-
The disc with two holes which the band of an S-move parametrises.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Square
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The sphere without two discs as the band

The Moebius map of the band carries the Riemann sphere without the open discs of radius `1 / 2`
about `2` and `4` bijectively onto the closed band, so with the reflection of one circle onto the
other it parametrises the torus.

## Main definitions and results

* `BordismPresentation.ModularFunctor.twoHoled`, `sphereTorus`: the sphere without the two discs
  and its map to the torus.
* `BordismPresentation.ModularFunctor.sphereTorus_eq_iff`, `surjOn_sphereTorus`.
-/

open Set Function Metric Filter Topology OnePoint
open scoped ComplexConjugate
open Manifold.FlatTorus

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The Riemann sphere without the two open discs. -/
def twoHoled : Set (OnePoint ℂ) :=
  ((fun z : ℂ => (z : OnePoint ℂ)) '' (ball 2 (1 / 2) ∪ ball 4 (1 / 2)))ᶜ

theorem coe_mem_twoHoled {z : ℂ} :
    (z : OnePoint ℂ) ∈ twoHoled ↔ 1 / 2 ≤ ‖z - 2‖ ∧ 1 / 2 ≤ ‖z - 4‖ := by
  simp [twoHoled, OnePoint.coe_injective.mem_set_image, dist_eq_norm]

theorem infty_mem_twoHoled : (∞ : OnePoint ℂ) ∈ twoHoled := by
  simp [twoHoled]

theorem isClosed_twoHoled : IsClosed twoHoled :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball.union isOpen_ball)).isClosed_compl

/-- The map of the band on the sphere. -/
def sphereBand (x : OnePoint ℂ) : ℂ :=
  x.elim 1 bandMap

@[simp]
theorem sphereBand_coe (z : ℂ) : sphereBand z = bandMap z :=
  rfl

/-- The inverse of the map of the band. -/
def sphereBandInv (w : ℂ) : OnePoint ℂ :=
  if w = 1 then ∞
  else ((((3 + limitOffset : ℝ) : ℂ) * w - ((3 - limitOffset : ℝ) : ℂ)) / (w - 1) : ℂ)

/-- The point of the torus over a point of the sphere. -/
def sphereTorus (x : OnePoint ℂ) : Manifold.FlatTorus 2 :=
  straightenTorus (bandPoint (sphereBand x))

/-- The squares of the distances to the limit points, compared through a circle. -/
theorem normSq_limit_sub (z : ℂ) :
    Complex.normSq (z - ((3 - limitOffset : ℝ) : ℂ)) -
        bandRadius ^ 2 * Complex.normSq (z - ((3 + limitOffset : ℝ) : ℂ)) =
      (1 - bandRadius ^ 2) * (Complex.normSq (z - 2) - 1 / 4) ∧
    Complex.normSq (z - ((3 + limitOffset : ℝ) : ℂ)) -
        bandRadius ^ 2 * Complex.normSq (z - ((3 - limitOffset : ℝ) : ℂ)) =
      (1 - bandRadius ^ 2) * (Complex.normSq (z - 4) - 1 / 4) := by
  simp only [bandRadius_eq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  constructor
  · linear_combination (-4 * limitOffset ^ 2 + 8 * limitOffset * z.re - 16 * limitOffset -
      8 * z.re + 21) * limitOffset_sq
  · linear_combination (-4 * limitOffset ^ 2 - 8 * limitOffset * z.re + 32 * limitOffset +
      8 * z.re - 27) * limitOffset_sq

theorem sub_limit_ne_zero {z : ℂ} (hz : (z : OnePoint ℂ) ∈ twoHoled) :
    z - ((3 + limitOffset : ℝ) : ℂ) ≠ 0 := fun h => by
  have h2 := (coe_mem_twoHoled.1 hz).2
  rw [sub_eq_zero.1 h, show ((3 + limitOffset : ℝ) : ℂ) - 4 = ((limitOffset - 1 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs, le_abs] at h2
  obtain ⟨h3, h4⟩ := limitOffset_mem
  rcases h2 with h2 | h2 <;> linarith

/-- The band is where the two holes are not, with the circles at its two ends. -/
theorem bandMap_band_iff {z : ℂ} (hz : z - ((3 + limitOffset : ℝ) : ℂ) ≠ 0) :
    (bandRadius ≤ ‖bandMap z‖ ↔ 1 / 2 ≤ ‖z - 2‖) ∧
    (‖bandMap z‖ ≤ bandRadius⁻¹ ↔ 1 / 2 ≤ ‖z - 4‖) ∧
    (‖bandMap z‖ = bandRadius ↔ ‖z - 2‖ = 1 / 2) ∧
    (‖bandMap z‖ = bandRadius⁻¹ ↔ ‖z - 4‖ = 1 / 2) := by
  obtain ⟨h1, h2⟩ := normSq_limit_sub z
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1 h2
  have hk := bandRadius_pos
  have hk1 : 0 < 1 - bandRadius ^ 2 := by nlinarith [bandRadius_lt_one]
  have hq : 0 < ‖z - ((3 + limitOffset : ℝ) : ℂ)‖ := norm_pos_iff.2 hz
  have hp := norm_nonneg (z - ((3 - limitOffset : ℝ) : ℂ))
  have ha := norm_nonneg (z - 2)
  have hb := norm_nonneg (z - 4)
  rw [bandMap, norm_div, le_div_iff₀ hq, div_le_iff₀ hq, div_eq_iff hq.ne', div_eq_iff hq.ne',
    inv_mul_eq_div, le_div_iff₀ hk, eq_div_iff hk.ne',
    ← sq_le_sq₀ (mul_nonneg hk.le hq.le) hp, ← sq_le_sq₀ (mul_nonneg hp hk.le) hq.le,
    ← sq_eq_sq₀ hp (mul_nonneg hk.le hq.le), ← sq_eq_sq₀ (mul_nonneg hp hk.le) hq.le,
    ← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ha, ← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hb,
    ← sq_eq_sq₀ ha (by norm_num : (0 : ℝ) ≤ 1 / 2), ← sq_eq_sq₀ hb (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> nlinarith

theorem mapsTo_sphereBand : MapsTo sphereBand twoHoled closedBand := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    simp only [sphereBand, OnePoint.elim_infty]
    exact ⟨by simpa using bandRadius_lt_one.le,
      by simpa using one_le_inv_iff₀.2 ⟨bandRadius_pos, bandRadius_lt_one.le⟩⟩
  | coe z =>
    obtain ⟨h1, h2, -⟩ := bandMap_band_iff (sub_limit_ne_zero hx)
    exact ⟨h1.2 (coe_mem_twoHoled.1 hx).1, h2.2 (coe_mem_twoHoled.1 hx).2⟩

theorem sphereBandInv_sphereBand {x : OnePoint ℂ} (hx : x ∈ twoHoled) :
    sphereBandInv (sphereBand x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [sphereBand, sphereBandInv]
  | coe z =>
    have hz := sub_limit_ne_zero hx
    have hqp : ((3 + limitOffset : ℝ) : ℂ) - ((3 - limitOffset : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      linarith [limitOffset_mem.1]
    have h1 : bandMap z - 1 = (((3 + limitOffset : ℝ) : ℂ) - ((3 - limitOffset : ℝ) : ℂ)) /
        (z - ((3 + limitOffset : ℝ) : ℂ)) := by
      rw [bandMap, div_sub_one hz]
      ring
    rw [sphereBand_coe, sphereBandInv,
      if_neg (fun h => by rw [h, sub_self, eq_comm, div_eq_zero_iff] at h1; tauto), h1, bandMap]
    congr 1
    field_simp
    ring

theorem sphereBand_sphereBandInv {w : ℂ} (hw : w ∈ closedBand) :
    sphereBandInv w ∈ twoHoled ∧ sphereBand (sphereBandInv w) = w := by
  by_cases h : w = 1
  · subst h
    simp [sphereBandInv, infty_mem_twoHoled, sphereBand]
  · set z : ℂ :=
      (((3 + limitOffset : ℝ) : ℂ) * w - ((3 - limitOffset : ℝ) : ℂ)) / (w - 1) with hz
    have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 h
    have hqp : ((3 + limitOffset : ℝ) : ℂ) - ((3 - limitOffset : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      linarith [limitOffset_mem.1]
    have hzq : z - ((3 + limitOffset : ℝ) : ℂ) =
        (((3 + limitOffset : ℝ) : ℂ) - ((3 - limitOffset : ℝ) : ℂ)) / (w - 1) := by
      rw [hz, div_sub' hw1]
      ring
    have hne : z - ((3 + limitOffset : ℝ) : ℂ) ≠ 0 := hzq ▸ div_ne_zero hqp hw1
    have hb : bandMap z = w := by
      rw [bandMap, hzq, hz, div_sub' hw1, div_div_div_cancel_right₀ hw1, div_eq_iff hqp]
      ring
    rw [sphereBandInv, if_neg h, ← hz, sphereBand_coe, coe_mem_twoHoled]
    obtain ⟨h1, h2, -⟩ := bandMap_band_iff hne
    exact ⟨⟨h1.1 (hb.symm ▸ hw.1), h2.1 (hb.symm ▸ hw.2)⟩, hb⟩

theorem straightenTorus_injective : Injective straightenTorus := fun q q' h => by
  rw [← straightenHomeo_apply, ← straightenHomeo_apply] at h
  exact straightenHomeo.injective h

/-- The torus is covered. -/
theorem surjOn_sphereTorus : SurjOn sphereTorus twoHoled univ := by
  intro q _
  obtain ⟨p, rfl⟩ := straightenHomeo.surjective q
  obtain ⟨w, hw, rfl⟩ := surjOn_bandPoint (mem_univ p)
  obtain ⟨h1, h2⟩ := sphereBand_sphereBandInv hw
  exact ⟨_, h1, by rw [sphereTorus, h2, straightenHomeo_apply]⟩

/-- The point `y` is the reflection of the point `x` of the circle about `2`. -/
def IsReflected (x y : OnePoint ℂ) : Prop :=
  ∃ z : ℂ, ‖z - 2‖ = 1 / 2 ∧ x = z ∧ y = ((6 - conj z : ℂ) : OnePoint ℂ)

theorem norm_reflect_sub {z : ℂ} : ‖(6 - conj z) - 4‖ = ‖z - 2‖ := by
  rw [← Complex.norm_conj (z - 2), ← norm_neg]
  congr 1
  simp only [map_sub, map_ofNat]
  ring

theorem mem_twoHoled_of_isReflected {x y : OnePoint ℂ} (h : IsReflected x y) :
    x ∈ twoHoled ∧ y ∈ twoHoled := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  have hre := abs_le.1 ((Complex.abs_re_le_norm (z - 2)).trans_eq hz)
  simp only [Complex.sub_re, Complex.re_ofNat] at hre
  refine ⟨coe_mem_twoHoled.2 ⟨hz.ge, ?_⟩,
    coe_mem_twoHoled.2 ⟨?_, (norm_reflect_sub.trans hz).ge⟩⟩
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    exact le_abs.2 (Or.inr (by simp; linarith))
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    exact le_abs.2 (Or.inl (by simp; linarith))

/-- Exactly the reflected points of the circles have one image on the torus. -/
theorem sphereTorus_eq_iff {x y : OnePoint ℂ} (hx : x ∈ twoHoled) (hy : y ∈ twoHoled) :
    sphereTorus x = sphereTorus y ↔ x = y ∨ IsReflected x y ∨ IsReflected y x := by
  constructor
  · intro h
    rcases (bandPoint_eq_iff (mapsTo_sphereBand hx) (mapsTo_sphereBand hy)).1
      (straightenTorus_injective h) with h | ⟨hb, hinv⟩
    · exact Or.inl (by rw [← sphereBandInv_sphereBand hx, h, sphereBandInv_sphereBand hy])
    have key : ∀ {x y : OnePoint ℂ}, x ∈ twoHoled → y ∈ twoHoled →
        ‖sphereBand x‖ = bandRadius → sphereBand y = (conj (sphereBand x))⁻¹ →
          IsReflected x y := by
      intro x y hx hy hn he
      induction x using OnePoint.rec with
      | infty =>
        simp only [sphereBand, OnePoint.elim_infty, norm_one] at hn
        exact absurd hn.symm bandRadius_lt_one.ne
      | coe z =>
        have hz := (bandMap_band_iff (sub_limit_ne_zero hx)).2.2.1.1 hn
        refine ⟨z, hz, rfl, ?_⟩
        rw [← sphereBandInv_sphereBand hy, he, sphereBand_coe, ← bandMap_reflect,
          ← sphereBand_coe,
          sphereBandInv_sphereBand (mem_twoHoled_of_isReflected ⟨z, hz, rfl, rfl⟩).2]
    rcases hb with hb | hb
    · exact Or.inr (Or.inl (key hx hy hb hinv))
    · refine Or.inr (Or.inr (key hy hx hb ?_))
      rw [hinv, map_inv₀, Complex.conj_conj, inv_inv]
  · have key : ∀ {x y : OnePoint ℂ}, IsReflected x y → sphereTorus x = sphereTorus y := by
      intro x y h
      obtain ⟨hx, hy⟩ := mem_twoHoled_of_isReflected h
      obtain ⟨z, hz, rfl, rfl⟩ := h
      refine congrArg straightenTorus ((bandPoint_eq_iff (mapsTo_sphereBand hx)
        (mapsTo_sphereBand hy)).2 (Or.inr ⟨Or.inl (norm_bandMap_eq hz), bandMap_reflect z⟩))
    rintro (rfl | h | h)
    exacts [rfl, key h, (key h).symm]

theorem continuousOn_sphereTorus : ContinuousOn sphereTorus twoHoled := by
  have hs : Continuous straightenTorus :=
    straightenHomeo.continuous.congr straightenHomeo_apply
  refine hs.comp_continuousOn (continuousOn_bandPoint.comp ?_ mapsTo_sphereBand)
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => z - ((3 + limitOffset : ℝ) : ℂ)) (cocompact ℂ) (cocompact ℂ) :=
      (Homeomorph.subRight ((3 + limitOffset : ℝ) : ℂ)).isClosedEmbedding.tendsto_cocompact
    have h2 : Tendsto (fun z : ℂ => 1 + (((3 + limitOffset : ℝ) : ℂ) -
        ((3 - limitOffset : ℝ) : ℂ)) * (z - ((3 + limitOffset : ℝ) : ℂ))⁻¹) (cocompact ℂ)
        (𝓝 1) := by
      rw [← Metric.cobounded_eq_cocompact] at h1 ⊢
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_inv₀_cobounded.comp h1))
    refine h2.congr' ?_
    filter_upwards [mem_cocompact'.2 ⟨{((3 + limitOffset : ℝ) : ℂ)}, isCompact_singleton,
      (compl_compl _).subset⟩] with z hz
    have hz' : z - ((3 + limitOffset : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 hz
    simp only [comp_apply, sphereBand_coe, bandMap]
    field_simp
    ring
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_limit_ne_zero hx)

/-- The disc of the first hole becomes round. -/
theorem sphereTorus_half {w : ℂ} (hw : ‖w‖ ≤ 1) :
    sphereTorus ((w / 2 : ℂ) : OnePoint ℂ) = torusPoint (-(1 / 10 : ℝ) • w) := by
  have e : bandPoint (bandMap (w / 2)) = torusPoint (holeCoord w) := rfl
  have hm : holeCoord w ∈ centredSquare := by
    obtain ⟨h1, h2, h3⟩ := holeCoord_mem hw
    rw [abs_lt] at h2
    refine ⟨⟨h3.le, by nlinarith [bandWidth_pos]⟩, ?_, ?_⟩ <;>
      nlinarith [Real.pi_gt_three]
  rw [sphereTorus, sphereBand_coe, e, straightenTorus, centredLift_torusPoint hm]
  congr 1
  rw [exists_holeMotion.choose_spec.2.1.self_of_nhdsSet _
    (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw)) |> fun h =>
      (show holeMotion 1 (holeCoord w) = _ from h), holeParam_holeCoord hw]

/-- The circle about `2` covers the line `x = 1/2`. -/
theorem image_circle :
    sphereTorus '' ((fun z : ℂ => (z : OnePoint ℂ)) '' sphere 2 (1 / 2)) =
      range fun y : ℝ => proj (pt (1 / 2) y) := by
  have fix : ∀ y : ℝ, straightenTorus (proj (pt (1 / 2) y)) = proj (pt (1 / 2) y) := fun y => by
    refine straightenTorus_of_notMem fun h => ?_
    obtain ⟨⟨m, hm⟩, -⟩ := torusPoint_eq_iff.1
      ((torusPoint_centredLift (proj (pt (1 / 2) y))).trans
        (show proj (pt (1 / 2) y) = torusPoint ⟨1 / 2, y⟩ from rfl))
    have hl := abs_lt.1 h.1
    have : -1 < m ∧ m < 1 → False := fun k => by
      obtain rfl : m = 0 := by omega
      simp at hm
      linarith
    have h0 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by simp at hm; linarith, by simp at hm; linarith⟩
    have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    omega
  ext q
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_sphere, dist_eq_norm] at hz
    have hx := (mem_twoHoled_of_isReflected ⟨z, hz, rfl, rfl⟩).1
    obtain ⟨y, hy⟩ := (bandPoint_mem_seam_iff (mapsTo_sphereBand hx)).2
      (Or.inl (norm_bandMap_eq hz))
    exact ⟨y, by rw [sphereTorus, hy, fix]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx, he⟩ := surjOn_sphereTorus (mem_univ (proj (pt (1 / 2) y)))
    have hb : bandPoint (sphereBand x) = proj (pt (1 / 2) y) :=
      straightenTorus_injective (he.trans (fix y).symm)
    have key : ∀ z : ℂ, (z : OnePoint ℂ) ∈ twoHoled → ‖z - 2‖ = 1 / 2 ∨ ‖z - 4‖ = 1 / 2 →
        ∃ z' : ℂ, ‖z' - 2‖ = 1 / 2 ∧ sphereTorus z' = sphereTorus z := by
      rintro z hz (h | h)
      · exact ⟨z, h, rfl⟩
      · have h' : ‖(6 - conj z) - 2‖ = 1 / 2 := by
          rw [← h, ← Complex.norm_conj (z - 4), ← norm_neg]
          congr 1
          simp only [map_sub, map_ofNat]
          ring
        refine ⟨6 - conj z, h', ?_⟩
        refine (sphereTorus_eq_iff (mem_twoHoled_of_isReflected ⟨_, h', rfl, rfl⟩).1 hz).2
          (Or.inr (Or.inl ⟨_, h', rfl, ?_⟩))
        simp [map_sub, map_ofNat]
    induction x using OnePoint.rec with
    | infty =>
      rcases (bandPoint_mem_seam_iff (mapsTo_sphereBand hx)).1 ⟨y, hb⟩ with h | h <;>
        simp only [sphereBand, OnePoint.elim_infty, norm_one] at h
      · exact absurd h.symm bandRadius_lt_one.ne
      · exact absurd (inv_eq_one.1 h.symm) bandRadius_lt_one.ne
    | coe z =>
      obtain ⟨-, -, h1, h2⟩ := bandMap_band_iff (sub_limit_ne_zero hx)
      obtain ⟨z', hz', e⟩ := key z hx
        (((bandPoint_mem_seam_iff (mapsTo_sphereBand hx)).1 ⟨y, hb⟩).imp h1.1 h2.1)
      exact ⟨z', mem_image_of_mem _ (by rwa [mem_sphere, dist_eq_norm]), e.trans he⟩

/-- The segment between the circles covers the line `y = 1/2`. -/
theorem image_segment :
    sphereTorus '' ((fun z : ℂ => (z : OnePoint ℂ)) '' segment ℝ (5 / 2 : ℂ) (7 / 2)) =
      range fun x : ℝ => proj (pt x (1 / 2)) := by
  have hseg : segment ℝ (5 / 2 : ℂ) (7 / 2) = Complex.ofRealCLM '' Icc (5 / 2 : ℝ) (7 / 2) := by
    rw [← segment_eq_Icc (by norm_num : (5 / 2 : ℝ) ≤ 7 / 2)]
    refine Eq.trans ?_ (_root_.image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap _ _).symm
    simp
  have fix : ∀ x : ℝ, straightenTorus (proj (pt x (1 / 2))) = proj (pt x (1 / 2)) := fun x => by
    refine straightenTorus_of_notMem fun h => ?_
    obtain ⟨-, n, hn⟩ := torusPoint_eq_iff.1
      ((torusPoint_centredLift (proj (pt x (1 / 2)))).trans
        (show proj (pt x (1 / 2)) = torusPoint ⟨x, 1 / 2⟩ from rfl))
    have hl := abs_lt.1 h.2
    have h0 : (0 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by simp at hn; linarith, by simp at hn; linarith⟩
    have : 0 < n ∧ n < 1 := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    omega
  rw [hseg]
  ext q
  constructor
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := mem_band_of_mem_segment ht.1 ht.2
    obtain ⟨s, hs, he⟩ := bandMap_ofReal_neg h1 h2
    obtain ⟨x, hx⟩ := (bandPoint_mem_segment_iff (s : ℂ)).2 ⟨hs, by simp⟩
    exact ⟨x, by rw [sphereTorus, Complex.ofRealCLM_apply, sphereBand_coe, he, hx, fix]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨v, hv, he⟩ := surjOn_sphereTorus (mem_univ (proj (pt x (1 / 2))))
    obtain ⟨hre, him⟩ := (bandPoint_mem_segment_iff _).1
      ⟨x, straightenTorus_injective (he.trans (fix x).symm)⟩
    set t := (sphereBand v).re with ht
    have hw : sphereBand v = (t : ℂ) := Complex.ext rfl (by simpa using him)
    set p : ℝ := 3 - limitOffset with hp
    set r : ℝ := ((3 + limitOffset) * t - p) / (t - 1) with hr
    have hv' : v = ((r : ℂ) : OnePoint ℂ) := by
      rw [← sphereBandInv_sphereBand hv, hw, sphereBandInv,
        if_neg (by rw [← Complex.ofReal_one, Complex.ofReal_inj]; linarith), hr, hp]
      push_cast
      rfl
    have hl := limitOffset_mem
    have hr1 : p ≤ r := by rw [hr, le_div_iff_of_neg (by linarith)]; nlinarith
    have hr2 : r ≤ 3 + limitOffset := by rw [hr, div_le_iff_of_neg (by linarith)]; nlinarith
    rw [hv'] at hv he
    obtain ⟨ha, hb⟩ := coe_mem_twoHoled.1 hv
    rw [show (r : ℂ) - 2 = ((r - 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, le_abs] at ha
    rw [show (r : ℂ) - 4 = ((r - 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, le_abs] at hb
    refine ⟨_, mem_image_of_mem _ ⟨r, ⟨?_, ?_⟩, rfl⟩, he⟩
    · rcases ha with h | h <;> linarith [hp]
    · rcases hb with h | h <;> linarith [hp]

end BordismPresentation.ModularFunctor

end
