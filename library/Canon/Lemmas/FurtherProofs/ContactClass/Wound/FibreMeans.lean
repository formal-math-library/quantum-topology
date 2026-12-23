/-
The point measures of the fibre function of a wound longitude.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.QuarterMeans
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxOctagon
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreFunction

/-!
# The point measures of the fibre function

At the crossing of the shifted longitude with the lower circle of angle `1` after `k` turns the
fibre function has the mean `1 - k`.  Near the points of the other cores in the lower half of the
circle it is one.  So its point measures at the two generators over the least one with `k` full
turns add to the genus less `k`.  For one bump it has a mean of at least one at every crossing.

## Main results

* `FurtherProofs.ContactClass.IsFibreFunction.sum_pointMeasureAt`: the generators over the least
  one.
* `FurtherProofs.ContactClass.IsFibreFunction.one_le_pointMeasureAt`: all generators for one bump.
* `FurtherProofs.ContactClass.IsFibreFunction.apply_bumpPoint`, `apply_tip`: the values at the
  basepoints.
* `FurtherProofs.ContactClass.IsFibreFunction.not_hasJump`: it jumps across the longitude.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S]

/-- A lower bound near a crossing is one for the mean. -/
theorem le_pointMeasureAt {n : ℕ} {a b : Fin n → Set S} {f : S → ℤ} {p : S}
    (hf : ∀ x ∈ offCurves a b, ∀ y ∈ connectedComponentIn (offCurves a b) x, f y = f x)
    (hp : IsCrossing a b p) {c : ℤ} (h : ∀ᶠ y in 𝓝 p, y ∈ offCurves a b → c ≤ f y) :
    c ≤ pointMeasureAt a b f p := by
  rw [pointMeasureAt, dif_pos hp]
  have hj : ∀ j, (c : ℚ) ≤ f (quadrantPoint (crossingChart hp) j) := fun j => by
    obtain ⟨y, ⟨hy, hyo⟩, he⟩ := exists_apply_eq_quadrantPoint hf (Classical.choose_spec hp) h j
    exact_mod_cast he ▸ hy hyo
  have e : ∀ q : ZMod 4 → ℚ, ∑ j, q j = q 0 + q 1 + q 2 + q 3 := Fin.sum_univ_four
  rw [e]
  linarith [hj 0, hj 1, hj 2, hj 3]

variable [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {δ : ℝ}
  {g : ℝ → ℝ} {b : S → ℝ} {f : S → ℤ}

/-- The shifted longitude in the band. -/
theorem band_mem_range_wound_iff (hg : IsShift δ g) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.band F.μ p ∈ range (F.wound g F.μ) ↔ ∃ k : ℤ, p.1 = F.s₀ + g p.2 + k * (2 * π) := by
  refine ⟨fun h => (F.band_mem_wound_iff hg hp).1 (mem_iUnion.2 ⟨_, h⟩), fun ⟨k, hk⟩ =>
    ⟨Circle.exp p.2, ?_⟩⟩
  rw [F.wound_self_exp g hp, ← (F.isBand F.μ).periodic_int k, ← hk]

/-- The shifted longitude misses the other bands. -/
theorem band_notMem_range_wound (hg : IsShift δ g) {j : Fin d} (hj : j ≠ F.μ) {p : ℝ × ℝ}
    (hp : |p.2| < 1) : F.band j p ∉ range (F.wound g F.μ) := by
  rintro ⟨u, hu⟩
  rcases F.wound_cases hg F.μ u with ⟨h, -⟩ | ⟨-, t, ht, -, hs⟩ | ⟨-, -, hs⟩
  · exact h rfl
  · exact hj (F.band_disjoint j F.μ p _ hp ht (hu.symm.trans hs))
  · exact F.long_notMem_band j p u hj hp (hs.symm.trans hu)

/-- Off the middle of the band the bump makes no shift. -/
theorem bumpShift_eq_zero (n : ℕ) {t : ℝ} (ht : 7 / 8 ≤ |t|) : bumpShift n t = 0 := by
  rcases le_abs'.1 ht with h | h
  · rw [bumpShift, bumpTurns_of_nonpos n (h.trans (by norm_num))]
    simp
  · rw [bumpShift, bumpTurns_of_seven_eighths_le n h]
    simp

/-- Off the middle of the band the fibre function is positive. -/
theorem IsFibreFunction.one_le_of_notMem (h : IsFibreFunction F i₀ A g b f)
    (hA : IsFrameAngle F i₀ A) (hg0 : ∀ t, δ ≤ |t| → g t = 0) {p : S}
    (hp : p ∉ F.band F.μ '' (univ ×ˢ Icc (-δ) δ)) : 1 ≤ f p := by
  by_cases hb : ∀ q : ℝ × ℝ, |q.2| < 1 → F.band F.μ q ≠ p
  · rw [h.of_notMem p hb]
    split_ifs <;> norm_num
  · push Not at hb
    obtain ⟨⟨s, t⟩, ht, rfl⟩ := hb
    have hδ : δ ≤ |t| := le_of_not_ge fun h' => hp ⟨(s, t), ⟨mem_univ _, abs_le.1 h'⟩, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos s (F.s₀ - 2 * π)
    obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos s 0
    simp only [zsmul_eq_mul, sub_add_cancel, zero_add] at hk hm
    rw [h.apply_band s t k m ht (by rwa [hg0 t hδ, sub_zero]) hm]
    have h1 : (-2 : ℝ) < m - k := by nlinarith [hk.1, hm.2, hA.s₀_mem.1, Real.pi_pos]
    have h1' : -2 < m - k := by exact_mod_cast h1
    omega

/-- **The values at the basepoints** on the radius of the longitude. -/
theorem IsFibreFunction.apply_bumpPoint {n j : ℕ} (h : IsFibreFunction F i₀ A (bumpShift n) b f)
    (hA : IsFrameAngle F i₀ A) (hj : j < n) : f (F.bumpPoint n j) = 1 - j := by
  obtain ⟨ht, hv⟩ := WindingFrame.bumpPoint_height hj
  have hπ := Real.pi_pos
  rw [WindingFrame.bumpPoint, h.apply_band _ _ (j + 1) 0 (abs_lt.2
      ⟨lt_of_le_of_lt (by norm_num) ht.1,
    by linarith [ht.2]⟩) (by
      rw [bumpShift, hv]
      constructor <;> push_cast <;> linarith) (by simpa using ⟨hA.s₀_mem.1.le, hA.s₀_mem.2⟩)]
  ring

/-- **The value at the tip** of the bump. -/
theorem IsFibreFunction.apply_tip {n : ℕ} (h : IsFibreFunction F i₀ A (bumpShift n) b f)
    (hA : IsFrameAngle F i₀ A) {x : ℝ} (hx : x ∈ Ioo (F.s₀ - 2 * π) 0) :
    f (F.band F.μ (x, 1 / 2)) = 1 - n := by
  have hs := hA.s₀_mem
  rw [h.apply_band _ _ n (-1) (by norm_num [abs_lt]) (by
      rw [bumpShift, bumpTurns_half]
      constructor <;> push_cast <;> linarith [hx.1, hx.2, hs.1])
    (by constructor <;> push_cast <;> linarith [hx.1, hx.2, hs.1])]
  ring

variable [RiemannSurface S]

/-- **The mean at the crossing with the lower circle** after `k` turns. -/
theorem IsFibreFunction.pointMeasureAt_band (h : IsFibreFunction F i₀ A g b f)
    (hA : IsFrameAngle F i₀ A) (hg : F.IsWoundProfile δ g) {t : ℝ} (ht : |t| < 1) {k : ℤ}
    (hk : F.s₀ + g t = -(k * (2 * π))) :
    pointMeasureAt (range ∘ F.lower) (range ∘ F.wound g) f (F.band F.μ (0, t)) = 1 - k := by
  classical
  have hG := F.isBand F.μ
  have hπ := Real.pi_pos
  have hla := F.isCurveFamily_lower
  have hwg := F.isCurveFamily_wound hg.isShift
  have hgc : Continuous g := hg.isShift.contDiff.continuous
  set p := F.band F.μ (0, t) with hp
  -- the window
  set W : Set (ℝ × ℝ) := {x | |x.1| < π} ∩ ({x | |x.2| < 1} ∩ {x | |g x.2 - g t| < π}) with hW
  have hWo : IsOpen W := (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hopen : ∀ U, IsOpen U → U ⊆ W → IsOpen (F.band F.μ '' U) := fun U hU hUW =>
    isOpen_image_band hG hU fun q hq => (hUW hq).2.1
  have hinj : InjOn (F.band F.μ) W := fun x hx y hy e => by
    obtain ⟨h2, m, hm⟩ := hG.injective x y hx.2.1 hy.2.1 e
    have h3 := abs_lt.1 (show |x.1| < π from hx.1)
    have h4 := abs_lt.1 (show |y.1| < π from hy.1)
    have h5 : (m : ℝ) < 1 := by nlinarith
    have h6 : (-1 : ℝ) < m := by nlinarith
    have h5' : m < 1 := by exact_mod_cast h5
    have h6' : -1 < m := by exact_mod_cast h6
    obtain rfl : m = 0 := by omega
    exact Prod.ext (by simpa [sub_eq_zero] using hm) h2
  -- the shear
  set E : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 + g x.2, x.2) with hE
  set E' : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 - g x.2, x.2) with hE'
  have hEc : Continuous E := by fun_prop
  have hEc' : Continuous E' := by fun_prop
  have hEE' : ∀ x, E (E' x) = x := fun x => by simp [hE, hE']
  have hE'E : ∀ x, E' (E x) = x := fun x => by simp [hE, hE']
  have himE : ∀ U : Set (ℝ × ℝ), E '' U = E' ⁻¹' U := fun U =>
    congrFun (image_eq_preimage_of_inverse hE'E hEE') U
  -- the two sides
  have h1 := isSideIndicator_halfPlane (C := range (F.lower i₀)) (α := -1) (β := 0) (a := 0)
    (e := (-1, 0)) hWo hinj hopen (fun x _ => hG.contMDiff.continuous.continuousAt) (by simp)
    fun x hx => by
      have hx1 := abs_lt.1 (show |x.1| < π from hx.1)
      have key := hA.eq_one_iff_band x.1 x.2 hx.2.1
      rw [Circle.exp_two_pi, hA.eq_one_iff] at key
      rw [key, Circle.exp_eq_one]
      constructor
      · rintro ⟨m, hm⟩
        have h5 : (m : ℝ) < 1 := by nlinarith
        have h6 : (-1 : ℝ) < m := by nlinarith
        have h5' : m < 1 := by exact_mod_cast h5
        have h6' : -1 < m := by exact_mod_cast h6
        obtain rfl : m = 0 := by omega
        simp [hm]
      · intro h
        exact ⟨0, by push_cast; linarith⟩
  have h2 := isSideIndicator_halfPlane (P := F.band F.μ ∘ E) (A := E ⁻¹' W)
    (C := range (F.wound g F.μ)) (α := 1) (β := 0)
    (a := F.s₀ + k * (2 * π)) (e := (1, 0)) (hWo.preimage hEc)
    (hinj.comp (fun x _ y _ e => by rw [← hE'E x, e, hE'E]) fun x hx => hx)
    (fun U hU hUW => by
      rw [image_comp, himE]
      exact hopen _ (hU.preimage hEc') fun x hx => hEE' x ▸ hUW hx)
    (fun x _ => (hG.contMDiff.continuous.comp hEc).continuousAt) (by simp)
    fun x hx => by
      have hx1 := abs_lt.1 (show |x.1 + g x.2| < π from hx.1)
      have hx2 := abs_lt.1 (show |g x.2 - g t| < π from hx.2.2)
      rw [comp_apply, band_mem_range_wound_iff hg.isShift hx.2.1]
      simp only [hE]
      constructor
      · rintro ⟨m, hm⟩
        have h5 : (m : ℝ) - k < 1 := by nlinarith
        have h6 : (-1 : ℝ) < m - k := by nlinarith
        have h5' : m - k < 1 := by exact_mod_cast h5
        have h6' : -1 < m - k := by exact_mod_cast h6
        obtain rfl : m = k := by omega
        linarith
      · intro h
        exact ⟨k, by linarith⟩
  have hT : (F.band F.μ ∘ E) '' (E ⁻¹' W) = F.band F.μ '' W := by
    rw [image_comp, image_preimage_eq _ fun x => ⟨E' x, hEE' x⟩]
  rw [hT] at h2
  have h0W : ((0 : ℝ), t) ∈ W := ⟨by simpa using hπ, ht, by simpa using hπ⟩
  have hpa : p ∈ range (F.lower i₀) := (hA.eq_one_iff p).1
    (((hA.eq_one_iff_band 0 t ht).2 (by simp)).trans Circle.exp_two_pi)
  have hpb : p ∈ range (F.wound g F.μ) :=
    (band_mem_range_wound_iff hg.isShift ht).2 ⟨k, by simp only; linarith⟩
  have hsum : HS.IsSideSum F.lower (F.wound g) f i₀ F.μ p (-k) 1 1 := by
    refine ⟨_, _, _, hopen W hWo subset_rfl, ⟨_, h0W, rfl⟩, hpa, hpb, h1, h2, ?_⟩
    rintro _ ⟨⟨s, r⟩, hx, rfl⟩ hna hnb
    have hx1 := abs_lt.1 (show |s| < π from hx.1)
    have hx2 := abs_lt.1 (show |g r - g t| < π from hx.2.2)
    have hr : |r| < 1 := hx.2.1
    have hs0 : s ≠ 0 := fun e => hna (mem_iUnion.2 ⟨i₀, (hA.eq_one_iff _).1
      (((hA.eq_one_iff_band s r hr).2 (by simp [e])).trans Circle.exp_two_pi)⟩)
    have hs1 : s - g r ≠ F.s₀ + k * (2 * π) := fun e => hnb (mem_iUnion.2 ⟨F.μ,
      (band_mem_range_wound_iff hg.isShift hr).2 ⟨k, by simp only; linarith⟩⟩)
    have e1 : (F.band F.μ '' {x ∈ W | -1 * x.1 + 0 * x.2 < 0}).indicator (1 : S → ℤ)
        (F.band F.μ (s, r)) = if 0 < s then 1 else 0 := by
      rw [indicator_apply]
      refine if_congr ⟨?_, fun h => ⟨_, ⟨hx, by simpa using h⟩, rfl⟩⟩ rfl rfl
      rintro ⟨y, ⟨hy, hy'⟩, e⟩
      rw [hinj hy hx e] at hy'
      simpa using hy'
    have e2 : ((F.band F.μ ∘ E) '' {x ∈ E ⁻¹' W | 1 * x.1 + 0 * x.2 < F.s₀ + k * (2 * π)}).indicator
        (1 : S → ℤ) (F.band F.μ (s, r)) = if s - g r < F.s₀ + k * (2 * π) then 1 else 0 := by
      rw [indicator_apply]
      refine if_congr ⟨?_, fun h => ⟨E' (s, r), ⟨?_, by simpa [hE'] using h⟩, ?_⟩⟩ rfl rfl
      · rintro ⟨y, ⟨hy, hy'⟩, e⟩
        have e3 := hinj hy hx e
        rw [← hE'E y, e3] at hy'
        simpa [hE'] using hy'
      · rwa [mem_preimage, hEE']
      · rw [comp_apply, hEE']
    rw [e1, e2]
    have hπ' := Real.pi_pos
    rcases lt_or_gt_of_ne hs0 with h3 | h3 <;> rcases lt_or_gt_of_ne hs1 with h4 | h4
    · rw [if_neg h3.not_gt, if_pos h4, h.apply_band s r k (-1) hr ⟨by linarith, sub_lt_iff_lt_add.2
        h4⟩
        ⟨by push_cast; linarith, by push_cast; linarith⟩]
      ring
    · rw [if_neg h3.not_gt, if_neg h4.not_gt, h.apply_band s r (k + 1) (-1) hr
        ⟨by push_cast; linarith, by push_cast; linarith⟩
        ⟨by push_cast; linarith, by push_cast; linarith⟩]
      ring
    · rw [if_pos h3, if_pos h4, h.apply_band s r k 0 hr ⟨by linarith, sub_lt_iff_lt_add.2 h4⟩
        ⟨by push_cast; linarith, by push_cast; linarith⟩]
      ring
    · rw [if_pos h3, if_neg h4.not_gt, h.apply_band s r (k + 1) 0 hr
        ⟨by push_cast; linarith, by push_cast; linarith⟩
        ⟨by push_cast; linarith, by push_cast; linarith⟩]
      ring
  have hcr : IsCrossing (range ∘ F.lower) (range ∘ F.wound g) p :=
    MOV.exists_isCrossingChart_of_crosses hla hwg hg.crosses_lower
      ⟨mem_iUnion.2 ⟨_, hpa⟩, mem_iUnion.2 ⟨_, hpb⟩⟩
  rw [hsum.pointMeasureAt_eq hla hwg (fun z hz w hw => ?_) hcr]
  · push_cast
    ring
  · have := DomainBoundary.eq_on_regions_of_isPeriodicDomain (h.isPeriodicDomain hA z) z hz w hw
    simpa [sub_eq_zero] using this

/-- **The mean at the crossings of the translates** over points of the cores in the lower half of
the circle. -/
theorem IsFibreFunction.pointMeasureAt_wound (h : IsFibreFunction F i₀ A g b f)
    (hA : IsFrameAngle F i₀ A) (hg : F.IsWoundProfile δ g) (hs₀ : F.s₀ ≤ π) {j i : Fin d}
    (hj : j ≠ F.μ) {u : Circle} (hu : F.core j u ∈ range (F.lower i))
    (him : (A (F.core j u) : ℂ).im < 0) :
    pointMeasureAt (range ∘ F.lower) (range ∘ F.wound g) f (F.wound g j u) = 1 := by
  have hla := F.isCurveFamily_lower
  have hwg := F.isCurveFamily_wound hg.isShift
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have hii : i ≠ i₀ := fun e => by
    rw [(hA.eq_one_iff _).2 (e ▸ hu)] at him
    simp at him
  have hL : s ∈ F.level j i := by
    rw [F.core_exp] at hu
    exact ((F.isRadial j).mem_iff i (s, 0) (by simp)).1 hu
  have hoff : ∀ t : ℝ, |t| < 1 → F.band j (s, t) ∈ (range (F.lower i₀) ∪ range (F.wound g F.μ))ᶜ :=
    fun t ht h' => h'.elim (disjoint_left.1 (hla.disjoint hii)
      (((F.isRadial j).mem_iff i (s, t) ht).2 hL)) (band_notMem_range_wound hg.isShift hj ht)
  have hcont : ContinuousOn f (range (F.lower i₀) ∪ range (F.wound g F.μ))ᶜ := by
    simpa using (h.isSplit hA 0).continuousOn
  -- the value at the core
  have h0 : f (F.band j (s, 0)) = 1 := by
    rw [h.of_notMem _ fun q hq e => hj (F.band_disjoint j F.μ _ q (by simp) hq e.symm), if_neg]
    rw [F.core_exp, ← exp_coreLevel (2 * π) (A _), Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im] at him
    obtain ⟨h2, h3⟩ := coreLevel_mem (2 * π) (A (F.band j (s, 0)))
    intro hlt
    exact him.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi ((sub_nonneg.2 le_rfl).trans h2)
        (hlt.le.trans hs₀))
  have ht := (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  have h1 : f (F.band j (s, translateHeight s)) = 1 := by
    rw [← h0]
    refine eq_of_continuousOn_of_isPreconnected hcont
      (((isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1)).image (fun t => F.band j (s, t))
        ((F.isBand j).contMDiff.continuous.comp (by fun_prop)).continuousOn)) ?_
      ⟨_, abs_lt.1 ht, rfl⟩ ⟨0, by simp, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hoff t (abs_lt.2 ht)
  rw [F.wound_exp g hj]
  have hcr : IsCrossing (range ∘ F.lower) (range ∘ F.wound g) (F.band j (s, translateHeight s)) :=
    MOV.exists_isCrossingChart_of_crosses hla hwg hg.crosses_lower
      ⟨mem_iUnion.2 ⟨i, ((F.isRadial j).mem_iff i _ ht).2 hL⟩,
        mem_iUnion.2 ⟨j, Circle.exp s, F.wound_exp g hj s⟩⟩
  have key := abs_pointMeasureAt_sub_le (f := f) (fun z hz w hw => by
    have := DomainBoundary.eq_on_regions_of_isPeriodicDomain (h.isPeriodicDomain hA z) z hz w hw
    simpa [sub_eq_zero] using this) hcr (c := 1) (R := 0) (by
      filter_upwards [eventually_eq_of_continuousOn
        ((hla.isClosed_range i₀).union (hwg.isClosed_range F.μ)).isOpen_compl hcont (hoff _ ht)]
        with y hy _
      rw [hy, h1]
      norm_num)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 key)

/-- **The point measures at the generators over the least one** with `k` full turns. -/
theorem IsFibreFunction.sum_pointMeasureAt {n : ℕ} (h : IsFibreFunction F i₀ A (bumpShift n) b f)
    (hA : IsFrameAngle F i₀ A) (hs₀ : F.s₀ ≤ π) {c : Fin d → Circle} (hc : IsLeastTuple F A c)
    {k : ℕ} (hk : k < n) {τ : Fin d → Circle}
    (hτ : τ = F.fallTuple n c k ∨ τ = F.returnTuple n c k) :
    ∑ j, pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) f
      (F.wound (bumpShift n) j (τ j)) = d - k := by
  have hg := F.isWoundProfile_bumpShift n
  obtain ⟨e, he⟩ := hc.isCrossingTuple
  have hμ : c F.μ = 1 := hA.apply_eq_one hc.isCrossingTuple hc.im_neg
  have hv := F.turnsAt_mem_Ioo (he F.μ) hk
  obtain ⟨t, ht, htv, hτμ⟩ : ∃ t : ℝ, |t| < 1 ∧ bumpTurns n t = F.turnsAt (c F.μ) k ∧
      τ F.μ = Circle.exp t := by
    rcases hτ with rfl | rfl
    · obtain ⟨h1, h2⟩ := fallHeight_spec hv
      exact ⟨_, abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h1.1, h1.2.trans_le (by norm_num)⟩, h2,
        by simp [WindingFrame.fallTuple]⟩
    · obtain ⟨h1, h2⟩ := returnHeight_spec hv
      exact ⟨_, abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h1.1, h1.2.trans_le (by norm_num)⟩, h2,
        by simp [WindingFrame.returnTuple]⟩
  have hτj : ∀ j, j ≠ F.μ → τ j = c j := fun j hj => by
    rcases hτ with rfl | rfl
    · rw [WindingFrame.fallTuple, update_of_ne hj]
    · rw [WindingFrame.returnTuple, update_of_ne hj]
  have h0 : coreLevel F.s₀ (c F.μ) = 0 := by
    rw [hμ, ← Circle.exp_zero]
    exact coreLevel_exp ⟨by linarith [hA.s₀_mem.2], hA.s₀_mem.1⟩
  have hk' : F.s₀ + bumpShift n t = -(((k : ℤ) : ℝ) * (2 * π)) := by
    have := F.sub_turnsAt (c F.μ) k
    rw [h0] at this
    rw [bumpShift, htv]
    push_cast
    linarith
  have hμm : pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) f
      (F.wound (bumpShift n) F.μ (τ F.μ)) = 1 - k := by
    rw [hτμ, F.wound_self_exp _ ht, hk', show -(((k : ℤ) : ℝ) * (2 * π)) =
      0 + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring, (F.isBand F.μ).periodic_int,
      h.pointMeasureAt_band hA hg ht hk', Int.cast_natCast]
  have hrest : ∀ j ∈ Finset.univ.erase F.μ, pointMeasureAt (range ∘ F.lower)
      (range ∘ F.wound (bumpShift n)) f (F.wound (bumpShift n) j (τ j)) = 1 := fun j hj => by
    have hj := Finset.ne_of_mem_erase hj
    rw [hτj j hj]
    exact h.pointMeasureAt_wound hA hg hs₀ hj (he j) (hc.im_neg j hj)
  have hd : 0 < d := F.μ.pos
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), hμm, Finset.sum_congr rfl hrest]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hd]
  push_cast
  exact sub_add_sub_cancel' _ _ _

/-- **The point measures for one bump**: every generator has at least one at each of its points. -/
theorem IsFibreFunction.one_le_pointMeasureAt (h : IsFibreFunction F i₀ A (bumpShift 1) b f)
    (hA : IsFrameAngle F i₀ A) {i j : Fin d} {u : Circle}
    (hu : F.wound (bumpShift 1) j u ∈ range (F.lower i)) :
    1 ≤ pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift 1)) f
      (F.wound (bumpShift 1) j u) := by
  have hg := F.isWoundProfile_bumpShift 1
  have hG := F.isBand F.μ
  have hla := F.isCurveFamily_lower
  have hwg := F.isCurveFamily_wound hg.isShift
  have hπ := Real.two_pi_pos
  obtain ⟨hs0, hs1⟩ := hA.s₀_mem
  have hv : ∀ t, -(2 * π) ≤ bumpShift 1 t := fun t => by
    have := (bumpTurns_mem 1 t).2
    rw [bumpShift]
    push_cast at this
    nlinarith
  set p := F.wound (bumpShift 1) j u with hp
  have hcr : IsCrossing (range ∘ F.lower) (range ∘ F.wound (bumpShift 1)) p :=
    MOV.exists_isCrossingChart_of_crosses hla hwg hg.crosses_lower
      ⟨mem_iUnion.2 ⟨i, hu⟩, mem_iUnion.2 ⟨j, u, rfl⟩⟩
  have hreg : ∀ x ∈ offCurves (range ∘ F.lower) (range ∘ F.wound (bumpShift 1)),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ F.lower) (range ∘ F.wound (bumpShift 1))) x,
        f y = f x := fun x hx y hy => by
    have := DomainBoundary.eq_on_regions_of_isPeriodicDomain (h.isPeriodicDomain hA x) x hx y hy
    simpa [sub_eq_zero] using this
  have hlow : (∀ᶠ y in 𝓝 p, 1 ≤ f y) →
      1 ≤ pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift 1)) f p := fun h' => by
    simpa using le_pointMeasureAt hreg hcr (c := 1)
      (h'.mono fun y hy _ => hy)
  by_cases hC : p ∈ F.band F.μ '' (univ ×ˢ Icc (-(7 / 8)) (7 / 8))
  swap
  · refine hlow ?_
    filter_upwards [(hG.isClosed_image_middle (δ := 7 / 8)).isOpen_compl.mem_nhds hC] with y hy
    exact h.one_le_of_notMem hA (fun t => bumpShift_eq_zero 1) hy
  obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := hC
  have ht1 : |t| < 1 := (abs_le.2 ht).trans_lt (by norm_num)
  have hL : s ∈ F.level F.μ i := ((F.isRadial F.μ).mem_iff i (s, t) ht1).1 (hst ▸ hu)
  obtain ⟨M, hM⟩ := (F.band_mem_wound_iff hg.isShift (p := (s, t)) ht1).1
    (by rw [hst]; exact mem_iUnion.2 ⟨j, u, rfl⟩)
  obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ s 0
  simp only [zsmul_eq_mul, zero_add] at hm hM
  have hper : F.band F.μ (s - m * (2 * π), t) = p := by
    rw [← hst, ← hG.periodic_int m, sub_add_cancel]
  by_cases hsm : s - m * (2 * π) = 0
  · -- the lower circle of angle one
    have hk : F.s₀ + bumpShift 1 t = -((M - m : ℤ) * (2 * π)) := by
      push_cast
      linarith
    rw [← hper, hsm, h.pointMeasureAt_band hA hg ht1 hk]
    have h1 : ((M - m : ℤ) : ℝ) < 1 := by nlinarith [hv t]
    have h1' : M - m < 1 := by exact_mod_cast h1
    have h2 : ((M - m : ℤ) : ℚ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 h1'
    exact le_sub_iff_add_le.2 (add_le_of_le_of_nonpos (by norm_num) h2)
  -- the others
  have hr0 : 0 < s - m * (2 * π) := hm.1.lt_of_ne (Ne.symm hsm)
  have hL' : s - m * (2 * π) ∈ F.level F.μ i := (F.level_add_mul m).1 (by rwa [sub_add_cancel])
  have hr1 : s - m * (2 * π) < F.s₀ := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun e => F.level_ne i hL' 0 (by simpa using e)
    refine hA.notMem_level i (s - m * (2 * π) - 2 * π) ⟨by linarith, sub_neg.2 hm.2⟩ ?_
    exact (F.level_add_mul 1).1 (by simpa using hL')
  refine hlow ?_
  filter_upwards [(isOpen_image_band hG (isOpen_Ioo.prod isOpen_Ioo) (fun q hq =>
    abs_lt.2 hq.2)).mem_nhds ⟨_, ⟨⟨hr0, hr1⟩, abs_lt.1 ht1⟩, hper⟩]
  rintro _ ⟨⟨r, v⟩, ⟨⟨h1, h2⟩, hv1⟩, rfl⟩
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ (r - bumpShift 1 v) (F.s₀ - 2 * π)
  simp only [zsmul_eq_mul, sub_add_cancel] at hk h1 h2
  rw [h.apply_band r v k 0 (abs_lt.2 hv1) hk ⟨by push_cast; linarith, by push_cast; linarith⟩]
  have h3 : (k : ℝ) < 2 := by nlinarith [hk.1, hv v]
  have h3' : k < 2 := by exact_mod_cast h3
  omega

/-- **The fibre function jumps across the shifted longitude**, at its point on the core. -/
theorem IsFibreFunction.not_hasJump (h : IsFibreFunction F i₀ A g b f) (hA : IsFrameAngle F i₀ A)
    (hg : F.IsWoundProfile δ g) (hg0 : g 0 = 0) (z : S) :
    (∀ i, F.wound g F.μ (Circle.exp 0) ∉ range (F.lower i)) ∧
      ¬ HasJump (fun p => f p - f z) (F.wound g F.μ) 0 0 := by
  have hG := F.isBand F.μ
  have hπ := Real.two_pi_pos
  obtain ⟨h0, h1⟩ := hA.s₀_mem
  have hp : F.wound g F.μ (Circle.exp 0) = F.band F.μ (F.s₀, 0) := by
    rw [F.wound_self_exp g (by simp), hg0, add_zero]
  have hlow : ∀ i, F.wound g F.μ (Circle.exp 0) ∉ range (F.lower i) := fun i hi => by
    rw [hp] at hi
    exact F.radius_notMem i 0 (by simpa using ((F.isRadial F.μ).mem_iff i (F.s₀, 0) (by simp)).1 hi)
  refine ⟨hlow, fun hj => ?_⟩
  have hcl : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsClosed (Manifold3.circleSet c) :=
    fun hc => isClosed_iUnion_of_finite hc.isClosed_range
  have hla := hcl F.isCurveFamily_lower
  have hwg := F.isCurveFamily_wound hg.isShift
  obtain ⟨-, l, hl⟩ := HS.exists_eventually_eq_of_hasJump_zero (hla.union (hcl hwg))
    (DomainBoundary.eq_on_regions_of_isPeriodicDomain (h.isPeriodicDomain hA z)) hwg hla
    subset_union_right (union_comm _ _).le (k := F.μ) (θ := 0) (fun hi => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hi
      exact hlow i hi) hj
  rw [hp] at hl
  have hlo : ∀ᶠ y in 𝓝 (F.band F.μ (F.s₀, 0)), y ∉ Manifold3.circleSet F.lower :=
    hla.isOpen_compl.eventually_mem fun hi => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hi
      exact hlow i (hp ▸ hi)
  have ht : Tendsto (fun u : ℝ => F.band F.μ (F.s₀ + u, 0)) (𝓝 0) (𝓝 (F.band F.μ (F.s₀, 0))) :=
    (hG.contMDiff.continuous.comp (by fun_prop)).tendsto' _ _ (by simp)
  have hu := ht.eventually (hl.and hlo)
  obtain ⟨u, ⟨⟨h2, h3⟩, h4⟩, h5 : 0 < u⟩ := (((hu.and
    ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hu)).and
      (Iio_mem_nhds (lt_min h0 (sub_pos.2 h1)))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h6 : u < F.s₀ := (show u < _ from h4).trans_le (min_le_left _ _)
  have h7 : u < 2 * π - F.s₀ := (show u < _ from h4).trans_le (min_le_right _ _)
  have hw : ∀ v : ℝ, v ≠ 0 → |v| < 2 * π →
      F.band F.μ (F.s₀ + v, 0) ∉ Manifold3.circleSet (F.wound g) := fun v hv hv' h' => by
    obtain ⟨k, hk⟩ := (F.band_mem_wound_iff hg.isShift (p := (F.s₀ + v, 0)) (by simp)).1 h'
    obtain rfl : v = k * (2 * π) := by simpa [hg0] using hk
    rw [abs_mul, abs_of_pos hπ] at hv'
    have hk' : |(k : ℝ)| < 1 := by nlinarith
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk')
    simp at hv
  have e1 := h2.1 fun h' => h'.elim h2.2 (hw u h5.ne' (by rw [abs_of_pos h5]; linarith))
  have e2 := h3.1 fun h' => h'.elim h3.2 (hw (-u) (neg_ne_zero.2 h5.ne') (by
    rw [abs_neg, abs_of_pos h5]; linarith))
  rw [h.apply_band _ 0 1 0 (by simp) (by rw [hg0]; constructor <;> push_cast <;> linarith)
    (by constructor <;> push_cast <;> linarith)] at e1
  rw [h.apply_band _ 0 0 0 (by simp) (by rw [hg0]; constructor <;> push_cast <;> linarith)
    (by constructor <;> push_cast <;> linarith)] at e2
  omega

end FurtherProofs.ContactClass
