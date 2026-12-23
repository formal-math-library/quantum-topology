/-
Doubled vertical chords on the standard surface, and the surface in the boundary of the model.
-/
import Canon.Lemmas.HandleCalculus.Model.Halves
import Canon.Lemmas.Surface.StandardHole
import Canon.Manifold3.HeegaardDiagram
import Mathlib.Analysis.Convex.PathConnected

/-!
# Doubled chords

Above each hole of the standard surface of genus `g` a vertical chord runs from the hole to the
rim, at a distance less than the radius from the centre.  Its preimage on the surface is a circle,
which bounds a disc in either half of the boundary of the four-dimensional model, and `g` such
circles, one for each hole, leave the surface connected.

## Main definitions

* `HandleCalculus.DiagramModels.holeChord g i d`: the circle above the hole `i` at the offset `d`.
* `HandleCalculus.DiagramModels.toModel g`: the standard surface as the equator of the boundary.

## Main results

* `HandleCalculus.DiagramModels.mem_range_holeChord_iff`: the points of the circle.
* `HandleCalculus.DiagramModels.isPathConnected_sdiff_holeChords`: the complement is connected.
* `HandleCalculus.DiagramModels.exists_disc`: the circle bounds a disc in either half.
-/

open Set Metric Topology Function
open Surface.StandardModel
open Surface (holeCentre holeRadius holeRadius_pos)
open HandleCalculus.Model (half)

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {g : ℕ}

/-- The square of the height of the middle of the chord. -/
def chordMiddle (g : ℕ) (i : Fin g) (d : ℝ) : ℝ :=
  (holeRadius g ^ 2 - d ^ 2 + (1 - (holeCentre g i + d) ^ 2)) / 2

/-- Half the range of the squared heights on the chord. -/
def chordSpread (g : ℕ) (i : Fin g) (d : ℝ) : ℝ :=
  (1 - (holeCentre g i + d) ^ 2 - (holeRadius g ^ 2 - d ^ 2)) / 2

/-- The factors of the other holes at the squared height that the parameter `a` gives. -/
def chordRest (g : ℕ) (i : Fin g) (d a : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    ((holeCentre g i + d - holeCentre g j) ^ 2 + (chordMiddle g i d + chordSpread g i d * a) -
      holeRadius g ^ 2)

/-- The centres stay three radii inside the disc. -/
theorem abs_centre_le (i : Fin g) : |holeCentre g i| ≤ 1 - 3 * holeRadius g := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have h3 : 3 * holeRadius g = 1 / g := by
    unfold holeRadius
    field_simp
  rw [h3, holeCentre, abs_le]
  constructor
  · have : 1 / (g : ℝ) ≤ (2 * (i : ℝ) + 1) / g := by gcongr; linarith [i.1.cast_nonneg (α := ℝ)]
    linarith
  · have h2 : (2 * (i : ℝ) + 1) / g + 1 / g ≤ 2 := by
      rw [← add_div, div_le_iff₀ hg]
      linarith
    linarith

/-- Two centres are at least three radii apart. -/
theorem three_radius_lt_abs_sub {i j : Fin g} (hij : i ≠ j) :
    3 * holeRadius g < |holeCentre g i - holeCentre g j| :=
  three_radius_lt_abs_centre_sub hij

/-- A point of the strip above a hole is two radii away from the other centres. -/
theorem two_radius_lt_abs_sub {i j : Fin g} (hij : i ≠ j) {x : ℝ}
    (hx : |x - holeCentre g i| ≤ holeRadius g) : 2 * holeRadius g < |x - holeCentre g j| := by
  have h := three_radius_lt_abs_sub hij
  have := abs_sub_le (holeCentre g i) x (holeCentre g j)
  rw [abs_sub_comm x (holeCentre g i)] at hx
  linarith

section Chord

variable {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g)
include hd

/-- The lower end of the chord is off the axis. -/
theorem low_pos : 0 < holeRadius g ^ 2 - d ^ 2 := by
  nlinarith [abs_lt.1 hd, sq_abs d, abs_nonneg d]

/-- The chord is not a point. -/
theorem chordSpread_pos : 0 < chordSpread g i d := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_centre_le i)
  obtain ⟨h3, h4⟩ := abs_lt.1 hd
  have hr := holeRadius_pos i
  unfold chordSpread
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1), sq_nonneg (holeCentre g i)]

/-- The squared heights are positive. -/
theorem height_pos {a : ℝ} (ha : |a| ≤ 1) : 0 < chordMiddle g i d + chordSpread g i d * a := by
  have hs := chordSpread_pos (i := i) hd
  have h := low_pos hd
  have : -chordSpread g i d ≤ chordSpread g i d * a := by nlinarith [(abs_le.1 ha).1]
  unfold chordMiddle at *
  unfold chordSpread at *
  linarith

/-- The other holes stay off the chord. -/
theorem chordRest_pos {a : ℝ} (ha : |a| ≤ 1) : 0 < chordRest g i d a := by
  refine Finset.prod_pos fun j hj => ?_
  have hij := (Finset.ne_of_mem_erase hj).symm
  have h2 := two_radius_lt_abs_sub hij (x := holeCentre g i + d) (by simpa using hd.le)
  have := height_pos (i := i) hd ha
  have hr := holeRadius_pos i
  nlinarith [sq_abs (holeCentre g i + d - holeCentre g j)]

/-- The profile on the chord. -/
theorem profile_chord {a : ℝ} (ha : |a| ≤ 1) :
    profile g (holeCentre g i + d) (Real.sqrt (chordMiddle g i d + chordSpread g i d * a)) =
      chordSpread g i d ^ 2 * (1 - a ^ 2) * chordRest g i d a := by
  have hy := Real.sq_sqrt (height_pos (i := i) hd ha).le
  rw [profile_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [hole, hy, chordRest]
  simp only [chordMiddle, chordSpread, holeCentre, holeRadius]
  ring

end Chord

/-- The point of parameters `(a, b)` over the chord. -/
def holeChordPoint (g : ℕ) (i : Fin g) (d a b : ℝ) : E3 :=
  !₂[holeCentre g i + d, Real.sqrt (chordMiddle g i d + chordSpread g i d * a),
    chordSpread g i d * b * Real.sqrt (chordRest g i d a)]

/-- The circle above the hole `i` at the offset `d`. -/
def holeChord (g : ℕ) (i : Fin g) (d : ℝ) (u : Circle) : E3 :=
  holeChordPoint g i d (u : ℂ).re (u : ℂ).im

/-- The circle is continuous. -/
theorem continuous_holeChord (g : ℕ) (i : Fin g) (d : ℝ) : Continuous (holeChord g i d) := by
  unfold holeChord holeChordPoint chordRest
  fun_prop

/-- The abscissa of the circle. -/
theorem holeChord_zero (g : ℕ) (i : Fin g) (d : ℝ) (u : Circle) :
    holeChord g i d u 0 = holeCentre g i + d := by
  simp [holeChord, holeChordPoint]

/-- The two coordinates of a point of the circle have squares adding to one. -/
theorem re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (u : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  linarith

/-- The real part on the circle is at most one. -/
theorem abs_re_le_one (u : Circle) : |(u : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (Circle.norm_coe u).le

/-- **The points of the circle**: those of the surface on the ray above the hole. -/
theorem mem_range_holeChord_iff {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g) {q : E3} :
    q ∈ range (holeChord g i d) ↔ q ∈ carrier g ∧ q 0 = holeCentre g i + d ∧ 0 < q 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, holeChord_zero g i d u, ?_⟩
    · show _ ^ 2 = profile g _ _
      simp only [holeChord, holeChordPoint, PiLp.toLp_apply, Matrix.cons_val]
      rw [profile_chord hd (abs_re_le_one u), mul_pow, mul_pow,
        Real.sq_sqrt (chordRest_pos hd (abs_re_le_one u)).le]
      linear_combination (chordSpread g i d ^ 2 * chordRest g i d (u : ℂ).re) * re_sq_add_im_sq u
    · simpa [holeChord, holeChordPoint] using height_pos hd (abs_re_le_one u)
  · rintro ⟨hq, hx, hy⟩
    have hq' : q 2 ^ 2 = profile g (q 0) (q 1) := hq
    obtain ⟨hu, hh⟩ := profile_nonneg_iff.1 (hq' ▸ sq_nonneg (q 2))
    have hi : holeRadius g ^ 2 - d ^ 2 ≤ q 1 ^ 2 := by
      have hhi : 0 ≤ (q 0 - holeCentre g i) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2 := hh i
      rw [hx, add_sub_cancel_left] at hhi
      linarith
    rw [hx] at hu
    have hs := chordSpread_pos (i := i) hd
    set a := (q 1 ^ 2 - chordMiddle g i d) / chordSpread g i d with hadef
    have ha : |a| ≤ 1 := by
      rw [hadef, abs_div, abs_of_pos hs, div_le_one hs, abs_le]
      unfold chordMiddle chordSpread
      constructor <;> linarith
    have hsq : chordMiddle g i d + chordSpread g i d * a = q 1 ^ 2 := by
      rw [hadef]
      field_simp
      ring
    have hyy : Real.sqrt (chordMiddle g i d + chordSpread g i d * a) = q 1 := by
      rw [hsq, Real.sqrt_sq hy.le]
    have hR := chordRest_pos (i := i) hd ha
    have hp := profile_chord (i := i) hd ha
    rw [hyy, ← hx, ← hq'] at hp
    set b := q 2 / (chordSpread g i d * Real.sqrt (chordRest g i d a)) with hbdef
    have hne : chordSpread g i d * Real.sqrt (chordRest g i d a) ≠ 0 := by positivity
    have hb : b ^ 2 = 1 - a ^ 2 := by
      rw [hbdef, div_pow, hp, mul_pow, Real.sq_sqrt hR.le]
      field_simp
    have hnorm : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only
      linarith
    refine ⟨⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 hnorm⟩, ?_⟩
    ext l
    fin_cases l
    · simp [holeChord, holeChordPoint, hx]
    · simp [holeChord, holeChordPoint, hyy]
    · have : chordSpread g i d * b * Real.sqrt (chordRest g i d a) = q 2 := by
        rw [hbdef]
        field_simp
      simpa [holeChord, holeChordPoint] using this

/-- The point over the chord determines its parameters. -/
theorem holeChordPoint_injOn {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g)
    {a b a' b' : ℝ} (ha : |a| ≤ 1)
    (ha' : |a'| ≤ 1) (h : holeChordPoint g i d a b = holeChordPoint g i d a' b') :
    a = a' ∧ b = b' := by
  have hs := chordSpread_pos (i := i) hd
  have h1 : Real.sqrt (chordMiddle g i d + chordSpread g i d * a) =
      Real.sqrt (chordMiddle g i d + chordSpread g i d * a') := by
    simpa [holeChordPoint] using congrArg (fun q : E3 => q 1) h
  rw [Real.sqrt_inj (height_pos hd ha).le (height_pos hd ha').le] at h1
  obtain rfl : a = a' := mul_left_cancel₀ hs.ne' (add_left_cancel h1)
  have h2 : chordSpread g i d * b * Real.sqrt (chordRest g i d a) =
      chordSpread g i d * b' * Real.sqrt (chordRest g i d a) := by
    simpa [holeChordPoint] using congrArg (fun q : E3 => q 2) h
  exact ⟨rfl, mul_left_cancel₀ hs.ne'
    (mul_right_cancel₀ (Real.sqrt_pos.2 (chordRest_pos hd ha)).ne' h2)⟩

/-- The circle lies on the standard surface. -/
theorem holeChord_mem_carrier {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g) (u : Circle) :
    holeChord g i d u ∈ carrier g :=
  ((mem_range_holeChord_iff hd).1 (mem_range_self u)).1

/-- The circle is simple. -/
theorem injective_holeChord {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g) :
    Injective (holeChord g i d) := fun u v h => by
  obtain ⟨h1, h2⟩ := holeChordPoint_injOn hd (abs_re_le_one u) (abs_re_le_one v) h
  exact Circle.ext (Complex.ext h1 h2)

/-- The holed disc without the rays above the holes. -/
def cutRegion (g : ℕ) (δ : Fin g → ℝ) : Set ℂ :=
  {w | 0 ≤ profile g w.re w.im ∧ ∀ i, w.re = holeCentre g i + δ i → w.im ≤ 0}

/-- Off the strips of the holes a point of the disc misses the holes and the rays. -/
theorem mem_cutRegion {δ : Fin g → ℝ} (hδ : ∀ i, |δ i| < holeRadius g) {x y : ℝ}
    (hu : x ^ 2 + y ^ 2 ≤ 1) (hx : ∀ i, holeRadius g ≤ |x - holeCentre g i|) :
    (⟨x, y⟩ : ℂ) ∈ cutRegion g δ := by
  refine ⟨profile_nonneg_iff.2 ⟨?_, fun i => ?_⟩, fun i hi => ?_⟩
  · dsimp only
    linarith
  · show 0 ≤ (x - holeCentre g i) ^ 2 + y ^ 2 - holeRadius g ^ 2
    nlinarith [hx i, sq_abs (x - holeCentre g i), holeRadius_pos i]
  · have : x = holeCentre g i + δ i := hi
    have h := hx i
    rw [this, add_sub_cancel_left] at h
    linarith [hδ i]

/-- Two points of a segment in the region are joined. -/
theorem joinedIn_segment {S : Set ℂ} {a b : ℝ} (f : ℝ → ℂ) (hf : Continuous f)
    (h : ∀ t ∈ uIcc a b, f t ∈ S) : JoinedIn S (f a) (f b) :=
  (((convex_uIcc a b).isPathConnected ⟨a, left_mem_uIcc⟩).image hf).joinedIn _
    (mem_image_of_mem f left_mem_uIcc) _ (mem_image_of_mem f right_mem_uIcc)
    |>.mono (image_subset_iff.2 h)

/-- The holed disc without the rays is path connected. -/
theorem isPathConnected_cutRegion {δ : Fin g → ℝ} (hδ : ∀ i, |δ i| < holeRadius g) :
    IsPathConnected (cutRegion g δ) := by
  set A := cutRegion g δ
  -- the lower half of the rim
  have hlow : ∀ {x y : ℝ}, (⟨x, y⟩ : ℂ) ∈ A → y ≤ 0 →
      ∀ t ∈ uIcc y (-Real.sqrt (1 - x ^ 2)), (⟨x, t⟩ : ℂ) ∈ A := fun {x y} hA hy t ht => by
    obtain ⟨hu, hh⟩ := profile_nonneg_iff.1 hA.1
    dsimp only at hu hh
    have hle : -Real.sqrt (1 - x ^ 2) ≤ y := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [sq_nonneg y]),
        Real.sqrt_nonneg (1 - x ^ 2)]
    rw [uIcc_of_ge hle] at ht
    have hs := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [sq_nonneg y])
    refine ⟨profile_nonneg_iff.2 ⟨?_, fun i => ?_⟩, fun i _ => ht.2.trans hy⟩
    · dsimp only
      nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (show 0 ≤ Real.sqrt (1 - x ^ 2) - t by
        linarith [ht.2, Real.sqrt_nonneg (1 - x ^ 2)])]
    · have := hh i
      simp only [hole] at this ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (show 0 ≤ -(y + t) by linarith [ht.2])]
  set arc : ℝ → ℂ := fun t => ⟨t, -Real.sqrt (1 - t ^ 2)⟩
  have harcc : Continuous arc :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous
      fun t : ℝ => (t, -Real.sqrt (1 - t ^ 2)))
  have harc : ∀ t ∈ Icc (-1 : ℝ) 1, arc t ∈ A := fun t ht => by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
    refine ⟨profile_nonneg_iff.2 ⟨?_, fun i => ?_⟩,
      fun i _ => neg_nonpos.2 (Real.sqrt_nonneg _)⟩
    · simp only [arc]
      nlinarith
    · by_contra hi
      have := disc_pos_of_hole_nonpos (not_le.1 hi).le
      simp only [arc] at this
      nlinarith
  have hone : arc 1 ∈ A := harc 1 (by norm_num)
  have down : ∀ {x y : ℝ}, (⟨x, y⟩ : ℂ) ∈ A → y ≤ 0 → JoinedIn A (arc 1) ⟨x, y⟩ :=
    fun {x y} hA hy => by
      obtain ⟨hu, -⟩ := profile_nonneg_iff.1 hA.1
      dsimp only at hu
      have hx : x ∈ Icc (-1 : ℝ) 1 := by
        constructor <;> nlinarith [sq_nonneg y]
      refine (joinedIn_segment arc harcc fun t ht => harc t ?_).trans
        (joinedIn_segment (fun t => (⟨x, t⟩ : ℂ)) ?_ (hlow hA hy)).symm
      · exact uIcc_subset_Icc (by norm_num) hx ht
      · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have across : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ 1 → (∀ i, holeRadius g ≤ |x - holeCentre g i|) →
      JoinedIn A (arc 1) ⟨x, y⟩ := fun {x y} hu hx => by
    refine (down (mem_cutRegion hδ (by nlinarith [sq_nonneg y]) hx) le_rfl).trans
      (joinedIn_segment (fun t => (⟨x, t⟩ : ℂ))
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
        fun t ht => mem_cutRegion hδ ?_ hx)
    rcases mem_uIcc.1 ht with h | h <;> nlinarith
  refine ⟨arc 1, hone, fun {w} hw => ?_⟩
  obtain ⟨x, y⟩ := w
  rcases le_or_gt y 0 with hy | hy
  · exact down hw hy
  obtain ⟨hu, hh⟩ := profile_nonneg_iff.1 hw.1
  dsimp only at hu hh
  by_cases hout : ∀ i, holeRadius g ≤ |x - holeCentre g i|
  · exact across (by linarith) hout
  -- above the hole `i`, beside its ray
  simp only [not_forall, not_le] at hout
  obtain ⟨i, hi⟩ := hout
  have hne : x ≠ holeCentre g i + δ i := fun e => (hw.2 i e).not_gt hy
  have hr := holeRadius_pos i
  obtain ⟨hc1, hc2⟩ := abs_le.1 (abs_centre_le i)
  have hstrip : ∀ x' : ℝ, |x' - holeCentre g i| ≤ holeRadius g → x' ^ 2 + holeRadius g ^ 2 ≤ 1 :=
    fun x' h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * holeRadius g - x' by linarith)
      (show 0 ≤ 1 - 2 * holeRadius g + x' by linarith)]
  have habove : ∀ x' t : ℝ, |x' - holeCentre g i| ≤ holeRadius g → x' ≠ holeCentre g i + δ i →
      x' ^ 2 + t ^ 2 ≤ 1 → holeRadius g ^ 2 ≤ (x' - holeCentre g i) ^ 2 + t ^ 2 →
      (⟨x', t⟩ : ℂ) ∈ A := fun x' t h hne' hu' hh' => by
    refine ⟨profile_nonneg_iff.2 ⟨?_, fun j => ?_⟩, fun j hj => ?_⟩
    · dsimp only
      linarith
    · show 0 ≤ (x' - holeCentre g j) ^ 2 + t ^ 2 - holeRadius g ^ 2
      rcases eq_or_ne i j with rfl | hij
      · linarith
      · nlinarith [two_radius_lt_abs_sub hij h, sq_abs (x' - holeCentre g j)]
    · have hj' : x' = holeCentre g j + δ j := hj
      rcases eq_or_ne i j with rfl | hij
      · exact absurd hj' hne'
      · have := two_radius_lt_abs_sub hij h
        rw [hj', add_sub_cancel_left] at this
        linarith [hδ j]
  -- the side of the strip away from the ray
  obtain ⟨e, hea, hsep⟩ : ∃ e, |e - holeCentre g i| = holeRadius g ∧
      ∀ x' ∈ uIcc e x, |x' - holeCentre g i| ≤ holeRadius g ∧ x' ≠ holeCentre g i + δ i := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hi
    obtain ⟨h3, h4⟩ := abs_lt.1 (hδ i)
    rcases hne.lt_or_gt with hlt | hlt
    · refine ⟨holeCentre g i - holeRadius g, by simp [abs_of_pos hr], fun x' hx' => ?_⟩
      rw [uIcc_of_le (by linarith)] at hx'
      exact ⟨abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, (hx'.2.trans_lt hlt).ne⟩
    · refine ⟨holeCentre g i + holeRadius g, by simp [abs_of_pos hr], fun x' hx' => ?_⟩
      rw [uIcc_of_ge (by linarith)] at hx'
      exact ⟨abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, (hlt.trans_le hx'.1).ne'⟩
  have hexit : JoinedIn A (arc 1) ⟨e, holeRadius g⟩ := across (hstrip e hea.le) fun j => by
    rcases eq_or_ne i j with rfl | hij
    · exact hea.ge
    · linarith [two_radius_lt_abs_sub hij hea.le]
  refine (hexit.trans (joinedIn_segment (fun t => (⟨t, holeRadius g⟩ : ℂ))
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
    fun t ht => habove t _ (hsep t ht).1 (hsep t ht).2 (hstrip t (hsep t ht).1)
      (by nlinarith [sq_nonneg (t - holeCentre g i)]))).trans ?_
  refine joinedIn_segment (fun t => (⟨x, t⟩ : ℂ))
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
    fun t ht => habove x t hi.le hne ?_ ?_
  · have := hstrip x hi.le
    rcases mem_uIcc.1 ht with h | h <;> nlinarith
  · have hhi : holeRadius g ^ 2 ≤ (x - holeCentre g i) ^ 2 + y ^ 2 := by
      have : 0 ≤ (x - holeCentre g i) ^ 2 + y ^ 2 - holeRadius g ^ 2 := hh i
      linarith
    rcases mem_uIcc.1 ht with h | h <;> nlinarith [sq_nonneg (x - holeCentre g i)]

/-- **The complement of one circle above each hole is path connected.** -/
theorem isPathConnected_sdiff_holeChords {δ : Fin g → ℝ} (hδ : ∀ i, |δ i| < holeRadius g) :
    IsPathConnected (carrier g \ ⋃ i, range (holeChord g i (δ i))) := by
  have key : ∀ {q : E3}, q ∈ ⋃ i, range (holeChord g i (δ i)) ↔
      q ∈ carrier g ∧ ∃ i, q 0 = holeCentre g i + δ i ∧ 0 < q 1 := fun {q} => by
    simp only [mem_iUnion, mem_range_holeChord_iff (hδ _)]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨h1, i, h2⟩, fun ⟨h1, i, h2⟩ => ⟨i, h1, h2⟩⟩
  have heq : carrier g \ ⋃ i, range (holeChord g i (δ i)) =
      sheet g 1 '' cutRegion g δ ∪ sheet g (-1) '' cutRegion g δ := by
    ext q
    constructor
    · rintro ⟨hq, hn⟩
      rw [carrier_eq_union] at hq
      have hcut : ∀ {s : ℝ} {w : ℂ}, sheet g s w = q → 0 ≤ profile g w.re w.im →
          sheet g s w ∈ sheet g s '' cutRegion g δ := fun {s w} e hw =>
        ⟨w, ⟨hw, fun i hi => not_lt.1 fun hp => hn (key.2 ⟨by rw [carrier_eq_union]; exact hq,
          i, by rw [← e]; simp [sheet, hi], by rw [← e]; simpa [sheet] using hp⟩)⟩, rfl⟩
      rcases hq with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
      exacts [Or.inl (e ▸ hcut e hw), Or.inr (e ▸ hcut e hw)]
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      all_goals
        refine ⟨sheet_mem_carrier (by norm_num) hw.1, fun h => ?_⟩
        obtain ⟨-, i, hi, hp⟩ := key.1 h
        simp only [sheet, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hi hp
        exact (hw.2 i hi).not_gt hp
  rw [heq]
  have hA := isPathConnected_cutRegion hδ
  refine (hA.image (continuous_sheet g 1)).union (hA.image (continuous_sheet g (-1))) ?_
  have h1 : profile g 1 0 = 0 := by
    rw [profile_eq]
    simp
  have hmem : (1 : ℂ) ∈ cutRegion g δ := ⟨by simp [h1], fun i _ => by simp⟩
  exact ⟨sheet g 1 1, ⟨1, hmem, rfl⟩, ⟨1, hmem, by simp [sheet, h1]⟩⟩

/-- The standard surface as the equator of the boundary of the model. -/
def toModel (g : ℕ) (q : carrier g) : frontier (Trisection.model g) :=
  ⟨!₂[(q : E3) 0, (q : E3) 1, (q : E3) 2, 0], by
    rw [Model.frontier_model]
    have hq : (q : E3) 2 ^ 2 = profile g ((q : E3) 0) ((q : E3) 1) := q.2
    simp [Model.height, hq]⟩

/-- The equator is embedded. -/
theorem isEmbedding_toModel (g : ℕ) : IsEmbedding (toModel g) := by
  have : CompactSpace (carrier g) := isCompact_iff_compactSpace.1 (isCompact_carrier g)
  refine (Continuous.isClosedEmbedding ?_ fun q q' h => ?_).isEmbedding
  · unfold toModel
    fun_prop
  · have h' : ∀ l : Fin 4, ((toModel g q : E4)) l = ((toModel g q' : E4)) l := fun l => by rw [h]
    apply Subtype.ext
    ext l
    fin_cases l
    exacts [by simpa [toModel] using h' 0, by simpa [toModel] using h' 1,
      by simpa [toModel] using h' 2]

/-- The equator is the common surface of the two halves. -/
theorem range_toModel (g : ℕ) : range (toModel g) = half g 1 ∩ half g (-1) := by
  rw [(Model.isHeegaardSplitting_halves g).2]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    simp [toModel]
  · intro hx
    have hx' : (x : E4) 3 = 0 := hx
    have hm : (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 = profile g ((x : E4) 0) ((x : E4) 1) :=
      sub_eq_zero.1 ((Set.ext_iff.1 (Model.frontier_model g) _).1 x.2)
    refine ⟨⟨!₂[(x : E4) 0, (x : E4) 1, (x : E4) 2], ?_⟩, Subtype.ext ?_⟩
    · show _ ^ 2 = profile g _ _
      simpa [hx'] using hm
    · ext l
      fin_cases l <;> simp [toModel, hx']

/-- The circle above the hole `i` at the offset `d`, on the surface. -/
def holeChordCurve {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g) (u : Circle) : carrier g :=
  ⟨holeChord g i d u, holeChord_mem_carrier hd u⟩

/-- **A circle above a hole bounds a disc in either half.** -/
theorem exists_disc {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ F : closedBall (0 : ℂ) 1 → frontier (Trisection.model g), IsEmbedding F ∧
      range F ⊆ half g s ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ half g (-s) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = toModel g (holeChordCurve (i := i) hd u) := by
  have hz : ∀ z : closedBall (0 : ℂ) 1, |(z : ℂ).re| ≤ 1 ∧
      0 ≤ 1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 := fun z => by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    refine ⟨(Complex.abs_re_le_norm _).trans h1, ?_⟩
    have h2 := Complex.sq_norm (z : ℂ)
    rw [Complex.normSq_apply] at h2
    nlinarith [norm_nonneg (z : ℂ)]
  let p : closedBall (0 : ℂ) 1 → E4 := fun z =>
    !₂[holeCentre g i + d, Real.sqrt (chordMiddle g i d + chordSpread g i d * (z : ℂ).re),
      chordSpread g i d * (z : ℂ).im * Real.sqrt (chordRest g i d (z : ℂ).re),
      s * (chordSpread g i d * Real.sqrt (1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) *
        Real.sqrt (chordRest g i d (z : ℂ).re))]
  have hp : ∀ z, p z ∈ frontier (Trisection.model g) := fun z => by
    rw [Model.frontier_model]
    show Model.height g (p z) = 0
    simp only [Model.height, p, Matrix.cons_val, profile_chord hd (hz z).1,
      mul_pow, hs, Real.sq_sqrt (hz z).2, Real.sq_sqrt (chordRest_pos hd (hz z).1).le]
    ring
  have hpc : Continuous p := by
    simp only [p, chordRest]
    fun_prop
  have hnn : ∀ z : closedBall (0 : ℂ) 1, 0 ≤ chordSpread g i d *
      Real.sqrt (1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) * Real.sqrt (chordRest g i d (z : ℂ).re) :=
    fun z =>
      mul_nonneg (mul_nonneg (chordSpread_pos hd).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hlast : ∀ z : closedBall (0 : ℂ) 1, p z 3 = 0 ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have h2 := Complex.sq_norm (z : ℂ)
    rw [Complex.normSq_apply] at h2
    simp only [p, Matrix.cons_val, mul_eq_zero, hs0, (chordSpread_pos hd).ne',
      (Real.sqrt_pos.2 (chordRest_pos hd (hz z).1)).ne', false_or, or_false,
      Real.sqrt_eq_zero (hz z).2]
    constructor
    · intro h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
    · intro h
      rw [h] at h2
      linarith
  refine ⟨fun z => ⟨p z, hp z⟩, ?_, ?_, fun z => ?_, fun z u e => ?_⟩
  · refine ((hpc.subtype_mk _).isClosedEmbedding fun z z' h => ?_).isEmbedding
    have hv : p z = p z' := congrArg Subtype.val h
    have h' : ∀ l : Fin 4, p z l = p z' l := fun l => by rw [hv]
    have h12 : holeChordPoint g i d (z : ℂ).re (z : ℂ).im =
        holeChordPoint g i d (z' : ℂ).re (z' : ℂ).im := by
      ext l
      fin_cases l
      exacts [by simp [holeChordPoint], by simpa [holeChordPoint, p] using h' 1,
        by simpa [holeChordPoint, p] using h' 2]
    obtain ⟨ea, eb⟩ := holeChordPoint_injOn hd (hz z).1 (hz z').1 h12
    exact Subtype.ext (Complex.ext ea eb)
  · rintro _ ⟨z, rfl⟩
    show 0 ≤ s * p z 3
    simp only [p, Matrix.cons_val, ← mul_assoc s s, ← sq, hs, one_mul]
    exact hnn z
  · rw [← hlast z]
    show 0 ≤ -s * p z 3 ↔ p z 3 = 0
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    simp only [p, Matrix.cons_val] at h ⊢
    have := hnn z
    rw [← mul_assoc, neg_mul, ← sq, hs] at h
    exact mul_eq_zero.2 (Or.inr (by linarith))
  · have h1 := (hlast z).2 (by rw [e, Circle.norm_coe])
    refine Subtype.ext ?_
    ext l
    fin_cases l
    exacts [by simp [p, toModel, holeChordCurve, holeChord, holeChordPoint],
      by simp [p, toModel, holeChordCurve, holeChord, holeChordPoint, e],
      by simp [p, toModel, holeChordCurve, holeChord, holeChordPoint, e],
      by simpa [toModel] using h1]

end HandleCalculus.DiagramModels

end
