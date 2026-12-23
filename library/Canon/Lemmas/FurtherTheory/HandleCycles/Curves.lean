import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HumphriesChain
import Canon.Lemmas.Surface.PairedCurves.Standard
import Canon.Lemmas.Surface.StandardCutChart

/-!
# Closed curves of the standard surface over segments

The standard surface of genus `g` is the double of a disc with `g` holes in a row.  Over a segment
that joins two boundary circles of this holed disc lies a closed curve.  This gives the curves
across the holes and the curves over the gaps between them.

## Main definitions

* `FurtherTheory.HandleCycles.rim g k`: the boundary circle of a hole.
* `FurtherTheory.HandleCycles.across g k s`: the closed curve across the hole `k` on the side `s`.
* `FurtherTheory.HandleCycles.gap g k`: the closed curve over the gap before the hole `k`.

## Main results

* `FurtherTheory.HandleCycles.isSimpleClosedCurve_rim`,
  `FurtherTheory.HandleCycles.isSimpleClosedCurve_across`,
  `FurtherTheory.HandleCycles.isSimpleClosedCurve_gap`.
-/

open Set Surface Surface.StandardModel Surface.StandardCut

noncomputable section

namespace FurtherTheory.HandleCycles

variable {g : ℕ}

/-- The boundary circle of the hole `k`. -/
def rim (g : ℕ) (k : Fin g) : Set (standard g) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
    ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      holeRadius g ^ 2}

/-- The closed curve across the hole `k` on the side of the sign `s`. -/
def across (g : ℕ) (k : Fin g) (s : ℝ) : Set (standard g) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g k ∧
    0 < s * (q : EuclideanSpace ℝ (Fin 3)) 1}

/-- The closed curve over the gap before the hole `k`. -/
def gap (g : ℕ) (k : Fin g) : Set (standard g) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
    holeCentre g k - 2 / g < (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
    (q : EuclideanSpace ℝ (Fin 3)) 0 < holeCentre g k}

/-- The point of the standard surface over a point of the holed disc, on the sheet `s`. -/
def lift (s : ℝ) (hs : s ^ 2 = 1) (w : {w : ℂ // 0 ≤ profile g w.re w.im}) : standard g :=
  ⟨sheet g s w, sheet_mem_carrier hs w.2⟩

/-- The points over a point of the holed disc. -/
theorem eq_lift (q : standard g) (w : {w : ℂ // 0 ≤ profile g w.re w.im})
    (h0 : (q : EuclideanSpace ℝ (Fin 3)) 0 = (w : ℂ).re)
    (h1 : (q : EuclideanSpace ℝ (Fin 3)) 1 = (w : ℂ).im) :
    q = lift 1 (by norm_num) w ∨ q = lift (-1) (by norm_num) w := by
  have hq : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = profile g (w : ℂ).re (w : ℂ).im := by
    rw [← h0, ← h1]
    exact q.2
  rw [← Real.sq_sqrt w.2, sq_eq_sq_iff_eq_or_eq_neg] at hq
  refine hq.imp (fun h => ?_) fun h => ?_ <;>
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [lift, sheet, h0, h1, h]

/-- **A closed curve over a segment.** -/
theorem isSimpleClosedCurve_segment {v w : ℂ} (hvw : v ≠ w)
    (hv : profile g v.re v.im = 0) (hw : profile g w.re w.im = 0)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < profile g (v + t * (w - v)).re (v + t * (w - v)).im) :
    IsSimpleClosedCurve {q : standard g | ∃ t ∈ Icc (0 : ℝ) 1,
      (q : EuclideanSpace ℝ (Fin 3)) 0 = (v + t * (w - v)).re ∧
      (q : EuclideanSpace ℝ (Fin 3)) 1 = (v + t * (w - v)).im} := by
  have hnn : ∀ t : Icc (0 : ℝ) 1,
      0 ≤ profile g (v + (t : ℝ) * (w - v)).re (v + (t : ℝ) * (w - v)).im := by
    rintro ⟨t, h0, h1⟩
    rcases h0.eq_or_lt with rfl | h0
    · simp [hv]
    · rcases h1.eq_or_lt with rfl | h1
      · simp [hw]
      · exact (hpos t ⟨h0, h1⟩).le
  let P (t : Icc (0 : ℝ) 1) : {w : ℂ // 0 ≤ profile g w.re w.im} := ⟨_, hnn t⟩
  let f (s : ℝ) (hs : s ^ 2 = 1) (t : ℝ) : standard g :=
    lift s hs (P (projIcc 0 1 zero_le_one t))
  have hfc : ∀ s hs, Continuous (f s hs) := fun s hs => by
    refine Continuous.subtype_mk ((continuous_sheet g s).comp ?_) _
    have : Continuous fun t : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
    exact continuous_const.add (this.mul continuous_const)
  have hco : ∀ s hs, ∀ t ∈ Icc (0 : ℝ) 1,
      (f s hs t : EuclideanSpace ℝ (Fin 3)) 0 = (v + t * (w - v)).re ∧
      (f s hs t : EuclideanSpace ℝ (Fin 3)) 1 = (v + t * (w - v)).im ∧
      (f s hs t : EuclideanSpace ℝ (Fin 3)) 2 =
        s * √(profile g (v + t * (w - v)).re (v + t * (w - v)).im) := fun s hs t ht => by
    simp [f, lift, sheet, P, projIcc_of_mem zero_le_one ht]
  have hinj : ∀ s s' hs hs', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      f s hs t = f s' hs' t' → t = t' := fun s s' hs hs' t ht t' ht' h => by
    have h0 := (hco s hs t ht).1.symm.trans ((congrArg (fun q : standard g =>
      (q : EuclideanSpace ℝ (Fin 3)) 0) h).trans (hco s' hs' t' ht').1)
    have h1 := (hco s hs t ht).2.1.symm.trans ((congrArg (fun q : standard g =>
      (q : EuclideanSpace ℝ (Fin 3)) 1) h).trans (hco s' hs' t' ht').2.1)
    have h2 := add_left_cancel (Complex.ext h0 h1)
    exact_mod_cast mul_right_cancel₀ (sub_ne_zero.2 hvw.symm) h2
  convert BordismPresentation.Generation.isSimpleClosedCurve_of_two_arcs
    (hfc 1 (by norm_num)).continuousOn (hfc (-1) (by norm_num)).continuousOn
    (fun t ht t' ht' h => hinj _ _ _ _ t ht t' ht' h)
    (fun t ht t' ht' h => hinj _ _ _ _ t ht t' ht' h) ?_ ?_ ?_ using 1
  · ext q
    constructor
    · rintro ⟨t, ht, h0, h1⟩
      refine (eq_lift q (P ⟨t, ht⟩) h0 h1).imp (fun h => ⟨t, ht, ?_⟩) fun h => ⟨t, ht, ?_⟩ <;>
      · rw [h]
        simp [f, projIcc_of_mem zero_le_one ht]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, ht, (hco _ _ t ht).1, (hco _ _ t ht).2.1⟩
      · exact ⟨t, ht, (hco _ _ t ht).1, (hco _ _ t ht).2.1⟩
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    have h := hco 1 (by norm_num) 0 (left_mem_Icc.2 zero_le_one)
    have h' := hco (-1) (by norm_num) 0 (left_mem_Icc.2 zero_le_one)
    fin_cases i
    exacts [h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm,
      h.2.2.trans (by simpa [hv] using h'.2.2.symm)]
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    have h := hco 1 (by norm_num) 1 (right_mem_Icc.2 zero_le_one)
    have h' := hco (-1) (by norm_num) 1 (right_mem_Icc.2 zero_le_one)
    fin_cases i
    exacts [h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm,
      h.2.2.trans (by simpa [hw] using h'.2.2.symm)]
  · intro t ht t' ht' h
    obtain rfl := hinj _ _ _ _ t ht t' ht' h
    refine ⟨rfl, ?_⟩
    by_contra hcon
    push Not at hcon
    have h2 := (hco _ _ t ht).2.2.symm.trans ((congrArg (fun q : standard g =>
      (q : EuclideanSpace ℝ (Fin 3)) 2) h).trans (hco _ _ t ht').2.2)
    have := Real.sqrt_pos.2 (hpos t ⟨ht.1.lt_of_ne hcon.1.symm, ht.2.lt_of_ne hcon.2⟩)
    linarith

/-- The rim of a hole is a simple closed curve. -/
theorem isSimpleClosedCurve_rim (k : Fin g) : IsSimpleClosedCurve (rim g k) := by
  refine ⟨_, isEmbedding_holeLoop g k, Set.ext fun q => ⟨?_, fun ⟨h2, h⟩ => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe z
      rw [Complex.normSq_apply] at h
      linarith
    refine ⟨rfl, ?_⟩
    change (holeCentre g k + holeRadius g * (z : ℂ).re - holeCentre g k) ^ 2 +
      (holeRadius g * (z : ℂ).im) ^ 2 = holeRadius g ^ 2
    linear_combination holeRadius g ^ 2 * hz
  · have hr := (holeRadius_pos k).ne'
    refine ⟨⟨(⟨((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) / holeRadius g,
      (q : EuclideanSpace ℝ (Fin 3)) 1 / holeRadius g⟩ : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩,
      Subtype.ext (PiLp.ext fun i => ?_)⟩
    · rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      field_simp
      linarith
    · fin_cases i
      · simp [holeLoop, holeParam, mul_div_cancel₀ _ hr]
      · simp [holeLoop, holeParam, mul_div_cancel₀ _ hr]
      · simp [holeLoop, holeParam, h2]

/-- A point of the surface lies over the closed disc and off the open holes. -/
theorem coord_nonneg (q : standard g) :
    0 ≤ 1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ∧
      ∀ i, 0 ≤ hole g i ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) :=
  profile_nonneg_iff.1 ((sq_nonneg _).trans_eq q.2)

/-- The curve across a hole on one side is a simple closed curve. -/
theorem isSimpleClosedCurve_across (k : Fin g) {s : ℝ} (hs : s ^ 2 = 1) :
    IsSimpleClosedCurve (across g k s) := by
  have hr := holeRadius_pos k
  have hlt := holeRadius_lt_ovalTop k
  have hT : ovalTop k ^ 2 = 1 - holeCentre g k ^ 2 :=
    Real.sq_sqrt (by linarith [holeCentre_sq_lt_one k])
  set c := holeCentre g k
  set r := holeRadius g
  set R := ovalTop k
  have hss : s * s = 1 := by linarith
  have key : ∀ t : ℝ, (⟨c, s * r⟩ + t * ((⟨c, s * R⟩ : ℂ) - ⟨c, s * r⟩) : ℂ) =
      ⟨c, s * (r + t * (R - r))⟩ := fun t => by
    apply Complex.ext <;> simp
    ring
  have hsq : ∀ a : ℝ, (s * a) ^ 2 = a ^ 2 := fun a => by rw [mul_pow, hs, one_mul]
  convert isSimpleClosedCurve_segment (g := g) (v := ⟨c, s * r⟩) (w := ⟨c, s * R⟩) ?_ ?_ ?_ ?_
    using 1
  · ext q
    simp only [across, mem_ofPred_eq, key]
    obtain ⟨hd, hh⟩ := coord_nonneg q
    constructor
    · rintro ⟨h0, h1⟩
      have hk := hh k
      rw [hole_eq, h0, sub_self, ← hsq] at hk
      rw [h0, ← hsq ((q : EuclideanSpace ℝ (Fin 3)) 1)] at hd
      refine ⟨(s * (q : EuclideanSpace ℝ (Fin 3)) 1 - r) / (R - r), ⟨?_, ?_⟩, h0, ?_⟩
      · exact div_nonneg (by nlinarith) (by linarith)
      · rw [div_le_one (by linarith)]
        nlinarith
      · rw [div_mul_cancel₀ _ (by linarith)]
        linear_combination (-(q : EuclideanSpace ℝ (Fin 3)) 1) * hss
    · rintro ⟨t, ⟨ht0, ht1⟩, h0, h1⟩
      refine ⟨h0, ?_⟩
      rw [h1, ← mul_assoc, hss, one_mul]
      nlinarith
  · intro h
    have := congrArg (s * Complex.im ·) h
    simp only [← mul_assoc, hss, one_mul] at this
    linarith
  · exact profile_eq_zero_iff.2 (.inr ⟨k, by rw [hole_eq]; simp only [hsq]; ring⟩)
  · exact profile_eq_zero_iff.2 (.inl (by simp only [hsq]; linarith))
  · rintro t ⟨ht0, ht1⟩
    simp only [key]
    have h1 : r < r + t * (R - r) := by nlinarith
    have h2 : r + t * (R - r) < R := by nlinarith
    rw [profile_eq]
    refine mul_pos (by rw [hsq]; nlinarith) (Finset.prod_pos fun i _ => ?_)
    rw [hole_eq, hsq]
    nlinarith [sq_nonneg (c - holeCentre g i)]

/-- The centre of the hole before. -/
theorem holeCentre_pred {k l : Fin g} (h : (l : ℕ) + 1 = k) :
    holeCentre g l = holeCentre g k - 2 / g := by
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  have : (k : ℝ) = l + 1 := by exact_mod_cast h.symm
  simp only [holeCentre, this]
  field_simp
  ring

/-- The centres increase. -/
theorem holeCentre_le_of_le {k l : Fin g} (h : k ≤ l) : holeCentre g k ≤ holeCentre g l := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 k.pos
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  unfold holeCentre
  gcongr

/-- The gap is three times as wide as a hole. -/
theorem two_div_eq (k : Fin g) : 2 / (g : ℝ) = 6 * holeRadius g := by
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  unfold holeRadius
  field_simp
  norm_num

/-- The curve over the gap between two holes is a simple closed curve. -/
theorem isSimpleClosedCurve_gap {k : Fin g} (hk : (k : ℕ) ≠ 0) :
    IsSimpleClosedCurve (gap g k) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin g, (l : ℕ) + 1 = k := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
  have hr := holeRadius_pos k
  have h6 := two_div_eq k
  have hlk := holeCentre_pred hl
  set c := holeCentre g k
  set r := holeRadius g
  have hcl : holeCentre g l = c - 6 * r := by rw [hlk, h6]
  have key : ∀ t : ℝ, (((c - 5 * r : ℝ) : ℂ) + t * (((c - r : ℝ) : ℂ) - ((c - 5 * r : ℝ) : ℂ))) =
      ((c - 5 * r + t * (4 * r) : ℝ) : ℂ) := fun t => by
    push_cast
    ring
  convert isSimpleClosedCurve_segment (g := g) (v := ((c - 5 * r : ℝ) : ℂ))
    (w := ((c - r : ℝ) : ℂ)) ?_ ?_ ?_ ?_ using 1
  · ext q
    simp only [gap, mem_ofPred_eq, key, Complex.ofReal_re, Complex.ofReal_im]
    obtain ⟨-, hh⟩ := coord_nonneg q
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hk := hh k
      have hl := hh l
      rw [hole_eq, h1] at hk hl
      rw [hcl] at hl
      refine ⟨((q : EuclideanSpace ℝ (Fin 3)) 0 - (c - 5 * r)) / (4 * r), ⟨?_, ?_⟩, ?_, h1⟩
      · refine div_nonneg ?_ (by linarith)
        change c - 2 / g < _ at h2
        nlinarith
      · rw [div_le_one (by linarith)]
        change _ < c at h3
        nlinarith
      · rw [div_mul_cancel₀ _ (by linarith)]
        ring
    · rintro ⟨t, ⟨ht0, ht1⟩, h0, h1⟩
      refine ⟨h1, ?_, ?_⟩
      · change c - 2 / g < _
        rw [h0, h6]
        nlinarith
      · change _ < c
        rw [h0]
        nlinarith
  · intro h
    have := Complex.ofReal_injective h
    linarith
  · exact profile_eq_zero_iff.2 (.inr ⟨l, by
      rw [hole_eq, hcl, Complex.ofReal_re, Complex.ofReal_im]; ring⟩)
  · exact profile_eq_zero_iff.2 (.inr ⟨k, by
      rw [hole_eq, Complex.ofReal_re, Complex.ofReal_im]; ring⟩)
  · rintro t ⟨ht0, ht1⟩
    rw [key, Complex.ofReal_re, Complex.ofReal_im]
    have h1 : c - 5 * r < c - 5 * r + t * (4 * r) := by nlinarith
    have h2 : c - 5 * r + t * (4 * r) < c - r := by nlinarith
    rw [profile_eq]
    refine mul_pos ?_ (Finset.prod_pos fun i _ => ?_)
    · have h3 := centre_add_two_radius_lt_one k
      have h4 := neg_one_lt_centre_sub_two_radius l
      change c + 2 * r < 1 at h3
      rw [hcl] at h4
      change -1 < c - 6 * r - 2 * r at h4
      nlinarith
    · rw [hole_eq]
      change 0 < _ - r ^ 2
      rcases lt_or_ge i k with hi | hi
      · have := holeCentre_le_of_le (show i ≤ l from Fin.le_def.2 (by
          have := Fin.lt_def.1 hi; omega))
        rw [hcl] at this
        nlinarith
      · have : c ≤ holeCentre g i := holeCentre_le_of_le hi
        nlinarith

end FurtherTheory.HandleCycles

end
