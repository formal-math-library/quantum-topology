import Canon.Lemmas.FurtherTheory.OrthoschemeSplitting.Segment
import Mathlib.Analysis.Complex.Norm

/-!
# The orthoscheme complex of the braid group splits off a line

Adding a constant to the profile moves a point along the diagonals of the orthoschemes, through
its column. These motions form a one-parameter group, which moves the vertex `g` to
`g * δ ^ k` in time `k`. Moving each point to height `0` makes the complex the product, with the
Euclidean rule for distances, of its slice at height `0` and a line.

## Main results

* `FurtherTheory.OrthoschemeSplitting.flow`: the motion along the diagonals.
* `FurtherTheory.OrthoschemeSplitting.edist_eq_sqrt`: the rule for distances.
* `FurtherTheory.OrthoschemeSplitting.exists_equiv_slice_prod`: the product.
-/

open Finset Braid

namespace FurtherTheory.OrthoschemeSplitting

variable {n : ℕ}

/-- A point carried by a simplex lies in the column of the simplex. -/
theorem support_subset_orbit {t : Finset (BraidGroup n)} {p : OrthoschemeComplex n}
    (hp : p.weight.support ⊆ t) : (p.weight.support : Set (BraidGroup n)) ⊆ orbit t :=
  (Finset.coe_subset.2 hp).trans (subset_orbit t)

/-- For each time some point of the column has the profile shifted by that time. -/
theorem exists_flow (hn : 2 ≤ n) (s : ℝ) (p : OrthoschemeComplex n) :
    ∃ q : OrthoschemeComplex n,
      (q.weight.support : Set (BraidGroup n)) ⊆ orbit p.weight.support ∧
        profile q = fun i => profile p i + s :=
  exists_point hn (isColumn_orbit p.support_mem) ((isProfile_profile hn p).add_const s)
    ((compatible_profile hn (isColumn_orbit p.support_mem) (subset_orbit _)).add_const s)

/-- The motion along the diagonals for the time `s`. -/
noncomputable def flow (hn : 2 ≤ n) (s : ℝ) (p : OrthoschemeComplex n) : OrthoschemeComplex n :=
  (exists_flow hn s p).choose

/-- The motion for the time `s` adds `s` to the profile. -/
theorem profile_flow (hn : 2 ≤ n) (s : ℝ) (p : OrthoschemeComplex n) :
    profile (flow hn s p) = fun i => profile p i + s :=
  (exists_flow hn s p).choose_spec.2

/-- The motion stays in every column of the point. -/
theorem support_flow (hn : 2 ≤ n) {S : Set (BraidGroup n)} (hS : IsColumn S) (s : ℝ)
    {p : OrthoschemeComplex n} (hp : (p.weight.support : Set (BraidGroup n)) ⊆ S) :
    ((flow hn s p).weight.support : Set (BraidGroup n)) ⊆ S :=
  (exists_flow hn s p).choose_spec.1.trans (orbit_subset hS hp)

/-- A point of the column with the shifted profile is the moved point. -/
theorem flow_eq (hn : 2 ≤ n) {S : Set (BraidGroup n)} (hS : IsColumn S) {s : ℝ}
    {p q : OrthoschemeComplex n} (hp : (p.weight.support : Set (BraidGroup n)) ⊆ S)
    (hq : (q.weight.support : Set (BraidGroup n)) ⊆ S)
    (h : ∀ i, profile q i = profile p i + s) : flow hn s p = q :=
  point_ext hn hS (support_flow hn hS s hp) hq (by rw [profile_flow]; exact (funext h).symm)

/-- For the time `0` nothing moves. -/
theorem flow_zero (hn : 2 ≤ n) (p : OrthoschemeComplex n) : flow hn 0 p = p :=
  flow_eq hn (isColumn_orbit p.support_mem) (subset_orbit _) (subset_orbit _) fun i => by simp

/-- Two motions in succession are the motion for the sum of the times. -/
theorem flow_flow (hn : 2 ≤ n) (s u : ℝ) (p : OrthoschemeComplex n) :
    flow hn s (flow hn u p) = flow hn (u + s) p :=
  flow_eq hn (isColumn_orbit p.support_mem)
    (support_flow hn (isColumn_orbit p.support_mem) u (subset_orbit _))
    (support_flow hn (isColumn_orbit p.support_mem) (u + s) (subset_orbit _))
    fun i => by simp only [profile_flow]; ring

/-- In a simplex the distance in coordinates is that of the profiles. -/
theorem coordDist_eq_dev_of_subset (hn : 2 ≤ n) {p q : OrthoschemeComplex n}
    {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces) (hp : p.weight.support ⊆ t)
    (hq : q.weight.support ⊆ t) :
    Geometry.OrthoschemeComplex.coordDist p q = dev n (profile p) (profile q) := by
  obtain ⟨a, ha, hmin⟩ := t.exists_min_image dualRank ((dualComplex n).isRelLowerSet_faces ht).1
  exact coordDist_eq_dev hn (lo := dualRank a)
    (fun v hv => ⟨hmin v (hp hv), DualChart.dualRank_le_add ht ha (hp hv)⟩)
    (fun v hv => ⟨hmin v (hq hv), DualChart.dualRank_le_add ht ha (hq hv)⟩)

/-- Over one period the numbers `below n r i` add up to the height `r`. -/
theorem sum_Ico_below (hn : 2 ≤ n) (r : ℤ) :
    ∑ i ∈ Finset.Ico 0 (width n), below n r i = r := by
  have hw := width_pos hn
  have hsucc : ∀ r : ℤ, ∑ i ∈ Finset.Ico 0 (width n), below n (r + 1) i =
      ∑ i ∈ Finset.Ico 0 (width n), below n r i + 1 := fun r => by
    have e : ∀ i, below n (r + 1) i = below n r (i - 1) := fun i => by
      simp only [below]; congr 2; ring
    have h0 := below_add_width hn r (-1)
    have h1 : ∑ i ∈ Finset.Ico (-1) (-1 + width n), below n r i =
        ∑ i ∈ Finset.Ico 0 (width n), below n r (i - 1) :=
      Finset.sum_nbij' (· + 1) (· - 1)
        (fun i hi => by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun i hi => by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun i _ => by simp) (fun i _ => by simp) (fun i _ => by simp)
    have h2 : ∑ i ∈ Finset.Ico (-1) (-1 + width n), below n r i + below n r (-1 + width n) =
        below n r (-1) + ∑ i ∈ Finset.Ico 0 (width n), below n r i := by
      rw [← Finset.sum_insert (s := Finset.Ico 0 (width n)) (a := (-1 : ℤ)) (by simp),
        add_comm, ← Finset.sum_insert (s := Finset.Ico (-1) (-1 + width n))
          (a := -1 + width n) (by simp)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    simp only [e]
    omega
  induction r using Int.induction_on with
  | zero =>
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [below, show 0 - i - 1 = (width n - i - 1) + (-1) * width n by ring,
      Int.add_mul_ediv_right _ _ hw.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring
  | succ k ih => rw [hsucc, ih]
  | pred k ih =>
    have := hsucc (-k - 1)
    rw [sub_add_cancel, ih] at this
    linarith

/-- The height is the sum of the profile over one period. -/
theorem height_eq_sum (hn : 2 ≤ n) (p : OrthoschemeComplex n) :
    Geometry.OrthoschemeComplex.height p = ∑ i ∈ Finset.Ico 0 (width n), profile p i := by
  simp only [profile, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← Int.cast_sum, sum_Ico_below hn]

/-- The motion for the time `s` raises the height by `width n * s`. -/
theorem height_flow (hn : 2 ≤ n) (s : ℝ) (p : OrthoschemeComplex n) :
    Geometry.OrthoschemeComplex.height (flow hn s p) =
      Geometry.OrthoschemeComplex.height p + (width n : ℝ) * s := by
  have hc : ((Finset.Ico 0 (width n)).card : ℝ) = width n := by
    rw [Int.card_Ico, sub_zero, ← Int.cast_natCast (R := ℝ),
      Int.toNat_of_nonneg (width_pos hn).le]
  rw [height_eq_sum hn, height_eq_sum hn, profile_flow, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, hc]

/-- The motion for the time `k` moves the vertex `g` to the vertex `g * δ ^ k`. -/
theorem flow_vertex (hn : 2 ≤ n) (g : BraidGroup n) (k : ℤ) :
    flow hn (k : ℝ) (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank g) =
      Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank (g * dualGarside n ^ k) := by
  refine flow_eq hn (isColumn_orbit ((dualComplex n).singleton_mem g))
    (by simpa using mem_orbit (Finset.mem_singleton_self g))
    (by simp only [Geometry.OrthoschemeComplex.support_weight_vertex, Finset.coe_singleton,
          Set.singleton_subset_iff]
        exact (isColumn_orbit ((dualComplex n).singleton_mem g)).mul_zpow_mem g
          (mem_orbit (Finset.mem_singleton_self g)) k) fun i => ?_
  show (Finsupp.single _ (1 : ℝ)).sum _ = (Finsupp.single _ (1 : ℝ)).sum _ + _
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), dualRank_mul_zpow,
    below_add_mul hn]
  push_cast
  ring

/-- The projection to height `0` along the diagonals. -/
noncomputable def slice (hn : 2 ≤ n) (p : OrthoschemeComplex n) : OrthoschemeComplex n :=
  flow hn (-(Geometry.OrthoschemeComplex.height p) / (width n : ℝ)) p

/-- The projection has height `0`. -/
theorem height_slice (hn : 2 ≤ n) (p : OrthoschemeComplex n) :
    Geometry.OrthoschemeComplex.height (slice hn p) = 0 := by
  have hw : (0 : ℝ) < width n := by exact_mod_cast width_pos hn
  rw [slice, height_flow, mul_div_cancel₀ _ hw.ne', add_neg_cancel]

/-- A point is recovered from its projection and its height. -/
theorem flow_slice (hn : 2 ≤ n) (s : ℝ) (p : OrthoschemeComplex n) :
    flow hn (Geometry.OrthoschemeComplex.height p / (width n : ℝ) + s) (slice hn p) =
      flow hn s p := by
  rw [slice, flow_flow]
  congr 1
  ring

/-- Moved points have the same projection. -/
theorem slice_flow (hn : 2 ≤ n) (s : ℝ) (p : OrthoschemeComplex n) :
    slice hn (flow hn s p) = slice hn p := by
  have hw : (0 : ℝ) < width n := by exact_mod_cast width_pos hn
  rw [slice, slice, flow_flow, height_flow]
  congr 1
  field_simp
  ring

/-- Shifting two profiles with equal sums adds the squares of the distance and the shift. -/
theorem sq_dev_add_const (hn : 2 ≤ n) {T U : ℤ → ℝ}
    (h : ∑ i ∈ Finset.Ico 0 (width n), (T i - U i) = 0) (a b : ℝ) :
    dev n (fun i => T i + a) (fun i => U i + b) ^ 2 =
      dev n T U ^ 2 + (width n : ℝ) * (a - b) ^ 2 := by
  have hc : ((Finset.Ico 0 (width n)).card : ℝ) = width n := by
    rw [Int.card_Ico, sub_zero, ← Int.cast_natCast (R := ℝ),
      Int.toNat_of_nonneg (width_pos hn).le]
  simp only [sq_dev]
  rw [Finset.sum_congr rfl fun i _ => show (T i + a - (U i + b)) ^ 2 =
      (T i - U i) ^ 2 + (2 * (a - b) * (T i - U i) + (a - b) ^ 2) by ring,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h, Finset.sum_const,
    nsmul_eq_mul, hc]
  ring

/-- Over one period the profiles of two projections have equal sums. -/
theorem sum_profile_slice (hn : 2 ≤ n) (p q : OrthoschemeComplex n) :
    ∑ i ∈ Finset.Ico 0 (width n), (profile (slice hn p) i - profile (slice hn q) i) = 0 := by
  rw [Finset.sum_sub_distrib, ← height_eq_sum hn, ← height_eq_sum hn, height_slice, height_slice,
    sub_zero]

/-- The distance of profiles splits into that of the slices and that of the heights. -/
theorem sq_dev_profile (hn : 2 ≤ n) (p q : OrthoschemeComplex n) :
    dev n (profile p) (profile q) ^ 2 = dev n (profile (slice hn p)) (profile (slice hn q)) ^ 2 +
      (Geometry.OrthoschemeComplex.height p - Geometry.OrthoschemeComplex.height q) ^ 2 /
        (width n : ℝ) := by
  have hw : (0 : ℝ) < width n := by exact_mod_cast width_pos hn
  have h := sq_dev_add_const hn (sum_profile_slice hn p q)
    (Geometry.OrthoschemeComplex.height p / (width n : ℝ))
    (Geometry.OrthoschemeComplex.height q / (width n : ℝ))
  have e : ∀ r : OrthoschemeComplex n, (fun i => profile (slice hn r) i +
      Geometry.OrthoschemeComplex.height r / (width n : ℝ)) = profile r := fun r => by
    funext i
    simp only [slice, profile_flow]
    ring
  rw [e, e] at h
  rw [h]
  field_simp

/-- The Euclidean triangle inequality in the plane. -/
theorem sqrt_add_sq_le (a b x y : ℝ) :
    √((a + b) ^ 2 + (x + y) ^ 2) ≤ √(a ^ 2 + x ^ 2) + √(b ^ 2 + y ^ 2) := by
  have h := norm_add_le (⟨a, x⟩ : ℂ) ⟨b, y⟩
  simpa [Complex.norm_eq_sqrt_sq_add_sq] using h

/-- A broken line, projected to height `0` and moved along the diagonals at the speed `β`. -/
theorem edist_flow_brokenLength_le (hn : 2 ≤ n) (β : ℝ) (l : List (OrthoschemeComplex n))
    (a b : OrthoschemeComplex n) (α : ℝ)
    (hfin : Geometry.OrthoschemeComplex.brokenLength a l b ≠ ⊤) :
    edist (flow hn α (slice hn a))
        (flow hn (α + β * (Geometry.OrthoschemeComplex.brokenLength a l b).toReal) (slice hn b)) ≤
      ENNReal.ofReal ((Geometry.OrthoschemeComplex.brokenLength a l b).toReal *
        √(1 + (width n : ℝ) * β ^ 2)) := by
  classical
  have step : ∀ (a r : OrthoschemeComplex n) (α : ℝ),
      Geometry.OrthoschemeComplex.stepLength a r ≠ ⊤ →
      edist (flow hn α (slice hn a))
          (flow hn (α + β * (Geometry.OrthoschemeComplex.stepLength a r).toReal) (slice hn r)) ≤
        ENNReal.ofReal ((Geometry.OrthoschemeComplex.stepLength a r).toReal *
          √(1 + (width n : ℝ) * β ^ 2)) := fun a r α h => by
    by_cases hf : ∃ t ∈ (dualComplex n).faces, a.weight.support ⊆ t ∧ r.weight.support ⊆ t
    swap
    · exact absurd (if_neg hf) h
    obtain ⟨t, ht, ha, hr⟩ := hf
    have hS := isColumn_orbit ht
    have hd : 0 ≤ Geometry.OrthoschemeComplex.coordDist a r := Real.sqrt_nonneg _
    rw [Geometry.OrthoschemeComplex.stepLength_eq ht ha hr, ENNReal.toReal_ofReal hd]
    refine (edist_le_dev hn hS
      (support_flow hn hS _ (support_flow hn hS _ (support_subset_orbit ha)))
      (support_flow hn hS _ (support_flow hn hS _ (support_subset_orbit hr)))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hw : (0 : ℝ) < width n := by exact_mod_cast width_pos hn
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    show dev n (profile (flow hn α (slice hn a))) (profile (flow hn _ (slice hn r))) ^ 2 ≤ _
    rw [profile_flow, profile_flow, sq_dev_add_const hn (sum_profile_slice hn a r), mul_pow,
      Real.sq_sqrt (by positivity), coordDist_eq_dev_of_subset hn ht ha hr]
    have h1 := sq_dev_profile hn a r
    have h2 : 0 ≤ (Geometry.OrthoschemeComplex.height a - Geometry.OrthoschemeComplex.height r) ^ 2
        / (width n : ℝ) := by positivity
    nlinarith [sq_nonneg (dev n (profile a) (profile r))]
  induction l generalizing a α with
  | nil => exact step a b α hfin
  | cons r l ih =>
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hfin
    simp only [Geometry.OrthoschemeComplex.brokenLength, ENNReal.toReal_add h1 h2, add_mul, mul_add,
      ← add_assoc]
    refine (edist_triangle _ (flow hn (α + β *
      (Geometry.OrthoschemeComplex.stepLength a r).toReal) (slice hn r)) _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (step a r α h1) (ih r _ h2)

/-- The rule for distances: the square of the distance is the sum of the square of the distance
of the slices and the square of the difference of the heights, the latter divided by `n - 1`. -/
theorem edist_eq_sqrt (hn : 2 ≤ n) (p q : OrthoschemeComplex n) :
    edist p q = ENNReal.ofReal √((edist (slice hn p) (slice hn q)).toReal ^ 2 +
      (Geometry.OrthoschemeComplex.height p - Geometry.OrthoschemeComplex.height q) ^ 2 /
        (width n : ℝ)) := by
  classical
  have hw : (0 : ℝ) < width n := by exact_mod_cast width_pos hn
  let h : OrthoschemeComplex n → ℝ := fun r => Geometry.OrthoschemeComplex.height r
  have hfin : ∀ a b : OrthoschemeComplex n, edist a b ≠ ⊤ :=
    fun a b => (Braid.OrthoschemeComplex.edist_lt_top a b).ne
  refine le_antisymm ?_ ?_
  · set Δ := h q - h p with hΔ
    rw [show (h p - h q) ^ 2 = Δ ^ 2 by rw [hΔ]; ring]
    have hpq : edist p q = edist (flow hn (h p / (width n : ℝ)) (slice hn p))
        (flow hn (h q / (width n : ℝ)) (slice hn q)) := by
      rw [← add_zero (h p / (width n : ℝ)), ← add_zero (h q / (width n : ℝ)), flow_slice,
        flow_slice, flow_zero, flow_zero]
    rcases (ENNReal.toReal_nonneg (a := edist (slice hn p) (slice hn q))).eq_or_lt with h0 | h0
    · have e : slice hn p = slice hn q := Braid.OrthoschemeComplex.eq_of_edist_eq_zero <| by
        rcases (ENNReal.toReal_eq_zero_iff _).1 h0.symm with h | h
        exacts [h, absurd h (hfin _ _)]
      rw [← h0, hpq, e]
      have hS := isColumn_orbit (slice hn q).support_mem
      refine (edist_le_dev hn hS (support_flow hn hS _ (subset_orbit _))
        (support_flow hn hS _ (subset_orbit _))).trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [profile_flow, profile_flow, sq_dev_add_const hn (sum_profile_slice hn q q),
        Real.sq_sqrt (by positivity), sq_dev]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add]
      refine le_of_eq ?_
      rw [hΔ]
      field_simp
      ring
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      by_cases htop : c = ⊤
      · simp [htop]
      obtain ⟨c, hc0, rfl⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ ENNReal.ofReal c' = c :=
        ⟨c.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop⟩
      rw [ENNReal.ofReal_lt_ofReal_iff'] at hc
      obtain ⟨hlt, hcpos⟩ := hc
      rw [Real.sqrt_lt' hcpos] at hlt
      set d := (edist (slice hn p) (slice hn q)).toReal
      have hd : ENNReal.ofReal d = edist (slice hn p) (slice hn q) :=
        ENNReal.ofReal_toReal (hfin _ _)
      have hlt' : edist (slice hn p) (slice hn q) <
          ENNReal.ofReal √(c ^ 2 - Δ ^ 2 / (width n : ℝ)) := by
        rw [← hd]
        refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).2 ((Real.lt_sqrt h0.le).2 ?_)
        linarith
      change (⨅ l, Geometry.OrthoschemeComplex.brokenLength (slice hn p) l (slice hn q)) < _ at hlt'
      obtain ⟨l, hl⟩ := iInf_lt_iff.1 hlt'
      have hlfin : Geometry.OrthoschemeComplex.brokenLength (slice hn p) l (slice hn q) ≠ ⊤ :=
        ne_top_of_lt hl
      set L := (Geometry.OrthoschemeComplex.brokenLength (slice hn p) l (slice hn q)).toReal
        with hL
      have hdL : d ≤ L := ENNReal.toReal_mono hlfin (iInf_le _ l)
      have hLc : L ≤ √(c ^ 2 - Δ ^ 2 / (width n : ℝ)) :=
        ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hl.le
      have key := edist_flow_brokenLength_le hn (Δ / (width n : ℝ) / L) l (slice hn p)
        (slice hn q) (h p / (width n : ℝ)) hlfin
      have hL0 : 0 < L := h0.trans_le hdL
      have hss : ∀ r, slice hn (slice hn r) = slice hn r := fun r => slice_flow hn _ r
      rw [hss, hss, ← hL, div_mul_cancel₀ _ hL0.ne', ← add_div,
        show h p + Δ = h q by rw [hΔ]; ring, ← hpq] at key
      refine key.trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_of_pow_le_pow_left₀ two_ne_zero hc0 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show L ^ 2 * (1 + (width n : ℝ) * (Δ / (width n : ℝ) / L) ^ 2) =
          L ^ 2 + Δ ^ 2 / (width n : ℝ) by field_simp]
      have hpos : 0 ≤ c ^ 2 - Δ ^ 2 / (width n : ℝ) := by nlinarith [sq_nonneg d]
      have := (Real.le_sqrt hL0.le hpos).1 hLc
      linarith
  · let d : OrthoschemeComplex n → OrthoschemeComplex n → ℝ := fun a b =>
      √((edist (slice hn a) (slice hn b)).toReal ^ 2 + ((h a - h b) / √(width n : ℝ)) ^ 2)
    have e : ∀ a b, d a b = √((edist (slice hn a) (slice hn b)).toReal ^ 2 +
        (h a - h b) ^ 2 / (width n : ℝ)) := fun a b => by
      simp only [d, div_pow, Real.sq_sqrt hw.le]
    rw [← e p q]
    refine Geometry.OrthoschemeComplex.le_edist_of_forall_segment d (fun a r b => ?_)
      (fun (a b : OrthoschemeComplex n) t ht ha hb => ?_) p q
    · refine le_trans (Real.sqrt_le_sqrt (add_le_add ?_ (le_of_eq ?_))) (sqrt_add_sq_le
        (edist (slice hn a) (slice hn r)).toReal (edist (slice hn r) (slice hn b)).toReal
        ((h a - h r) / √(width n : ℝ)) ((h r - h b) / √(width n : ℝ)))
      · refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
        rw [← ENNReal.toReal_add (hfin _ _) (hfin _ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩)
          (edist_triangle _ _ _)
      · ring
    · rw [show d a b = _ from e a b, coordDist_eq_dev_of_subset hn ht ha hb,
        ← Real.sqrt_sq (dev_nonneg (n := n) _ _), sq_dev_profile hn]
      refine Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2) _)
      have hS := isColumn_orbit ht
      exact ENNReal.toReal_le_of_le_ofReal (dev_nonneg _ _) (edist_le_dev hn hS
        (support_flow hn hS _ (support_subset_orbit ha))
        (support_flow hn hS _ (support_subset_orbit hb)))

/-- The complex is, with the Euclidean rule for distances, the product of its slice at height `0`
and a line, the vertices `g * δ ^ k` of one column lying over one point of the slice `√(n - 1)`
apart. -/
theorem exists_equiv_slice_prod (hn : 2 ≤ n) :
    ∃ e : OrthoschemeComplex n ≃
        {p : OrthoschemeComplex n // Geometry.OrthoschemeComplex.height p = 0} × ℝ,
      (∀ p q, edist p q = ENNReal.ofReal √((edist (e p).1.1 (e q).1.1).toReal ^ 2 +
        ((e p).2 - (e q).2) ^ 2)) ∧
      ∀ (g : BraidGroup n) (k : ℤ),
        e (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank (g * dualGarside n ^ k)) =
          ((e (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank g)).1,
           (e (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank g)).2 +
            k * √(n - 1 : ℕ)) := by
  have hw : (0 : ℝ) < width n := by exact_mod_cast width_pos hn
  have hr : √(width n : ℝ) = √(n - 1 : ℕ) := by simp [width]
  have hs0 : √(width n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have hsq : √(width n : ℝ) * √(width n : ℝ) = width n := Real.mul_self_sqrt hw.le
  refine ⟨{
    toFun := fun p => (⟨slice hn p, height_slice hn p⟩,
      Geometry.OrthoschemeComplex.height p / √(width n : ℝ))
    invFun := fun x => flow hn (x.2 / √(width n : ℝ)) x.1.1
    left_inv := fun p => ?_
    right_inv := fun x => ?_ }, fun p q => ?_, fun g k => ?_⟩
  · show flow hn _ (slice hn p) = p
    rw [div_div, hsq, ← add_zero (_ / _), flow_slice, flow_zero]
  · obtain ⟨⟨y, hy⟩, s⟩ := x
    refine Prod.ext (Subtype.ext ?_) ?_
    · show slice hn (flow hn _ y) = y
      rw [slice_flow, slice, hy, neg_zero, zero_div, flow_zero]
    · show Geometry.OrthoschemeComplex.height (flow hn _ y) / _ = s
      rw [height_flow, hy, zero_add, div_eq_iff hs0, mul_div_assoc', div_eq_iff hs0, mul_assoc,
        hsq, mul_comm]
  · simp only [Equiv.coe_fn_mk, ← sub_div, div_pow, Real.sq_sqrt hw.le]
    exact edist_eq_sqrt hn p q
  · refine Prod.ext (Subtype.ext ?_) ?_
    · show slice hn (Geometry.OrthoschemeComplex.vertex _ _ (g * dualGarside n ^ k)) =
        slice hn (Geometry.OrthoschemeComplex.vertex _ _ g)
      exact (congrArg (slice hn) (flow_vertex hn g k)).symm.trans (slice_flow hn (k : ℝ) _)
    · show Geometry.OrthoschemeComplex.height
          (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank (g * dualGarside n ^ k)) /
            √(width n : ℝ) =
        Geometry.OrthoschemeComplex.height
          (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank g) /
            √(width n : ℝ) + (k : ℝ) * √(n - 1 : ℕ)
      have e : Geometry.OrthoschemeComplex.height
          (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank (g * dualGarside n ^ k)) =
          Geometry.OrthoschemeComplex.height
            (Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank g) + (width n : ℝ) * k :=
        (congrArg (fun x : OrthoschemeComplex n => Geometry.OrthoschemeComplex.height x)
          (flow_vertex hn g k)).symm.trans (height_flow hn (k : ℝ) _)
      rw [e, ← hr, add_div]
      congr 1
      rw [div_eq_iff hs0, mul_assoc, hsq, mul_comm]

end FurtherTheory.OrthoschemeSplitting
