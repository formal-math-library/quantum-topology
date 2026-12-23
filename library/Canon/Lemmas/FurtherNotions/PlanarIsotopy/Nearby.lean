/-
The rows of a drawing at nearby heights.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Levels

/-!
# The rows of a drawing at nearby heights

A row consists of the points at one height. When the height changes a little, the points of a row
move along its legs, which gives the number of points on the left of any point nearby.

## Main definitions

* `FurtherNotions.PlanarIsotopy.HasLegs`: the legs of a point.
* `FurtherNotions.PlanarIsotopy.row`: a row.

## Main results

* `FurtherNotions.PlanarIsotopy.IsRegularAt.hasLegs`, `FurtherNotions.PlanarIsotopy.IsMinAt.hasLegs_above`,
  `FurtherNotions.PlanarIsotopy.IsMinAt.hasLegs_below`,
  `FurtherNotions.PlanarIsotopy.IsMaxAt.hasLegs_above`,
  `FurtherNotions.PlanarIsotopy.IsMaxAt.hasLegs_below`,
  `FurtherNotions.PlanarIsotopy.IsVertexAt.hasLegs_above`,
  `FurtherNotions.PlanarIsotopy.IsVertexAt.hasLegs_below`: the legs of the four kinds of points.
* `FurtherNotions.PlanarIsotopy.eventually_bijOn_row`: nearby rows consist of legs.
* `FurtherNotions.PlanarIsotopy.eventually_leftCount`: the number of points on the left.
* `FurtherNotions.PlanarIsotopy.eventually_leftCount_of_regular`: no exceptional point.
* `FurtherNotions.PlanarIsotopy.eventually_leftCount_left`,
  `FurtherNotions.PlanarIsotopy.eventually_leftCount_right`,
  `FurtherNotions.PlanarIsotopy.eventually_leftCount_event`: one exceptional point.
* `FurtherNotions.PlanarIsotopy.eventually_ncard_row_of_regular`,
  `FurtherNotions.PlanarIsotopy.eventually_ncard_row`: the number of points of a row.
-/

open Set Filter Topology ShadedPlanar
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The legs of a point of a drawing

Let `l` be a filter of heights, such as the heights slightly above or slightly below the one of a
point `z`. The set `S` has `n` legs at `z` along `l` when near `z`, at the heights of `l`, it
consists of `n` strands that come to `z`, numbered from the left. A regular point has one leg
upwards and one downwards, a minimum has two legs upwards and none downwards, a maximum the
reverse, and the vertex of a disc with `n` marked points has `n` legs upwards and none downwards. -/

section Legs

variable {S : Set ℂ} {z : ℂ} {l l' : Filter ℝ} {n : ℕ} {x : ℕ → ℝ → ℝ}

/-- Near `z`, at the heights of the filter `l`, the set `S` consists of the `n` strands
`x 0 < x 1 < ⋯`, which come to `z`. -/
structure HasLegs (S : Set ℂ) (z : ℂ) (l : Filter ℝ) (n : ℕ) (x : ℕ → ℝ → ℝ) : Prop where
  tendsto : ∀ j < n, Tendsto (x j) l (𝓝 z.re)
  lt : ∀ i j, i < j → j < n → ∀ᶠ y in l, x i y < x j y
  mem_iff : ∀ᶠ p in 𝓝 z.re ×ˢ l, (⟨p.1, p.2⟩ : ℂ) ∈ S ↔ ∃ j < n, p.1 = x j p.2

/-- The legs at the heights of a filter are the legs at those of any finer filter. -/
theorem HasLegs.mono (h : HasLegs S z l n x) (hl : l' ≤ l) : HasLegs S z l' n x where
  tendsto j hj := (h.tendsto j hj).mono_left hl
  lt i j hi hj := (h.lt i j hi hj).filter_mono hl
  mem_iff := h.mem_iff.filter_mono (prod_mono_right _ hl)

/-- The point with given coordinates tends to `z` when the coordinates do. -/
theorem tendsto_mk (z : ℂ) (hl : l ≤ 𝓝 z.im) :
    Tendsto (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) (𝓝 z.re ×ˢ l) (𝓝 z) := by
  have h : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous
  exact ((h.tendsto (z.re, z.im)).mono_left (by rw [nhds_prod_eq])).mono_left
    (prod_mono_right _ hl)

/-- A regular point has one leg. -/
theorem IsRegularAt.hasLegs (hz : z ∈ S) (h : IsRegularAt S z) :
    ∃ x, HasLegs S z (𝓝 z.im) 1 x := by
  obtain ⟨g, hg, hS⟩ := h
  have hz' : z.re = g z.im := hS.self_of_nhds.1 hz
  refine ⟨fun _ => g, fun j _ => ?_, fun i j hi hj => by omega, ?_⟩
  · rw [hz']
    exact hg.continuous.tendsto _
  · filter_upwards [(tendsto_mk z le_rfl).eventually hS] with p hp
    rw [hp]
    exact ⟨fun h => ⟨0, one_pos, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- A minimum has two legs upwards. -/
theorem IsMinAt.hasLegs_above (hz : z ∈ S) (h : IsMinAt S z) :
    ∃ x, HasLegs S z (𝓝[>] z.im) 2 x := by
  obtain ⟨g, hg, h0, h2, hS⟩ := h
  have hz' : z.im = g z.re := hS.self_of_nhds.1 hz
  obtain ⟨a, ha, ha0, hsq⟩ := exists_isIncrDiffeo_of_min hg h0 h2
  have hinv : Continuous (Function.invFun a) := ha.invFun.contDiff.continuous
  have hz0 : Function.invFun a 0 = z.re := by rw [← ha0, ha.invFun_apply]
  have hroot : Tendsto (fun y => √(y - z.im)) (𝓝[>] z.im) (𝓝 0) := by
    have : Continuous fun y => √(y - z.im) := by fun_prop
    simpa using (this.tendsto z.im).mono_left nhdsWithin_le_nhds
  refine ⟨fun j y => Function.invFun a (if j = 0 then -√(y - z.im) else √(y - z.im)),
    fun j _ => ?_, fun i j hi hj => ?_, ?_⟩
  · rw [← hz0]
    refine (hinv.tendsto 0).comp ?_
    split_ifs
    · simpa using hroot.neg
    · exact hroot
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine ha.invFun.strictMono ?_
    have : 0 < √(y - z.im) := Real.sqrt_pos.2 (sub_pos.2 hy)
    simp only [if_true, if_neg one_ne_zero]
    linarith
  · have hpos : ∀ᶠ p in 𝓝 z.re ×ˢ 𝓝[>] z.im, z.im < p.2 :=
      tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [(tendsto_mk z nhdsWithin_le_nhds).eventually hS, tendsto_fst.eventually hsq,
      hpos] with p hp hp' hp2
    have hr : 0 ≤ p.2 - z.im := by linarith
    rw [hp, hp', ← hz', one_mul]
    constructor
    · intro h
      have h1 : a p.1 ^ 2 = √(p.2 - z.im) ^ 2 := by
        rw [Real.sq_sqrt hr]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h3 | h3
      · exact ⟨1, by norm_num, by simp [← h3, ha.invFun_apply]⟩
      · exact ⟨0, by norm_num, by simp [← h3, ha.invFun_apply]⟩
    · rintro ⟨j, -, h⟩
      have h1 : a p.1 ^ 2 = √(p.2 - z.im) ^ 2 := by
        rw [h, ha.apply_invFun]
        split_ifs
        · rw [neg_sq]
        · rfl
      rw [h1, Real.sq_sqrt hr]
      ring

/-- A minimum has no leg downwards. -/
theorem IsMinAt.hasLegs_below (hz : z ∈ S) (h : IsMinAt S z) (x : ℕ → ℝ → ℝ) :
    HasLegs S z (𝓝[<] z.im) 0 x := by
  obtain ⟨g, hg, h0, h2, hS⟩ := h
  have hz' : z.im = g z.re := hS.self_of_nhds.1 hz
  obtain ⟨a, ha, ha0, hsq⟩ := exists_isIncrDiffeo_of_min hg h0 h2
  refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun i j _ hj => absurd hj (Nat.not_lt_zero j),
    ?_⟩
  have hneg : ∀ᶠ p in 𝓝 z.re ×ˢ 𝓝[<] z.im, p.2 < z.im :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [(tendsto_mk z nhdsWithin_le_nhds).eventually hS, tendsto_fst.eventually hsq,
    hneg] with p hp hp' hp2
  rw [hp, hp', ← hz', one_mul]
  constructor
  · intro h
    nlinarith [sq_nonneg (a p.1)]
  · rintro ⟨j, hj, -⟩
    exact absurd hj (Nat.not_lt_zero j)

open ComplexConjugate in
/-- The legs of the mirror image in the real axis. -/
theorem HasLegs.of_conj (h : HasLegs {w | conj w ∈ S} (conj z) l n x)
    (hl : Tendsto Neg.neg l' l) : HasLegs S z l' n fun j y => x j (-y) where
  tendsto j hj := (h.tendsto j hj).comp hl
  lt i j hi hj := hl.eventually (h.lt i j hi hj)
  mem_iff := by
    have h1 : Tendsto (fun p : ℝ × ℝ => (p.1, -p.2)) (𝓝 z.re ×ˢ l') (𝓝 (conj z).re ×ˢ l) :=
      tendsto_fst.prodMk (hl.comp tendsto_snd)
    filter_upwards [h1.eventually h.mem_iff] with p hp
    rw [← hp]
    show _ ↔ conj (⟨p.1, -p.2⟩ : ℂ) ∈ S
    have : conj (⟨p.1, -p.2⟩ : ℂ) = ⟨p.1, p.2⟩ := Complex.ext rfl (neg_neg p.2)
    rw [this]

open ComplexConjugate in
/-- The mirror image of a maximum is a minimum. -/
theorem IsMaxAt.conj (h : IsMaxAt S z) : IsMinAt {w | conj w ∈ S} (conj z) := by
  obtain ⟨g, hg, h0, h2, hS⟩ := h
  have h1 : deriv (fun u => -g u) = fun u => -deriv g u := funext fun u => deriv.neg
  refine ⟨fun u => -g u, hg.neg, ?_, ?_, ?_⟩
  · rw [h1]
    show -deriv g z.re = 0
    rw [h0, neg_zero]
  · rw [h1]
    have : deriv (fun u => -deriv g u) (conj z).re = -deriv (deriv g) z.re := deriv.neg
    rw [this]
    linarith
  · have hc : Tendsto (fun w : ℂ => conj w) (𝓝 (conj z)) (𝓝 z) := by
      have := Complex.continuous_conj.tendsto (conj z)
      rwa [Complex.conj_conj] at this
    filter_upwards [hc.eventually hS] with w hw
    show conj w ∈ S ↔ _
    rw [hw]
    show -w.im = g w.re ↔ _
    exact neg_eq_iff_eq_neg

/-- A maximum has two legs downwards. -/
theorem IsMaxAt.hasLegs_below (hz : z ∈ S) (h : IsMaxAt S z) :
    ∃ x, HasLegs S z (𝓝[<] z.im) 2 x := by
  obtain ⟨x, hx⟩ := h.conj.hasLegs_above (by simpa using hz)
  exact ⟨_, hx.of_conj tendsto_neg_nhdsLT⟩

/-- A maximum has no leg upwards. -/
theorem IsMaxAt.hasLegs_above (hz : z ∈ S) (h : IsMaxAt S z) (x : ℕ → ℝ → ℝ) :
    HasLegs S z (𝓝[>] z.im) 0 x := by
  have hx := h.conj.hasLegs_below (by simpa using hz) fun j y => x j (-y)
  simpa using hx.of_conj tendsto_neg_nhdsGT

/-- The upward direction number `s`, between the angles `3 π / 4` for `s = 0` and `π / 4` for
`s = 1`. -/
def dir (s : ℝ) : ℂ :=
  Complex.exp ((3 * Real.pi / 4 - s * (Real.pi / 2) : ℝ) * Complex.I)

/-- The direction of a marked point is the upward direction with the number `(j + 1) / (n + 1)`. -/
theorem markDir_eq (n j : ℕ) : markDir n j = dir ((j + 1) / (n + 1)) := rfl

/-- The real part of an upward direction is the cosine of its angle. -/
theorem dir_re (s : ℝ) : (dir s).re = Real.cos (3 * Real.pi / 4 - s * (Real.pi / 2)) :=
  Complex.exp_ofReal_mul_I_re _

/-- The imaginary part of an upward direction is the sine of its angle. -/
theorem dir_im (s : ℝ) : (dir s).im = Real.sin (3 * Real.pi / 4 - s * (Real.pi / 2)) :=
  Complex.exp_ofReal_mul_I_im _

/-- An upward direction points upwards. -/
theorem dir_im_pos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < (dir s).im := by
  rw [dir_im]
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)

/-- The directions go from the left to the right. -/
theorem dir_slope_lt {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) :
    (dir s).re / (dir s).im < (dir t).re / (dir t).im := by
  rw [div_lt_div_iff₀ (dir_im_pos h0 (hst.le.trans h1)) (dir_im_pos (h0.trans hst.le) h1),
    dir_re, dir_re, dir_im, dir_im, ← sub_pos]
  have := Real.pi_pos
  have h2 := Real.sin_pos_of_pos_of_lt_pi (x := 3 * Real.pi / 4 - s * (Real.pi / 2) -
    (3 * Real.pi / 4 - t * (Real.pi / 2))) (by nlinarith) (by nlinarith)
  rw [Real.sin_sub] at h2
  linarith

/-- The number of the direction of a marked point lies between `0` and `1`. -/
theorem mark_mem {n j : ℕ} (hj : j < n) :
    0 ≤ ((j : ℝ) + 1) / (n + 1) ∧ ((j : ℝ) + 1) / (n + 1) ≤ 1 := by
  have h : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- The points of a vertex at another height. -/
theorem sub_mem_cone_iff {n : ℕ} {w : ℂ} (hw : w.im ≠ z.im) :
    w - z ∈ cone n ↔ z.im < w.im ∧
      ∃ j < n, w.re = z.re + (w.im - z.im) * ((markDir n j).re / (markDir n j).im) := by
  constructor
  · rintro (h | ⟨j, hj, t, ht, h⟩)
    · exact absurd (congrArg Complex.im (sub_eq_zero.1 h)) hw
    · have h1 : w.im - z.im = t * (markDir n j).im := by
        simpa using congrArg Complex.im h
      have h2 : w.re - z.re = t * (markDir n j).re := by
        simpa using congrArg Complex.re h
      have h3 := markDir_im_pos hj
      have h4 : t ≠ 0 := by
        rintro rfl
        rw [zero_mul, sub_eq_zero] at h1
        exact hw h1
      refine ⟨?_, j, hj, ?_⟩
      · have : 0 < t * (markDir n j).im := mul_pos (lt_of_le_of_ne ht h4.symm) h3
        linarith
      · rw [h1]
        field_simp
        linarith
  · rintro ⟨h, j, hj, h1⟩
    have h3 := markDir_im_pos hj
    refine Or.inr ⟨j, hj, (w.im - z.im) / (markDir n j).im, div_nonneg (by linarith) h3.le, ?_⟩
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_ofReal_mul]
      rw [h1]
      ring
    · simp only [Complex.sub_im, Complex.im_ofReal_mul]
      field_simp

/-- The vertex of a disc with `n` marked points has `n` legs upwards. -/
theorem IsVertexAt.hasLegs_above (h : IsVertexAt n S z) :
    HasLegs S z (𝓝[>] z.im) n
      fun j y => z.re + (y - z.im) * ((markDir n j).re / (markDir n j).im) where
  tendsto j _ := by
    have : Continuous fun y => z.re + (y - z.im) * ((markDir n j).re / (markDir n j).im) := by
      fun_prop
    simpa using (this.tendsto z.im).mono_left nhdsWithin_le_nhds
  lt i j hi hj := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : (markDir n i).re / (markDir n i).im < (markDir n j).re / (markDir n j).im := by
      rw [markDir_eq, markDir_eq]
      refine dir_slope_lt (mark_mem (hi.trans hj)).1 ?_ (mark_mem hj).2
      gcongr
    have h1 : 0 < y - z.im := sub_pos.2 hy
    nlinarith
  mem_iff := by
    have hpos : ∀ᶠ p in 𝓝 z.re ×ˢ 𝓝[>] z.im, z.im < p.2 :=
      tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [(tendsto_mk z nhdsWithin_le_nhds).eventually h, hpos] with p hp hp2
    rw [hp, sub_mem_cone_iff hp2.ne']
    exact and_iff_right hp2

/-- A vertex has no leg downwards. -/
theorem IsVertexAt.hasLegs_below (h : IsVertexAt n S z) (x : ℕ → ℝ → ℝ) :
    HasLegs S z (𝓝[<] z.im) 0 x where
  tendsto j hj := absurd hj (Nat.not_lt_zero j)
  lt i j _ hj := absurd hj (Nat.not_lt_zero j)
  mem_iff := by
    have hneg : ∀ᶠ p in 𝓝 z.re ×ˢ 𝓝[<] z.im, p.2 < z.im :=
      tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [(tendsto_mk z nhdsWithin_le_nhds).eventually h, hneg] with p hp hp2
    rw [hp, sub_mem_cone_iff hp2.ne]
    exact ⟨fun h => absurd h.1 hp2.not_gt, fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩

end Legs

/-! ### The rows of a drawing

The row of a set `S` at the height `y` consists of the real parts of the points of `S` at that
height. When the points of one row have legs, the rows at nearby heights consist of these legs.
This gives the number of points on the left of any point nearby. -/

section Rows

variable {S : Set ℂ} {l : Filter ℝ} {r y₀ a : ℝ} {n : ℝ → ℕ} {x : ℝ → ℕ → ℝ → ℝ}

/-- The real parts of the points of `S` at the height `y`. -/
def row (S : Set ℂ) (y : ℝ) : Set ℝ :=
  {a | (⟨a, y⟩ : ℂ) ∈ S}

/-- The points on the left of `z` are those of its row with a smaller real part. -/
theorem leftCount_eq (S : Set ℂ) (z : ℂ) : leftCount S z = (row S z.im ∩ Iio z.re).ncard :=
  leftCount_mk S z.re z.im

/-- The points of a finite row have finitely many legs altogether. -/
theorem finite_legs (hfin : (row S y₀).Finite) (n : ℝ → ℕ) :
    {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1}.Finite := by
  refine (hfin.biUnion fun a _ => (finite_lt_nat (n a)).image fun j => (a, j)).subset ?_
  rintro ⟨a, j⟩ ⟨ha, hj⟩
  exact mem_biUnion ha ⟨j, hj, rfl⟩

/-- The rows near the height `y₀` consist of the legs of the points at the height `y₀`. -/
theorem eventually_bijOn_row (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r) (hl : l ≤ 𝓝 y₀)
    (hfin : (row S y₀).Finite) (h : ∀ a ∈ row S y₀, HasLegs S ⟨a, y₀⟩ l (n a) (x a)) :
    ∀ᶠ y in l, BijOn (fun p : ℝ × ℕ => x p.1 p.2 y) {p | p.1 ∈ row S y₀ ∧ p.2 < n p.1}
      (row S y) := by
  have hleg := finite_legs hfin n
  have h1 : ∀ᶠ y in l, ∀ p ∈ {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1},
      x p.1 p.2 y ∈ row S y := by
    rw [eventually_all_finite hleg]
    rintro ⟨a, j⟩ ⟨ha, hj⟩
    have ht : Tendsto (fun y => (x a j y, y)) l (𝓝 a ×ˢ l) :=
      ((h a ha).tendsto j hj).prodMk tendsto_id
    filter_upwards [ht.eventually (h a ha).mem_iff] with y hy
    exact hy.2 ⟨j, hj, rfl⟩
  have h2 : ∀ᶠ y in l, ∀ p ∈ {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1},
      ∀ q ∈ {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1}, p ≠ q → x p.1 p.2 y ≠ x q.1 q.2 y := by
    rw [eventually_all_finite hleg]
    intro p hp
    rw [eventually_all_finite hleg]
    intro q hq
    rw [eventually_imp_distrib_left]
    intro hpq
    by_cases h1 : p.1 = q.1
    · obtain ⟨a, i⟩ := p
      obtain ⟨b, j⟩ := q
      obtain rfl : a = b := h1
      have hij : i ≠ j := fun h => hpq (by rw [h])
      rcases lt_or_gt_of_ne hij with h2 | h2
      · exact ((h a hp.1).lt i j h2 hq.2).mono fun _ => ne_of_lt
      · exact ((h a hp.1).lt j i h2 hp.2).mono fun _ => ne_of_gt
    · have ht := ((h p.1 hp.1).tendsto p.2 hp.2).prodMk_nhds ((h q.1 hq.1).tendsto q.2 hq.2)
      exact ht.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h1)
  have h3 : ∀ᶠ y in l, ∀ u ∈ Icc (-r) r, (⟨u, y⟩ : ℂ) ∈ S →
      ∃ p ∈ {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1}, x p.1 p.2 y = u := by
    have hK : {q : ℝ × ℝ | (⟨q.2, q.1⟩ : ℂ) ∈ S →
        ∃ p ∈ {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1}, x p.1 p.2 q.1 = q.2} ∈
        l ×ˢ 𝓝ˢ (Icc (-r) r) := by
      refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun a _ => ?_
      rw [prod_comm, mem_map]
      by_cases ha : a ∈ row S y₀
      · filter_upwards [(h a ha).mem_iff] with p hp hp'
        obtain ⟨j, hj, hj'⟩ := hp.1 hp'
        exact ⟨(a, j), ⟨ha, hj⟩, hj'.symm⟩
      · filter_upwards [(tendsto_mk ⟨a, y₀⟩ hl).eventually (hS.isOpen_compl.mem_nhds ha)]
          with p hp hp'
        exact absurd hp' hp
    have h4 := prod_mono_right l (principal_le_nhdsSet (s := Icc (-r) r)) hK
    exact eventually_prod_principal_iff.1 h4
  filter_upwards [h1, h2, h3] with y h1 h2 h3
  refine ⟨h1, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · by_contra hne
    exact h2 p hp q hq hne hpq
  · have := abs_lt.1 (hr _ hu)
    obtain ⟨p, hp, hp'⟩ := h3 u ⟨this.1.le, this.2.le⟩ hu
    exact ⟨p, hp, hp'⟩

/-- The number of points on the left of a point near `⟨a, y₀⟩`. -/
theorem eventually_leftCount (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r) (hl : l ≤ 𝓝 y₀)
    (hfin : (row S y₀).Finite) (h : ∀ a ∈ row S y₀, HasLegs S ⟨a, y₀⟩ l (n a) (x a)) (a : ℝ) :
    ∀ᶠ p in 𝓝 a ×ˢ l, leftCount S ⟨p.1, p.2⟩ =
      {q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1}.ncard +
        {j | a ∈ row S y₀ ∧ j < n a ∧ x a j p.2 < p.1}.ncard := by
  have hleg := finite_legs hfin n
  have h1 : ∀ᶠ p in 𝓝 a ×ˢ l, ∀ q ∈ {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1},
      (q.1 < a → x q.1 q.2 p.2 < p.1) ∧ (a < q.1 → p.1 < x q.1 q.2 p.2) := by
    rw [eventually_all_finite hleg]
    rintro ⟨b, j⟩ ⟨hb, hj⟩
    have ht : Tendsto (fun p : ℝ × ℝ => x b j p.2) (𝓝 a ×ˢ l) (𝓝 b) :=
      ((h b hb).tendsto j hj).comp tendsto_snd
    rw [eventually_and, eventually_imp_distrib_left, eventually_imp_distrib_left]
    exact ⟨ht.eventually_lt tendsto_fst, tendsto_fst.eventually_lt ht⟩
  filter_upwards [tendsto_snd.eventually (eventually_bijOn_row hS hr hl hfin h), h1] with p hp hq
  rw [leftCount_eq]
  show (row S p.2 ∩ Iio p.1).ncard = _
  have hset : row S p.2 ∩ Iio p.1 = (fun q : ℝ × ℕ => x q.1 q.2 p.2) ''
      ({q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1} ∪
        (fun j => (a, j)) '' {j | a ∈ row S y₀ ∧ j < n a ∧ x a j p.2 < p.1}) := by
    ext u
    constructor
    · rintro ⟨hu, hu'⟩
      obtain ⟨q, hq1, rfl⟩ := hp.surjOn hu
      refine ⟨q, ?_, rfl⟩
      rcases lt_trichotomy q.1 a with h2 | h2 | h2
      · exact Or.inl ⟨hq1.1, h2, hq1.2⟩
      · obtain ⟨b, j⟩ := q
        obtain rfl : b = a := h2
        exact Or.inr ⟨j, ⟨hq1.1, hq1.2, hu'⟩, rfl⟩
      · exact absurd hu' ((hq q hq1).2 h2).not_gt
    · rintro ⟨q, h2 | ⟨j, h2, rfl⟩, rfl⟩
      · exact ⟨hp.mapsTo ⟨h2.1, h2.2.2⟩, (hq q ⟨h2.1, h2.2.2⟩).1 h2.2.1⟩
      · exact ⟨hp.mapsTo ⟨h2.1, h2.2.1⟩, h2.2.2⟩
  have hsub : {q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1} ∪
      (fun j => (a, j)) '' {j | a ∈ row S y₀ ∧ j < n a ∧ x a j p.2 < p.1} ⊆
      {p : ℝ × ℕ | p.1 ∈ row S y₀ ∧ p.2 < n p.1} := by
    rintro q (h2 | ⟨j, h2, rfl⟩)
    · exact ⟨h2.1, h2.2.2⟩
    · exact ⟨h2.1, h2.2.1⟩
  have hfin' := hleg.subset hsub
  rw [hset, (hp.injOn.mono hsub).ncard_image, ncard_union_eq ?_
    (hfin'.subset subset_union_left) (hfin'.subset subset_union_right), ncard_image_of_injective]
  · intro i j hij
    exact congrArg Prod.snd hij
  · rw [Set.disjoint_left]
    rintro q h2 ⟨j, -, rfl⟩
    exact lt_irrefl _ h2.2.1

/-- The number of legs on the left, when all points on the left have one leg. -/
theorem ncard_legs_of_eq_one (h : ∀ b ∈ row S y₀, b < a → n b = 1) :
    {q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1}.ncard = leftCount S ⟨a, y₀⟩ := by
  have hset : {q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1} =
      (fun b => (b, 0)) '' (row S y₀ ∩ Iio a) := by
    ext ⟨b, j⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [h b h1 h2] at h3
      exact ⟨b, ⟨h1, h2⟩, Prod.ext rfl (by simp only; omega)⟩
    · rintro ⟨b, ⟨h1, h2⟩, h3⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact ⟨h1, h2, by rw [h b h1 h2]; exact one_pos⟩
  rw [hset, ncard_image_of_injective, leftCount_eq]
  intro b c hbc
  exact congrArg Prod.fst hbc

/-- There are `m` natural numbers less than `m`. -/
theorem ncard_lt (m : ℕ) : {j | j < m}.ncard = m := by
  have := ncard_coe_finset (Finset.range m)
  rwa [Finset.coe_range, Finset.card_range] at this

/-- The number of legs on the left, when all points but one have one leg. -/
theorem ncard_legs_add_one (hfin : (row S y₀).Finite) {e : ℝ} (he : e ∈ row S y₀) (hea : e < a)
    (h : ∀ b ∈ row S y₀, b ≠ e → n b = 1) :
    {q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1}.ncard + 1 =
      leftCount S ⟨a, y₀⟩ + n e := by
  have hset : {q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1} =
      (fun b => (b, 0)) '' ((row S y₀ ∩ Iio a) \ {e}) ∪ (fun j => (e, j)) '' {j | j < n e} := by
    ext ⟨b, j⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hbe : b = e
      · subst hbe
        exact Or.inr ⟨j, h3, rfl⟩
      · simp only at h3
        rw [h b h1 hbe] at h3
        exact Or.inl ⟨b, ⟨⟨h1, h2⟩, hbe⟩, Prod.ext rfl (by simp only; omega)⟩
    · rintro (⟨b, ⟨⟨h1, h2⟩, h4⟩, h3⟩ | ⟨j, h1, h3⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        exact ⟨h1, h2, by rw [h b h1 h4]; exact one_pos⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        exact ⟨he, hea, h1⟩
  have hf : (row S y₀ ∩ Iio a).Finite := hfin.subset inter_subset_left
  have h1 := ncard_sdiff_singleton_add_one (show e ∈ row S y₀ ∩ Iio a from ⟨he, hea⟩) hf
  rw [hset, ncard_union_eq ?_ ((hf.subset sdiff_subset).image _) ((finite_lt_nat _).image _),
    ncard_image_of_injective, ncard_image_of_injective, leftCount_eq]
  · rw [ncard_lt, ← h1]
    ring
  · intro b c hbc
    exact congrArg Prod.snd hbc
  · intro b c hbc
    exact congrArg Prod.fst hbc
  · rw [Set.disjoint_left]
    rintro q ⟨b, hb, rfl⟩ ⟨j, -, hj⟩
    exact hb.2 (congrArg Prod.fst hj).symm

end Rows

/-! ### The number of points on the left of nearby points

Let all points of `S` at one height be regular, except perhaps one, which has `m` legs along a
filter `l` of heights. Left of the exceptional point the number of points on the left is the same at
the heights of `l`; right of it the exceptional point counts `m` times. -/

section Nearby

variable {S : Set ℂ} {l : Filter ℝ} {r y₀ a e : ℝ} {m : ℕ} {x : ℕ → ℝ → ℝ}

/-- Near a point which is not in `S` or has one leg, the number of points on the left, for points of
the same kind, is the number of legs on the left. -/
theorem eventually_leftCount_of_eq_one (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r) (hl : l ≤ 𝓝 y₀)
    (hfin : (row S y₀).Finite) {n : ℝ → ℕ} {x : ℝ → ℕ → ℝ → ℝ}
    (h : ∀ a ∈ row S y₀, HasLegs S ⟨a, y₀⟩ l (n a) (x a)) (ha : a ∈ row S y₀ → n a = 1) :
    ∀ᶠ p in 𝓝 a ×ˢ l, ((⟨p.1, p.2⟩ : ℂ) ∈ S ↔ a ∈ row S y₀) → leftCount S ⟨p.1, p.2⟩ =
      {q : ℝ × ℕ | q.1 ∈ row S y₀ ∧ q.1 < a ∧ q.2 < n q.1}.ncard := by
  have h1 : ∀ᶠ p in 𝓝 a ×ˢ l, a ∈ row S y₀ → (⟨p.1, p.2⟩ : ℂ) ∈ S → p.1 = x a 0 p.2 := by
    by_cases haS : a ∈ row S y₀
    · filter_upwards [(h a haS).mem_iff] with p hp _ hp'
      obtain ⟨j, hj, hj'⟩ := hp.1 hp'
      rw [ha haS] at hj
      obtain rfl : j = 0 := by omega
      exact hj'
    · exact .of_forall fun p h => absurd h haS
  filter_upwards [eventually_leftCount hS hr hl hfin h a, h1] with p hp hp1 hp2
  rw [hp, Nat.add_eq_left, ncard_eq_zero ((finite_lt_nat (n a)).subset fun j hj => hj.2.1),
    eq_empty_iff_forall_notMem]
  rintro j ⟨h2, h3, h4⟩
  rw [ha h2] at h3
  obtain rfl : j = 0 := by omega
  exact h4.ne' (hp1 h2 (hp2.2 h2))

/-- The number of points on the left near a height at which all points are regular. -/
theorem eventually_leftCount_of_regular (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r)
    (hfin : (row S y₀).Finite) (h : ∀ a ∈ row S y₀, IsRegularAt S ⟨a, y₀⟩) (a : ℝ) :
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 y₀, ((⟨p.1, p.2⟩ : ℂ) ∈ S ↔ a ∈ row S y₀) →
      leftCount S ⟨p.1, p.2⟩ = leftCount S ⟨a, y₀⟩ := by
  have h1 : ∀ a, ∃ x, a ∈ row S y₀ → HasLegs S ⟨a, y₀⟩ (𝓝 y₀) 1 x := fun a => by
    by_cases ha : a ∈ row S y₀
    · obtain ⟨x, hx⟩ := (h a ha).hasLegs ha
      exact ⟨x, fun _ => hx⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h ha⟩
  choose x hx using h1
  filter_upwards [eventually_leftCount_of_eq_one (n := fun _ => 1) (a := a) hS hr le_rfl hfin hx
    fun _ => rfl] with p hp hp1
  rw [hp hp1, ncard_legs_of_eq_one fun _ _ _ => rfl]

/-- All points of a row are on the left of the line `re = r`. -/
theorem ncard_row_eq (hr : ∀ z ∈ S, |z.re| < r) (y : ℝ) : (row S y).ncard = leftCount S ⟨r, y⟩ := by
  have : row S y ⊆ Iio r := fun u hu => (abs_lt.1 (hr _ hu)).2
  rw [leftCount_eq]
  exact congrArg ncard (inter_eq_left.2 this).symm

/-- No row contains the real part `r`, as the set lies in the strip `|re| < r`. -/
theorem notMem_row (hr : ∀ z ∈ S, |z.re| < r) (y : ℝ) : r ∉ row S y := fun h =>
  lt_irrefl r ((le_abs_self r).trans_lt (hr _ h))

/-- The number of points of a row near a height at which all points are regular. -/
theorem eventually_ncard_row_of_regular (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r)
    (hfin : (row S y₀).Finite) (h : ∀ a ∈ row S y₀, IsRegularAt S ⟨a, y₀⟩) :
    ∀ᶠ y in 𝓝 y₀, (row S y).ncard = (row S y₀).ncard := by
  have ht : Tendsto (fun y => (r, y)) (𝓝 y₀) (𝓝 r ×ˢ 𝓝 y₀) := tendsto_const_nhds.prodMk tendsto_id
  filter_upwards [ht.eventually (eventually_leftCount_of_regular hS hr hfin h r)] with y hy
  rw [ncard_row_eq hr, ncard_row_eq hr]
  exact hy (iff_of_false (notMem_row hr y) (notMem_row hr y₀))

section Event

variable (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r) (hl : l ≤ 𝓝 y₀) (hfin : (row S y₀).Finite)
  (hx : HasLegs S ⟨e, y₀⟩ l m x)
  (hreg : ∀ a ∈ row S y₀, a ≠ e → IsRegularAt S ⟨a, y₀⟩)
include hl hx hreg

/-- The legs of all points at one height. -/
theorem exists_legs : ∃ (n : ℝ → ℕ) (X : ℝ → ℕ → ℝ → ℝ), n e = m ∧ X e = x ∧ (∀ a ≠ e, n a = 1) ∧
    ∀ a ∈ row S y₀, HasLegs S ⟨a, y₀⟩ l (n a) (X a) := by
  have h1 : ∀ a, ∃ x, a ∈ row S y₀ → a ≠ e → HasLegs S ⟨a, y₀⟩ l 1 x := fun a => by
    by_cases ha : a ∈ row S y₀ ∧ a ≠ e
    · obtain ⟨x, hx⟩ := (hreg a ha.1 ha.2).hasLegs ha.1
      exact ⟨x, fun _ _ => hx.mono hl⟩
    · exact ⟨fun _ _ => 0, fun h h' => absurd ⟨h, h'⟩ ha⟩
  choose X hX using h1
  classical
  refine ⟨fun a => if a = e then m else 1, fun a => if a = e then x else X a, if_pos rfl,
    if_pos rfl, fun a ha => if_neg ha, fun a ha => ?_⟩
  by_cases hae : a = e
  · subst hae
    simpa using hx
  · simpa [hae] using hX a ha hae

include hS hr hfin

/-- On the left of the exceptional point the number of points on the left does not change. -/
theorem eventually_leftCount_left (hae : a < e) :
    ∀ᶠ p in 𝓝 a ×ˢ l, ((⟨p.1, p.2⟩ : ℂ) ∈ S ↔ a ∈ row S y₀) →
      leftCount S ⟨p.1, p.2⟩ = leftCount S ⟨a, y₀⟩ := by
  obtain ⟨n, X, -, -, hn, hX⟩ := exists_legs hl hx hreg
  filter_upwards [eventually_leftCount_of_eq_one (a := a) hS hr hl hfin hX fun _ => hn a hae.ne]
    with p hp hp1
  rw [hp hp1, ncard_legs_of_eq_one fun b _ hb => hn b (hb.trans hae).ne]

/-- On the right of the exceptional point, this point counts as often as it has legs. -/
theorem eventually_leftCount_right (he : e ∈ row S y₀) (hae : e < a) :
    ∀ᶠ p in 𝓝 a ×ˢ l, ((⟨p.1, p.2⟩ : ℂ) ∈ S ↔ a ∈ row S y₀) →
      leftCount S ⟨p.1, p.2⟩ + 1 = leftCount S ⟨a, y₀⟩ + m := by
  obtain ⟨n, X, hm, -, hn, hX⟩ := exists_legs hl hx hreg
  filter_upwards [eventually_leftCount_of_eq_one (a := a) hS hr hl hfin hX fun _ => hn a hae.ne']
    with p hp hp1
  rw [hp hp1, ncard_legs_add_one hfin he hae fun b _ hb => hn b hb, hm]

/-- Near the exceptional point the legs on the left are counted too. -/
theorem eventually_leftCount_event (he : e ∈ row S y₀) :
    ∀ᶠ p in 𝓝 e ×ˢ l, leftCount S ⟨p.1, p.2⟩ =
      leftCount S ⟨e, y₀⟩ + {j | j < m ∧ x j p.2 < p.1}.ncard := by
  obtain ⟨n, X, hm, hXx, hn, hX⟩ := exists_legs hl hx hreg
  filter_upwards [eventually_leftCount hS hr hl hfin hX e] with p hp
  rw [hp, ncard_legs_of_eq_one fun b _ hb => hn b hb.ne, hm, hXx]
  congr 2
  ext j
  exact and_iff_right he

/-- The number of points on the left of a leg of the exceptional point. -/
theorem eventually_leftCount_leg (he : e ∈ row S y₀) {j : ℕ} (hj : j < m) :
    ∀ᶠ y in l, leftCount S ⟨x j y, y⟩ = leftCount S ⟨e, y₀⟩ + j := by
  have ht : Tendsto (fun y => (x j y, y)) l (𝓝 e ×ˢ l) := (hx.tendsto j hj).prodMk tendsto_id
  have h1 : ∀ᶠ y in l, ∀ i ∈ {i | i < m}, x i y < x j y ↔ i < j := by
    rw [eventually_all_finite (finite_lt_nat m)]
    intro i hi
    rcases lt_trichotomy i j with h | rfl | h
    · filter_upwards [hx.lt i j h hj] with y hy using iff_of_true hy h
    · exact .of_forall fun y => iff_of_false (lt_irrefl _) (lt_irrefl _)
    · filter_upwards [hx.lt j i h hi] with y hy using iff_of_false hy.not_gt h.not_gt
  filter_upwards [ht.eventually (eventually_leftCount_event hS hr hl hfin hx hreg he), h1]
    with y hy hy1
  rw [hy]
  congr 1
  have : {i | i < m ∧ x i y < x j y} = {i | i < j} := by
    ext i
    constructor
    · rintro ⟨h2, h3⟩
      exact (hy1 i h2).1 h3
    · intro h2
      exact ⟨lt_trans h2 hj, (hy1 i (lt_trans h2 hj)).2 h2⟩
  rw [this, ncard_lt]

/-- The points near the exceptional point lie on its legs. -/
theorem eventually_exists_leg (he : e ∈ row S y₀) : ∀ᶠ p in 𝓝 e ×ˢ l, (⟨p.1, p.2⟩ : ℂ) ∈ S →
    ∃ j < m, leftCount S ⟨p.1, p.2⟩ = leftCount S ⟨e, y₀⟩ + j := by
  have h1 : ∀ᶠ y in l, ∀ j ∈ {j | j < m}, leftCount S ⟨x j y, y⟩ = leftCount S ⟨e, y₀⟩ + j := by
    rw [eventually_all_finite (finite_lt_nat m)]
    exact fun j hj => eventually_leftCount_leg hS hr hl hfin hx hreg he hj
  filter_upwards [hx.mem_iff, tendsto_snd.eventually h1] with p h2 h3 h4
  obtain ⟨j, hj, h5⟩ := h2.1 h4
  exact ⟨j, hj, by rw [h5]; exact h3 j hj⟩

/-- The number of points of a row. -/
theorem eventually_ncard_row (he : e ∈ row S y₀) :
    ∀ᶠ y in l, (row S y).ncard + 1 = (row S y₀).ncard + m := by
  have ht : Tendsto (fun y => (r, y)) l (𝓝 r ×ˢ l) := tendsto_const_nhds.prodMk tendsto_id
  filter_upwards [ht.eventually (eventually_leftCount_right hS hr hl hfin hx hreg he
    (abs_lt.1 (hr _ he)).2)] with y hy
  rw [ncard_row_eq hr, ncard_row_eq hr]
  exact hy (iff_of_false (notMem_row hr y) (notMem_row hr y₀))

end Event

end Nearby

end FurtherNotions.PlanarIsotopy
