/-
Local geodesics inside a doubled interval of an orthoscheme cone.
-/
import Canon.Lemmas.Geometry.CATZero.Radial
import Canon.Lemmas.Geometry.OrthoschemeCone.Concave
import Canon.Lemmas.Geometry.OrthoschemeCone.Star

/-!
# Local geodesics inside a doubled interval

Let `a ≤ w` and let `j` carry the interval `Q` from `a` to `w` one rank up, so that `Q` and its
image are ordered as `Q × {0, 1}` with top `b`. A point of the cone from `a` to `b` with weights
on these elements has a projection to the cone of `Q` and a height, the sum of its weights on the
image. Within a chamber this is an isometry onto the product with a line, and inserting a height
into a point of the cone of `Q` does not increase distances. So a short geodesic between such
points goes to a midpoint in each factor, and two local geodesics with the same ends coincide
when the cone of `Q` is CAT(0).

## Main results

* `Geometry.OrthoschemeCone.IsDoubling.dist_le`: the distance is at most that of the product.
* `Geometry.OrthoschemeCone.IsDoubling.eq_of_isLocalGeodesicOn`: local geodesics inside a
  doubled interval are determined by their ends.
-/

open Set Function Metric Filter Topology

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a w b : P}

open Classical in
/-- The squared distance of coordinates, from the differences of the weights. -/
theorem sq_norm_vec_sub_eq_sum (hN : ∀ z, r z ≤ N) (p q : OrthoschemeCone N r a b) :
    ‖vec p - vec q‖ ^ 2 = ∑ z, ∑ y, (p.weight z - q.weight z) * (p.weight y - q.weight y) *
      ((min (r z) (r y) - r a : ℕ) : ℝ) := by
  have hcard : ∀ m ≤ N, ((m - r a : ℕ) : ℝ) =
      ∑ i : Fin N, if r a ≤ i ∧ (i : ℕ) < m then (1 : ℝ) else 0 := fun m hm => by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if r a ≤ i ∧ i < m then (1 : ℝ) else 0),
      Finset.sum_boole]
    congr 1
    rw [show (Finset.range N).filter (fun i => r a ≤ i ∧ i < m) = Finset.Ico (r a) m by
      ext i; simp; omega, Nat.card_Ico]
  simp only [hcard _ ((min_le_left _ _).trans (hN _))]
  simp only [Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : r a ≤ i
  · simp only [vec, PiLp.sub_apply, hi, if_true, tail, ← Finset.sum_sub_distrib, sq,
      Finset.mul_sum, Finset.sum_mul, true_and]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hz : (i : ℕ) < r z <;> by_cases hy : (i : ℕ) < r y <;> simp [hz, hy]
  · simp [vec, hi]

/-- The map `j` carries the interval from `a` to `w` one rank up to a copy with top `b`, the two
being ordered as a product with a two-element chain. -/
structure IsDoubling (r : P → ℕ) (a w b : P) (j : P → P) : Prop where
  le_top : a ≤ w
  map_top : j w = b
  rank_map : ∀ x ∈ Icc a w, r (j x) = r x + 1
  map_le_map_iff : ∀ x ∈ Icc a w, ∀ y ∈ Icc a w, j x ≤ j y ↔ x ≤ y
  le_map_iff : ∀ x ∈ Icc a w, ∀ y ∈ Icc a w, x ≤ j y ↔ x ≤ y
  not_map_le : ∀ x ∈ Icc a w, ∀ y ∈ Icc a w, ¬ j x ≤ y

open Classical in
/-- The elements of the interval from `a` to `w`. -/
noncomputable def lowInterval (a w : P) : Finset P := Finset.univ.filter (· ∈ Icc a w)

omit [Fintype P] in
theorem IsDoubling.injOn {j : P → P} (hj : IsDoubling r a w b j) : InjOn j (Icc a w) :=
  fun x hx y hy e => le_antisymm ((hj.map_le_map_iff x hx y hy).1 e.le)
    ((hj.map_le_map_iff y hy x hx).1 e.ge)

omit [Fintype P] in
theorem IsDoubling.map_mem {j : P → P} (hj : IsDoubling r a w b j) {x : P} (hx : x ∈ Icc a w) :
    a < j x ∧ j x ≤ b := by
  have ha : a ∈ Icc a w := ⟨le_rfl, hj.le_top⟩
  refine ⟨((hj.le_map_iff a ha x hx).2 hx.1).lt_of_ne fun e => hj.not_map_le x hx a ha e.ge, ?_⟩
  rw [← hj.map_top]
  exact (hj.map_le_map_iff x hx w ⟨hj.le_top, le_rfl⟩).2 hx.2

omit [Fintype P] in
theorem IsDoubling.ne_map {j : P → P} (hj : IsDoubling r a w b j) {x y : P} (hx : x ∈ Icc a w)
    (hy : y ∈ Icc a w) : x ≠ j y := fun e =>
  hj.not_map_le y hy x hx e.ge

open Classical in
/-- A sum of a function supported on the doubled interval. -/
theorem IsDoubling.sum_eq {j : P → P} (hj : IsDoubling r a w b j) {f : P → ℝ}
    (hf : ∀ z, f z ≠ 0 → z ∈ Icc a w ∪ j '' Icc a w) :
    ∑ z, f z = ∑ x ∈ lowInterval a w, (f x + f (j x)) := by
  have hmem : ∀ {x}, x ∈ lowInterval a w ↔ x ∈ Icc a w := fun {x} => by simp [lowInterval]
  rw [Finset.sum_add_distrib, ← Finset.sum_image (g := j)
      fun x hx y hy e => hj.injOn (hmem.1 hx) (hmem.1 hy) e,
    ← Finset.sum_union]
  · refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
    by_contra hfz
    rcases hf z hfz with h | ⟨x, hx, rfl⟩
    · exact hz (Finset.mem_union_left _ (hmem.2 h))
    · exact hz (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hmem.2 hx)))
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz'
    exact hj.ne_map (hmem.1 hz) (hmem.1 hx) rfl

/-- The part of the weight at `x` put above when the height `h` is inserted into `o`. -/
noncomputable def upperPart (o : OrthoschemeCone N r a w) (h : ℝ) (x : P) : ℝ :=
  open Classical in
  min h (upSum x o.weight) - min h (upSum x o.weight - o.weight x) +
    (if x = a then h - min h (∑ z, o.weight z) else 0) + (if x = w then min h 0 else 0)

open Classical in
/-- A larger set has at least the weight of a smaller one when both or neither contain the top. -/
theorem sum_ite_le_sum_ite (o : OrthoschemeCone N r a w) {R R' : P → Prop}
    (h : ∀ z, R' z → R z) (hw : R w → R' w) :
    (∑ z, if R' z then o.weight z else 0) ≤ ∑ z, if R z then o.weight z else 0 := by
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (h z h₁) h₂
  · exact o.nonneg z fun e => h₁ (e ▸ hw (e ▸ h₂))
  · exact le_rfl

open Classical in
theorem upSum_sub_eq (o : OrthoschemeCone N r a w) (x : P) :
    upSum x o.weight - o.weight x = ∑ z, if x < z then o.weight z else 0 := by
  have e : ∀ z, (if x < z then o.weight z else 0) =
      (if x ≤ z then o.weight z else 0) - (if z = x then o.weight x else 0) := fun z => by
    rcases eq_or_ne z x with rfl | h
    · simp
    · simp [h, lt_iff_le_and_ne, h.symm]
  simp only [upSum, e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem upSum_top (o : OrthoschemeCone N r a w) : upSum w o.weight = o.weight w := by
  classical
  refine (Finset.sum_eq_single w (fun z _ hz => ?_) (by simp)).trans (if_pos le_rfl)
  split_ifs with h
  · exact by_contra fun h0 => hz (le_antisymm (o.mem z h0).2 h)
  · rfl

omit [Fintype P] in
theorem weight_bot (o : OrthoschemeCone N r a w) : o.weight a = 0 :=
  by_contra fun h => (o.mem a h).1.false

theorem upSum_bot (o : OrthoschemeCone N r a w) : upSum a o.weight = ∑ z, o.weight z := by
  classical
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rfl
  · exact (by_contra fun h0 => h (o.mem z (Ne.symm h0)).1.le)

omit [Fintype P] in
open Classical in
/-- Along a chain the differences of a function of the partial sums telescope. -/
theorem sum_sub_of_isChain (g : ℝ → ℝ) (f : P → ℝ) (T : Finset P)
    (hT : IsChain (· ≤ ·) (T : Set P)) :
    ∑ x ∈ T, (g (∑ z ∈ T, if x ≤ z then f z else 0) - g (∑ z ∈ T, if x < z then f z else 0)) =
      g (∑ z ∈ T, f z) - g 0 := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm⟩ := T.exists_minimal hne
    have hle : ∀ z ∈ T, m ≤ z := fun z hz =>
      (hT.total hm.prop hz).elim id fun h => hm.le_of_le hz h
    have hlow : ∀ x ∈ T.erase m, ¬ x ≤ m := fun x hx h =>
      (Finset.mem_erase.1 hx).1 (le_antisymm h (hle x (Finset.mem_erase.1 hx).2))
    have hrest : ∀ x ∈ T.erase m,
        g (∑ z ∈ T, if x ≤ z then f z else 0) - g (∑ z ∈ T, if x < z then f z else 0) =
          g (∑ z ∈ T.erase m, if x ≤ z then f z else 0) -
            g (∑ z ∈ T.erase m, if x < z then f z else 0) := fun x hx => by
      rw [← Finset.add_sum_erase T (fun z => if x ≤ z then f z else 0) hm.prop,
        ← Finset.add_sum_erase T (fun z => if x < z then f z else 0) hm.prop,
        if_neg (hlow x hx), if_neg fun h => hlow x hx h.le, zero_add, zero_add]
    have h1 : (∑ z ∈ T, if m < z then f z else 0) = ∑ z ∈ T.erase m, f z := by
      rw [← Finset.add_sum_erase T _ hm.prop, if_neg (lt_irrefl m), zero_add]
      exact Finset.sum_congr rfl fun z hz => if_pos
        ((hle z (Finset.mem_erase.1 hz).2).lt_of_ne (Finset.mem_erase.1 hz).1.symm)
    rw [← Finset.add_sum_erase T _ hm.prop, Finset.sum_congr rfl hrest,
      ih _ (Finset.erase_ssubset hm.prop) (hT.mono (by simp)), h1,
      Finset.sum_congr rfl fun z hz => if_pos (hle z hz)]
    ring

/-- Along the interval the differences of a function of the partial sums telescope. -/
theorem sum_upSum_sub (o : OrthoschemeCone N r a w) (g : ℝ → ℝ) :
    ∑ x ∈ lowInterval a w, (g (upSum x o.weight) - g (upSum x o.weight - o.weight x)) =
      g (∑ z, o.weight z) - g 0 := by
  classical
  set T := Finset.univ.filter fun z => o.weight z ≠ 0
  have hsum : ∀ R : P → Prop, (∑ z ∈ T, if R z then o.weight z else 0) =
      ∑ z, if R z then o.weight z else 0 := fun R =>
    Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
      simp [hz]
  have htot : ∑ z ∈ T, o.weight z = ∑ z, o.weight z := Finset.sum_filter_ne_zero _
  have hT := sum_sub_of_isChain g o.weight T (o.chain.mono fun z hz => by simpa [T] using hz)
  simp only [hsum, ← upSum_sub_eq, htot] at hT
  rw [← hT]
  refine (Finset.sum_subset (fun z hz => ?_) fun z _ hz => ?_).symm
  · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp [lowInterval, (o.mem z hz).1.le, (o.mem z hz).2]
  · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
    simp [hz]

theorem sum_upperPart (haw : a ≤ w) (o : OrthoschemeCone N r a w) (h : ℝ) :
    ∑ x ∈ lowInterval a w, upperPart o h x = h := by
  classical
  simp only [upperPart, Finset.sum_add_distrib, sum_upSum_sub o (min h), Finset.sum_ite_eq',
    show a ∈ lowInterval a w by simp [lowInterval, haw],
    show w ∈ lowInterval a w by simp [lowInterval, haw], if_true]
  ring

/-- Below an element with weight put above, all weight is put above. -/
theorem upperPart_eq_of_lt (o : OrthoschemeCone N r a w) (h : ℝ) {x y : P} (hx : x ∈ Icc a w)
    (hy : a < y ∧ y ≤ w) (hxy : x < y) (hU : upperPart o h x ≠ 0) :
    upperPart o h y = o.weight y := by
  classical
  have hxw : x ≠ w := (hxy.trans_le hy.2).ne
  have hox : 0 ≤ o.weight x := o.nonneg x hxw
  have hlt : upSum x o.weight - o.weight x < h := by
    by_contra hle
    apply hU
    rw [upperPart, if_neg hxw, min_eq_left (not_lt.1 hle), min_eq_left (by linarith)]
    split_ifs with e
    · subst e
      rw [min_eq_left]
      · simp
      · rw [← upSum_bot o]
        linarith
    · simp
  have hle : upSum y o.weight ≤ upSum x o.weight - o.weight x := by
    rw [upSum_sub_eq]
    exact sum_ite_le_sum_ite o (fun z hz => hxy.trans_le hz) fun _ => hy.2
  rw [upperPart, if_neg hy.1.ne', min_eq_right (a := h) (by linarith)]
  rcases eq_or_ne y w with rfl | hyw
  · rw [if_pos rfl, upSum_top, sub_self]
    ring
  · rw [if_neg hyw, min_eq_right (by linarith [o.nonneg y hyw])]
    ring

theorem upperPart_mem_Icc (o : OrthoschemeCone N r a w) (h : ℝ) {x : P} (hax : a < x)
    (hxw : x ≠ w) : upperPart o h x ∈ Icc 0 (o.weight x) := by
  have h0 := o.nonneg x hxw
  rw [upperPart, if_neg hax.ne', if_neg hxw, add_zero, add_zero]
  constructor <;>
    rcases le_total h (upSum x o.weight) with h₁ | h₁ <;>
    rcases le_total h (upSum x o.weight - o.weight x) with h₂ | h₂ <;>
    simp [h₁, h₂] <;> linarith

theorem upperPart_le_top (o : OrthoschemeCone N r a w) (h : ℝ) (haw : a ≠ w) :
    upperPart o h w ≤ o.weight w := by
  rw [upperPart, if_neg haw.symm, if_pos rfl, upSum_top, sub_self]
  linarith [min_le_right h (o.weight w)]

theorem upperPart_bot_nonneg (o : OrthoschemeCone N r a w) (h : ℝ) (haw : a ≠ w) :
    0 ≤ upperPart o h a := by
  rw [upperPart, if_pos rfl, if_neg haw, weight_bot, sub_zero, sub_self, zero_add, add_zero,
    sub_nonneg]
  exact min_le_left _ _

theorem upperPart_eq_zero (o : OrthoschemeCone N r a w) (h : ℝ) {x : P} (ha : x ≠ a)
    (hw : x ≠ w) (hx : o.weight x = 0) : upperPart o h x = 0 := by
  rw [upperPart, if_neg ha, if_neg hw, hx, sub_zero, sub_self, add_zero, add_zero]

open Classical in
/-- The weights of `o` with the height `h` inserted. -/
noncomputable def insertWeight (j : P → P) (o : OrthoschemeCone N r a w) (h : ℝ) (z : P) : ℝ :=
  (if a < z ∧ z ≤ w then o.weight z - upperPart o h z else 0) +
    ∑ x ∈ lowInterval a w, if j x = z then upperPart o h x else 0

theorem mem_of_insertWeight_ne_zero {j : P → P} (o : OrthoschemeCone N r a w)
    (h : ℝ) {z : P} (hz : insertWeight j o h z ≠ 0) :
    (a < z ∧ z ≤ w) ∨ z ∈ j '' Icc a w := by
  classical
  by_contra hc
  rw [not_or] at hc
  refine hz ?_
  rw [insertWeight, if_neg hc.1, Finset.sum_eq_zero fun x hx => if_neg fun e =>
    hc.2 ⟨x, by simpa [lowInterval] using hx, e⟩, add_zero]

omit [Fintype P] in
/-- Elements carrying weight of a point of the lower cone, with both ends, are comparable. -/
theorem le_or_le_of_mem (o : OrthoschemeCone N r a w) {x y : P} (hx : x ∈ Icc a w)
    (hy : y ∈ Icc a w) (hx' : x = a ∨ x = w ∨ o.weight x ≠ 0)
    (hy' : y = a ∨ y = w ∨ o.weight y ≠ 0) : x ≤ y ∨ y ≤ x := by
  rcases hx' with rfl | rfl | hx'
  · exact .inl hy.1
  · exact .inr hy.2
  rcases hy' with rfl | rfl | hy'
  · exact .inr hx.1
  · exact .inl hx.2
  exact o.chain.total hx' hy'

namespace IsDoubling

variable {j : P → P} (hj : IsDoubling r a w b j)
include hj

omit [Fintype P] in
/-- The images in the lower interval of the elements of a chain are comparable. -/
theorem le_or_le_of_isChain {C : Set P} (hC : IsChain (· ≤ ·) C) {x y : P} (hx : x ∈ Icc a w)
    (hy : y ∈ Icc a w) (hx' : x ∈ C ∨ j x ∈ C) (hy' : y ∈ C ∨ j y ∈ C) : x ≤ y ∨ y ≤ x := by
  rcases hx' with h | h <;> rcases hy' with h' | h'
  · exact hC.total h h'
  · refine (hC.total h h').imp (hj.le_map_iff x hx y hy).1 fun e => ?_
    exact absurd e (hj.not_map_le y hy x hx)
  · refine (hC.total h h').imp (fun e => ?_) (hj.le_map_iff y hy x hx).1
    exact absurd e (hj.not_map_le x hx y hy)
  · exact (hC.total h h').imp (hj.map_le_map_iff x hx y hy).1 (hj.map_le_map_iff y hy x hx).1

open Classical in
/-- The projection to the cone of the lower interval. -/
noncomputable def proj (p : OrthoschemeCone N r a b) : OrthoschemeCone N r a w where
  weight z := if a < z ∧ z ≤ w then p.weight z + p.weight (j z) else 0
  mem z hz := of_not_not fun h => hz (if_neg h)
  chain x hx y hy _ := by
    simp only [mem_support, ne_eq, ite_eq_right_iff, not_forall] at hx hy
    obtain ⟨hx₁, hx₂⟩ := hx
    obtain ⟨hy₁, hy₂⟩ := hy
    refine hj.le_or_le_of_isChain p.chain ⟨hx₁.1.le, hx₁.2⟩ ⟨hy₁.1.le, hy₁.2⟩ ?_ ?_
    · exact not_and_or.1 fun h => hx₂ (by rw [h.1, h.2, add_zero])
    · exact not_and_or.1 fun h => hy₂ (by rw [h.1, h.2, add_zero])
  nonneg z hz := by
    split_ifs with h
    · have hw : w ∈ Icc a w := ⟨hj.le_top, le_rfl⟩
      have hzw : z ∈ Icc a w := ⟨h.1.le, h.2⟩
      refine add_nonneg (p.nonneg z ?_) (p.nonneg (j z) ?_) <;> rw [← hj.map_top]
      · exact hj.ne_map hzw hw
      · exact fun e => hz (hj.injOn hzw hw e)
    · exact le_rfl

open Classical in
/-- In the doubled interval the weight from `j a` on is the weight on the image. -/
theorem upSum_map_bot {p : OrthoschemeCone N r a b}
    (hp : support p.weight ⊆ Icc a w ∪ j '' Icc a w) :
    upSum (j a) p.weight = ∑ x ∈ lowInterval a w, p.weight (j x) := by
  have ha : a ∈ Icc a w := ⟨le_rfl, hj.le_top⟩
  rw [upSum, hj.sum_eq fun z hz => hp fun h0 => hz (by simp [h0])]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ∈ Icc a w := by simpa [lowInterval] using hx
  rw [if_neg (hj.not_map_le a ha x hx'), if_pos ((hj.map_le_map_iff a ha x hx').2 hx'.1), zero_add]

omit [Fintype P] in
/-- Projections keep points in one chamber. -/
theorem joined_proj {p q : OrthoschemeCone N r a b} (h : Joined p q) :
    Joined (hj.proj p) (hj.proj q) := by
  classical
  have key : ∀ z ∈ support (hj.proj p).weight ∪ support (hj.proj q).weight, z ∈ Icc a w ∧
      (z ∈ support p.weight ∪ support q.weight ∨ j z ∈ support p.weight ∪ support q.weight) := by
    intro z hz
    simp only [mem_union, mem_support, proj, ne_eq, ite_eq_right_iff, not_forall] at hz ⊢
    rcases hz with ⟨h', hz⟩ | ⟨h', hz⟩
    · exact ⟨⟨h'.1.le, h'.2⟩,
        (not_and_or.1 fun e => hz (by rw [e.1, e.2, add_zero])).imp Or.inl Or.inl⟩
    · exact ⟨⟨h'.1.le, h'.2⟩,
        (not_and_or.1 fun e => hz (by rw [e.1, e.2, add_zero])).imp Or.inr Or.inr⟩
  exact fun x hx y hy _ =>
    hj.le_or_le_of_isChain h (key x hx).1 (key y hy).1 (key x hx).2 (key y hy).2

/-- In a chamber of the doubled interval the projection and the height give the distance. -/
theorem sq_norm_vec_sub (hr : StrictMono r) (hN : ∀ z, r z ≤ N) {p q : OrthoschemeCone N r a b}
    (h : Joined p q) (hp : support p.weight ⊆ Icc a w ∪ j '' Icc a w)
    (hq : support q.weight ⊆ Icc a w ∪ j '' Icc a w) :
    ‖vec p - vec q‖ ^ 2 = ‖vec (hj.proj p) - vec (hj.proj q)‖ ^ 2 +
      (upSum (j a) p.weight - upSum (j a) q.weight) ^ 2 := by
  classical
  set d : P → ℝ := fun z => p.weight z - q.weight z with hd
  have hdC : ∀ z, d z ≠ 0 → z ∈ support p.weight ∪ support q.weight := fun z hz => by
    by_contra hc
    simp only [mem_union, mem_support, not_or, not_not] at hc
    simp [hd, hc.1, hc.2] at hz
  have hdS : ∀ z, d z ≠ 0 → z ∈ Icc a w ∪ j '' Icc a w := fun z hz =>
    (hdC z hz).elim (@hp z) (@hq z)
  set e : P → ℝ := fun z => (hj.proj p).weight z - (hj.proj q).weight z
  have he : ∀ z, e z ≠ 0 → z ∈ Icc a w ∪ j '' Icc a w := fun z hz => by
    by_contra hc
    have h0 : ∀ o : OrthoschemeCone N r a b, (hj.proj o).weight z = 0 := fun o => by
      by_contra h'
      exact hc (.inl ⟨((hj.proj o).mem z h').1.le, ((hj.proj o).mem z h').2⟩)
    simp [e, h0] at hz
  have hej : ∀ x ∈ lowInterval a w, e (j x) = 0 := fun x hx => by
    have h' : ¬ j x ≤ w := hj.not_map_le x (by simpa [lowInterval] using hx) w ⟨hj.le_top, le_rfl⟩
    simp [e, proj, h']
  have hdouble : ∀ g : P → ℝ, (∀ z, g z ≠ 0 → z ∈ Icc a w ∪ j '' Icc a w) →
      (∑ z, ∑ y, g z * g y * ((min (r z) (r y) - r a : ℕ) : ℝ)) =
        ∑ x ∈ lowInterval a w, ∑ y ∈ lowInterval a w,
          (g x * g y * ((min (r x) (r y) - r a : ℕ) : ℝ) +
            g x * g (j y) * ((min (r x) (r (j y)) - r a : ℕ) : ℝ) +
            (g (j x) * g y * ((min (r (j x)) (r y) - r a : ℕ) : ℝ) +
              g (j x) * g (j y) * ((min (r (j x)) (r (j y)) - r a : ℕ) : ℝ))) := fun g hg => by
    rw [hj.sum_eq fun z hz => hg z fun h0 => hz (by simp [h0])]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hj.sum_eq fun y hy => hg y fun h0 => hy (by simp [h0]),
      hj.sum_eq fun y hy => hg y fun h0 => hy (by simp [h0]), ← Finset.sum_add_distrib]
  rw [sq_norm_vec_sub_eq_sum hN, sq_norm_vec_sub_eq_sum hN, hj.upSum_map_bot hp,
    hj.upSum_map_bot hq, ← Finset.sum_sub_distrib, sq (∑ x ∈ _, _), Finset.sum_mul_sum,
    hdouble d hdS, hdouble e he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [hej x hx, hej y hy, mul_zero, zero_mul, add_zero]
  have hx' : x ∈ Icc a w := by simpa [lowInterval] using hx
  have hy' : y ∈ Icc a w := by simpa [lowInterval] using hy
  rw [hj.rank_map x hx', hj.rank_map y hy']
  have hax := hr.monotone hx'.1
  have hay := hr.monotone hy'.1
  -- mixed terms only occur with the lower element below
  have mixed : ∀ {s t}, s ∈ Icc a w → t ∈ Icc a w → d s * d (j t) ≠ 0 →
      min (r s) (r t + 1) = min (r s) (r t) := fun {s t} hs ht hne => by
    have hst : s ≤ t := by
      rcases h.total (hdC s (left_ne_zero_of_mul hne)) (hdC (j t) (right_ne_zero_of_mul hne))
        with h' | h'
      · exact (hj.le_map_iff s hs t ht).1 h'
      · exact absurd h' (hj.not_map_le t ht s hs)
    have := hr.monotone hst
    omega
  have e₁ : d x * d (j y) * ((min (r x) (r y + 1) - r a : ℕ) : ℝ) =
      d x * d (j y) * ((min (r x) (r y) - r a : ℕ) : ℝ) := by
    by_cases h0 : d x * d (j y) = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [mixed hx' hy' h0]
  have e₂ : d (j x) * d y * ((min (r x + 1) (r y) - r a : ℕ) : ℝ) =
      d (j x) * d y * ((min (r x) (r y) - r a : ℕ) : ℝ) := by
    by_cases h0 : d (j x) * d y = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [min_comm, mixed hy' hx' (by rwa [mul_comm]), min_comm]
  have e₃ : ((min (r x + 1) (r y + 1) - r a : ℕ) : ℝ) =
      ((min (r x) (r y) - r a : ℕ) : ℝ) + 1 := by
    rw [← Nat.cast_add_one]
    congr 1
    omega
  have e₄ : e x * e y * ((min (r x) (r y) - r a : ℕ) : ℝ) =
      (d x + d (j x)) * (d y + d (j y)) * ((min (r x) (r y) - r a : ℕ) : ℝ) := by
    rcases hx'.1.eq_or_lt with rfl | hax'
    · simp [min_eq_left hay]
    rcases hy'.1.eq_or_lt with rfl | hay'
    · simp [min_eq_right hax]
    simp only [e, hd, proj, hax', hx'.2, hay', hy'.2, and_self, if_true]
    ring
  rw [e₁, e₂, e₃, e₄]
  simp only [hd]
  ring

theorem insertWeight_low (o : OrthoschemeCone N r a w) (h : ℝ) {x : P} (hx : a < x ∧ x ≤ w) :
    insertWeight j o h x = o.weight x - upperPart o h x := by
  classical
  rw [insertWeight, if_pos hx, Finset.sum_eq_zero fun y hy => if_neg fun e =>
    hj.ne_map ⟨hx.1.le, hx.2⟩ (by simpa [lowInterval] using hy) e.symm, add_zero]

theorem insertWeight_map (o : OrthoschemeCone N r a w) (h : ℝ) {x : P} (hx : x ∈ Icc a w) :
    insertWeight j o h (j x) = upperPart o h x := by
  classical
  rw [insertWeight, if_neg fun e => hj.not_map_le x hx w ⟨hj.le_top, le_rfl⟩ e.2, zero_add,
    Finset.sum_eq_single x _ fun hn => absurd (by simp [lowInterval, hx.1, hx.2]) hn, if_pos rfl]
  exact fun y hy hne => if_neg fun e => hne (hj.injOn (by simpa [lowInterval] using hy) hx e)

/-- The point of the doubled interval over `o` at height `h`. -/
noncomputable def insertHeight (o : OrthoschemeCone N r a w) (h : ℝ) :
    OrthoschemeCone N r a b where
  weight := insertWeight j o h
  mem z hz := by
    rcases mem_of_insertWeight_ne_zero o h hz with h' | ⟨x, hx, rfl⟩
    · exact ⟨h'.1, h'.2.trans (((hj.le_map_iff w ⟨hj.le_top, le_rfl⟩ w ⟨hj.le_top, le_rfl⟩).2
        le_rfl).trans_eq hj.map_top)⟩
    · exact hj.map_mem hx
  chain := by
    have hlow : ∀ {x}, a < x ∧ x ≤ w → insertWeight j o h x ≠ 0 →
        upperPart o h x ≠ o.weight x ∧ (x = a ∨ x = w ∨ o.weight x ≠ 0) := fun {x} hx hne => by
      rw [hj.insertWeight_low o h hx, sub_ne_zero] at hne
      refine ⟨hne.symm, or_iff_not_imp_left.2 fun ha => or_iff_not_imp_left.2 fun hw h0 => ?_⟩
      exact hne (h0.trans (upperPart_eq_zero o h ha hw h0).symm)
    have hup : ∀ {x}, x ∈ Icc a w → insertWeight j o h (j x) ≠ 0 →
        upperPart o h x ≠ 0 ∧ (x = a ∨ x = w ∨ o.weight x ≠ 0) := fun {x} hx hne => by
      rw [hj.insertWeight_map o h hx] at hne
      refine ⟨hne, or_iff_not_imp_left.2 fun ha => or_iff_not_imp_left.2 fun hw h0 => ?_⟩
      exact hne (upperPart_eq_zero o h ha hw h0)
    have key : ∀ {x y}, a < x ∧ x ≤ w → y ∈ Icc a w → insertWeight j o h x ≠ 0 →
        insertWeight j o h (j y) ≠ 0 → x ≤ j y := fun {x y} hx hy hx' hy' => by
      rcases le_or_le_of_mem o ⟨hx.1.le, hx.2⟩ hy (hlow hx hx').2 (hup hy hy').2 with e | e
      · exact (hj.le_map_iff x ⟨hx.1.le, hx.2⟩ y hy).2 e
      rcases e.eq_or_lt with rfl | hlt
      · exact (hj.le_map_iff y hy y hy).2 le_rfl
      · exact absurd (upperPart_eq_of_lt o h hy hx hlt (hup hy hy').1) (hlow hx hx').1
    intro z hz y hy _
    rcases mem_of_insertWeight_ne_zero o h hz with h₁ | ⟨z, hzw, rfl⟩ <;>
      rcases mem_of_insertWeight_ne_zero o h hy with h₂ | ⟨y, hyw, rfl⟩
    · exact le_or_le_of_mem o ⟨h₁.1.le, h₁.2⟩ ⟨h₂.1.le, h₂.2⟩ (hlow h₁ hz).2 (hlow h₂ hy).2
    · exact .inl (key h₁ hyw hz hy)
    · exact .inr (key h₂ hzw hy hz)
    · exact (le_or_le_of_mem o hzw hyw (hup hzw hz).2 (hup hyw hy).2).imp
        (hj.map_le_map_iff z hzw y hyw).2 (hj.map_le_map_iff y hyw z hzw).2
  nonneg z hz := by
    by_contra hneg
    rw [not_le] at hneg
    rcases mem_of_insertWeight_ne_zero o h hneg.ne with h' | ⟨x, hx, rfl⟩
    · rw [hj.insertWeight_low o h h'] at hneg
      rcases eq_or_ne z w with rfl | hzw
      · linarith [upperPart_le_top o h h'.1.ne]
      · linarith [(upperPart_mem_Icc o h h'.1 hzw).2]
    · rw [hj.insertWeight_map o h hx] at hneg
      have hxw : x ≠ w := fun e => hz (e ▸ hj.map_top)
      rcases hx.1.eq_or_lt with rfl | hax
      · linarith [upperPart_bot_nonneg o h hxw]
      · linarith [(upperPart_mem_Icc o h hax hxw).1]

theorem proj_insertHeight (o : OrthoschemeCone N r a w) (h : ℝ) :
    hj.proj (hj.insertHeight o h) = o := by
  classical
  refine OrthoschemeCone.ext (funext fun z => ?_)
  simp only [proj, insertHeight]
  split_ifs with h'
  · rw [hj.insertWeight_low o h h', hj.insertWeight_map o h ⟨h'.1.le, h'.2⟩, sub_add_cancel]
  · exact (by_contra fun h0 => h' (o.mem z (Ne.symm h0)))

theorem support_insertHeight (o : OrthoschemeCone N r a w) (h : ℝ) :
    support (hj.insertHeight o h).weight ⊆ Icc a w ∪ j '' Icc a w := fun _ hz =>
  (mem_of_insertWeight_ne_zero o h hz).imp_left fun h' => ⟨h'.1.le, h'.2⟩

theorem upSum_insertHeight (o : OrthoschemeCone N r a w) (h : ℝ) :
    upSum (j a) (hj.insertHeight o h).weight = h := by
  refine (hj.upSum_map_bot (hj.support_insertHeight o h)).trans
    ((Finset.sum_congr rfl fun x hx => ?_).trans (sum_upperPart hj.le_top o h))
  exact hj.insertWeight_map o h (by simpa [lowInterval] using hx)

open Classical in
/-- On an upper set the least of the height and the projected weight is the weight above. -/
theorem min_upSum {p : OrthoschemeCone N r a b}
    (hp : support p.weight ⊆ Icc a w ∪ j '' Icc a w) {R : P → Prop} (hRa : ∀ z, R z → a < z)
    (hRw : R w) (hR : ∀ x y, x ≤ y → R x → R y) :
    min (upSum (j a) p.weight) (∑ z, if R z then (hj.proj p).weight z else 0) =
      ∑ x ∈ lowInterval a w, if R x then p.weight (j x) else 0 := by
  set U := ∑ x ∈ lowInterval a w, if R x then p.weight (j x) else 0
  set L := ∑ x ∈ lowInterval a w, if R x then p.weight x else 0
  have hmem : ∀ {x}, x ∈ lowInterval a w ↔ x ∈ Icc a w := fun {x} => by simp [lowInterval]
  have hw : w ∈ Icc a w := ⟨hj.le_top, le_rfl⟩
  have hsum : (∑ z, if R z then (hj.proj p).weight z else 0) = U + L := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ (lowInterval a w))]
    · refine Finset.sum_congr rfl fun z hz => ?_
      split_ifs with hR'
      · rw [proj]
        simp [hRa z hR', (hmem.1 hz).2, add_comm]
      · simp
    · intro z _ hz
      split_ifs with hR'
      · exact if_neg fun h => hz (hmem.2 ⟨h.1.le, h.2⟩)
      · rfl
  have hU : upSum (j a) p.weight - U =
      ∑ x ∈ lowInterval a w, if R x then 0 else p.weight (j x) := by
    rw [hj.upSum_map_bot hp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hpos : ∀ x ∈ lowInterval a w, 0 ≤ if R x then 0 else p.weight (j x) := fun x hx => by
    split_ifs with hR'
    · exact le_rfl
    · refine p.nonneg _ fun e => hR' ?_
      rwa [hj.injOn (hmem.1 hx) hw (e.trans hj.map_top.symm)]
  have hlow : ∀ x ∈ lowInterval a w, 0 ≤ if R x then p.weight x else 0 := fun x hx => by
    split_ifs
    · exact p.nonneg x (hj.map_top ▸ hj.ne_map (hmem.1 hx) hw)
    · exact le_rfl
  have hL : 0 ≤ L := Finset.sum_nonneg hlow
  have hh : U ≤ upSum (j a) p.weight := sub_nonneg.1 (hU ▸ Finset.sum_nonneg hpos)
  rw [hsum]
  rcases hL.eq_or_lt with h0 | h0
  · rw [← h0, add_zero, min_eq_right hh]
  suffices upSum (j a) p.weight = U by rw [this, min_eq_left (by linarith)]
  refine sub_eq_zero.1 (hU.trans (Finset.sum_eq_zero fun x hx => ?_))
  split_ifs with hR'
  · rfl
  by_contra hne
  obtain ⟨l, hl, hl'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0.ne'
  rw [ne_eq, ite_eq_right_iff, not_forall] at hl'
  obtain ⟨hRl, hpl⟩ := hl'
  rcases p.chain.total (mem_support.2 hpl) (mem_support.2 hne) with h' | h'
  · exact hR' (hR l x ((hj.le_map_iff l (hmem.1 hl) x (hmem.1 hx)).1 h') hRl)
  · exact hj.not_map_le x (hmem.1 hx) l (hmem.1 hl) h'

/-- A point of the doubled interval is inserted at its height over its projection. -/
theorem insertHeight_proj {p : OrthoschemeCone N r a b}
    (hp : support p.weight ⊆ Icc a w ∪ j '' Icc a w) :
    hj.insertHeight (hj.proj p) (upSum (j a) p.weight) = p := by
  classical
  have hmem : ∀ {x}, x ∈ lowInterval a w ↔ x ∈ Icc a w := fun {x} => by simp [lowInterval]
  have hup : ∀ {x}, x ∈ Icc a w →
      upperPart (hj.proj p) (upSum (j a) p.weight) x = p.weight (j x) := fun {x} hx => by
    rcases eq_or_ne a w with rfl | haw
    · obtain rfl : x = a := le_antisymm hx.2 hx.1
      have h0 : ∀ z, (hj.proj p).weight z = 0 := fun z =>
        if_neg fun e => (e.1.trans_le e.2).false
      have hl : lowInterval x x = {x} := by ext; simp [lowInterval]
      rw [hj.upSum_map_bot hp, hl, Finset.sum_singleton]
      simp [upperPart, h0, upSum]
    rcases hx.1.eq_or_lt with rfl | hax
    · rw [upperPart, if_pos rfl, if_neg haw, weight_bot, sub_zero, sub_self, zero_add, add_zero,
        ← upSum_bot]
      have := hj.min_upSum hp (R := (a < ·)) (fun _ h => h)
        (lt_of_le_of_ne hj.le_top haw) fun _ _ h h' => h'.trans_le h
      rw [show upSum a (hj.proj p).weight = ∑ z, if a < z then (hj.proj p).weight z else 0 by
        rw [← upSum_sub_eq, weight_bot, sub_zero], this, hj.upSum_map_bot hp,
        ← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single a (fun z hz hne => ?_) fun hn => absurd (hmem.2 hx) hn).trans ?_
      · rw [if_pos ((hmem.1 hz).1.lt_of_ne hne.symm), sub_self]
      · simp
    rw [upperPart, if_neg hax.ne', add_zero, upSum_sub_eq]
    have h₁ := hj.min_upSum hp (R := (x ≤ ·)) (fun _ h => hax.trans_le h) hx.2
      fun _ _ h h' => le_trans h' h
    rw [← upSum] at h₁
    rcases eq_or_ne x w with rfl | hxw
    · rw [if_pos rfl, h₁, Finset.sum_eq_zero (s := Finset.univ) fun z _ => ?_, sub_add_cancel]
      · refine (Finset.sum_eq_single x (fun z hz hne => if_neg fun h => hne ?_) ?_).trans
          (if_pos le_rfl)
        · exact le_antisymm (hmem.1 hz).2 h
        · exact fun hn => absurd (hmem.2 hx) hn
      · split_ifs with h
        · exact if_neg fun e => (h.trans_le e.2).false
        · rfl
    · rw [if_neg hxw, add_zero, h₁, hj.min_upSum hp (fun _ h => hax.trans h)
        (lt_of_le_of_ne hx.2 hxw) (fun _ _ h h' => h'.trans_le h), ← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single x (fun z _ hne => ?_) fun hn => absurd (hmem.2 hx) hn).trans ?_
      · simp [lt_iff_le_and_ne, hne.symm]
      · simp
  refine OrthoschemeCone.ext (funext fun z => ?_)
  by_cases hz : (a < z ∧ z ≤ w) ∨ z ∈ j '' Icc a w
  · rcases hz with hz | ⟨x, hx, rfl⟩
    · simp only [insertHeight, hj.insertWeight_low _ _ hz, hup ⟨hz.1.le, hz.2⟩]
      simp [proj, hz]
    · simp only [insertHeight, hj.insertWeight_map _ _ hx, hup hx]
  · have h0 : p.weight z = 0 := by
      by_contra hne
      refine hz ((hp hne).imp_left fun h => ⟨h.1.lt_of_ne fun e => ?_, h.2⟩)
      exact (p.mem z hne).1.ne e
    rw [h0]
    exact by_contra fun hne => hz (mem_of_insertWeight_ne_zero _ _ hne)

/-- Inserting heights does not increase distances beyond those of the product. -/
theorem dist_insertHeight_le (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hQ : HasGeodesics (OrthoschemeCone N r a w)) (o o' : OrthoschemeCone N r a w) (h h' : ℝ) :
    dist (hj.insertHeight o h) (hj.insertHeight o' h') ≤
      √(dist o o' ^ 2 + (h - h') ^ 2) := by
  classical
  obtain ⟨η, hη0, hη1, hη⟩ := hQ o o'
  set H : ℝ → OrthoschemeCone N r a b := fun t => hj.insertHeight (η t) ((1 - t) * h + t * h')
  have e0 : H 0 = hj.insertHeight o h := by simp [H, hη0]
  have e1 : H 1 = hj.insertHeight o' h' := by simp [H, hη1]
  rw [← e0, ← e1]
  have hw : ∀ z, ContinuousOn (fun t => (η t).weight z) (Icc 0 1) := fun z =>
    (continuous_weight hr hN z).comp_continuousOn
      (LipschitzOnWith.of_dist_le_mul (K := ⟨dist o o', dist_nonneg⟩) fun u hu t ht => by
        rw [hη u hu t ht, Real.dist_eq]; rfl).continuousOn
  have hUp : ∀ x, ContinuousOn (fun t => upperPart (η t) ((1 - t) * h + t * h') x) (Icc 0 1) :=
    fun x => by
      have hh : ContinuousOn (fun t : ℝ => (1 - t) * h + t * h') (Icc 0 1) := by fun_prop
      have hs : ContinuousOn (fun t => upSum x (η t).weight) (Icc 0 1) :=
        continuousOn_finsetSum _ fun z _ => by
          split_ifs <;> [exact hw z; exact continuousOn_const]
      refine (((hh.inf hs).sub (hh.inf (hs.sub (hw x)))).add ?_).add ?_ <;> split_ifs
      exacts [hh.sub (hh.inf (continuousOn_finsetSum _ fun z _ => hw z)), continuousOn_const,
        hh.inf continuousOn_const, continuousOn_const]
  have hH : ∀ z, ContinuousOn (fun t => (H t).weight z) (Icc 0 1) := fun z => by
    refine ContinuousOn.add ?_ (continuousOn_finsetSum _ fun x _ => ?_) <;> split_ifs
    exacts [(hw z).sub (hUp z), continuousOn_const, hUp x, continuousOn_const]
  set A : Finset P → Set ℝ := fun C => {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ z ∉ C, (H t).weight z = 0}
  have := dist_le_of_finite_closed_cover (γ := H) (v := √(dist o o' ^ 2 + (h - h') ^ 2))
    (Finset.univ.filter fun C : Finset P => IsChain (· ≤ ·) (C : Set P)) A ?_ ?_ zero_le_one ?_
  · simpa using this
  · intro C _
    have : A C = Icc 0 1 ∩ ⋂ z, {t | t ∈ Icc (0 : ℝ) 1 ∧ (z ∉ C → (H t).weight z = 0)} := by
      ext t
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun z => ⟨h.1, h.2 z⟩⟩, fun h => ⟨h.1, fun z => (h.2 z).2⟩⟩
    rw [this]
    refine isClosed_Icc.inter (isClosed_iInter fun z => ?_)
    by_cases hz : z ∈ C
    · simpa [hz, Icc_def] using isClosed_Icc (a := (0 : ℝ)) (b := 1)
    · simpa [hz, inter_def] using (hH z).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ)))
  · intro C hC u hu t ht hut
    have hj' : Joined (H u) (H t) := (Finset.mem_filter.1 hC).2.mono (union_subset
      (fun z hz => by_contra fun h => hz (hu.2 z h))
      (fun z hz => by_contra fun h => hz (ht.2 z h)))
    have e := hj.sq_norm_vec_sub hr hN hj' (hj.support_insertHeight _ _)
      (hj.support_insertHeight _ _)
    simp only [H, proj_insertHeight, upSum_insertHeight] at e
    rw [dist_eq_of_joined hj', ← Real.sqrt_sq (norm_nonneg _), e, ← abs_of_nonneg
      (sub_nonneg.2 hut), ← Real.sqrt_sq_eq_abs (t - u), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_vec_sub_le_dist (η u) (η t)) 2
    rw [hη u hu.1 t ht.1, mul_pow, sq_abs] at h₁
    linarith
  · intro t ht
    refine ⟨Finset.univ.filter fun z => (H t).weight z ≠ 0, ?_, ht, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter]
    exact (H t).chain

/-- In a doubled interval the distance is at most that of the product. -/
theorem dist_le (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hQ : HasGeodesics (OrthoschemeCone N r a w)) {p q : OrthoschemeCone N r a b}
    (hp : support p.weight ⊆ Icc a w ∪ j '' Icc a w)
    (hq : support q.weight ⊆ Icc a w ∪ j '' Icc a w) :
    dist p q ≤ √(dist (hj.proj p) (hj.proj q) ^ 2 +
      (upSum (j a) p.weight - upSum (j a) q.weight) ^ 2) := by
  have := hj.dist_insertHeight_le hr hN hQ (hj.proj p) (hj.proj q) (upSum (j a) p.weight)
    (upSum (j a) q.weight)
  rwa [hj.insertHeight_proj hp, hj.insertHeight_proj hq] at this

/-- Halfway along a short geodesic the projection and the height are halfway. -/
theorem isMidpoint_proj (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hQ : HasGeodesics (OrthoschemeCone N r a w)) {y p q : OrthoschemeCone N r a b} {d : ℝ}
    (hy : support y.weight ⊆ Icc a w ∪ j '' Icc a w)
    (hp : support p.weight ⊆ Icc a w ∪ j '' Icc a w)
    (hq : support q.weight ⊆ Icc a w ∪ j '' Icc a w) (hyp : Joined y p) (hyq : Joined y q)
    (dp : dist y p = d) (dq : dist y q = d) (dpq : dist p q = 2 * d) :
    IsMidpoint (hj.proj y) (hj.proj p) (hj.proj q) ∧
      2 * upSum (j a) y.weight = upSum (j a) p.weight + upSum (j a) q.weight := by
  have hprod : ∀ {o}, Joined y o → support o.weight ⊆ Icc a w ∪ j '' Icc a w →
      dist y o ^ 2 = dist (hj.proj y) (hj.proj o) ^ 2 +
        (upSum (j a) y.weight - upSum (j a) o.weight) ^ 2 := fun {o} ho ho' => by
    rw [dist_eq_of_joined ho, dist_eq_of_joined (hj.joined_proj ho),
      hj.sq_norm_vec_sub hr hN ho hy ho']
  have e₁ := hprod hyp hp
  have e₂ := hprod hyq hq
  rw [dp] at e₁
  rw [dq] at e₂
  have hd : 0 ≤ d := dp ▸ dist_nonneg
  have e₃ := hj.dist_le hr hN hQ hp hq
  rw [dpq, Real.le_sqrt (mul_nonneg zero_le_two hd) (by positivity)] at e₃
  have htri := pow_le_pow_left₀ dist_nonneg
    (dist_triangle (hj.proj p) (hj.proj y) (hj.proj q)) 2
  rw [dist_comm (hj.proj p) (hj.proj y)] at htri
  set D₁ := dist (hj.proj y) (hj.proj p)
  set D₂ := dist (hj.proj y) (hj.proj q)
  set D := dist (hj.proj p) (hj.proj q)
  have hD : D₁ = D₂ := by
    nlinarith [sq_nonneg (D₁ - D₂),
      sq_nonneg ((upSum (j a) p.weight - upSum (j a) y.weight) -
        (upSum (j a) y.weight - upSum (j a) q.weight))]
  have hh : 2 * upSum (j a) y.weight = upSum (j a) p.weight + upSum (j a) q.weight := by
    nlinarith [sq_nonneg (D₁ - D₂),
      sq_nonneg ((upSum (j a) p.weight - upSum (j a) y.weight) -
        (upSum (j a) y.weight - upSum (j a) q.weight))]
  have hDD : D = D₁ + D₂ := by
    refine le_antisymm ?_ (le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_)
    · exact (dist_triangle _ (hj.proj y) _).trans_eq (by rw [dist_comm])
    · nlinarith [sq_nonneg (D₁ - D₂)]
  refine ⟨⟨?_, ?_⟩, hh⟩
  · rw [dist_comm]; linarith
  · linarith

/-- **Two local geodesics inside a doubled interval with the same ends are equal**, when the cone
of the lower interval is CAT(0). -/
theorem eq_of_isLocalGeodesicOn (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hQ : HasGeodesics (OrthoschemeCone N r a w))
    (hQ' : IsCATZeroSet (univ : Set (OrthoschemeCone N r a w)))
    {γ γ' : ℝ → OrthoschemeCone N r a b} {v v' : ℝ}
    (hγ : IsLocalGeodesicOn γ v (Icc 0 1)) (hγ' : IsLocalGeodesicOn γ' v' (Icc 0 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, support (γ t).weight ⊆ Icc a w ∪ j '' Icc a w)
    (hS' : ∀ t ∈ Icc (0 : ℝ) 1, support (γ' t).weight ⊆ Icc a w ∪ j '' Icc a w)
    (h₀ : γ 0 = γ' 0) (h₁ : γ 1 = γ' 1) : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ' t := by
  have hcont : ∀ {δ : ℝ → OrthoschemeCone N r a b} {c : ℝ}, IsLocalGeodesicOn δ c (Icc 0 1) →
      ContinuousOn δ (Icc 0 1) := fun {δ c} hδ t ht => by
    obtain ⟨e, he, he'⟩ := hδ t ht
    refine Metric.continuousWithinAt_iff.2 fun ε hε =>
      ⟨min e (ε / (|c| + 1)), lt_min he (by positivity), fun u hu hut => ?_⟩
    have hu' : u ∈ Icc 0 1 ∩ ball t e := ⟨hu, hut.trans_le (min_le_left _ _)⟩
    have hv := (lt_div_iff₀ (by positivity : (0 : ℝ) < |c| + 1)).1
      (hut.trans_le (min_le_right _ _))
    rw [he' u hu' t ⟨ht, mem_ball_self he⟩, ← Real.dist_eq]
    nlinarith [le_abs_self c, dist_nonneg (x := u) (y := t)]
  have hproj : ∀ {δ : ℝ → OrthoschemeCone N r a b}, ContinuousOn δ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, support (δ t).weight ⊆ Icc a w ∪ j '' Icc a w) →
      ContinuousOn (fun t => hj.proj (δ t)) (Icc 0 1) := fun {δ} hδ hδS t ht => by
    obtain ⟨η, hη, hη'⟩ := exists_forall_joined hr hN (δ t)
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    obtain ⟨e, he, he'⟩ := Metric.continuousWithinAt_iff.1 (hδ t ht) (min η ε) (lt_min hη hε)
    refine ⟨e, he, fun u hu hut => ?_⟩
    have hd := lt_min_iff.1 (he' hu hut)
    rw [dist_comm (δ u)] at hd
    have hjo := hη' _ hd.1
    rw [dist_comm, dist_eq_of_joined (hj.joined_proj hjo)]
    rw [dist_eq_of_joined hjo] at hd
    refine lt_of_le_of_lt ?_ hd.2
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [hj.sq_norm_vec_sub hr hN hjo (hδS t ht) (hδS u hu)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hmid : ∀ {δ : ℝ → OrthoschemeCone N r a b} {c : ℝ}, IsLocalGeodesicOn δ c (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, support (δ t).weight ⊆ Icc a w ∪ j '' Icc a w) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ e in 𝓝[>] (0 : ℝ),
        IsMidpoint (hj.proj (δ t)) (hj.proj (δ (t - e))) (hj.proj (δ (t + e))) ∧
          2 * upSum (j a) (δ t).weight =
            upSum (j a) (δ (t - e)).weight + upSum (j a) (δ (t + e)).weight := by
    intro δ c hδ hδS t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    obtain ⟨e₀, he₀, hloc⟩ := hδ t htI
    obtain ⟨η, hη, hη'⟩ := exists_forall_joined hr hN (δ t)
    have hsmall : (0 : ℝ) < min (min e₀ (η / (|c| + 1))) (min t (1 - t)) :=
      lt_min (lt_min he₀ (by positivity)) (lt_min ht.1 (sub_pos.2 ht.2))
    filter_upwards [Ioo_mem_nhdsGT hsmall] with e he
    simp only [mem_Ioo, lt_min_iff] at he
    obtain ⟨hpos, ⟨hee₀, heη⟩, het, het'⟩ := he
    have heη' := (lt_div_iff₀ (by positivity : (0 : ℝ) < |c| + 1)).1 heη
    have m₀ : t ∈ Icc 0 1 ∩ ball t e₀ := ⟨htI, mem_ball_self he₀⟩
    have m₁ : t - e ∈ Icc 0 1 ∩ ball t e₀ :=
      ⟨⟨by linarith, by linarith [ht.2]⟩, by
        rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hpos]; exact hee₀⟩
    have m₂ : t + e ∈ Icc 0 1 ∩ ball t e₀ :=
      ⟨⟨by linarith [ht.1], by linarith⟩, by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]; exact hee₀⟩
    have d₁ : dist (δ t) (δ (t - e)) = c * e := by
      rw [hloc t m₀ _ m₁, sub_sub_cancel, abs_of_pos hpos]
    have d₂ : dist (δ t) (δ (t + e)) = c * e := by
      rw [hloc t m₀ _ m₂, show t - (t + e) = -e by ring, abs_neg, abs_of_pos hpos]
    have hce : c * e < η := by nlinarith [le_abs_self c]
    refine hj.isMidpoint_proj hr hN hQ (hδS t htI) (hδS _ m₁.1) (hδS _ m₂.1)
      (hη' _ (d₁.trans_lt hce)) (hη' _ (d₂.trans_lt hce)) d₁ d₂ ?_
    rw [hloc _ m₁ _ m₂, show t - e - (t + e) = -(2 * e) by ring, abs_neg,
      abs_of_pos (by positivity)]
    ring
  intro t ht
  have hdist : dist (hj.proj (γ t)) (hj.proj (γ' t)) ≤ 0 := by
    have := le_chord_of_eventually_midpoint_convex
      (f := fun s => dist (hj.proj (γ s)) (hj.proj (γ' s)))
      (continuous_dist.comp_continuousOn ((hproj (hcont hγ) hS).prodMk (hproj (hcont hγ') hS')))
      ?_ ht
    · simpa [h₀, h₁] using this
    · intro s hs
      filter_upwards [hmid hγ hS s hs, hmid hγ' hS' s hs] with e he he'
      have := hQ'.dist_midpoint_midpoint_le (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
        (mem_univ _) (mem_univ _) he.1 he'.1
      linarith
  have hheight : |upSum (j a) (γ t).weight - upSum (j a) (γ' t).weight| ≤ 0 := by
    have hc : Continuous fun p : OrthoschemeCone N r a b => upSum (j a) p.weight :=
      continuous_finsetSum _ fun x _ => by
        classical
        split_ifs <;> [exact continuous_weight hr hN x; exact continuous_const]
    have := le_chord_of_eventually_midpoint_convex
      (f := fun s => |upSum (j a) (γ s).weight - upSum (j a) (γ' s).weight|)
      (((hc.comp_continuousOn (hcont hγ)).sub (hc.comp_continuousOn (hcont hγ'))).abs) ?_ ht
    · simpa [h₀, h₁] using this
    · intro s hs
      filter_upwards [hmid hγ hS s hs, hmid hγ' hS' s hs] with e he he'
      have := abs_add_le (upSum (j a) (γ (s - e)).weight - upSum (j a) (γ' (s - e)).weight)
        (upSum (j a) (γ (s + e)).weight - upSum (j a) (γ' (s + e)).weight)
      rw [show upSum (j a) (γ (s - e)).weight - upSum (j a) (γ' (s - e)).weight +
          (upSum (j a) (γ (s + e)).weight - upSum (j a) (γ' (s + e)).weight) =
          2 * (upSum (j a) (γ s).weight - upSum (j a) (γ' s).weight) by linarith [he.2, he'.2],
        abs_mul, abs_two] at this
      linarith
  refine eq_of_dist_eq_zero hr hN (le_antisymm ?_ dist_nonneg)
  refine (hj.dist_le hr hN hQ (hS t ht) (hS' t ht)).trans ?_
  rw [le_antisymm hdist dist_nonneg, sub_eq_zero.1 (abs_nonpos_iff.1 hheight), sub_self]
  simp

end IsDoubling

end Geometry.OrthoschemeCone
