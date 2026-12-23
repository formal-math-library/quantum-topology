/-
Colourings of the rows of a set that is scanned upwards.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PlaneColouring

/-!
# Colourings of the rows of a scanned set

A closed set in a vertical strip of the plane is scanned upwards.  But for finitely many events at
different heights it consists of graphs over the height; from an event any numbers of legs go down
and up.  The functions that are locally constant on the set and on its complement are the colourings
of the rows between the events.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsScanned`: a set with its events.
* `FurtherNotions.PlanarIsotopy.IsField`: the functions.
* `FurtherNotions.PlanarIsotopy.IsRowColouring`: the colourings of the rows.

## Main results

* `FurtherNotions.PlanarIsotopy.IsScanned.exists_isField`: the function of a colouring.
* `FurtherNotions.PlanarIsotopy.IsScanned.exists_isRowColouring`: the colouring of a function.
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions.PlanarIsotopy

variable {K : Type*} {S V : Set ℂ} {z : ℕ → ℂ} {n : ℕ} {a b : ℕ → ℕ} {h : ℂ → K}
  {Φ : ℕ → ℕ → Prop → K} {c : ℕ → Prop → K}

/-- The closed set `S` in a vertical strip consists, but for the points `z 0, …, z (n - 1)` of
increasing heights, of graphs over the height.  The point `z k` has `a k` legs downwards and `b k`
legs upwards. -/
structure IsScanned (S : Set ℂ) (z : ℕ → ℂ) (n : ℕ) (a b : ℕ → ℕ) : Prop where
  isClosed : IsClosed S
  exists_lt : ∃ r, ∀ q ∈ S, |q.re| < r
  finite_row : ∀ y, (row S y).Finite
  im_lt : ∀ i j, i < j → j < n → (z i).im < (z j).im
  mem : ∀ k < n, z k ∈ S
  below : ∀ k < n, ∃ x, HasLegs S (z k) (𝓝[<] (z k).im) (a k) x
  above : ∀ k < n, ∃ x, HasLegs S (z k) (𝓝[>] (z k).im) (b k) x
  regular : ∀ q ∈ S, (∀ k < n, q ≠ z k) → IsRegularAt S q

/-- The function `h` is locally constant on `S` and on its complement, away from the points of
`V`. -/
def IsField (S V : Set ℂ) (h : ℂ → K) : Prop :=
  ∀ q ∉ V, ∀ᶠ q' in 𝓝 q, (q' ∈ S ↔ q ∈ S) → h q' = h q

/-- The rows between the events `z k` have the colours `Φ k`: `Φ k t False` is the colour of the gap
and `Φ k t True` that of the strand with `t` strands on its left.  Gaps and strands that go past an
event keep their colours, and all legs of an event outside `V` have one colour.  The numbers run
over all of `ℕ`, the colours beyond the last strand are carried along. -/
structure IsRowColouring (S V : Set ℂ) (z : ℕ → ℂ) (n : ℕ) (a b : ℕ → ℕ)
    (Φ : ℕ → ℕ → Prop → K) : Prop where
  gap : ∀ k < n, ∀ t ≤ leftCount S (z k), Φ (k + 1) t False = Φ k t False
  strand : ∀ k < n, ∀ t < leftCount S (z k), Φ (k + 1) t True = Φ k t True
  right : ∀ k < n, ∀ t, leftCount S (z k) ≤ t → ∀ s, Φ (k + 1) (t + b k) s = Φ k (t + a k) s
  leg : ∀ k < n, z k ∉ V → ∃ κ, (∀ j < a k, Φ k (leftCount S (z k) + j) True = κ) ∧
    ∀ j < b k, Φ (k + 1) (leftCount S (z k) + j) True = κ

/-- The colours `c` are the values of `h` on the gaps and strands at the height `y`, followed by the
colours `d`. -/
structure IsRowAt (S : Set ℂ) (h : ℂ → K) (d : ℕ → Prop → K) (y : ℝ) (c : ℕ → Prop → K) :
    Prop where
  eq : ∀ x : ℝ, c (leftCount S ⟨x, y⟩) ((⟨x, y⟩ : ℂ) ∈ S) = h ⟨x, y⟩
  strand : ∀ j, c ((row S y).ncard + j) True = d j True
  gap : ∀ j, c ((row S y).ncard + j + 1) False = d j False

/-- The colours of a row are determined. -/
theorem IsRowAt.unique {c' d : ℕ → Prop → K} {y : ℝ} (hfin : (row S y).Finite)
    (hc : IsRowAt S h d y c) (hc' : IsRowAt S h d y c') : c = c' := by
  have key (x : ℝ) : c (row S y ∩ Iio x).ncard (x ∈ row S y) =
      c' (row S y ∩ Iio x).ncard (x ∈ row S y) := by
    have h₁ := (hc.eq x).trans (hc'.eq x).symm
    rwa [leftCount_eq] at h₁
  funext t p
  by_cases hp : p
  · rw [eq_true hp]
    by_cases ht : t < (row S y).ncard
    · obtain ⟨x, hx, rfl⟩ := exists_mem_ncard_eq hfin ht
      simpa only [hx] using key x
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 ht)
      rw [hc.strand, hc'.strand]
  · rw [eq_false hp]
    by_cases ht : t ≤ (row S y).ncard
    · obtain ⟨x, hx, rfl⟩ := exists_notMem_ncard_eq hfin ht
      simpa only [hx] using key x
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 ht)
      rw [hc.gap, hc'.gap]

namespace IsScanned

variable {q : ℂ}

section

variable (hS : IsScanned S z n a b)
include hS

/-- The other points at the height of an event are no events. -/
theorem ne_of_ne_re {k : ℕ} (hk : k < n) {x : ℝ} (hx : x ≠ (z k).re) :
    ∀ j < n, (⟨x, (z k).im⟩ : ℂ) ≠ z j := by
  intro j hj h₁
  have h₂ : (z j).im = (z k).im := (congrArg Complex.im h₁).symm
  rcases lt_trichotomy j k with h₃ | rfl | h₃
  · exact (hS.im_lt j k h₃ hk).ne h₂
  · exact hx (congrArg Complex.re h₁)
  · exact (hS.im_lt k j h₃ hj).ne' h₂

/-- The other points of `S` at the height of an event are regular. -/
theorem regular_row {k : ℕ} (hk : k < n) :
    ∀ x ∈ row S (z k).im, x ≠ (z k).re → IsRegularAt S ⟨x, (z k).im⟩ :=
  fun _ hx hxk ↦ hS.regular _ hx (hS.ne_of_ne_re hk hxk)

/-- The points of `S` at the height of no event are regular. -/
theorem regular_of_ne {y : ℝ} (hy : ∀ k < n, (z k).im ≠ y) :
    ∀ x ∈ row S y, IsRegularAt S ⟨x, y⟩ :=
  fun _ hx ↦ hS.regular _ hx fun k hk h₁ ↦ hy k hk (by rw [← h₁])

/-- The numbers of strands of the rows. -/
theorem exists_ncard_eq : ∃ N : ℕ → ℕ,
    (∀ y, (∀ k < n, (z k).im ≠ y) → (row S y).ncard = N (storey z n y)) ∧
    ∀ k < n, leftCount S (z k) + a k ≤ N k ∧ N (k + 1) + a k = N k + b k := by
  obtain ⟨r, hr⟩ := hS.exists_lt
  obtain ⟨N, hN⟩ := exists_storey_eq hS.im_lt (C := fun y ↦ (row S y).ncard) fun y hy ↦
    eventually_ncard_row_of_regular hS.isClosed hr (hS.finite_row y) (hS.regular_of_ne hy)
  refine ⟨N, hN, fun k hk ↦ ?_⟩
  obtain ⟨x, hx⟩ := hS.below k hk
  obtain ⟨x', hx'⟩ := hS.above k hk
  have h₀ := eventually_storey_near hS.im_lt hk
  obtain ⟨y, ⟨h₁, h₂⟩, h₃⟩ := (((eventually_ncard_row hS.isClosed hr nhdsWithin_le_nhds
    (hS.finite_row _) hx (hS.regular_row hk) (hS.mem k hk)).and
    (h₀.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨y', ⟨h₁', h₂'⟩, h₃'⟩ := (((eventually_ncard_row hS.isClosed hr nhdsWithin_le_nhds
    (hS.finite_row _) hx' (hS.regular_row hk) (hS.mem k hk)).and
    (h₀.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  rw [hN y (h₂.1 h₃).1, (h₂.1 h₃).2] at h₁
  rw [hN y' (h₂'.2 h₃').1, (h₂'.2 h₃').2] at h₁'
  have h₄ : leftCount S (z k) < (row S (z k).im).ncard :=
    leftCount_lt_ncard (hS.finite_row _) (hS.mem k hk)
  omega

/-- Near a point which is no event there are points of the same kind at other heights. -/
theorem frequently_same (hq : ∀ k < n, q ≠ z k) (y : ℝ) :
    ∃ᶠ q' in 𝓝 q, q'.im ≠ q.im ∧ q'.im ≠ y ∧ (q' ∈ S ↔ q ∈ S) := by
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℝ → ℝ, Tendsto u (𝓝[≠] q.im) (𝓝 q.re) ∧
      ∀ᶠ y in 𝓝[≠] q.im, (⟨u y, y⟩ : ℂ) ∈ S ↔ q ∈ S := by
    by_cases hqS : q ∈ S
    · obtain ⟨x, hx⟩ := (hS.regular q hqS hq).hasLegs hqS
      have hx := hx.mono (nhdsWithin_le_nhds (s := {q.im}ᶜ))
      refine ⟨x 0, hx.tendsto 0 one_pos, ?_⟩
      filter_upwards [((hx.tendsto 0 one_pos).prodMk tendsto_id).eventually hx.mem_iff] with y hy
      exact iff_of_true (hy.2 ⟨0, one_pos, rfl⟩) hqS
    · refine ⟨fun _ ↦ q.re, tendsto_const_nhds, ?_⟩
      filter_upwards [((tendsto_mk q nhdsWithin_le_nhds).comp
        (tendsto_const_nhds.prodMk tendsto_id)).eventually
          (hS.isClosed.isOpen_compl.mem_nhds hqS)] with y hy
      exact iff_of_false hy hqS
  have hy : ∀ᶠ y' in 𝓝[≠] q.im, y' ≠ y := by
    by_cases hy : y = q.im
    · exact hy ▸ self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm hy))
  exact ((tendsto_mk q nhdsWithin_le_nhds).comp (hu.prodMk tendsto_id)).frequently
    (((eventually_mem_nhdsWithin).and (hy.and hu')).frequently)

/-- The colour of a point does not change nearby, when there is no event at its height. -/
theorem eventually_rowColour_of_ne (hq : ∀ k < n, (z k).im ≠ q.im) :
    ∀ᶠ q' in 𝓝 q, (q' ∈ S ↔ q ∈ S) → rowColour Φ z n S q' = rowColour Φ z n S q := by
  obtain ⟨r, hr⟩ := hS.exists_lt
  have ht : Tendsto (fun q' : ℂ ↦ (q'.re, q'.im)) (𝓝 q) (𝓝 q.re ×ˢ 𝓝 q.im) :=
    (Complex.continuous_re.tendsto q).prodMk (Complex.continuous_im.tendsto q)
  filter_upwards [ht.eventually (eventually_leftCount_of_regular hS.isClosed hr (hS.finite_row _)
      (hS.regular_of_ne hq) q.re),
    (Complex.continuous_im.tendsto q).eventually (eventually_storey_of_ne hS.im_lt hq)]
    with q' h₁ h₂ h₃
  exact rowColour_eq h₂.2 (h₁ h₃) h₃

/-- Near a point outside `V`, all points of the same kind at other heights have one colour. -/
theorem exists_eventually_rowColour (hΦ : IsRowColouring S V z n a b Φ) (hq : q ∉ V) :
    ∃ κ, ∀ᶠ q' in 𝓝 q, q'.im ≠ q.im → (q' ∈ S ↔ q ∈ S) → rowColour Φ z n S q' = κ := by
  by_cases hne : ∀ k < n, (z k).im ≠ q.im
  · exact ⟨_, (hS.eventually_rowColour_of_ne hne).mono fun _ h _ ↦ h⟩
  push Not at hne
  obtain ⟨k, hk, hkq⟩ := hne
  obtain ⟨x₀, y₀⟩ := q
  obtain rfl : (z k).im = y₀ := hkq
  obtain ⟨r, hr⟩ := hS.exists_lt
  have hfin := hS.finite_row (z k).im
  have hreg := hS.regular_row hk
  have hkS := hS.mem k hk
  obtain ⟨x, hx⟩ := hS.below k hk
  obtain ⟨x', hx'⟩ := hS.above k hk
  have hst := eventually_storey_near hS.im_lt hk
  have hst₀ : ∀ᶠ y in 𝓝[<] (z k).im, storey z n y = k := by
    filter_upwards [hst.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    exact (hy.1 hy').2
  have hst₁ : ∀ᶠ y in 𝓝[>] (z k).im, storey z n y = k + 1 := by
    filter_upwards [hst.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    exact (hy.2 hy').2
  set q : ℂ := ⟨x₀, (z k).im⟩
  rcases lt_trichotomy x₀ (z k).re with hlt | rfl | hgt
  · -- on the left of the event
    have hrule : Φ (k + 1) (leftCount S q) (q ∈ S) = Φ k (leftCount S q) (q ∈ S) := by
      by_cases hqS : q ∈ S
      · rw [eq_true hqS]
        exact hΦ.strand k hk _ (leftCount_lt hfin hqS rfl hlt)
      · rw [eq_false hqS]
        refine hΦ.gap k hk _ ?_
        rw [leftCount_eq, leftCount_eq]
        exact ncard_le_ncard (fun u hu ↦ ⟨hu.1, lt_trans hu.2 hlt⟩) (hfin.subset inter_subset_left)
    refine ⟨Φ k (leftCount S q) (q ∈ S), eventually_of_below_above ?_ ?_⟩
    · filter_upwards [eventually_leftCount_left hS.isClosed hr nhdsWithin_le_nhds hfin hx hreg hlt,
        tendsto_snd.eventually hst₀] with p h₁ h₂ h₃
      exact rowColour_eq h₂ (h₁ h₃) h₃
    · filter_upwards [eventually_leftCount_left hS.isClosed hr nhdsWithin_le_nhds hfin hx' hreg hlt,
        tendsto_snd.eventually hst₁] with p h₁ h₂ h₃
      exact (rowColour_eq h₂ (h₁ h₃) h₃).trans hrule
  · -- the event itself
    obtain ⟨κ, h₀, h₁⟩ := hΦ.leg k hk hq
    refine ⟨κ, eventually_of_below_above ?_ ?_⟩
    · filter_upwards [eventually_exists_leg hS.isClosed hr nhdsWithin_le_nhds hfin hx hreg hkS,
        tendsto_snd.eventually hst₀] with p h₂ h₃ h₄
      obtain ⟨j, hj, h₅⟩ := h₂ (h₄.2 hkS)
      exact (rowColour_eq h₃ h₅ (iff_of_true (h₄.2 hkS) trivial)).trans (h₀ j hj)
    · filter_upwards [eventually_exists_leg hS.isClosed hr nhdsWithin_le_nhds hfin hx' hreg hkS,
        tendsto_snd.eventually hst₁] with p h₂ h₃ h₄
      obtain ⟨j, hj, h₅⟩ := h₂ (h₄.2 hkS)
      exact (rowColour_eq h₃ h₅ (iff_of_true (h₄.2 hkS) trivial)).trans (h₁ j hj)
  · -- on the right of the event
    have hl₀ := eventually_leftCount_right hS.isClosed hr nhdsWithin_le_nhds hfin hx hreg hkS hgt
    have hl₁ := eventually_leftCount_right hS.isClosed hr nhdsWithin_le_nhds hfin hx' hreg hkS hgt
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (leftCount_lt hfin hkS rfl hgt : leftCount S (z k) <
      leftCount S q)
    refine ⟨Φ k (leftCount S (z k) + t + a k) (q ∈ S), eventually_of_below_above ?_ ?_⟩
    · filter_upwards [hl₀, tendsto_snd.eventually hst₀] with p h₁ h₂ h₃
      have h₄ : _ + 1 = leftCount S q + _ := h₁ h₃
      exact rowColour_eq h₂ (by omega) h₃
    · filter_upwards [hl₁, tendsto_snd.eventually hst₁] with p h₁ h₂ h₃
      have h₄ : _ + 1 = leftCount S q + _ := h₁ h₃
      exact (rowColour_eq h₂ (by omega) h₃).trans (hΦ.right k hk _ (Nat.le_add_right _ _) _)

/-- A colouring of the rows gives a function on the plane. -/
theorem exists_isField (hV : ∀ q ∈ V, ∃ k < n, q = z k) (hΦ : IsRowColouring S V z n a b Φ) :
    ∃ (h : ℂ → K) (d : ℕ → Prop → K), IsField S V h ∧
      ∀ y, (∀ k < n, (z k).im ≠ y) → IsRowAt S h d y (Φ (storey z n y)) := by
  have hex : ∀ q, ∃ κ, q ∉ V → ∀ᶠ q' in 𝓝 q, q'.im ≠ q.im → (q' ∈ S ↔ q ∈ S) →
      rowColour Φ z n S q' = κ := fun q ↦ by
    by_cases hq : q ∈ V
    · exact ⟨Φ 0 0 False, fun h ↦ absurd hq h⟩
    · obtain ⟨κ, hκ⟩ := hS.exists_eventually_rowColour hΦ hq
      exact ⟨κ, fun _ ↦ hκ⟩
  choose h hh using hex
  obtain ⟨N, hN, hN'⟩ := hS.exists_ncard_eq
  have hd (j : ℕ) (s : Prop) : ∀ k ≤ n, Φ k (N k + j) s = Φ 0 (N 0 + j) s := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have h₁ := hN' k hk
      rw [← ih (by omega), show N (k + 1) + j = N k - a k + j + b k by omega,
        hΦ.right k hk _ (by omega), show N k - a k + j + a k = N k + j by omega]
  have heq : ∀ q : ℂ, (∀ k < n, (z k).im ≠ q.im) → h q = rowColour Φ z n S q := by
    intro q hq
    have hq' : ∀ k < n, q ≠ z k := fun k hk h₁ ↦ hq k hk (by rw [h₁])
    obtain ⟨q', ⟨h₁, -, h₂⟩, h₃, h₄⟩ := ((hS.frequently_same hq' 0).and_eventually
      ((hh q fun h₀ ↦ (hV q h₀).elim fun k hk ↦ hq' k hk.1 hk.2).and
        (hS.eventually_rowColour_of_ne hq))).exists
    rw [← h₃ h₁ h₂, h₄ h₂]
  classical
  refine ⟨h, fun j s ↦ Φ 0 (N 0 + (j + if s then 0 else 1)) s, fun q hq ↦ ?_, fun y hy ↦ ?_⟩
  · have hfin : (z '' {k | k < n} \ {q}).Finite := ((finite_lt_nat n).image z).sdiff
    filter_upwards [eventually_eventually_nhds.2 (hh q hq),
      hfin.isClosed.isOpen_compl.mem_nhds fun h₀ ↦ h₀.2 rfl] with q' h₁ h₂ h₃
    obtain rfl | hne := eq_or_ne q' q
    · rfl
    have h₄ : ∀ k < n, q' ≠ z k := fun k hk h₄ ↦ h₂ ⟨⟨k, hk, h₄.symm⟩, hne⟩
    obtain ⟨q'', ⟨h₅, h₆, h₇⟩, h₈, h₉⟩ := ((hS.frequently_same h₄ q.im).and_eventually
      (h₁.and (hh q' fun h₀ ↦ (hV q' h₀).elim fun k hk ↦ h₄ k hk.1 hk.2))).exists
    rw [← h₈ h₆ (h₇.trans h₃), ← h₉ h₅ h₇]
  · have hd' (j : ℕ) (s : Prop) := hN y hy ▸ hd j s _ storey_le
    refine ⟨fun x ↦ (heq ⟨x, y⟩ hy).symm, fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa using hd' j True
    · simpa [add_assoc] using hd' (j + 1) False

/-- A function on the plane gives a colouring of the rows, with any colours beyond the last
strands. -/
theorem exists_isRowColouring (hV : ∀ q ∈ V, ∃ k < n, q = z k) (hh : IsField S V h)
    (d : ℕ → Prop → K) : ∃ Φ, IsRowColouring S V z n a b Φ ∧
      ∀ y, (∀ k < n, (z k).im ≠ y) → IsRowAt S h d y (Φ (storey z n y)) := by
  obtain ⟨r, hr⟩ := hS.exists_lt
  have hS' := hS.isClosed
  have hVS : ∀ q ∉ S, q ∉ V := fun q hq h₀ ↦ (hV q h₀).elim fun k hk ↦ hq (hk.2 ▸ hS.mem k hk.1)
  have hf (y x : ℝ) (hx : x ∉ row S y) : ∀ᶠ u in 𝓝 x, h ⟨u, y⟩ = h ⟨x, y⟩ := by
    have hc : Tendsto (fun u : ℝ ↦ (⟨u, y⟩ : ℂ)) (𝓝 x) (𝓝 ⟨x, y⟩) :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
    filter_upwards [hc.eventually (hh ⟨x, y⟩ (hVS _ hx)),
      hc.eventually (hS'.isOpen_compl.mem_nhds hx)] with u h₁ h₂
    exact h₁ (iff_of_false h₂ hx)
  classical
  choose C hC₁ hC₂ using fun y ↦ exists_row_colours (f := fun x ↦ h ⟨x, y⟩) (hS.finite_row y)
    (hf y) fun j s ↦ d (j - if s then 0 else 1) s
  have hC : IsRowColours S h (fun j s ↦ d (j - if s then 0 else 1) s) C :=
    ⟨fun y x ↦ by rw [leftCount_eq]; exact hC₁ y x, fun y j ↦ (hC₂ y j).1, fun y j ↦ (hC₂ y j).2⟩
  obtain ⟨Φ, hΦ⟩ := exists_storey_eq hS.im_lt (C := C) fun y hy ↦
    hC.eventually_eq_self hS' hr (hS.finite_row y) (hS.regular_of_ne hy) fun x ↦
      hh _ fun h₀ ↦ (hV _ h₀).elim fun k hk ↦ hy k hk.1 (by rw [← hk.2])
  have hrow (y : ℝ) (hy : ∀ k < n, (z k).im ≠ y) : IsRowAt S h d y (Φ (storey z n y)) :=
    hΦ y hy ▸ ⟨hC.eq y, fun j ↦ by simpa using hC.strand y j, fun j ↦ by simpa using hC.gap y j⟩
  -- the rows slightly below and above an event
  have key (k : ℕ) (hk : k < n) : (∀ᶠ y in 𝓝[<] (z k).im, C y = Φ k) ∧
      ∀ᶠ y in 𝓝[>] (z k).im, C y = Φ (k + 1) := by
    have h₁ := eventually_storey_near hS.im_lt hk
    constructor
    · filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
      rw [hΦ y (hy.1 hy').1, (hy.1 hy').2]
    · filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
      rw [hΦ y (hy.2 hy').1, (hy.2 hy').2]
  choose x hx using hS.below
  choose x' hx' using hS.above
  have hloc (k : ℕ) (hk : k < n) (u : ℝ) (hu : u ≠ (z k).re) :=
    hh ⟨u, (z k).im⟩ fun h₀ ↦ (hV _ h₀).elim fun j hj ↦ hS.ne_of_ne_re hk hu j hj.1 hj.2
  have hagree (k : ℕ) (hk : k < n) :=
    (hC.isSide hS' hr nhdsWithin_le_nhds (hS.finite_row _) (hS.mem k hk) (hx k hk)
      (hS.regular_row hk) (hloc k hk) (key k hk).1).agree (hC.isSide hS' hr nhdsWithin_le_nhds
        (hS.finite_row _) (hS.mem k hk) (hx' k hk) (hS.regular_row hk) (hloc k hk) (key k hk).2)
          (hS.mem k hk) (hS.finite_row _)
  refine ⟨Φ, ⟨fun k hk ↦ (hagree k hk).1, fun k hk ↦ (hagree k hk).2.1, fun k hk t ht s ↦ ?_,
    fun k hk hkV ↦ ⟨h (z k), fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩, hrow⟩
  · by_cases hs : s
    · rw [eq_true hs]
      exact ((hagree k hk).2.2 t ht).2
    · rw [eq_false hs]
      exact ((hagree k hk).2.2 t ht).1
  · exact hC.eq_leg hS' hr nhdsWithin_le_nhds (hS.finite_row _) (hS.mem k hk) (hx k hk)
      (hS.regular_row hk) (hh _ hkV) (key k hk).1 hj
  · exact hC.eq_leg hS' hr nhdsWithin_le_nhds (hS.finite_row _) (hS.mem k hk) (hx' k hk)
      (hS.regular_row hk) (hh _ hkV) (key k hk).2 hj

/-- The values of `h` on the sides of `S` at a point of `S` at the height of no event. -/
theorem sideValues_eq {d : ℕ → Prop → K} (hq : q ∈ S) (hne : ∀ k < n, (z k).im ≠ q.im)
    (hc : ∀ y, (∀ k < n, (z k).im ≠ y) → IsRowAt S h d y (Φ (storey z n y))) :
    {κ | ∃ᶠ q' in 𝓝 q, q' ∉ S ∧ h q' = κ} =
      {Φ (storey z n q.im) (leftCount S q) False,
        Φ (storey z n q.im) (leftCount S q + 1) False} := by
  obtain ⟨r, hr⟩ := hS.exists_lt
  have hreg := hS.regular_of_ne hne
  obtain ⟨x, hx⟩ := (hreg q.re hq).hasLegs hq
  have ht : Tendsto (fun q' : ℂ ↦ (q'.re, q'.im)) (𝓝 q) (𝓝 q.re ×ˢ 𝓝 q.im) :=
    (Complex.continuous_re.tendsto q).prodMk (Complex.continuous_im.tendsto q)
  have hcount := ht.eventually (eventually_leftCount_event hS.isClosed hr le_rfl (hS.finite_row _)
    hx (fun u hu _ ↦ hreg u hu) hq)
  -- the colour of a nearby point on the left or right of the strand
  have hval : ∀ᶠ q' in 𝓝 q, q' ∉ S → ∀ t, leftCount S q' = t →
      h q' = Φ (storey z n q.im) t False := by
    filter_upwards [(Complex.continuous_im.tendsto q).eventually
      (eventually_storey_of_ne hS.im_lt hne)] with q' h₁ h₂ t h₃
    have h₄ : Φ (storey z n q'.im) (leftCount S q') (q' ∈ S) = h q' := (hc _ h₁.1).eq q'.re
    rw [← h₄, h₁.2, h₃, eq_false h₂]
  ext κ
  constructor
  · intro hκ
    obtain ⟨q', ⟨h₁, rfl⟩, h₂, h₃⟩ := (hκ.and_eventually (hcount.and hval)).exists
    have h₄ : {j | j < 1 ∧ x j q'.im < q'.re}.ncard ≤ 1 :=
      (ncard_le_ncard (fun j hj ↦ hj.1) (finite_lt_nat 1)).trans (ncard_lt 1).le
    change leftCount S q' = leftCount S q + _ at h₂
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h₄ with h₅ | h₅
    · exact Or.inl (h₃ h₁ _ (by rw [h₂, h₅, add_zero]))
    · exact Or.inr (h₃ h₁ _ (by rw [h₂, h₅]))
  · have hxq : x 0 q.im = q.re := by
      have h₁ := hx.mem_iff
      rw [← nhds_prod_eq] at h₁
      obtain ⟨j, hj, h₂⟩ := h₁.self_of_nhds.1 hq
      obtain rfl : j = 0 := by omega
      exact h₂.symm
    have hcq : Tendsto (fun u : ℝ ↦ (⟨u, q.im⟩ : ℂ)) (𝓝 q.re) (𝓝 q) :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
    have key (l : Filter ℝ) [NeBot l] (s : Set ℕ) (hl : l ≤ 𝓝[≠] q.re)
        (hs : ∀ᶠ u in l, {j | j < 1 ∧ x j q.im < u} = s) :
        ∃ᶠ q' in 𝓝 q, q' ∉ S ∧ h q' = Φ (storey z n q.im) (leftCount S q + s.ncard) False := by
      have hl' := hl.trans nhdsWithin_le_nhds
      refine (hcq.mono_left hl').frequently (Eventually.frequently ?_)
      filter_upwards [(hcq.mono_left hl').eventually hcount, (hcq.mono_left hl').eventually hval,
        hl' ((hreg q.re hq).isolated hq), hl self_mem_nhdsWithin, hs] with u h₁ h₂ h₃ h₄ h₅
      exact ⟨fun h ↦ h₄ (h₃ h), h₂ (fun h ↦ h₄ (h₃ h)) _ (h₅ ▸ h₁)⟩
    rintro (rfl | rfl)
    · have h₀ : ∀ᶠ u in 𝓝[<] q.re, {j | j < 1 ∧ x j q.im < u} = ∅ := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        refine eq_empty_iff_forall_notMem.2 fun j hj ↦ ?_
        obtain rfl : j = 0 := Nat.lt_one_iff.1 hj.1
        exact (hxq ▸ hj.2).not_gt hu
      simpa using key (𝓝[<] q.re) ∅ (nhdsWithin_mono _ fun u hu ↦ ne_of_lt hu) h₀
    · refine ncard_singleton 0 ▸ key (𝓝[>] q.re) {0} (nhdsWithin_mono _ fun u hu ↦ ne_of_gt hu) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      refine eq_singleton_iff_unique_mem.2 ⟨⟨one_pos, hxq.trans_lt hu⟩, fun j hj ↦
        Nat.lt_one_iff.1 hj.1⟩

end

end IsScanned

end FurtherNotions.PlanarIsotopy
