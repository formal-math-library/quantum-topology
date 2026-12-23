/-
Colourings of the rows of a drawing.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Nearby
import Canon.PlanarAlgebra.Shaded.Tangle
import Mathlib.Data.List.GetD

/-!
# Colourings of the rows of a drawing

The gaps and strands of a list of slices are coloured. In a drawing, the rows between two events
have the same colours.

## Main definitions

* `FurtherNotions.PlanarIsotopy.GapRule`, `FurtherNotions.PlanarIsotopy.StrandRule`: the rules at a slice.
* `FurtherNotions.PlanarIsotopy.IsGapColouring`, `FurtherNotions.PlanarIsotopy.IsStrandColouring`: the
  colourings of all rows of a list of slices.
* `FurtherNotions.PlanarIsotopy.HasEvents`: the numbered events of a drawing.
* `FurtherNotions.PlanarIsotopy.storey`: the number of the storey of a height.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_storey_eq`: functions of the height as functions of the storey.
* `FurtherNotions.PlanarIsotopy.exists_notMem_ncard_eq`, `FurtherNotions.PlanarIsotopy.exists_mem_ncard_eq`:
  the gaps and points with a given number.
* `FurtherNotions.PlanarIsotopy.exists_row_colours`: the colours.
-/

open Set Filter Topology ShadedPlanar

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Colourings of a list of slices

A list of slices, read upwards, has rows of strands between its slices. A gap colouring gives a
colour to every gap of every row, so that gaps which belong to one region next to a slice have one
colour; a strand colouring gives a colour to every strand of every row, so that strands which
belong to one string next to a slice have one colour. Gaps and strands are numbered from the left,
from `0`. The numbers run over all of `ℕ`: beyond the last strand of a row the colours are carried
along by every slice. -/

section Colouring

variable {ι : Type} {K : Type*}

/-- The gaps of the row below the slice `g` have the colours `c`, those of the row above it the
colours `c'`, and the interval `m` of the disc `i` has the colour `d i m`, so that gaps and
intervals in one region next to the slice have one colour. -/
def GapRule (X : ι → Colour) (d : ι → ℕ → K) (g : Slice ι) (c c' : ℕ → K) : Prop :=
  (∀ t ≤ g.pos, c' t = c t) ∧ (∀ t, g.pos ≤ t → c' (t + g.out X) = c (t + g.inp)) ∧
    match g with
    | .disc p i => d i 0 = c p ∧ ∀ m < 2 * (X i).2, d i m = c' (p + m)
    | _ => True

/-- The strands of the row below the slice `g` have the colours `c`, those of the row above it the
colours `c'`, and the marked point `m` of the disc `i` has the colour `e i m`, so that strands and
marked points on one string next to the slice have one colour. -/
def StrandRule (X : ι → Colour) (e : ι → ℕ → K) (g : Slice ι) (c c' : ℕ → K) : Prop :=
  (∀ t < g.pos, c' t = c t) ∧ (∀ t, g.pos ≤ t → c' (t + g.out X) = c (t + g.inp)) ∧
    match g with
    | .min p => c' p = c' (p + 1)
    | .max p => c p = c (p + 1)
    | .disc p i => ∀ m < 2 * (X i).2, e i m = c' (p + m)

/-- `F k t` is the colour of the gap `t` of the row `k` of the list of slices `w`, the row `0` being
the lowest one, and `d i m` is the colour of the interval `m` of the disc `i`. -/
def IsGapColouring (X : ι → Colour) (w : List (Slice ι)) (d : ι → ℕ → K) (F : ℕ → ℕ → K) : Prop :=
  ∀ k, (h : k < w.length) → GapRule X d w[k] (F k) (F (k + 1))

/-- `F k t` is the colour of the strand `t` of the row `k` of the list of slices `w`, the row `0`
being the lowest one, and `e i m` is the colour of the marked point `m` of the disc `i`. -/
def IsStrandColouring (X : ι → Colour) (w : List (Slice ι)) (e : ι → ℕ → K) (F : ℕ → ℕ → K) :
    Prop :=
  ∀ k, (h : k < w.length) → StrandRule X e w[k] (F k) (F (k + 1))

end Colouring

/-! ### The storeys of a drawing

The heights of the events cut the heights into storeys, numbered upwards from `0`. A function of the
height that is locally constant away from the events is a function of the number of the storey. -/

section Storeys

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {w : List (Slice ι)} {S : Set ℂ} {z : ℕ → ℂ}
  {k n m : ℕ} {y y₀ : ℝ}

/-- The points `z 0`, `z 1`, … are the events of the drawing `S` of the slices `w`, in the order of
their heights. -/
structure HasEvents (X : ι → Colour) (v : ι → ℂ) (w : List (Slice ι)) (S : Set ℂ) (z : ℕ → ℂ) :
    Prop where
  im_lt : ∀ i j, i < j → j < w.length → (z i).im < (z j).im
  event : ∀ k, (h : k < w.length) → IsEvent X v S w[k] (z k)
  regular : ∀ q ∈ S, (∀ k < w.length, q ≠ z k) → IsRegularAt S q

/-- The events of a drawing can be numbered. -/
theorem IsDrawing.exists_hasEvents {s t r : ℝ} {A B : Set ℝ} (h : IsDrawing X v s t r A w B S) :
    ∃ z, HasEvents X v w S z := by
  obtain ⟨e, he, hw, hreg⟩ := h.events
  have hlen := hw.length_eq
  refine ⟨fun k => e.getD k 0, fun i j hij hj => ?_, fun k hk => ?_, fun q hq hne => ?_⟩
  · rw [hlen] at hj
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hij.trans hj)]
    exact List.pairwise_iff_getElem.1 he i j _ _ hij
  · have hk' := hlen ▸ hk
    simp only [List.getD_eq_getElem _ _ hk']
    exact (List.forall₂_iff_get.1 hw).2 k hk hk'
  · refine (hreg q hq).resolve_left fun hqe => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hqe
    exact hne k (hlen ▸ hk) (List.getD_eq_getElem _ _ hk).symm

/-- The number of points among `z 0`, …, `z (n - 1)` below the height `y`, when their heights
increase. -/
def storey (z : ℕ → ℂ) (n : ℕ) (y : ℝ) : ℕ :=
  sInf {k | k = n ∨ y ≤ (z k).im}

/-- There are at most `n` points below a height. -/
theorem storey_le : storey z n y ≤ n :=
  Nat.sInf_le (Or.inl rfl)

section Storey

variable (hz : ∀ i j, i < j → j < n → (z i).im < (z j).im)
include hz

/-- The point `z i` lies below the height `y` exactly when its number is less than that of the
storey. -/
theorem lt_storey_iff {i : ℕ} (hi : i < n) : i < storey z n y ↔ (z i).im < y := by
  constructor
  · intro h
    exact not_le.1 fun h' => Nat.notMem_of_lt_sInf h (Or.inr h')
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hmem : storey z n y ∈ {k | k = n ∨ y ≤ (z k).im} := Nat.sInf_mem ⟨n, Or.inl rfl⟩
    rcases hmem with h1 | h1
    · omega
    · rcases hle.eq_or_lt with h2 | h2
      · rw [h2] at h1
        exact h1.not_gt h
      · exact (h1.trans_lt (hz _ _ h2 hi)).not_gt h

/-- If exactly the first `m` points lie below the height `y`, then its storey has the number `m`. -/
theorem storey_eq (hm : m ≤ n) (h : ∀ i < n, (z i).im < y ↔ i < m) : storey z n y = m := by
  refine le_antisymm (le_of_not_gt fun h1 => ?_) (le_of_not_gt fun h1 => ?_)
  · have h2 : m < n := h1.trans_le storey_le
    exact lt_irrefl m ((h m h2).1 ((lt_storey_iff hz h2).1 h1))
  · have h2 : storey z n y < n := h1.trans_le hm
    exact lt_irrefl _ ((lt_storey_iff hz h2).2 ((h _ h2).2 h1))

/-- Away from the events the storey does not change. -/
theorem eventually_storey_of_ne (h : ∀ i < n, (z i).im ≠ y₀) :
    ∀ᶠ y in 𝓝 y₀, (∀ i < n, (z i).im ≠ y) ∧ storey z n y = storey z n y₀ := by
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ {i | i < n}, (z i).im ≠ y ∧ ((z i).im < y ↔ (z i).im < y₀) := by
    rw [eventually_all_finite (finite_lt_nat n)]
    intro i hi
    rcases lt_or_gt_of_ne (h i hi) with h2 | h2
    · filter_upwards [lt_mem_nhds h2] with y hy using ⟨ne_of_lt hy, iff_of_true hy h2⟩
    · filter_upwards [gt_mem_nhds h2] with y hy using
        ⟨ne_of_gt hy, iff_of_false (not_lt.2 (le_of_lt hy)) (not_lt.2 h2.le)⟩
  filter_upwards [h1] with y hy
  exact ⟨fun i hi => (hy i hi).1, storey_eq hz storey_le fun i hi => by
    rw [(hy i hi).2, lt_storey_iff hz hi]⟩

/-- Slightly below and above an event. -/
theorem eventually_storey_near (hk : k < n) :
    ∀ᶠ y in 𝓝 (z k).im, (y < (z k).im → (∀ i < n, (z i).im ≠ y) ∧ storey z n y = k) ∧
      ((z k).im < y → (∀ i < n, (z i).im ≠ y) ∧ storey z n y = k + 1) := by
  have h1 : ∀ᶠ y in 𝓝 (z k).im, ∀ i ∈ {i | i < n}, (i < k → (z i).im < y) ∧ (k < i → y < (z i).im)
      := by
    rw [eventually_all_finite (finite_lt_nat n)]
    intro i hi
    rw [eventually_and, eventually_imp_distrib_left, eventually_imp_distrib_left]
    exact ⟨fun h => lt_mem_nhds (hz i k h hk), fun h => gt_mem_nhds (hz k i h hi)⟩
  filter_upwards [h1] with y hy
  refine ⟨fun hlt => ⟨fun i hi => ?_, storey_eq hz hk.le fun i hi => ?_⟩,
    fun hlt => ⟨fun i hi => ?_, storey_eq hz hk fun i hi => ?_⟩⟩
  · rcases lt_trichotomy i k with h | rfl | h
    exacts [((hy i hi).1 h).ne, hlt.ne', ((hy i hi).2 h).ne']
  · rcases lt_trichotomy i k with h | rfl | h
    exacts [iff_of_true ((hy i hi).1 h) h, iff_of_false hlt.not_gt (lt_irrefl _),
      iff_of_false ((hy i hi).2 h).not_gt h.not_gt]
  · rcases lt_trichotomy i k with h | rfl | h
    exacts [((hy i hi).1 h).ne, hlt.ne, ((hy i hi).2 h).ne']
  · rcases lt_trichotomy i k with h | rfl | h
    exacts [iff_of_true ((hy i hi).1 h) (by omega), iff_of_true hlt (by omega),
      iff_of_false ((hy i hi).2 h).not_gt (by omega)]

/-- A function of the height that is locally constant away from the events is a function of the
number of the storey. -/
theorem exists_storey_eq {α : Type*} {C : ℝ → α}
    (hC : ∀ y₀, (∀ i < n, (z i).im ≠ y₀) → ∀ᶠ y in 𝓝 y₀, C y = C y₀) :
    ∃ F : ℕ → α, ∀ y, (∀ i < n, (z i).im ≠ y) → C y = F (storey z n y) := by
  have h1 : ∀ y y', y ≤ y' → (∀ i < n, (z i).im ≠ y) → (∀ i < n, (z i).im ≠ y') →
      storey z n y = storey z n y' → C y = C y' := by
    intro y y' hyy' hy hy' h
    have h2 : ∀ u ∈ Icc y y', ∀ i < n, (z i).im ≠ u := by
      rintro u hu i hi rfl
      have h3 : i < storey z n y' := (lt_storey_iff hz hi).2 (lt_of_le_of_ne hu.2 (hy' i hi))
      rw [← h, lt_storey_iff hz hi] at h3
      exact h3.not_ge hu.1
    let _ : TopologicalSpace α := ⊥
    have : DiscreteTopology α := ⟨rfl⟩
    refine isPreconnected_Icc.constant (f := C) (fun u hu => ?_) (left_mem_Icc.2 hyy')
      (right_mem_Icc.2 hyy')
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, nhds_discrete α, tendsto_pure]
    exact hC u (h2 u hu)
  classical
  refine ⟨fun k => if h : ∃ y, (∀ i < n, (z i).im ≠ y) ∧ storey z n y = k then C h.choose else C 0,
    fun y hy => ?_⟩
  have h2 : ∃ y', (∀ i < n, (z i).im ≠ y') ∧ storey z n y' = storey z n y := ⟨y, hy, rfl⟩
  simp only [dif_pos h2]
  rcases le_total y h2.choose with h3 | h3
  · exact h1 _ _ h3 hy h2.choose_spec.1 h2.choose_spec.2.symm
  · exact (h1 _ _ h3 h2.choose_spec.1 hy h2.choose_spec.2).symm

end Storey

end Storeys

/-! ### The colours of a row

A function on the plane that is constant on the gaps between the points of a row colours the numbers
of these gaps and points. -/

section RowColours

variable {R : Set ℝ} {t : ℕ}

/-- In a finite set of reals, after a gap with `t` elements on the left there is an element with `t`
elements on the left. -/
theorem exists_mem_of_notMem (hR : R.Finite) {a : ℝ} (ha : a ∉ R)
    (hat : (R ∩ Iio a).ncard < R.ncard) : ∃ b ∈ R, (R ∩ Iio b).ncard = (R ∩ Iio a).ncard := by
  have hne : (R ∩ Ioi a).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : R ∩ Iio a = R := inter_eq_left.2 fun u hu => by
      rcases lt_trichotomy u a with h2 | rfl | h2
      · exact h2
      · exact absurd hu ha
      · exact absurd (h ▸ (⟨hu, h2⟩ : u ∈ R ∩ Ioi a)) (notMem_empty u)
    rw [h1] at hat
    exact lt_irrefl _ hat
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image (R ∩ Ioi a) id (hR.subset inter_subset_left) hne
  refine ⟨b, hb.1, ?_⟩
  congr 1
  ext u
  refine and_congr_right fun hu => ⟨fun h => ?_, fun h => (mem_Iio.1 h).trans hb.2⟩
  by_contra h1
  rw [mem_Iio, not_lt] at h1
  rcases h1.eq_or_lt with rfl | h2
  · exact ha hu
  · exact (hmin u ⟨hu, h2⟩).not_gt h

/-- In a finite set of reals, after an element with `t` elements on the left there is a gap with
`t + 1` elements on the left. -/
theorem exists_notMem_of_mem (hR : R.Finite) {b : ℝ} (hb : b ∈ R) :
    ∃ a ∉ R, (R ∩ Iio a).ncard = (R ∩ Iio b).ncard + 1 := by
  have h1 : (R \ {b})ᶜ ∈ 𝓝 b :=
    (hR.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  have h3 : ∀ u ∈ R, b < u → b + ε ≤ u := by
    intro u hu hbu
    by_contra h
    exact h2 (show u ∈ Metric.ball b ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨hu, hbu.ne'⟩
  refine ⟨b + ε / 2, fun h => ?_, ?_⟩
  · linarith [h3 _ h (by linarith)]
  · have h4 : R ∩ Iio (b + ε / 2) = insert b (R ∩ Iio b) := by
      ext u
      constructor
      · rintro ⟨hu, hu'⟩
        rcases lt_trichotomy u b with h | rfl | h
        · exact Or.inr ⟨hu, h⟩
        · exact Or.inl rfl
        · have := h3 u hu h
          rw [mem_Iio] at hu'
          linarith
      · rintro (rfl | ⟨hu, hu'⟩)
        · exact ⟨hb, by rw [mem_Iio]; linarith⟩
        · exact ⟨hu, by rw [mem_Iio] at *; linarith⟩
    have h5 : b ∉ R ∩ Iio b := fun h => lt_irrefl b h.2
    rw [h4, ncard_insert_of_notMem h5 (hR.subset inter_subset_left)]

/-- The gap with `t` elements on the left. -/
theorem exists_notMem_ncard_eq (hR : R.Finite) (ht : t ≤ R.ncard) :
    ∃ a ∉ R, (R ∩ Iio a).ncard = t := by
  induction t with
  | zero =>
    obtain ⟨a, ha⟩ := hR.bddBelow
    have h1 : ∀ u ∈ R, a - 1 < u := fun u hu => by linarith [ha hu]
    refine ⟨a - 1, fun h => lt_irrefl _ (h1 _ h), ?_⟩
    rw [ncard_eq_zero (hR.subset inter_subset_left), eq_empty_iff_forall_notMem]
    exact fun u hu => (h1 u hu.1).not_gt hu.2
  | succ t ih =>
    obtain ⟨a, ha, hat⟩ := ih (by omega)
    obtain ⟨b, hb, hbt⟩ := exists_mem_of_notMem hR ha (by omega)
    obtain ⟨a', ha', hat'⟩ := exists_notMem_of_mem hR hb
    exact ⟨a', ha', by omega⟩

/-- The element with `t` elements on the left. -/
theorem exists_mem_ncard_eq (hR : R.Finite) (ht : t < R.ncard) :
    ∃ a ∈ R, (R ∩ Iio a).ncard = t := by
  obtain ⟨a, ha, hat⟩ := exists_notMem_ncard_eq hR ht.le
  obtain ⟨b, hb, hbt⟩ := exists_mem_of_notMem hR ha (by omega)
  exact ⟨b, hb, by omega⟩

/-- Between two reals with equally many elements on the left there is no element, except perhaps the
right one. -/
theorem notMem_of_ncard_eq (hR : R.Finite) {a a' : ℝ}
    (h : (R ∩ Iio a).ncard = (R ∩ Iio a').ncard) {u : ℝ} (hu : a ≤ u) (hu' : u < a') : u ∉ R := by
  intro hR'
  have h1 : R ∩ Iio a ⊂ R ∩ Iio a' :=
    ⟨fun b hb => ⟨hb.1, lt_trans hb.2 (hu.trans_lt hu')⟩, fun h2 => (h2 ⟨hR', hu'⟩).2.not_ge hu⟩
  exact (ncard_lt_ncard h1 (hR.subset inter_subset_left)).ne h

variable {K : Type*} {f : ℝ → K}

/-- A function that is locally constant on the gaps takes one value on each of them. -/
theorem eq_of_ncard_eq (hR : R.Finite) (hf : ∀ a ∉ R, ∀ᶠ u in 𝓝 a, f u = f a) {a a' : ℝ}
    (h : (R ∩ Iio a).ncard = (R ∩ Iio a').ncard) (hm : a ∈ R ↔ a' ∈ R) : f a = f a' := by
  wlog haa' : a ≤ a' generalizing a a'
  · exact (this h.symm hm.symm (le_of_not_ge haa')).symm
  rcases haa'.eq_or_lt with rfl | hlt
  · rfl
  have ha : a ∉ R := notMem_of_ncard_eq hR h le_rfl hlt
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  refine isPreconnected_Icc.constant (f := f) (fun u hu => ?_) (left_mem_Icc.2 haa')
    (right_mem_Icc.2 haa')
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, nhds_discrete K, tendsto_pure]
  refine hf u ?_
  rcases hu.2.eq_or_lt with rfl | h1
  · exact fun h2 => ha (hm.2 h2)
  · exact notMem_of_ncard_eq hR h hu.1 h1

/-- The colours of the gaps and elements of a finite set of reals, followed by given colours: the
colour `c t False` is the one of the gap with `t` elements on the left, and `c t True` is the one of
the element with `t` elements on the left. -/
theorem exists_row_colours (hR : R.Finite) (hf : ∀ a ∉ R, ∀ᶠ u in 𝓝 a, f u = f a)
    (b : ℕ → Prop → K) : ∃ c : ℕ → Prop → K, (∀ a, c (R ∩ Iio a).ncard (a ∈ R) = f a) ∧
      ∀ j, c (R.ncard + j) True = b j True ∧ c (R.ncard + j + 1) False = b (j + 1) False := by
  classical
  refine ⟨fun t p => if h : ∃ a, (R ∩ Iio a).ncard = t ∧ (a ∈ R ↔ p) then f h.choose else
    b (t - R.ncard) p, fun a => ?_, fun j => ⟨?_, ?_⟩⟩
  · have h : ∃ a', (R ∩ Iio a').ncard = (R ∩ Iio a).ncard ∧ (a' ∈ R ↔ a ∈ R) := ⟨a, rfl, Iff.rfl⟩
    simp only [dif_pos h]
    exact eq_of_ncard_eq hR hf h.choose_spec.1 h.choose_spec.2
  · have h : ¬∃ a, (R ∩ Iio a).ncard = R.ncard + j ∧ (a ∈ R ↔ True) := by
      rintro ⟨a, h1, h2⟩
      have h3 : R ∩ Iio a ⊂ R := ⟨inter_subset_left, fun h3 => lt_irrefl a (h3 (h2.2 trivial)).2⟩
      have := ncard_lt_ncard h3 hR
      omega
    simp only [dif_neg h, Nat.add_sub_cancel_left]
  · have h : ¬∃ a, (R ∩ Iio a).ncard = R.ncard + j + 1 ∧ (a ∈ R ↔ False) := by
      rintro ⟨a, h1, h2⟩
      have := ncard_le_ncard (inter_subset_left : R ∩ Iio a ⊆ R) hR
      omega
    simp only [dif_neg h]
    rw [add_assoc, Nat.add_sub_cancel_left]

end RowColours

end FurtherNotions.PlanarIsotopy
