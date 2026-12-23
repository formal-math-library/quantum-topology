/-
A cycle of Lee's complex of a pretzel diagram with one short band of negative crossings.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Points
import Canon.Lemmas.Knot.SliceRibbon.AlternatingPath
import Canon.Lemmas.Knot.SliceRibbon.PretzelBandsDiagram
import Mathlib.Data.Nat.Choose.Basic

/-!
# A cycle of high degree on three bands

Let a diagram consist of three bands of odd numbers of crossings, in one of which the strand of
positive slope is the upper one and in the two others the lower one, the first band being the
shortest.  For every orientation its crossings in the first band are negative and the others
positive.  A cycle is built from the states in which the first `a` and `b` crossings of the long
bands and any `a + b` crossings of the short band are changed from the oriented smoothing, with
binomial coefficients; it shows `3 ≤ s_max`.

* `KhovanovB.PretzelCycle.three_le_sMax`: the bound.
-/

namespace KhovanovB

namespace PretzelCycle

open Diagram ColourCycle AlternatingPath Finset Equiv

variable {D : PD} {n : Fin 3 → ℕ} {o : Fin 3 → Bool}

/-- The band and the position of the crossing with a given number. -/
def coord (n : Fin 3 → ℕ) (v : ℕ) : Fin 3 × ℕ :=
  if v < n 0 then (0, v) else if v < n 0 + n 1 then (1, v - n 0) else (2, v - (n 0 + n 1))

/-- The number `bandStart n i + j` has the coordinates `i`, `j`. -/
theorem coord_bandStart {i : Fin 3} {j : ℕ} (hj : j < n i) :
    coord n (bandStart n i + j) = (i, j) := by
  unfold coord
  fin_cases i <;> simp [bandStart] at hj ⊢
  · simp [hj]
  · simp [hj]
  · omega

/-- The four positions of a dart. -/
theorem zmodFour_cases : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide

/-- Even and odd positions of darts. -/
theorem zmodFour_parity :
    ((0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3) ∧
      ((1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 3) ∧
      ((1 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 0) ∧
      ((2 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2) := by decide

/-- The position chosen by a point is kept exactly at the even positions. -/
theorem zmodFour_point : ∀ s : ZMod 4,
    ((if decide (s = 2) then (2 : ZMod 4) else 0) = s ↔ s = 0 ∨ s = 2) ∧
      ((s + 1 = 0 ∨ s + 1 = 2) ↔ ¬(s = 0 ∨ s = 2)) ∧
      ((s = 1 ∨ s = 3) ↔ ¬(s = 0 ∨ s = 2)) := by decide

/-- The circle of the oriented state through a point: the bottom one, the top one, or one inside
a band. -/
def node (n : Fin 3 → ℕ) (x : D.Crossing × Bool) : Fin 2 ⊕ (Fin 3 × ℕ) :=
  let p := coord n x.1.val
  let l := if x.2 then p.2 else p.2 + 1
  if l = 0 then .inl 0 else if l = n p.1 then .inl 1 else .inr (p.1, l)

/-- The colouring that alternates along every band. -/
def altColour (n : Fin 3 → ℕ) (x : D.Crossing × Bool) : Bool :=
  Sum.elim (fun e => decide (e = 1)) (fun p => decide (Odd p.2)) (node n x)

/-- The crossings that do not carry the oriented smoothing. -/
def flipped (s : D.State) : Finset D.Crossing :=
  univ.filter fun c => s c ≠ D.oddOver c

/-- The product of the factors of the saddles at the changed crossings. -/
noncomputable def saddles (F : Finset D.Crossing) (κ : D.Crossing × Bool → Bool) : ℂ :=
  ∏ c ∈ F, ColourCycle.flip (c, false) (c, true) κ

section

variable (H : IsThreeBands D n o) (hn : ∀ i, 0 < n i)
include H hn

/-- The crossing in a position of a band. -/
def cr (i : Fin 3) (j : ℕ) : D.Crossing :=
  ⟨bandStart n i + j % n i, by
    have h1 := Nat.mod_lt j (hn i)
    have h2 := H.numCrossings
    fin_cases i <;> simp [bandStart] at h1 ⊢ <;> omega⟩

/-- The number of a crossing of a band. -/
theorem val_cr {i : Fin 3} {j : ℕ} (hj : j < n i) : (cr H hn i j).val = bandStart n i + j := by
  simp [cr, Nat.mod_eq_of_lt hj]

/-- The coordinates of a crossing of a band. -/
theorem coord_cr {i : Fin 3} {j : ℕ} (hj : j < n i) : coord n (cr H hn i j).val = (i, j) := by
  rw [val_cr H hn hj, coord_bandStart hj]

/-- Every crossing lies in a band. -/
theorem exists_cr (c : D.Crossing) : ∃ i j, j < n i ∧ cr H hn i j = c := by
  have hc : c.val < D.numCrossings := c.isLt
  have h2 := H.numCrossings
  by_cases h0 : c.val < n 0
  · exact ⟨0, c.val, h0, Fin.ext (by rw [val_cr H hn h0]; simp [bandStart])⟩
  by_cases h1 : c.val < n 0 + n 1
  · have h : c.val - n 0 < n 1 := by omega
    exact ⟨1, _, h, Fin.ext (by rw [val_cr H hn h]; simp [bandStart]; omega)⟩
  · have h : c.val - (n 0 + n 1) < n 2 := by omega
    exact ⟨2, _, h, Fin.ext (by rw [val_cr H hn h]; simp [bandStart]; omega)⟩

/-- Different positions are different crossings. -/
theorem cr_inj {i i' : Fin 3} {j j' : ℕ} (hj : j < n i) (hj' : j' < n i')
    (h : cr H hn i j = cr H hn i' j') : i = i' ∧ j = j' := by
  have := congrArg (fun c : D.Crossing => coord n c.val) h
  simpa [coord_cr H hn hj, coord_cr H hn hj', Prod.ext_iff] using this

/-- A sum over the crossings is a sum over the bands. -/
theorem sum_cr {M : Type*} [AddCommMonoid M] (f : D.Crossing → M) :
    ∑ c, f c = ∑ i, ∑ j ∈ range (n i), f (cr H hn i j) := by
  rw [← Finset.sum_sigma univ (fun i => range (n i)) (fun x => f (cr H hn x.1 x.2))]
  symm
  refine Finset.sum_nbij (fun x => cr H hn x.1 x.2) (fun x _ => mem_univ _) ?_ ?_ fun _ _ => rfl
  · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy h
    simp only [mem_coe, mem_sigma, mem_univ, mem_range, true_and] at hx hy
    obtain ⟨rfl, rfl⟩ := cr_inj H hn hx hy h
    rfl
  · intro c _
    obtain ⟨i, j, hj, rfl⟩ := exists_cr H hn c
    exact ⟨⟨i, j⟩, by simp [hj], rfl⟩

/-- The upper strand in a band. -/
theorem oddOver_cr {i : Fin 3} {j : ℕ} (hj : j < n i) : D.oddOver (cr H hn i j) = o i :=
  H.oddOver i _ (by rw [val_cr H hn hj]; omega) (by rw [val_cr H hn hj]; omega)

/-- The arcs inside a band. -/
theorem edge_inner {i : Fin 3} {j : ℕ} (hj : j + 1 < n i) :
    D.edge (cr H hn i j, 0) = (cr H hn i (j + 1), 1) ∧
      D.edge (cr H hn i j, 3) = (cr H hn i (j + 1), 2) :=
  have h1 := val_cr H hn (show j < n i by omega)
  have h2 := val_cr H hn hj
  H.inner i _ _ (by omega) (by omega) (by omega)

/-- The arcs between the tops of the bands. -/
theorem edge_top (i : Fin 3) :
    D.edge (cr H hn i (n i - 1), 3) = (cr H hn (i + 1) (n (i + 1) - 1), 0) :=
  H.top i _ _ (by have := hn i; rw [val_cr H hn (by omega)]; omega)
    (by have := hn (i + 1); rw [val_cr H hn (by omega)]; omega)

/-- The arcs between the bottoms of the bands. -/
theorem edge_bottom (i : Fin 3) : D.edge (cr H hn i 0, 2) = (cr H hn (i + 1) 0, 1) :=
  H.bottom i _ _ (by rw [val_cr H hn (hn i)]; rfl) (by rw [val_cr H hn (hn (i + 1))]; rfl)

/-- An arc has one end at a dart with even and one at a dart with odd position. -/
theorem edge_parity (d : D.Dart) :
    (d.2 = 0 ∨ d.2 = 2) ↔ ((D.edge d).2 = 1 ∨ (D.edge d).2 = 3) := by
  obtain ⟨c, s⟩ := d
  obtain ⟨i, j, hj, rfl⟩ := exists_cr H hn c
  have h12 : j ≠ 0 → D.edge (cr H hn i j, 1) = (cr H hn i (j - 1), 0) ∧
      D.edge (cr H hn i j, 2) = (cr H hn i (j - 1), 3) := fun h0 => by
    obtain ⟨a, b⟩ := edge_inner H hn (i := i) (j := j - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at a b
    exact ⟨by rw [← a, D.edge_edge], by rw [← b, D.edge_edge]⟩
  have hprev : D.edge (cr H hn i 0, 1) = (cr H hn (i + 2) 0, 2) := by
    have h := edge_bottom H hn (i + 2)
    rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero] at h
    rw [← h, D.edge_edge]
  have hprev' : D.edge (cr H hn i (n i - 1), 0) = (cr H hn (i + 2) (n (i + 2) - 1), 3) := by
    have h := edge_top H hn (i + 2)
    rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero] at h
    rw [← h, D.edge_edge]
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 :=
    zmodFour_cases s
  · by_cases hl : j + 1 < n i
    · rw [(edge_inner H hn hl).1]; simp [zmodFour_parity]
    · rw [show j = n i - 1 by omega, hprev']; simp [zmodFour_parity]
  · by_cases h0 : j = 0
    · rw [h0, hprev]; simp [zmodFour_parity]
    · rw [(h12 h0).1]; simp [zmodFour_parity]
  · by_cases h0 : j = 0
    · rw [h0, edge_bottom H hn i]; simp [zmodFour_parity]
    · rw [(h12 h0).2]; simp [zmodFour_parity]
  · by_cases hl : j + 1 < n i
    · rw [(edge_inner H hn hl).2]; simp [zmodFour_parity]
    · rw [show j = n i - 1 by omega, edge_top H hn i]; simp [zmodFour_parity]

/-- The points: the darts at the upper left and lower right corners. -/
noncomputable def points : Points D (D.Crossing × Bool) :=
  Points.ofInverse (fun x => (x.1, if x.2 then 2 else 0)) (fun d => (d.1, decide (d.2 = 2)))
    (fun x => by obtain ⟨c, b⟩ := x; cases b <;> rfl)
    (fun d => by
      have key : ∀ e : D.Dart,
          ((e.1, if decide (e.2 = 2) then (2 : ZMod 4) else 0) = e) ↔ (e.2 = 0 ∨ e.2 = 2) :=
        fun e => ⟨fun h => (zmodFour_point e.2).1.1 (congrArg Prod.snd h),
          fun h => Prod.ext rfl ((zmodFour_point e.2).1.2 h)⟩
      rw [key, key, edge_parity H hn d]
      exact (zmodFour_point (D.edge d).2).2.2)
    (fun c i => by
      simp only [Prod.mk.injEq, true_and]
      rw [(zmodFour_point (i + 1)).1, (zmodFour_point i).1]
      exact (zmodFour_point i).2.1)
    (fun c => (c, false)) (fun c => (c, true)) (fun _ => rfl) (fun _ => rfl)
    (fun c h => by simp at h)

omit H hn in
/-- The oriented smoothing at every crossing. -/
theorem smooth_oddOver (c : D.Crossing) :
    D.smooth D.oddOver (c, 0) = (c, 3) ∧ D.smooth D.oddOver (c, 2) = (c, 1) := by
  unfold PD.smooth
  rw [D.isOver_eq, D.isOver_eq]
  constructor <;> rw [if_neg (by cases D.oddOver c <;> simp [zmodFour_parity])]
  · exact Prod.ext rfl (show (0 : ZMod 4) - 1 = 3 by decide)
  · exact Prod.ext rfl (show (2 : ZMod 4) - 1 = 1 by decide)

/-- The circles of the oriented state inside a band. -/
theorem perm_inner {i : Fin 3} {j : ℕ} (hj : j + 1 < n i) :
    (points H hn).perm D.oddOver (cr H hn i j, false) = (cr H hn i (j + 1), true) := by
  apply (points H hn).ι_injective
  rw [(points H hn).ι_perm]
  exact (congrArg D.edge (smooth_oddOver _).1).trans (edge_inner H hn hj).2

/-- The circle of the oriented state through the tops. -/
theorem perm_top (i : Fin 3) :
    (points H hn).perm D.oddOver (cr H hn i (n i - 1), false) =
      (cr H hn (i + 1) (n (i + 1) - 1), false) := by
  apply (points H hn).ι_injective
  rw [(points H hn).ι_perm]
  exact (congrArg D.edge (smooth_oddOver _).1).trans (edge_top H hn i)

/-- The circle of the oriented state through the bottoms. -/
theorem perm_bottom (i : Fin 3) :
    (points H hn).perm D.oddOver (cr H hn (i + 1) 0, true) = (cr H hn i 0, true) := by
  apply (points H hn).ι_injective
  rw [(points H hn).ι_perm]
  refine (congrArg D.edge (smooth_oddOver _).2).trans ?_
  rw [← edge_bottom H hn i, D.edge_edge]
  rfl

/-- The circles of the oriented state inside a band, backwards. -/
theorem perm_inner' {i : Fin 3} {j : ℕ} (hj : j + 1 < n i) :
    (points H hn).perm D.oddOver (cr H hn i (j + 1), true) = (cr H hn i j, false) := by
  apply (points H hn).ι_injective
  rw [(points H hn).ι_perm]
  refine (congrArg D.edge (smooth_oddOver _).2).trans ?_
  rw [← (edge_inner H hn hj).1, D.edge_edge]
  rfl

/-- A point on the circle between two crossings of a band. -/
def pt (i : Fin 3) (l : ℕ) : D.Crossing × Bool :=
  if l < n i then (cr H hn i l, true) else (cr H hn i (n i - 1), false)

/-- An invariant colouring at the upper left point of a crossing. -/
theorem colour_false {κ : D.Crossing × Bool → Bool}
    (hκ : Invariant ((points H hn).perm D.oddOver) κ) {i : Fin 3} {j : ℕ} (hj : j < n i) :
    κ (cr H hn i j, false) = κ (pt H hn i (j + 1)) := by
  unfold pt
  split_ifs with h
  · rw [← hκ, perm_inner H hn h]
  · rw [show n i - 1 = j by omega]

/-- An invariant colouring at the lower right point of a crossing. -/
theorem colour_true (κ : D.Crossing × Bool → Bool) {i : Fin 3} {j : ℕ} (hj : j < n i) :
    κ (cr H hn i j, true) = κ (pt H hn i j) := by
  simp [pt, hj]

/-- The ends of all bands have the same colours. -/
theorem colour_ends {κ : D.Crossing × Bool → Bool}
    (hκ : Invariant ((points H hn).perm D.oddOver) κ) (i : Fin 3) :
    κ (pt H hn i 0) = κ (pt H hn 0 0) ∧ κ (pt H hn i (n i)) = κ (pt H hn 0 (n 0)) := by
  have b : ∀ i, κ (pt H hn (i + 1) 0) = κ (pt H hn i 0) := fun i => by
    simp only [pt, hn, if_true]
    rw [← hκ (cr H hn (i + 1) 0, true), perm_bottom]
  have t : ∀ i, κ (pt H hn (i + 1) (n (i + 1))) = κ (pt H hn i (n i)) := fun i => by
    simp only [pt, lt_irrefl, if_false]
    rw [← hκ (cr H hn i (n i - 1), false), perm_top]
  fin_cases i
  · exact ⟨rfl, rfl⟩
  · exact ⟨b 0, t 0⟩
  · exact ⟨(b 1).trans (b 0), (t 1).trans (t 0)⟩

/-- The circle through a point of a band. -/
theorem node_cr {i : Fin 3} {j : ℕ} (hj : j < n i) (b : Bool) :
    node n (cr H hn i j, b) = (if (if b then j else j + 1) = 0 then .inl 0
      else if (if b then j else j + 1) = n i then .inl 1
      else .inr (i, if b then j else j + 1)) := by
  simp [node, coord_cr H hn hj]

/-- The circle through a point is constant on the circles. -/
theorem node_perm (x : D.Crossing × Bool) :
    node n ((points H hn).perm D.oddOver x) = node n x := by
  obtain ⟨c, b⟩ := x
  obtain ⟨i, j, hj, rfl⟩ := exists_cr H hn c
  cases b
  · by_cases h : j + 1 < n i
    · rw [perm_inner H hn h, node_cr H hn h, node_cr H hn hj]; simp
    · have hn' := hn (i + 1)
      have hje : j = n i - 1 := by omega
      subst hje
      rw [perm_top, node_cr H hn (by omega), node_cr H hn hj]
      simp [show n (i + 1) - 1 + 1 = n (i + 1) by omega, show n i - 1 + 1 = n i by omega,
        (hn i).ne', hn'.ne']
  · cases j with
    | zero =>
      have e : i + 2 + 1 = i := by
        rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
      have h := perm_bottom H hn (i + 2)
      rw [e] at h
      rw [h, node_cr H hn (hn _), node_cr H hn hj]
      simp
    | succ j =>
      rw [perm_inner' H hn hj, node_cr H hn (by omega), node_cr H hn hj]
      simp

/-- A representative of each circle. -/
theorem node_pt {i : Fin 3} {l : ℕ} (hl : l ≤ n i) :
    node n (pt H hn i l) =
      if l = 0 then .inl 0 else if l = n i then .inl 1 else .inr (i, l) := by
  unfold pt
  split_ifs with h
  all_goals (first | rw [node_cr H hn h] | rw [node_cr H hn (by have := hn i; omega)])
  all_goals simp_all
  all_goals (have := hn i; (try split_ifs) <;> (try simp_all) <;> omega)

/-- The oriented state has at least as many circles as the bands leave. -/
theorem le_numCycles :
    n 0 + n 1 + n 2 ≤ numCycles ((points H hn).perm D.oddOver) + 1 := by
  have hx : ∀ x, ∀ m : ℕ, node n (((points H hn).perm D.oddOver ^ m) x) = node n x := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, node_perm, ih]
  let f : Quotient (Perm.SameCycle.setoid ((points H hn).perm D.oddOver)) → Fin 2 ⊕ (Fin 3 × ℕ) :=
    Quotient.lift (node n) fun x y h => by
      obtain ⟨m, rfl⟩ := (h : ((points H hn).perm D.oddOver).SameCycle x y).exists_nat_pow_eq
      exact (hx x m).symm
  let g : Fin 2 ⊕ (Σ i : Fin 3, Fin (n i - 1)) →
      Quotient (Perm.SameCycle.setoid ((points H hn).perm D.oddOver)) :=
    Sum.elim (fun e => Quotient.mk _ (pt H hn 0 (if e = 0 then 0 else n 0)))
      (fun p => Quotient.mk _ (pt H hn p.1 (p.2.val + 1)))
  have hg : Function.Injective g := by
    refine Function.Injective.of_comp (f := f) ?_
    have e : f ∘ g = Sum.map id (fun p => (p.1, p.2.val + 1)) := by
      funext x
      rcases x with e | ⟨i, l⟩
      · show node n (pt H hn 0 (if e = 0 then 0 else n 0)) = _
        obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
        · rw [if_pos rfl, node_pt H hn (Nat.zero_le _)]; simp
        · rw [node_pt H hn (by simp)]; simp [(hn 0).ne']
      · show node n (pt H hn i (l.val + 1)) = _
        have := l.isLt
        rw [node_pt H hn (by omega)]
        simp [show l.val + 1 ≠ n i by omega]
    rw [e]
    refine Function.Injective.sumMap Function.injective_id ?_
    rintro ⟨i, l⟩ ⟨i', l'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [Fin.ext (show l.val = l'.val by omega)]
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card, ← numCycles_eq_natCard, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma, Fin.sum_univ_three] at this
  simp only [Fintype.card_fin] at this
  have := hn 0; have := hn 1; have := hn 2
  omega

/-- The alternating colouring is constant on the circles of the oriented state. -/
theorem invariant_altColour : Invariant ((points H hn).perm D.oddOver) (altColour n) :=
  fun x => by simp only [altColour, node_perm]

/-- The alternating colouring along a band. -/
theorem altColour_pt (hodd : ∀ i, Odd (n i)) {i : Fin 3} {l : ℕ} (hl : l ≤ n i) :
    altColour n (pt H hn i l) = decide (Odd l) := by
  rw [altColour, node_pt H hn hl]
  split_ifs with h h'
  · simp [h]
  · simp [h', hodd i]
  · rfl

/-- The positions of those crossings in a band. -/
def band (s : D.State) (i : Fin 3) : Finset ℕ :=
  (range (n i)).filter fun j => s (cr H hn i j) ≠ o i

/-- The colours along a band. -/
def wt (κ : D.Crossing × Bool → Bool) (i : Fin 3) (l : ℕ) : Bool :=
  κ (pt H hn i l)

/-- The base chain on the oriented state. -/
noncomputable def base : (D.Crossing × Bool → Bool) → ℂ :=
  {κ | Invariant ((points H hn).perm D.oddOver) κ}.indicator
    fun κ => mon [] κ / cycleRoot ((points H hn).perm D.oddOver) κ

/-- The factor of a band. -/
noncomputable def bandWeight (s : D.State) (κ : D.Crossing × Bool → Bool) (i : Fin 3) : ℂ :=
  if band H hn s i = range (band H hn s i).card then
    weight (wt H hn κ i) (n i) (band H hn s i).card else 0

end

/-- The binomial coefficients of the cycle. -/
def coeff (a b : ℕ) : ℂ :=
  if Odd a ∧ Odd b then 0 else (-1) ^ (a / 2 + b / 2) * ((a / 2 + b / 2).choose (a / 2) : ℕ)

/-- The coefficients satisfy the equations of a cycle. -/
theorem coeff_identity (a b : ℕ) (hab : 1 ≤ a + b) (x y : ℂ) :
    (if a = 0 then 0 else coeff (a - 1) b * (x + (-1) ^ (a - 1) * y)) +
        (-1) ^ a * (if b = 0 then 0 else coeff a (b - 1) * (x + (-1) ^ (b - 1) * y)) +
      (-1) ^ (a + b) * (coeff a b * (x - (-1) ^ (a + b) * y)) = 0 := by
  have hee : ∀ m l, coeff (2 * m) (2 * l) = (-1) ^ (m + l) * ((m + l).choose m : ℕ) := fun m l => by
    simp [coeff, Nat.not_odd_iff_even]
  have hoe : ∀ m l, coeff (2 * m + 1) (2 * l) = (-1) ^ (m + l) * ((m + l).choose m : ℕ) :=
    fun m l => by
    rw [coeff, if_neg (by simp [Nat.not_odd_iff_even]), show (2 * m + 1) / 2 = m by omega,
      show 2 * l / 2 = l by omega]
  have heo : ∀ m l, coeff (2 * m) (2 * l + 1) = (-1) ^ (m + l) * ((m + l).choose m : ℕ) :=
    fun m l => by
    rw [coeff, if_neg (by simp [Nat.not_odd_iff_even]), show (2 * l + 1) / 2 = l by omega,
      show 2 * m / 2 = m by omega]
  have hoo : ∀ m l, coeff (2 * m + 1) (2 * l + 1) = 0 := fun m l => by simp [coeff]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' b
  · rcases m with _ | m <;> rcases l with _ | l
    · simp at hab
    · rw [if_pos (by omega), if_neg (show 2 * (l + 1) ≠ 0 by omega),
        show 2 * (l + 1) - 1 = 2 * l + 1 by omega, hee, heo]
      simp [pow_add, pow_mul]
      ring
    · rw [if_neg (show 2 * (m + 1) ≠ 0 by omega), if_pos (show 2 * 0 = 0 by rfl),
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hee, hoe]
      simp [pow_add, pow_mul]
      ring
    · rw [if_neg (by omega), if_neg (by omega), show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (l + 1) - 1 = 2 * l + 1 by omega, hee, hoe, heo,
        show m + 1 + l = m + (l + 1) by omega, show m + 1 + (l + 1) = m + (l + 1) + 1 by omega,
        Nat.choose_succ_succ' (m + (l + 1)) m]
      simp only [pow_add, pow_one, pow_mul, neg_one_sq, one_pow]
      push_cast
      ring
  · rw [if_neg (show 2 * l + 1 ≠ 0 by omega), show 2 * l + 1 - 1 = 2 * l by omega, hee, heo]
    rcases m with _ | m
    · simp [pow_add, pow_mul]
    · rw [if_neg (by omega), show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hoo]
      simp [pow_add, pow_mul]
  · rw [if_neg (show 2 * m + 1 ≠ 0 by omega), show 2 * m + 1 - 1 = 2 * m by omega, hee, hoe]
    rcases l with _ | l
    · simp [pow_add, pow_mul]
    · rw [if_neg (show 2 * (l + 1) ≠ 0 by omega), show 2 * (l + 1) - 1 = 2 * l + 1 by omega, hoo]
      simp [pow_add, pow_mul]
  · rw [if_neg (by omega), if_neg (by omega), show 2 * m + 1 - 1 = 2 * m by omega,
      show 2 * l + 1 - 1 = 2 * l by omega, hoo, heo, hoe]
    simp [pow_mul, pow_add]

/-- The changes of the oriented smoothing at a set of crossings. -/
def changed (F : Finset D.Crossing) : D.State :=
  fun c => if c ∈ F then !D.oddOver c else D.oddOver c

/-- A state is the oriented one changed at its changed crossings. -/
theorem changed_flipped (s : D.State) : changed (flipped s) = s := by
  funext c
  unfold changed flipped
  by_cases h : s c = D.oddOver c
  · simp [h]
  · simp only [mem_filter, mem_univ, true_and, ne_eq, h, not_false_eq_true, if_true]
    revert h
    cases s c <;> cases D.oddOver c <;> simp

section

variable (H : IsThreeBands D n o) (hn : ∀ i, 0 < n i)
include H hn

/-- Every changed crossing lowers the degree by one. -/
theorem saddles_base_mem_fil (F : Finset D.Crossing) :
    (fun κ => saddles F κ * base H hn κ) ∈ Fil ((points H hn).perm (changed F))
      ((numCycles ((points H hn).perm D.oddOver) : ℤ) - F.card) := by
  induction F using Finset.induction_on with
  | empty =>
    have e : changed (∅ : Finset D.Crossing) = D.oddOver := by funext c; simp [changed]
    rw [e, card_empty, Nat.cast_zero, sub_zero]
    refine Submodule.subset_span ⟨[], by simp, ?_⟩
    funext κ
    simp [saddles, base]
  | @insert c F hc ih =>
    have hs : changed F c = D.oddOver c := if_neg hc
    have hu : changed (insert c F) = Function.update (changed F) c (!D.oddOver c) := by
      funext d
      by_cases hd : d = c
      · subst hd; simp [changed]
      · simp [changed, hd]
    have hperm : (points H hn).perm (changed (insert c F)) =
        (points H hn).perm (changed F) * swap (c, false) (c, true) := by
      rw [hu]
      cases ho : D.oddOver c
      · exact (points H hn).perm_update (hs.trans ho)
      · have e := (points H hn).perm_update
          (s := Function.update (changed F) c false) (c := c) (by simp)
        rw [Function.update_idem, show Function.update (changed F) c true = changed F from
          Function.update_eq_self_iff.2 (hs.trans ho).symm] at e
        show (points H hn).perm (Function.update (changed F) c false) = _
        rw [e, mul_assoc]
        erw [swap_mul_self, mul_one]
    rw [hperm]
    have h := flip_mem_fil ih (show (c, false) ≠ (c, true) by simp)
    rw [card_insert_of_notMem hc, Nat.cast_succ,
      show ∀ x y : ℤ, x - (y + 1) = x - y - 1 from fun x y => by ring]
    convert h using 1
    funext κ
    simp [saddles, prod_insert hc, mul_assoc]

/-- The chain of the cycle, the short band being `ρ`. -/
noncomputable def chain (ρ : Fin 3) (s : D.State) (κ : D.Crossing × Bool → Bool) : ℂ :=
  (if (band H hn s ρ).card = (band H hn s (ρ + 1)).card + (band H hn s (ρ + 2)).card then
      coeff (band H hn s (ρ + 1)).card (band H hn s (ρ + 2)).card else 0) *
    (bandWeight H hn s κ (ρ + 1) * bandWeight H hn s κ (ρ + 2)) *
      (saddles (flipped s) κ * base H hn κ)

/-- The number of changed crossings is the sum over the bands. -/
theorem card_flipped (s : D.State) : (flipped s).card = ∑ i, (band H hn s i).card := by
  rw [flipped, card_filter, sum_cr H hn]
  refine sum_congr rfl fun i _ => ?_
  rw [band, card_filter]
  exact sum_congr rfl fun j hj => by rw [oddOver_cr H hn (mem_range.1 hj)]

/-- The changed positions lie in their band. -/
theorem band_subset (s : D.State) (i : Fin 3) : band H hn s i ⊆ range (n i) :=
  filter_subset _ _

/-- The crossings with the smoothing `1` in a band. -/
theorem count_ones (s : D.State) (i : Fin 3) :
    Nat.count (fun l => s (cr H hn i l) = true) (n i) =
      if o i then n i - (band H hn s i).card else (band H hn s i).card := by
  rw [Nat.count_eq_card_filter_range]
  cases hi : o i
  · simp [band, hi]
  · have h := card_filter_add_card_filter_not (s := range (n i))
      (fun l => s (cr H hn i l) = true)
    rw [card_range] at h
    simp only [band, hi, if_true] at *
    simp only [ne_eq] at *
    omega

variable {ρ : Fin 3}

omit H hn in
/-- The three bands are `ρ`, `ρ + 1` and `ρ + 2`. -/
theorem sum_roles {M : Type*} [AddCommMonoid M] (ρ : Fin 3) (f : Fin 3 → M) :
    ∑ i, f i = f ρ + f (ρ + 1) + f (ρ + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases ρ <;> simp [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> abel

/-- **The degree of the chain.** -/
theorem chain_mem_fil (hodd : ∀ i, Odd (n i)) (hρ : o ρ = true) (hP : o (ρ + 1) = false)
    (hQ : o (ρ + 2) = false) (hnP : n ρ < n (ρ + 1)) (hnQ : n ρ < n (ρ + 2)) (s : D.State) :
    chain H hn ρ s ∈ Fil ((points H hn).perm s)
      (3 - ((univ.filter fun c => s c = true).card : ℤ) - ((n (ρ + 1) + n (ρ + 2) : ℕ) : ℤ) +
        2 * (n ρ : ℤ)) := by
  set a := (band H hn s (ρ + 1)).card with ha
  set b := (band H hn s (ρ + 2)).card with hb
  set k := (band H hn s ρ).card with hk
  by_cases hkab : k = a + b
  swap
  · have e : chain H hn ρ s = 0 := by
      funext κ
      simp [chain, ← hk, ← ha, ← hb, hkab]
    rw [e]
    exact Submodule.zero_mem _
  by_cases hp : band H hn s (ρ + 1) = range a ∧ band H hn s (ρ + 2) = range b
  swap
  · have e : chain H hn ρ s = 0 := by
      funext κ
      rw [not_and_or] at hp
      rcases hp with hp | hp
      · simp [chain, bandWeight, ← ha, hp]
      · simp [chain, bandWeight, ← hb, hp]
    rw [e]
    exact Submodule.zero_mem _
  have hkr : k ≤ n ρ := by simpa using card_le_card (band_subset H hn s ρ)
  have hF : (flipped s).card = k + a + b := by
    rw [card_flipped H hn, sum_roles ρ]
  have hones : (univ.filter fun c => s c = true).card = n ρ := by
    rw [card_filter, sum_cr H hn, sum_roles ρ]
    simp only [← card_filter, ← Nat.count_eq_card_filter_range, count_ones H hn, hρ, hP, hQ,
      if_true, Bool.false_eq_true, if_false, ← hk, ← ha, ← hb]
    omega
  have hcyc := le_numCycles H hn
  have hsum : n 0 + n 1 + n 2 = n ρ + n (ρ + 1) + n (ρ + 2) := by
    rw [← Fin.sum_univ_three, sum_roles ρ]
  have hwP := hasDegree_weight (pt H hn (ρ + 1)) (n := n (ρ + 1)) (i := a) (by omega) (hodd _)
  have hwQ := hasDegree_weight (pt H hn (ρ + 2)) (n := n (ρ + 2)) (i := b) (by omega) (hodd _)
  have h := ((hwP.mul hwQ).const_mul (coeff a b)) _ _ _ (saddles_base_mem_fil H hn (flipped s))
  rw [changed_flipped] at h
  have h' : chain H hn ρ s ∈ Fil ((points H hn).perm s)
      ((numCycles ((points H hn).perm D.oddOver) : ℤ) - ((flipped s).card : ℤ) -
        2 * ((n (ρ + 1) : ℤ) - 1 - a + ((n (ρ + 2) : ℤ) - 1 - b))) := by
    convert h using 1
    funext κ
    simp only [chain, bandWeight, ← hk, ← ha, ← hb, if_pos hkab, if_pos hp.1, if_pos hp.2]
    rfl
  exact fil_antitone _ (by omega) h'

/-- Outside the oriented circles the chain vanishes. -/
theorem chain_of_not_invariant {κ : D.Crossing × Bool → Bool}
    (hκ : ¬ Invariant ((points H hn).perm D.oddOver) κ) (s : D.State) :
    chain H hn ρ s κ = 0 := by
  simp [chain, base, Set.indicator_of_notMem (show κ ∉ {κ | Invariant _ κ} from hκ)]

/-- The states differing at one crossing of a band. -/
theorem band_update {s : D.State} {i : Fin 3} {j : ℕ} (hj : j < n i) (v : Bool) :
    band H hn (Function.update s (cr H hn i j) v) i =
        (if v ≠ o i then insert j (band H hn s i) else (band H hn s i).erase j) ∧
      ∀ i', i' ≠ i → band H hn (Function.update s (cr H hn i j) v) i' = band H hn s i' := by
  have hne : ∀ i' l, l < n i' → (i' ≠ i ∨ l ≠ j) →
      Function.update s (cr H hn i j) v (cr H hn i' l) = s (cr H hn i' l) := fun i' l hl h =>
    Function.update_of_ne (fun e => by
      obtain ⟨e1, e2⟩ := cr_inj H hn hl hj e
      exact h.elim (fun h => h e1) (fun h => h e2)) _ _
  refine ⟨?_, fun i' hi' => filter_congr fun l hl => by rw [hne i' l (mem_range.1 hl) (Or.inl hi')]⟩
  ext l
  by_cases hlj : l = j
  · subst hlj
    split_ifs with hv <;> simp [band, hj, hv]
  · split_ifs <;> simp only [mem_insert, mem_erase, ne_eq, hlj, false_or, not_false_eq_true,
      true_and, band, mem_filter, mem_range] <;>
    exact and_congr_right fun hl => by rw [hne i l hl (Or.inr hlj)]

omit H hn in
/-- The changed crossings after changing one. -/
theorem flipped_update (s : D.State) (c : D.Crossing) :
    flipped (Function.update s c false) =
      if D.oddOver c then insert c (flipped s) else (flipped s).erase c := by
  ext d
  by_cases hd : d = c
  · subst hd
    cases h : D.oddOver d <;> simp [flipped, h]
  · split_ifs <;> simp [flipped, hd]

/-- The number of ones in the bands before one of them. -/
def onesBefore (s : D.State) (i : Fin 3) : ℕ :=
  ∑ i' ∈ univ.filter (· < i), Nat.count (fun l => s (cr H hn i' l) = true) (n i')

/-- The sign of an edge of the cube. -/
theorem edgeSign_cr (s : D.State) {i : Fin 3} {j : ℕ} (hj : j < n i) :
    (KhovanovB.edgeSign (Function.update s (cr H hn i j) false) (cr H hn i j) : ℂ) =
      (-1) ^ onesBefore H hn s i * (-1) ^ Nat.count (fun l => s (cr H hn i l) = true) j := by
  rw [← pow_add, KhovanovB.edgeSign]
  push_cast
  congr 1
  set c := cr H hn i j
  have e : univ.filter (fun k => k < c ∧ Function.update s c false k = true) =
      univ.filter fun k => k < c ∧ s k = true := by
    refine filter_congr fun k _ => and_congr_right fun hk => ?_
    rw [Function.update_of_ne (ne_of_lt hk)]
  rw [e, card_filter, sum_cr H hn, onesBefore, sum_filter]
  have hlt : ∀ i' l, l < n i' → (cr H hn i' l < c ↔ i' < i ∨ i' = i ∧ l < j) := by
    intro i' l hl
    rw [Fin.lt_def, val_cr H hn hl, val_cr H hn hj]
    fin_cases i <;> fin_cases i' <;> simp [bandStart] at hl hj ⊢ <;> omega
  rw [← Fintype.sum_ite_eq' i (fun i' => Nat.count (fun l => s (cr H hn i' l) = true) j),
    ← sum_add_distrib]
  refine sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy i' i with h | rfl | h
  · rw [if_pos h, if_neg h.ne, add_zero, Nat.count_eq_card_filter_range, card_filter]
    exact sum_congr rfl fun l hl => by simp [hlt i' l (mem_range.1 hl), h]
  · rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, Nat.count_eq_card_filter_range,
      card_filter]
    rw [← sum_subset (range_subset_range.2 hj.le) (f := fun l =>
      if cr H hn i' l < c ∧ s (cr H hn i' l) = true then 1 else 0)]
    · refine sum_congr rfl fun l hl => ?_
      have hlj := mem_range.1 hl
      simp [hlt i' l (hlj.trans hj), hlj]
    · intro l hl hl'
      simp only [mem_range, not_lt] at hl hl'
      simp [hlt i' l hl, hl'.not_gt]
  · rw [if_neg h.not_gt, if_neg h.ne', zero_add]
    exact sum_eq_zero fun l hl => by
      simp [hlt i' l (mem_range.1 hl), h.not_gt, h.ne']

/-- The signs in front of the three bands differ by the numbers of their changed crossings. -/
theorem neg_one_pow_onesBefore (hodd : Odd (n ρ)) (hρ : o ρ = true) (hP : o (ρ + 1) = false)
    (hQ : o (ρ + 2) = false) (s : D.State)
    (hk : (band H hn s ρ).card + 1 =
      (band H hn s (ρ + 1)).card + (band H hn s (ρ + 2)).card) :
    (-1 : ℂ) ^ onesBefore H hn s (ρ + 2) =
        (-1) ^ onesBefore H hn s (ρ + 1) * (-1) ^ (band H hn s (ρ + 1)).card ∧
      (-1 : ℂ) ^ onesBefore H hn s ρ = (-1) ^ onesBefore H hn s (ρ + 1) *
        (-1) ^ ((band H hn s (ρ + 1)).card + (band H hn s (ρ + 2)).card) := by
  have hkr : (band H hn s ρ).card ≤ n ρ := by simpa using card_le_card (band_subset H hn s ρ)
  have c := count_ones H hn s
  obtain ⟨m, hm⟩ := hodd
  simp only [neg_one_pow_eq_pow_mod_two (R := ℂ) (n := onesBefore H hn s _)]
  have hc0 := c ρ
  have hc1 := c (ρ + 1)
  have hc2 := c (ρ + 2)
  rw [hρ] at hc0
  rw [hP] at hc1
  rw [hQ] at hc2
  simp only [if_true, Bool.false_eq_true, if_false] at hc0 hc1 hc2
  simp only [← pow_add]
  constructor <;> rw [neg_one_pow_eq_pow_mod_two (R := ℂ)] <;>
    conv_rhs => rw [neg_one_pow_eq_pow_mod_two (R := ℂ)]
  all_goals congr 1
  all_goals
    fin_cases ρ <;>
      simp [onesBefore, sum_filter, Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] at hc0 hc1 hc2 hm hk hkr ⊢ <;>
      omega

/-- **The chain is a cycle.** -/
theorem sum_edgeSign_chain (hodd : ∀ i, Odd (n i)) (hρ : o ρ = true) (hP : o (ρ + 1) = false)
    (hQ : o (ρ + 2) = false) (hnP : n ρ < n (ρ + 1)) (hnQ : n ρ < n (ρ + 2)) (s : D.State)
    (κ : D.Crossing × Bool → Bool) :
    ∑ c : D.Crossing, (if s c = true then
      (KhovanovB.edgeSign (Function.update s c false) c : ℂ) *
        ColourCycle.flip (c, false) (c, true) κ * chain H hn ρ (Function.update s c false) κ
      else 0) = 0 := by
  by_cases hκ : Invariant ((points H hn).perm D.oddOver) κ
  swap
  · exact sum_eq_zero fun c _ => by simp [chain_of_not_invariant H hn hκ]
  set W := saddles (flipped s) κ * base H hn κ with hWdef
  set A := band H hn s (ρ + 1) with hA
  set B := band H hn s (ρ + 2) with hB
  set R := band H hn s ρ with hR
  set wP := bandWeight H hn s κ (ρ + 1) with hwP
  set wQ := bandWeight H hn s κ (ρ + 2) with hwQ
  have hne3 : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  obtain ⟨n01, n02, n12⟩ := hne3 ρ
  -- the terms of the long band `ρ + 1`
  have tP : ∀ j ∈ range (n (ρ + 1)), (if s (cr H hn (ρ + 1) j) = true then
      (KhovanovB.edgeSign (Function.update s (cr H hn (ρ + 1) j) false) (cr H hn (ρ + 1) j) : ℂ) *
        ColourCycle.flip (cr H hn (ρ + 1) j, false) (cr H hn (ρ + 1) j, true) κ *
          chain H hn ρ (Function.update s (cr H hn (ρ + 1) j) false) κ else 0) =
      ((-1) ^ onesBefore H hn s (ρ + 1) *
        ((if R.card + 1 = A.card + B.card then coeff (A.card - 1) B.card else 0) * wQ * W)) *
      (if j ∈ A then (-1) ^ (A.filter (· < j)).card *
        (if A.erase j = range (A.card - 1) then
          weight (wt H hn κ (ρ + 1)) (n (ρ + 1)) (A.card - 1) else 0) else 0) := by
    intro j hj
    have hjn := mem_range.1 hj
    have hmem : j ∈ A ↔ s (cr H hn (ρ + 1) j) = true := by simp [hA, band, hj, hP]
    by_cases hs : s (cr H hn (ρ + 1) j) = true
    swap
    · rw [if_neg hs, if_neg (mt hmem.1 hs), mul_zero]
    rw [if_pos hs, if_pos (hmem.2 hs), edgeSign_cr H hn s hjn]
    have e0 : Nat.count (fun l => s (cr H hn (ρ + 1) l) = true) j = (A.filter (· < j)).card := by
      rw [Nat.count_eq_card_filter_range, hA, band, filter_filter, hP]
      congr 1
      ext l
      simp only [mem_filter, mem_range, ne_eq, Bool.not_eq_false]
      exact ⟨fun h => ⟨h.1.trans hjn, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
    obtain ⟨b1, b2⟩ := band_update H hn (s := s) hjn false
    rw [hP] at b1
    simp only [ne_eq, not_true_eq_false, if_false] at b1
    have hfl : (flipped (Function.update s (cr H hn (ρ + 1) j) false)) =
        (flipped s).erase (cr H hn (ρ + 1) j) := by
      rw [flipped_update, oddOver_cr H hn hjn, hP]
      simp
    have hmem' : cr H hn (ρ + 1) j ∈ flipped s := by simp [flipped, oddOver_cr H hn hjn, hP, hs]
    rw [e0, hWdef, saddles, ← mul_prod_erase _ _ hmem']
    simp only [chain, bandWeight, saddles, hfl, b1, b2 _ n01, b2 _ n12.symm, ← hR, ← hA, ← hB,
      card_erase_of_mem (hmem.2 hs), hwQ]
    have hA1 : 1 ≤ A.card := card_pos.2 ⟨j, hmem.2 hs⟩
    simp only [show R.card = A.card - 1 + B.card ↔ R.card + 1 = A.card + B.card by omega]
    ring
  -- the terms of the long band `ρ + 2`
  have tQ : ∀ j ∈ range (n (ρ + 2)), (if s (cr H hn (ρ + 2) j) = true then
      (KhovanovB.edgeSign (Function.update s (cr H hn (ρ + 2) j) false) (cr H hn (ρ + 2) j) : ℂ) *
        ColourCycle.flip (cr H hn (ρ + 2) j, false) (cr H hn (ρ + 2) j, true) κ *
          chain H hn ρ (Function.update s (cr H hn (ρ + 2) j) false) κ else 0) =
      ((-1) ^ onesBefore H hn s (ρ + 2) *
        ((if R.card + 1 = A.card + B.card then coeff A.card (B.card - 1) else 0) * wP * W)) *
      (if j ∈ B then (-1) ^ (B.filter (· < j)).card *
        (if B.erase j = range (B.card - 1) then
          weight (wt H hn κ (ρ + 2)) (n (ρ + 2)) (B.card - 1) else 0) else 0) := by
    intro j hj
    have hjn := mem_range.1 hj
    have hmem : j ∈ B ↔ s (cr H hn (ρ + 2) j) = true := by simp [hB, band, hj, hQ]
    by_cases hs : s (cr H hn (ρ + 2) j) = true
    swap
    · rw [if_neg hs, if_neg (mt hmem.1 hs), mul_zero]
    rw [if_pos hs, if_pos (hmem.2 hs), edgeSign_cr H hn s hjn]
    have e0 : Nat.count (fun l => s (cr H hn (ρ + 2) l) = true) j = (B.filter (· < j)).card := by
      rw [Nat.count_eq_card_filter_range, hB, band, filter_filter, hQ]
      congr 1
      ext l
      simp only [mem_filter, mem_range, ne_eq, Bool.not_eq_false]
      exact ⟨fun h => ⟨h.1.trans hjn, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
    obtain ⟨b1, b2⟩ := band_update H hn (s := s) hjn false
    rw [hQ] at b1
    simp only [ne_eq, not_true_eq_false, if_false] at b1
    have hfl : (flipped (Function.update s (cr H hn (ρ + 2) j) false)) =
        (flipped s).erase (cr H hn (ρ + 2) j) := by
      rw [flipped_update, oddOver_cr H hn hjn, hQ]
      simp
    have hmem' : cr H hn (ρ + 2) j ∈ flipped s := by simp [flipped, oddOver_cr H hn hjn, hQ, hs]
    rw [e0, hWdef, saddles, ← mul_prod_erase _ _ hmem']
    simp only [chain, bandWeight, saddles, hfl, b1, b2 _ n02, b2 _ n12, ← hR, ← hA, ← hB,
      card_erase_of_mem (hmem.2 hs), hwP]
    have hB1 : 1 ≤ B.card := card_pos.2 ⟨j, hmem.2 hs⟩
    simp only [show R.card = A.card + (B.card - 1) ↔ R.card + 1 = A.card + B.card by omega]
    ring
  -- the terms of the short band
  have tR : ∀ j ∈ range (n ρ), (if s (cr H hn ρ j) = true then
      (KhovanovB.edgeSign (Function.update s (cr H hn ρ j) false) (cr H hn ρ j) : ℂ) *
        ColourCycle.flip (cr H hn ρ j, false) (cr H hn ρ j, true) κ *
          chain H hn ρ (Function.update s (cr H hn ρ j) false) κ else 0) =
      ((-1) ^ onesBefore H hn s ρ *
        ((if R.card + 1 = A.card + B.card then coeff A.card B.card else 0) * (wP * wQ) * W)) *
      (if j ∈ R then 0 else (-1) ^ Nat.count (fun l => ¬ l ∈ R) j *
        (σ (wt H hn κ ρ (j + 1)) + σ (wt H hn κ ρ j))) := by
    intro j hj
    have hjn := mem_range.1 hj
    have hmem : j ∈ R ↔ s (cr H hn ρ j) = false := by simp [hR, band, hj, hρ]
    by_cases hs : s (cr H hn ρ j) = true
    swap
    · rw [if_neg hs, if_pos (hmem.2 (by simpa using hs)), mul_zero]
    have hnm : j ∉ R := fun h => by simp [hmem.1 h] at hs
    rw [if_pos hs, if_neg hnm, edgeSign_cr H hn s hjn]
    have e0 : Nat.count (fun l => s (cr H hn ρ l) = true) j = Nat.count (fun l => ¬ l ∈ R) j := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      refine filter_congr fun l hl => ?_
      simp [hR, band, hρ, (mem_range.1 hl).trans hjn]
    obtain ⟨b1, b2⟩ := band_update H hn (s := s) hjn false
    rw [hρ] at b1
    simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, if_true] at b1
    have hfl : (flipped (Function.update s (cr H hn ρ j) false)) =
        insert (cr H hn ρ j) (flipped s) := by
      rw [flipped_update, oddOver_cr H hn hjn, hρ]
      simp
    have hmem' : cr H hn ρ j ∉ flipped s := by simp [flipped, oddOver_cr H hn hjn, hρ, hs]
    have hflip := flip_mul_flip (cr H hn ρ j, false) (cr H hn ρ j, true) κ
    rw [colour_false H hn hκ hjn, colour_true H hn κ hjn] at hflip
    rw [e0, hWdef]
    simp only [chain, bandWeight, saddles, hfl, b1, b2 _ n01.symm, b2 _ n02.symm, ← hR, ← hA,
      ← hB, card_insert_of_notMem hnm, prod_insert hmem', hwP, hwQ, wt]
    rw [← hflip]
    ring
  rw [sum_cr H hn, sum_roles ρ, sum_congr rfl tP, sum_congr rfl tQ, sum_congr rfl tR,
    ← mul_sum, ← mul_sum, ← mul_sum]
  by_cases hk : R.card + 1 = A.card + B.card
  swap
  · simp [if_neg hk]
  by_cases hW : W = 0
  · simp [hW]
  -- the saddles at the changed crossings see equal colours
  have hsad : ∀ c ∈ flipped s, κ (c, false) = κ (c, true) := fun c hc => by
    by_contra hne
    apply hW
    rw [hWdef, saddles, prod_eq_zero hc (if_neg hne), zero_mul]
  have heq : ∀ i, ∀ l ∈ band H hn s i, wt H hn κ i l = wt H hn κ i (l + 1) := fun i l hl => by
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    have h := hsad (cr H hn i l) (by simp [flipped, oddOver_cr H hn (mem_range.1 hl1), hl2])
    rw [colour_false H hn hκ (mem_range.1 hl1), colour_true H hn κ (mem_range.1 hl1)] at h
    exact h.symm
  have hlo : ∀ i, wt H hn κ i 0 = wt H hn κ 0 0 := fun i => (colour_ends H hn hκ i).1
  have hhi : ∀ i, wt H hn κ i (n i) = wt H hn κ 0 (n 0) := fun i => (colour_ends H hn hκ i).2
  set x := σ (wt H hn κ 0 0) with hx
  set y := σ (wt H hn κ 0 (n 0)) with hy
  have hkr : R.card ≤ n ρ := by simpa using card_le_card (band_subset H hn s ρ)
  have merge : ∀ i, (band H hn s i).card ≤ R.card + 1 → n ρ < n i →
      ∑ j ∈ range (n i), (if j ∈ band H hn s i then
          (-1 : ℂ) ^ ((band H hn s i).filter (· < j)).card *
            (if (band H hn s i).erase j = range ((band H hn s i).card - 1) then
              weight (wt H hn κ i) (n i) ((band H hn s i).card - 1) else 0) else 0) =
        (if (band H hn s i).card = 0 then 0 else
          (x + (-1) ^ ((band H hn s i).card - 1) * y) * bandWeight H hn s κ i) := by
    intro i hle hlt
    rw [sum_ite_mem, inter_eq_right.2 (band_subset H hn s i)]
    by_cases h0 : (band H hn s i).card = 0
    · rw [if_pos h0, card_eq_zero.1 h0, sum_empty]
    rw [if_neg h0]
    obtain ⟨m, hm⟩ : ∃ m, (band H hn s i).card = m + 1 := ⟨_, (Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.2 h0)).symm⟩
    obtain ⟨u, hu⟩ := hodd ρ
    obtain ⟨v, hv⟩ := hodd i
    rw [hm, Nat.add_sub_cancel, bandWeight, hm, hx, hy, ← hlo i, ← hhi i]
    exact sum_merge (wt H hn κ i) (n i) (band_subset H hn s i) hm (by omega) (hodd i) (heq i)
  have hAle : A.card ≤ R.card + 1 := by omega
  have hBle : B.card ≤ R.card + 1 := by omega
  have hsplit := sum_split (wt H hn κ ρ) (n ρ) (fun l => l ∈ R) fun l _ hl => heq ρ l hl
  have hcount : Nat.count (fun l => ¬ l ∈ R) (n ρ) = n ρ - R.card := by
    rw [Nat.count_eq_card_filter_range, filter_not, card_sdiff]
    congr 1
    · exact card_range _
    · congr 1
      ext l
      simp only [mem_inter, mem_filter, mem_range]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨mem_range.1 (band_subset H hn s ρ h), h⟩,
        mem_range.1 (band_subset H hn s ρ h)⟩⟩
  have hpar : (-1 : ℂ) ^ (n ρ - R.card) = (-1) ^ (A.card + B.card) := by
    obtain ⟨u, hu⟩ := hodd ρ
    rw [neg_one_pow_eq_pow_mod_two (R := ℂ), neg_one_pow_eq_pow_mod_two (R := ℂ)
      (n := A.card + B.card)]
    congr 1
    omega
  rw [merge (ρ + 1) hAle hnP, merge (ρ + 2) hBle hnQ, hsplit, hcount, hpar, hlo, hhi, ← hA, ← hB,
    ← hx, ← hy, ← hwP, ← hwQ, if_pos hk, if_pos hk, if_pos hk]
  obtain ⟨eQ, eR⟩ := neg_one_pow_onesBefore H hn (hodd ρ) hρ hP hQ s hk
  rw [eQ, eR, ← hA, ← hB]
  have hid := coeff_identity A.card B.card (by omega) x y
  set p := (-1 : ℂ) ^ onesBefore H hn s (ρ + 1)
  by_cases ha : A.card = 0 <;> by_cases hb : B.card = 0 <;>
    simp only [ha, hb, if_true, if_false] at hid ⊢ <;>
    linear_combination (p * wP * wQ * W) * hid

/-- The signs of the crossings for every orientation: a band is negative exactly when the strand
of positive slope is the upper one. -/
theorem sign_cr (hodd : ∀ i, Odd (n i)) (O : D.Orientation) {i : Fin 3} {j : ℕ} (hj : j < n i) :
    D.sign O (cr H hn i j) = if o i then -1 else 1 := by
  let A : Fin 3 → Bool := fun i => O.out (cr H hn i 0, 1)
  let B : Fin 3 → Bool := fun i => O.out (cr H hn i 0, 2)
  have opp : ∀ c : D.Crossing, O.out (c, 0) = !O.out (c, 2) ∧ O.out (c, 3) = !O.out (c, 1) :=
    fun c => ⟨by
      rw [← O.out_opp (c, 2)]
      exact congrArg O.out (Prod.ext rfl (show (0 : ZMod 4) = 2 + 2 by decide)), by
      rw [← O.out_opp (c, 1)]
      exact congrArg O.out (Prod.ext rfl (show (3 : ZMod 4) = 1 + 2 by decide))⟩
  have hout : ∀ i, ∀ j < n i, O.out (cr H hn i j, 1) = (if Odd j then B i else A i) ∧
      O.out (cr H hn i j, 2) = (if Odd j then A i else B i) := by
    intro i j
    induction j with
    | zero => intro _; simp [A, B]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨e1, e2⟩ := edge_inner H hn (i := i) (j := j) hj
      rw [← e1, ← e2, O.out_edge, O.out_edge, (opp _).1, (opp _).2, Bool.not_not, Bool.not_not,
        h1, h2]
      by_cases hjo : Odd j <;> simp [hjo, Nat.odd_add_one]
  have hb : ∀ i, A (i + 1) = !B i := fun i => by
    show O.out (cr H hn (i + 1) 0, 1) = _
    rw [← edge_bottom H hn i, O.out_edge]
  have htop : ∀ i, B (i + 1) = !A i := fun i => by
    have hl : ∀ i, O.out (cr H hn i (n i - 1), 1) = A i ∧ O.out (cr H hn i (n i - 1), 2) = B i := by
      intro i
      obtain ⟨u, hu⟩ := hodd i
      have h := hout i (n i - 1) (by omega)
      rw [if_neg, if_neg] at h
      · exact h
      all_goals (rw [Nat.not_odd_iff_even]; exact ⟨u, by omega⟩)
    have h := congrArg O.out (edge_top H hn i)
    rw [O.out_edge, (opp _).1, (opp _).2, (hl i).1, (hl (i + 1)).2, Bool.not_not] at h
    rw [h, Bool.not_not]
  have hAB : ∀ i, A i ≠ B i := fun i => by
    have e : i + 1 + 1 + 1 = i := by revert i; decide
    have h1 := hb (i + 1 + 1)
    rw [e, htop (i + 1), Bool.not_not, hb i] at h1
    rw [h1]
    simp
  obtain ⟨h1, h2⟩ := hout i j hj
  unfold PD.sign
  rw [(opp _).1, h1, h2, oddOver_cr H hn hj]
  have := hAB i
  revert this
  by_cases hjo : Odd j <;> simp [hjo] <;> cases A i <;> cases B i <;> cases o i <;> simp

end

/-- **The bound.**  A diagram of three bands of odd numbers of crossings, the shortest of them
with the strand of positive slope on top and the two others with it below, has `3 ≤ s_max`. -/
theorem three_le_sMax (H : IsThreeBands D n o) {ρ : Fin 3} (hodd : ∀ i, Odd (n i))
    (hρ : o ρ = true) (hP : o (ρ + 1) = false) (hQ : o (ρ + 2) = false)
    (hnP : n ρ < n (ρ + 1)) (hnQ : n ρ < n (ρ + 2)) (O : D.Orientation) :
    3 ≤ sMax D O := by
  have hn : ∀ i, 0 < n i := fun i => (hodd i).pos
  refine ColourCycle.le_sMax (points H hn) O D.isPlanar H.loops (chain H hn ρ) (fun s κ _ => ?_)
    (fun s => ?_) ⟨D.oddOver, altColour n, invariant_altColour H hn, fun c => ?_, ?_⟩
  · exact sum_edgeSign_chain H hn hodd hρ hP hQ hnP hnQ s κ
  · refine fil_antitone _ (le_of_eq ?_) (chain_mem_fil H hn hodd hρ hP hQ hnP hnQ s)
    have e : ∀ v : ℤ, ((univ.filter fun c => D.sign O c = v).card : ℤ) =
        ∑ i, if (if o i then -1 else 1) = v then (n i : ℤ) else 0 := fun v => by
      rw [card_filter, sum_cr H hn]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl fun j hj => by rw [sign_cr H hn hodd O (mem_range.1 hj)]]
      split_ifs <;> simp
    rw [e, e, sum_roles ρ, sum_roles ρ, hρ, hP, hQ]
    norm_num
  · obtain ⟨i, j, hj, rfl⟩ := exists_cr H hn c
    show altColour n (cr H hn i j, false) ≠ altColour n (cr H hn i j, true)
    rw [colour_false H hn (invariant_altColour H hn) hj, colour_true H hn (altColour n) hj,
      altColour_pt H hn hodd (by omega), altColour_pt H hn hodd hj.le]
    by_cases hjo : Odd j <;> simp [Nat.odd_add_one, hjo]
  · have e0 : ∀ i, band H hn D.oddOver i = ∅ := fun i =>
      filter_eq_empty_iff.2 fun j hj => by
        simpa using oddOver_cr H hn (mem_range.1 hj)
    have ew : ∀ i, bandWeight H hn D.oddOver (altColour n) i = 1 := fun i => by
      simp only [bandWeight, e0, card_empty, range_zero, if_true, weight, pow_zero, one_mul]
      refine if_pos fun l hl => ?_
      obtain ⟨-, hl⟩ := mem_Ico.1 hl
      show altColour n (pt H hn i l) ≠ altColour n (pt H hn i (l + 1))
      rw [altColour_pt H hn hodd hl.le, altColour_pt H hn hodd (by omega)]
      by_cases hlo : Odd l <;> simp [Nat.odd_add_one, hlo]
    have ef : flipped D.oddOver = ∅ := filter_eq_empty_iff.2 fun c _ => by simp
    simp only [chain, e0, card_empty, add_zero, if_true, ew, ef, saddles, prod_empty, one_mul,
      mul_one, coeff]
    rw [base, Set.indicator_of_mem (show altColour n ∈ {κ | Invariant _ κ} from
      invariant_altColour H hn)]
    simp [mon, cycleRoot_ne_zero]

end PretzelCycle

end KhovanovB
