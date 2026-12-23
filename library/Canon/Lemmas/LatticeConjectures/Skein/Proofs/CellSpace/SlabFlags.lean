import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Coordinates
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.VertexStrips
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The flags of a two-cell and the two sides of the two-cell

A flag lies on the two-cell of the curve through its point. Seen along that curve it is on one of
the two sides of the two-cell; the changes of vertex and edge keep the side and join all flags of
one two-cell on one side, the change of the three-cell exchanges the sides. Near a two-cell a
point of a tetrahedron has three coordinates: the share of the two-cell and the three-cell, the
share of the edge in the rest, and the share of the three-cell in the first sum.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.cellOf`: the two-cell of a flag.
* `LatticeConjectures.PlaquetteCurves.cellSide`: its side of the two-cell.
* `LatticeConjectures.Skein.shellPoint`: a point of a tetrahedron by the three coordinates.

## Main results

* `LatticeConjectures.PlaquetteCurves.changeSetoid_zero_one`: the flags of one side.
* `LatticeConjectures.PlaquetteCurves.shellMap_eq_spec`: what equal points share.
-/

open CombinatorialMapB Function Set
open RibbonGraphB (outward)
open scoped unitInterval

noncomputable section

namespace LatticeConjectures

namespace Skein

/-- The size of a signed share is the share. -/
theorem abs_outward_mul (b : Bool) {r : ℝ} (hr : 0 ≤ r) : |outward b * r| = r := by
  cases b <;> simp [outward, abs_of_nonneg hr]

/-- Equal signed shares are equal, on one side unless they vanish. -/
theorem outward_mul_inj {b b' : Bool} {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : outward b * r = outward b' * r') : r = r' ∧ (r = 0 ∨ b = b') := by
  have e : r = r' := by rw [← abs_outward_mul b hr, h, abs_outward_mul b' hr']
  refine ⟨e, or_iff_not_imp_left.2 fun h0 => ?_⟩
  subst e
  cases b <;> cases b' <;> simp [outward] at h <;> first | rfl | exact absurd (by linarith) h0

/-- The point of the tetrahedron in which two-cell and three-cell have the share `s`, the edge
the share `a` in the rest and the three-cell the share `q` in `s`. -/
def shellPoint (s a q : I) : stdSimplex ℝ (Fin 4) :=
  ⟨![(1 - s) * (1 - a), (1 - s) * a, s * (1 - q), s * q], fun i => by
    fin_cases i <;>
      simp [mul_nonneg, s.2.1, a.2.1, q.2.1, sub_nonneg.2 s.2.2, sub_nonneg.2 a.2.2,
        sub_nonneg.2 q.2.2], by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring⟩

/-- The four coordinates of the point. -/
theorem shellPoint_val (s a q : I) :
    (shellPoint s a q).1 0 = (1 - s) * (1 - a) ∧ (shellPoint s a q).1 1 = (1 - s) * a ∧
      (shellPoint s a q).1 2 = s * (1 - q) ∧ (shellPoint s a q).1 3 = s * q :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The sum of the last two coordinates. -/
theorem shellPoint_sum (s a q : I) :
    (shellPoint s a q).1 2 + (shellPoint s a q).1 3 = (s : ℝ) := by
  obtain ⟨-, -, h₂, h₃⟩ := shellPoint_val s a q
  rw [h₂, h₃]
  ring

/-- The point is continuous in its coordinates. -/
theorem continuous_shellPoint :
    Continuous fun z : I × I × I => shellPoint z.1 z.2.1 z.2.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
    Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

/-- The coordinates are determined by the point, the share of the edge unless the rest
vanishes. -/
theorem shellPoint_inj {s a q s' a' q' : I} (hs : 0 < (s : ℝ))
    (h : shellPoint s a q = shellPoint s' a' q') : s = s' ∧ q = q' ∧ ((s : ℝ) < 1 → a = a') := by
  have hc : ∀ i, (shellPoint s a q).1 i = (shellPoint s' a' q').1 i := fun i => by rw [h]
  obtain ⟨-, e₁, -, e₃⟩ := shellPoint_val s a q
  obtain ⟨-, f₁, -, f₃⟩ := shellPoint_val s' a' q'
  have es : s = s' := Subtype.ext (by
    rw [← shellPoint_sum s a q, ← shellPoint_sum s' a' q', hc 2, hc 3])
  subst es
  refine ⟨rfl, Subtype.ext (mul_left_cancel₀ hs.ne' ?_), fun hs1 =>
    Subtype.ext (mul_left_cancel₀ (sub_pos.2 hs1).ne' ?_)⟩
  · rw [← e₃, ← f₃, hc 3]
  · rw [← e₁, ← f₁, hc 1]

/-- Every point with a positive share of two-cell and three-cell has such coordinates. -/
theorem exists_shellPoint_eq (t : stdSimplex ℝ (Fin 4)) (h : 0 < t.1 2 + t.1 3) :
    ∃ s a q : I, shellPoint s a q = t := by
  have hsum : t.1 0 + t.1 1 + t.1 2 + t.1 3 = 1 := by
    rw [← Fin.sum_univ_four]
    exact t.2.2
  have h₀ := t.2.1 0
  have h₁ := t.2.1 1
  have h₂ := t.2.1 2
  have h₃ := t.2.1 3
  have hq : t.1 3 / (t.1 2 + t.1 3) ∈ I :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have ha : t.1 1 / (t.1 0 + t.1 1) ∈ I :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  refine ⟨⟨t.1 2 + t.1 3, by linarith, by linarith⟩, ⟨_, ha⟩, ⟨_, hq⟩,
    Subtype.ext (funext fun i => ?_)⟩
  have hr : (1 - (t.1 2 + t.1 3)) * (t.1 1 / (t.1 0 + t.1 1)) = t.1 1 := by
    rw [show 1 - (t.1 2 + t.1 3) = t.1 0 + t.1 1 by linarith]
    rcases (add_nonneg h₀ h₁).lt_or_eq with h01 | h01
    · rw [mul_div_cancel₀ _ h01.ne']
    · rw [← h01, zero_mul]
      linarith
  have hq' : (t.1 2 + t.1 3) * (t.1 3 / (t.1 2 + t.1 3)) = t.1 3 := mul_div_cancel₀ _ h.ne'
  fin_cases i
  · change (1 - (t.1 2 + t.1 3)) * (1 - _) = t.1 0
    linear_combination -hr - hsum
  · exact hr
  · change (t.1 2 + t.1 3) * (1 - _) = t.1 2
    linear_combination -hq'
  · exact hq'

/-- Off the two ends of the share `s` the vanishing coordinates do not depend on it. -/
theorem shellPoint_eq_zero_iff {s s' : I} (a q : I) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hs' : (s' : ℝ) ∈ Ioo (0 : ℝ) 1) (i : Fin 4) :
    (shellPoint s a q).1 i = 0 ↔ (shellPoint s' a q).1 i = 0 := by
  have h₁ : (1 : ℝ) - s ≠ 0 := (sub_pos.2 hs.2).ne'
  have h₂ : (1 : ℝ) - s' ≠ 0 := (sub_pos.2 hs'.2).ne'
  fin_cases i <;> simp [shellPoint, h₁, h₂, hs.1.ne', hs'.1.ne']

end Skein

namespace PlaquetteCurves

open _root_.LatticeConjectures.Skein SimplexGluing

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The two-cell of a flag: the curve through its point. -/
def cellOf (f : L.Flag) : P :=
  (L.isCurveFamily.exists_entersAt f.1.1).choose

/-- A flag is along its two-cell if the curve enters at its point. -/
def IsAlong (f : L.Flag) : Prop :=
  EntersAt L.chord joinPoint L.start (L.cellOf f) f.1.1

/-- Whether the sheet and the side of a flag agree. -/
def flagSide (f : L.Flag) : Bool :=
  f.2 == f.1.1.2.2.1

open Classical in
/-- The side of its two-cell on which a flag lies, seen along the curve. -/
def cellSide (f : L.Flag) : Bool :=
  if L.IsAlong f then L.flagSide f else !L.flagSide f

variable {L}

/-- The curve of a flag enters or leaves at its point. -/
theorem cellOf_spec (f : L.Flag) :
    EntersAt L.chord joinPoint L.start (L.cellOf f) f.1.1 ∨
      EntersAt L.chord joinPoint L.start (L.cellOf f) (L.chord f.1.1) :=
  (L.isCurveFamily.exists_entersAt f.1.1).choose_spec

/-- Where a curve enters or leaves is its two-cell. -/
theorem cellOf_eq {f : L.Flag} {p : P}
    (h : EntersAt L.chord joinPoint L.start p f.1.1 ∨
      EntersAt L.chord joinPoint L.start p (L.chord f.1.1)) : L.cellOf f = p := by
  rcases h with h | h
  · exact L.isCurveFamily.eq_of_entersAt h (cellOf_spec f)
  · refine L.isCurveFamily.eq_of_entersAt h ?_
    rw [L.chord_chord]
    exact (cellOf_spec f).symm

/-- A flag whose point a curve enters is along it. -/
theorem isAlong_of_entersAt {f : L.Flag} {p : P} (h : EntersAt L.chord joinPoint L.start p f.1.1) :
    L.cellOf f = p ∧ L.IsAlong f := by
  have e := cellOf_eq (Or.inl h)
  exact ⟨e, by rwa [IsAlong, e]⟩

/-- A flag whose point a curve leaves is not along it. -/
theorem not_isAlong_of_entersAt {f : L.Flag} {p : P}
    (h : EntersAt L.chord joinPoint L.start p (L.chord f.1.1)) :
    L.cellOf f = p ∧ ¬L.IsAlong f := by
  refine ⟨cellOf_eq (Or.inr h), fun h' => ?_⟩
  exact L.isCurveFamily.not_entersAt_chord h' h

/-- The side of a flag along its two-cell. -/
theorem cellSide_of_along {f : L.Flag} (h : L.IsAlong f) : L.cellSide f = L.flagSide f := by
  simp [cellSide, h]

/-- The side of a flag against its two-cell. -/
theorem cellSide_of_against {f : L.Flag} (h : ¬L.IsAlong f) :
    L.cellSide f = !L.flagSide f := by
  simp [cellSide, h]

/-- The change of the vertex keeps two-cell and side. -/
theorem cell_otherEnd (f : L.Flag) :
    L.cellOf (L.otherEnd f) = L.cellOf f ∧ L.cellSide (L.otherEnd f) = L.cellSide f := by
  let := Fintype.ofFinite D
  have hx : (L.otherEnd f).1.1 = joinPoint f.1.1 := by rw [L.otherEnd_eq]
  have hside : L.flagSide (L.otherEnd f) = !L.flagSide f := by
    rw [flagSide, flagSide, L.otherEnd_eq]
    simp only [(joinPoint_mid f.1.2).2.2]
    cases f.1.1.2.2.1 <;> cases f.2 <;> rfl
  rcases cellOf_spec f with h | h
  · have h' : EntersAt L.chord joinPoint L.start (L.cellOf f) (L.chord (L.otherEnd f).1.1) := by
      rw [← L.isCurveFamily.entersAt_join_iff, hx, joinPoint_joinPoint]
      exact h
    obtain ⟨e, hb⟩ := not_isAlong_of_entersAt h'
    exact ⟨e, by rw [cellSide_of_against hb, cellSide_of_along (isAlong_of_entersAt h).2, hside,
      Bool.not_not]⟩
  · have h' : EntersAt L.chord joinPoint L.start (L.cellOf f) (L.otherEnd f).1.1 := by
      rw [hx, L.isCurveFamily.entersAt_join_iff]
      exact h
    obtain ⟨e, hb⟩ := isAlong_of_entersAt h'
    exact ⟨e, by rw [cellSide_of_along hb, cellSide_of_against (not_isAlong_of_entersAt h).2,
      hside]⟩

/-- Going on along a curve keeps entering. -/
theorem entersAt_iterate_next_iff (p : P) (x : Γ.SidePoint L.mid L.corner) :
    ∀ k, EntersAt L.chord joinPoint L.start p (L.next^[k] x) ↔
      EntersAt L.chord joinPoint L.start p x
  | 0 => Iff.rfl
  | k + 1 => by
    rw [iterate_succ_apply']
    exact (L.isCurveFamily.entersAt_next_iff p _).trans (entersAt_iterate_next_iff p x k)

/-- The change of the edge keeps two-cell and side. -/
theorem cell_otherEdge (f : L.Flag) :
    L.cellOf (L.otherEdge f) = L.cellOf f ∧ L.cellSide (L.otherEdge f) = L.cellSide f := by
  obtain ⟨hx₁, hx₂⟩ := Skein.change_one_eq f
  change (L.otherEdge f).1.1 = _ at hx₁
  change (L.otherEdge f).2 = _ at hx₂
  set k := visitCorners L f.1.1
  have hside : L.flagSide (L.otherEdge f) = !L.flagSide f := by
    have hsheet : (L.otherEdge f).1.1.2.2.1 = not^[k] f.1.1.2.2.1 :=
      (congrArg (fun x : Γ.SidePoint L.mid L.corner => x.2.2.1) hx₁).trans
        ((L.chord_sheet _).trans (Skein.sheet_iterate_next _ k le_rfl))
    simp only [flagSide, hsheet, hx₂, iterate_succ_apply not k, Skein.beq_iterate_not]
    cases f.1.1.2.2.1 <;> cases f.2 <;> rfl
  rcases cellOf_spec f with h | h
  · have h' : EntersAt L.chord joinPoint L.start (L.cellOf f) (L.chord (L.otherEdge f).1.1) := by
      rw [hx₁, L.chord_chord]
      exact (entersAt_iterate_next_iff _ _ k).2 h
    obtain ⟨e, hb⟩ := not_isAlong_of_entersAt h'
    exact ⟨e, by rw [cellSide_of_against hb, cellSide_of_along (isAlong_of_entersAt h).2, hside,
      Bool.not_not]⟩
  · have h' : EntersAt L.chord joinPoint L.start (L.cellOf f) (L.otherEdge f).1.1 := by
      have e : L.next^[k] (L.otherEdge f).1.1 = L.chord f.1.1 := by
        rw [hx₁, L.iterate_next_chord _ k k le_rfl, Nat.sub_self, iterate_zero_apply]
      rw [← entersAt_iterate_next_iff _ _ k, e]
      exact h
    obtain ⟨e, hb⟩ := isAlong_of_entersAt h'
    exact ⟨e, by rw [cellSide_of_along hb, cellSide_of_against (not_isAlong_of_entersAt h).2,
      hside]⟩

/-- The change of the three-cell keeps the two-cell and changes the side. -/
theorem cell_otherSide (f : L.Flag) :
    L.cellOf (L.change 3 f) = L.cellOf f ∧ L.cellSide (L.change 3 f) = !L.cellSide f := by
  classical
  change L.cellOf (f.1, !f.2) = _ ∧ L.cellSide (f.1, !f.2) = _
  refine ⟨rfl, ?_⟩
  have hside : L.flagSide (f.1, !f.2) = !L.flagSide f := by
    simp only [flagSide]
    cases f.1.1.2.2.1 <;> cases f.2 <;> rfl
  by_cases h : L.IsAlong f
  · rw [cellSide_of_along h, cellSide_of_along (f := (f.1, !f.2)) h, hside]
  · rw [cellSide_of_against h, cellSide_of_against (f := (f.1, !f.2)) h, hside]

/-- Changes other than that of the two-cell keep the two-cell. -/
theorem cellOf_of_changeSetoid {f g : L.Flag} {S : Set (Fin 4)} (hS : (2 : Fin 4) ∉ S)
    (h : changeSetoid L.change S f g) : L.cellOf f = L.cellOf g := by
  refine changeSetoid_induction L.change L.cellOf (fun i hi a => ?_) h
  fin_cases i
  exacts [(cell_otherEnd a).1, (cell_otherEdge a).1, absurd hi hS, (cell_otherSide a).1]

/-- Changes of vertex and edge keep the side. -/
theorem cellSide_of_changeSetoid {f g : L.Flag} {S : Set (Fin 4)} (hS : (2 : Fin 4) ∉ S)
    (hS' : (3 : Fin 4) ∉ S) (h : changeSetoid L.change S f g) :
    L.cellSide f = L.cellSide g := by
  refine changeSetoid_induction L.change L.cellSide (fun i hi a => ?_) h
  fin_cases i
  exacts [(cell_otherEnd a).2, (cell_otherEdge a).2, absurd hi hS, absurd hi hS']

/-- Flags at one point on one side are equal. -/
theorem flag_eq_of_cellSide {f g : L.Flag} (hx : f.1.1 = g.1.1)
    (hs : L.cellSide f = L.cellSide g) : f = g := by
  classical
  obtain ⟨x, s⟩ := f
  obtain ⟨y, s'⟩ := g
  obtain rfl : x = y := Subtype.ext hx
  rcases Bool.eq_or_eq_not s' s with rfl | rfl
  · rfl
  · rw [show ((x, !s) : L.Flag) = L.change 3 (x, s) from rfl, (cell_otherSide _).2] at hs
    exact absurd hs.symm (Bool.not_ne_self _)

/-- **The flags on one side of a two-cell are joined by changes of vertex and edge.** -/
theorem changeSetoid_zero_one {f g : L.Flag} (hp : L.cellOf f = L.cellOf g)
    (hs : L.cellSide f = L.cellSide g) : changeSetoid L.change {0, 1} f g := by
  classical
  have step : ∀ i ∈ ({0, 1} : Set (Fin 4)), ∀ a,
      changeSetoid L.change {0, 1} a (L.change i a) := fun i hi a =>
    changeSetoid_change L.change hi a
  have hkeep : ∀ a b, changeSetoid L.change {0, 1} a b →
      L.cellOf a = L.cellOf b ∧ L.cellSide a = L.cellSide b := fun a b h =>
    ⟨cellOf_of_changeSetoid (by simp) h, cellSide_of_changeSetoid (by simp) (by simp) h⟩
  set x₀ : {x : Γ.SidePoint L.mid L.corner // x.2.1 = false} :=
    ⟨L.start (L.cellOf g), L.start_mid _⟩
  -- flags along the curve, by induction on the place of their points
  have key : ∀ n, ∀ a : L.Flag, L.next^[n] x₀.1 = a.1.1 → L.cellSide a = L.cellSide g →
      ∀ b : L.Flag, b.1.1 = x₀.1 → L.cellSide b = L.cellSide g →
        changeSetoid L.change {0, 1} b a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hsa b hb hsb
      rcases n with _ | n
      · rw [flag_eq_of_cellSide (hb.trans ha) (hsb.trans hsa.symm)]
      set j := Nat.findGreatest (fun j => (L.next^[j] x₀.1).2.1 = false) n with hj
      have hjn : j ≤ n := Nat.findGreatest_le n
      have hjm : (L.next^[j] x₀.1).2.1 = false :=
        Nat.findGreatest_spec (P := fun j => (L.next^[j] x₀.1).2.1 = false) n.zero_le x₀.2
      obtain ⟨c, hc, hsc⟩ : ∃ c : L.Flag, L.next^[j] x₀.1 = c.1.1 ∧
          L.cellSide c = L.cellSide g := by
        rcases Bool.eq_or_eq_not (L.cellSide g)
          (L.cellSide (⟨L.next^[j] x₀.1, hjm⟩, true)) with e | e
        · exact ⟨(⟨_, hjm⟩, true), rfl, e.symm⟩
        · refine ⟨(⟨_, hjm⟩, false), rfl, ?_⟩
          rw [e, ← (cell_otherSide _).2]
          rfl
      have hk : ∀ i, i < n - j → (L.next^[i + 1] c.1.1).2.1 = true := by
        intro i hi
        rw [← hc, ← iterate_add_apply]
        simpa using Nat.findGreatest_is_greatest (P := fun j => (L.next^[j] x₀.1).2.1 = false)
          (n := n) (show j < i + 1 + j by omega) (by omega)
      have hend : (L.next^[n - j + 1] c.1.1).2.1 = false := by
        rw [← hc, ← iterate_add_apply, show n - j + 1 + j = n + 1 by omega, ha]
        exact a.1.2
      have hc' := step 0 (by simp) (L.change 1 c)
      have hpt : (L.change 0 (L.change 1 c)).1.1 = a.1.1 := by
        change (L.otherEnd (L.otherEdge c)).1.1 = _
        rw [L.otherEnd_eq, L.otherEdge_eq c hk hend]
        change L.next (L.next^[n - j] c.1.1) = _
        rw [← iterate_succ_apply' L.next, ← hc, ← iterate_add_apply,
          show (n - j).succ + j = n + 1 by omega, ha]
      have hca : changeSetoid L.change {0, 1} c (L.change 0 (L.change 1 c)) :=
        Setoid.trans' _ (step 1 (by simp) c) hc'
      rw [flag_eq_of_cellSide hpt.symm (hsa.trans (hsc.symm.trans (hkeep _ _ hca).2))]
      exact Setoid.trans' _ (ih j (by omega) c hc hsc b hb hsb) hca
  have along : ∀ a, L.cellOf a = L.cellOf g → L.cellSide a = L.cellSide g →
      ∀ b : L.Flag, b.1.1 = x₀.1 → L.cellSide b = L.cellSide g →
        changeSetoid L.change {0, 1} b a := by
    intro a hpa hsa b hb hsb
    obtain ⟨a', haa', ⟨n, hn⟩⟩ : ∃ a', changeSetoid L.change {0, 1} a a' ∧
        EntersAt L.chord joinPoint L.start (L.cellOf a) a'.1.1 := by
      rcases cellOf_spec a with h | h
      · exact ⟨a, Setoid.refl' _ _, h⟩
      · refine ⟨L.change 0 a, step 0 (by simp) a, ?_⟩
        change EntersAt _ _ _ _ (L.otherEnd a).1.1
        rw [L.otherEnd_eq]
        exact (L.isCurveFamily.entersAt_join_iff _ _).2 h
    rw [hpa] at hn
    exact Setoid.trans' _ (key n a' hn ((hkeep _ _ haa').2.symm.trans hsa) b hb hsb)
      (Setoid.symm' _ haa')
  obtain ⟨b, hb, hsb⟩ : ∃ b : L.Flag, b.1.1 = x₀.1 ∧ L.cellSide b = L.cellSide g := by
    rcases Bool.eq_or_eq_not (L.cellSide g) (L.cellSide (x₀, true)) with e | e
    · exact ⟨(x₀, true), rfl, e.symm⟩
    · refine ⟨(x₀, false), rfl, ?_⟩
      rw [e, ← (cell_otherSide _).2]
      rfl
  exact Setoid.trans' _ (Setoid.symm' _ (along f hp hs b hb hsb)) (along g rfl rfl b hb hsb)

variable (L) in
/-- The point of the cellulated space with shell coordinates in the tetrahedron of a flag. -/
def shellMap (f : L.Flag) (s a q : I) : L.cellulatedSpace :=
  L.toCellulatedSpace f (shellPoint s a q)

/-- What equal points near a two-cell share. -/
theorem shellMap_eq_spec {f g : L.Flag} {s a q s' a' q' : I} (hs : 0 < (s : ℝ))
    (hq : (q : ℝ) < 1) (h : L.shellMap f s a q = L.shellMap g s' a' q') :
    s = s' ∧ q = q' ∧ L.cellOf f = L.cellOf g ∧
      ((q : ℝ) = 0 ∨ L.cellSide f = L.cellSide g) ∧ ((s : ℝ) < 1 → a = a') := by
  obtain ⟨he, hfg⟩ := (L.toCellulatedSpace_eq_iff _ _ _ _).1 h
  obtain ⟨rfl, rfl, ha⟩ := shellPoint_inj hs he
  have h2 : (2 : Fin 4) ∉ {i | (shellPoint s a q).1 i = 0} := fun h =>
    (mul_pos hs (sub_pos.2 hq)).ne' ((shellPoint_val s a q).2.2.1.symm.trans h)
  refine ⟨rfl, rfl, cellOf_of_changeSetoid h2 hfg, or_iff_not_imp_left.2 fun h0 => ?_, ha⟩
  exact cellSide_of_changeSetoid h2 (fun h =>
    mul_ne_zero hs.ne' h0 ((shellPoint_val s a q).2.2.2.symm.trans h)) hfg

/-- Points that agree at one share `s` between zero and one agree at every other. -/
theorem shellMap_congr {f g : L.Flag} {s a q a' q' : I} (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h : L.shellMap f s a q = L.shellMap g s a' q') (s' : I) (hs' : (s' : ℝ) ∈ Ioo (0 : ℝ) 1) :
    L.shellMap f s' a q = L.shellMap g s' a' q' := by
  obtain ⟨he, hfg⟩ := (L.toCellulatedSpace_eq_iff _ _ _ _).1 h
  obtain ⟨-, rfl, ha⟩ := shellPoint_inj hs.1 he
  obtain rfl := ha hs.2
  exact (L.toCellulatedSpace_eq_iff _ _ _ _).2 ⟨rfl, changeSetoid_mono _
    (fun i hi => (shellPoint_eq_zero_iff a q hs hs' i).1 hi) hfg⟩

/-- On the line over the barycentre of a two-cell a point is given by side and share. -/
theorem shellMap_one_eq {f g : L.Flag} {a a' q : I} (hp : L.cellOf f = L.cellOf g)
    (hs : (q : ℝ) = 0 ∨ L.cellSide f = L.cellSide g) :
    L.shellMap f 1 a q = L.shellMap g 1 a' q := by
  have hsame : ∀ b : I, shellPoint 1 b q = shellPoint 1 a' q := fun b =>
    Subtype.ext (funext fun i => by fin_cases i <;> simp [shellPoint])
  refine (L.toCellulatedSpace_eq_iff _ _ _ _).2 ⟨hsame a, ?_⟩
  have h01 : ∀ g', L.cellOf f = L.cellOf g' → L.cellSide f = L.cellSide g' →
      changeSetoid L.change {i | (shellPoint 1 a q).1 i = 0} f g' := fun g' h₁ h₂ => by
    refine changeSetoid_mono _ ?_ (changeSetoid_zero_one h₁ h₂)
    rintro i (rfl | rfl) <;> simp [shellPoint]
  rcases Bool.eq_or_eq_not (L.cellSide f) (L.cellSide g) with e | e
  · exact h01 g hp e
  · rcases hs with h0 | h0
    · obtain ⟨h₁, h₂⟩ := cell_otherSide g
      refine Setoid.trans' _ (h01 (L.change 3 g) (hp.trans h₁.symm) (e.trans h₂.symm)) ?_
      exact Setoid.symm' _ (changeSetoid_change _
        (S := {i | (shellPoint 1 a q).1 i = 0}) (i := 3)
        ((shellPoint_val 1 a q).2.2.2.trans (mul_eq_zero_of_right _ h0)) g)
    · exact h01 g hp h0

/-- The points are continuous in their coordinates. -/
theorem continuous_shellMap (f : L.Flag) :
    Continuous fun z : I × I × I => L.shellMap f z.1 z.2.1 z.2.2 :=
  (SimplexGluing.continuous_mk L.change f).comp continuous_shellPoint

end PlaquetteCurves

end LatticeConjectures
