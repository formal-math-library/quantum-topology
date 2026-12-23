import Canon.PlanarAlgebra.AnnularTL.CellModule
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of the cell modules of the affine Temperley–Lieb algebras

The cell module `W_{t,z}(t + 2 k)` has dimension `(t + 2 k).choose k`: it has a basis indexed by the
sets of `k` of the outer points. A diagram gives the set of the points where a curve returning to
the outer circle starts, which determines the diagram up to turning the inner circle; conversely a
set of `k` points is read as a periodic line of steps up and down, whose matching steps are joined.

## Main results

* `FurtherTheory.CellDimension.card_opens`: a diagram has `k` starting points.
* `FurtherTheory.CellDimension.exists_shiftInner_eq`: diagrams with the same starting points differ
  by a turn of the inner circle.
* `FurtherTheory.CellDimension.exists_opens`: every set of `k` points occurs.
* `FurtherTheory.finrank_cellModule`: the dimension of the cell modules.
-/

namespace FurtherTheory.CellDimension

open Sum AnnularTL AnnularTL.Winding

variable {t n k : ℕ}

/-- The outer point is a starting point: its curve returns to the outer circle further to the
right. -/
def Opens (D : Diagram t n) (x : Point n) : Prop :=
  ∃ y, D.arc (inr x) = inr y ∧ x.pos < y.pos

/-- A curve that starts under a returning curve ends under it. -/
theorem exists_between (D : Diagram t n) {x y z : Point n} (h : D.arc (inr x) = inr y)
    (hx : x.pos < z.pos) (hy : z.pos < y.pos) :
    ∃ w, D.arc (inr z) = inr w ∧ x.pos < w.pos ∧ w.pos < y.pos := by
  have h' : D.arc (inr y) = inr x := by rw [← h, D.arc_arc]
  rcases hz : D.arc (inr z) with w | w
  · have hz' : D.arc (inl w) = inr z := by rw [← hz, D.arc_arc]
    exact (D.noncrossing (inl w) (inr y) trivial (by rw [hz']; exact hy)
      (by rw [hz', h']; exact hx)).elim
  · have hz' : D.arc (inr w) = inr z := by rw [← hz, D.arc_arc]
    refine ⟨w, rfl, ?_, ?_⟩
    · rcases lt_trichotomy x.pos w.pos with hw | hw | hw
      · exact hw
      · rw [← Point.pos_injective hw, h] at hz'
        rw [inr.inj hz'] at hy
        exact (lt_irrefl _ hy).elim
      · exact (D.noncrossing (inr y) (inr z) hy (by rw [h']; exact hx)
          (by rw [h', hz]; exact hw)).elim
    · rcases lt_trichotomy w.pos y.pos with hw | hw | hw
      · exact hw
      · rw [Point.pos_injective hw, h'] at hz'
        rw [inr.inj hz'] at hx
        exact (lt_irrefl _ hx).elim
      · exact (D.noncrossing (inr w) (inr y) hw (by rw [hz']; exact hy)
          (by rw [hz', h']; exact hx)).elim

/-- The starting points determine the returning curves. -/
theorem arc_eq_of_opens {D D' : Diagram t n} (h : ∀ x, Opens D x ↔ Opens D' x) {x y : Point n}
    (hxy : D.arc (inr x) = inr y) : D'.arc (inr x) = inr y := by
  suffices ∀ d : ℕ, ∀ x y : Point n, y.pos = x.pos + d → D.arc (inr x) = inr y →
      D'.arc (inr x) = inr y by
    rcases le_total x.pos y.pos with hle | hle
    · exact this (y.pos - x.pos).toNat x y (by omega) hxy
    · have := this (x.pos - y.pos).toNat y x (by omega) (by rw [← hxy, D.arc_arc])
      rw [← this, D'.arc_arc]
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x y hd hxy
    have hsymm : ∀ {E : Diagram t n} {a b : Point n}, E.arc (inr a) = inr b →
        E.arc (inr b) = inr a := fun {E} a b e => by rw [← e, E.arc_arc]
    have hne : ∀ {E : Diagram t n} {a b : Point n}, E.arc (inr a) = inr b → a.pos ≠ b.pos :=
      fun {E a b} e e' => E.arc_ne _ (e.trans (congrArg inr (Point.pos_injective e').symm))
    have hlt : x.pos < y.pos := by have := hne hxy; omega
    obtain ⟨y', hy', hlt'⟩ := (h x).1 ⟨y, hxy, hlt⟩
    rcases lt_trichotomy y'.pos y.pos with hc | hc | hc
    · obtain ⟨w, hw, h1, h2⟩ := exists_between D hxy hlt' hc
      have hwlt : w.pos < y'.pos := by
        rcases lt_trichotomy w.pos y'.pos with e | e | e
        · exact e
        · exact (hne hw e.symm).elim
        · obtain ⟨u, hu, hu'⟩ := (h y').1 ⟨w, hw, e⟩
          rw [hsymm hy'] at hu
          rw [← inr.inj hu] at hu'
          omega
      have := hsymm (ih (y'.pos - w.pos).toNat (by omega) w y' (by omega) (hsymm hw))
      rw [hsymm hy'] at this
      rw [inr.inj this] at h1
      exact (lt_irrefl _ h1).elim
    · rw [hy', Point.pos_injective hc]
    · obtain ⟨w, hw, h1, h2⟩ := exists_between D' hy' hlt hc
      have hwlt : w.pos < y.pos := by
        rcases lt_trichotomy w.pos y.pos with e | e | e
        · exact e
        · exact (hne hw e.symm).elim
        · obtain ⟨u, hu, hu'⟩ := (h y).2 ⟨w, hw, e⟩
          rw [hsymm hxy] at hu
          rw [← inr.inj hu] at hu'
          omega
      obtain ⟨u, hu, hu'⟩ := (h w).2 ⟨y, hsymm hw, hwlt⟩
      obtain ⟨v, hv, h3, h4⟩ := exists_between D hxy h1 hwlt
      obtain rfl := inr.inj (hu.symm.trans hv)
      have := ih (u.pos - w.pos).toNat (by omega) w u (by omega) hu
      rw [hsymm hw] at this
      rw [inr.inj this] at h4
      exact (lt_irrefl _ h4).elim

/-- Starting points are translated to starting points. -/
theorem opens_translate (D : Diagram t n) (c : ℤ) (x : Point n) :
    Opens D (x.translate c) ↔ Opens D x := by
  have key : ∀ (c : ℤ) (x : Point n), Opens D x → Opens D (x.translate c) := by
    rintro c x ⟨y, hy, hlt⟩
    refine ⟨y.translate c, ?_, ?_⟩
    · have := D.arc_translate c (inr x)
      rw [hy] at this
      exact this
    · rw [Point.pos_translate, Point.pos_translate]
      omega
  refine ⟨fun h => ?_, key c x⟩
  have := key (-c) _ h
  rwa [show (x.translate c).translate (-c) = x by simp [Point.translate]] at this

/-- The number of starting points in a period. -/
theorem card_opens (D : CellDiagram t (t + 2 * k)) (S : Finset (Fin (t + 2 * k)))
    (hS : ∀ i, i ∈ S ↔ Opens D.diagram (0, i)) : S.card = k := by
  classical
  have hw := isPartial_wind D.diagram
  have hleft : ∀ {i j q}, wind D.diagram (inr i) = (inl j, q) → i ∉ S := fun {i j q} h hi => by
    obtain ⟨y, hy, -⟩ := (hS i).1 hi
    have := arc_lift D.diagram 0 (inr i)
    rw [h] at this
    exact absurd (hy.symm.trans this) nofun
  have hright : ∀ {i j q}, wind D.diagram (inr i) = (inr j, q) →
      (i ∈ S ↔ Point.pos (0, i) < Point.pos (q, j)) := fun {i j q} h => by
    have := arc_lift D.diagram 0 (inr i)
    rw [h, zero_add] at this
    rw [hS]
    constructor
    · rintro ⟨y, hy, hlt⟩
      rwa [inr.inj (hy.symm.trans this)] at hlt
    · exact fun hlt => ⟨_, this, hlt⟩
  have h0 : ∑ x : Fin t ⊕ Fin (t + 2 * k),
      Sum.elim (fun _ => (-1 : ℤ)) (fun i => if i ∈ S then -1 else 1) x = 0 := by
    refine Finset.sum_involution (fun x _ => (wind D.diagram x).1) (fun x _ => ?_)
      (fun x _ _ h => (hw.fixed x).1 h) (fun _ _ => Finset.mem_univ _)
      (fun x _ => congrArg Prod.fst (hw.symm x))
    have hx := hw.symm x
    rcases x with j | i
    · obtain ⟨i, q, h⟩ : ∃ i q, wind D.diagram (inl j) = (inr i, q) := by
        obtain ⟨y, hy⟩ := Sum.isRight_iff.1
          ((Diagram.throughCount_eq_iff D.diagram).1 D.throughCount_eq (0, j))
        exact ⟨y.2, y.1, by rw [wind]; exact congrArg split hy⟩
      rw [h] at hx ⊢
      simp [hleft hx]
    · rcases h : wind D.diagram (inr i) with ⟨j | j, q⟩
      · simp [hleft h]
      · rw [h] at hx
        have h1 := hright h
        have h2 := hright hx
        have h3 : Point.pos (0, i) ≠ Point.pos (q, j) := fun e => by
          have := arc_lift D.diagram 0 (inr i)
          rw [h, zero_add] at this
          exact D.diagram.arc_ne _ (this.trans (congrArg inr (Point.pos_injective e).symm))
        simp only [Point.pos, zero_mul, zero_add, neg_mul] at h1 h2 h3
        by_cases hi : i ∈ S
        · have hj : j ∉ S := by
            rw [h2]
            have := h1.1 hi
            omega
          simp [hi, hj]
        · have hj : j ∈ S := by
            rw [h2]
            rw [h1] at hi
            omega
          simp [hi, hj]
  rw [Fintype.sum_sum_type] at h0
  simp only [elim_inl, elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not,
    Finset.card_univ_sdiff] at h0
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  simp only [nsmul_eq_mul] at h0
  push_cast [Nat.cast_sub this] at h0
  omega

/-- Diagrams with the same starting points have the same ends of curves joining the circles. -/
theorem exists_arc_inl_eq {D D' : CellDiagram t n}
    (h : ∀ x, Opens D.diagram x ↔ Opens D'.diagram x) (x : Point t) :
    ∃ y, D.diagram.arc (inl y) = D'.diagram.arc (inl x) := by
  obtain ⟨u, hu⟩ := Sum.isRight_iff.1
    ((Diagram.throughCount_eq_iff D'.diagram).1 D'.throughCount_eq x)
  rcases hz : D.diagram.arc (inr u) with y | v
  · exact ⟨y, by rw [hu, ← hz, D.diagram.arc_arc]⟩
  · have := arc_eq_of_opens h hz
    rw [← hu, D'.diagram.arc_arc] at this
    exact absurd this nofun

/-- Diagrams with the same starting points differ by a turn of the inner circle. -/
theorem exists_shiftInner_eq {D D' : CellDiagram t n}
    (h : ∀ x, Opens D.diagram x ↔ Opens D'.diagram x) :
    ∃ c : ℤ, (t = 0 → c = 0) ∧ D'.diagram = D.diagram.shiftInner c := by
  choose φ hφ using exists_arc_inl_eq h
  choose ψ hψ using exists_arc_inl_eq fun x => (h x).symm
  have hinj : ∀ {E : Diagram t n} {x y : Point t}, E.arc (inl x) = E.arc (inl y) → x = y :=
    fun {E x y} e => by
      have := congrArg E.arc e
      rw [E.arc_arc, E.arc_arc] at this
      exact inl.inj this
  have hφψ : ∀ x, φ (ψ x) = x := fun x => hinj ((hφ _).trans (hψ x))
  have hψφ : ∀ x, ψ (φ x) = x := fun x => hinj ((hψ _).trans (hφ x))
  have hmono : ∀ {E E' : CellDiagram t n} {f : Point t → Point t},
      (∀ x, E.diagram.arc (inl (f x)) = E'.diagram.arc (inl x)) →
      ∀ x y, x.pos < y.pos → (f x).pos < (f y).pos := by
    intro E E' f hf x y hxy
    obtain ⟨u, hu⟩ := Sum.isRight_iff.1
      ((Diagram.throughCount_eq_iff E'.diagram).1 E'.throughCount_eq x)
    obtain ⟨v, hv⟩ := Sum.isRight_iff.1
      ((Diagram.throughCount_eq_iff E'.diagram).1 E'.throughCount_eq y)
    have h1 := E'.diagram.through_pos_lt hu hv hxy
    rcases lt_trichotomy (f x).pos (f y).pos with e | e | e
    · exact e
    · have := (hf x).symm.trans ((congrArg (fun z => E.diagram.arc (inl z))
        (Point.pos_injective e)).trans (hf y))
      rw [hinj this] at hxy
      exact (lt_irrefl _ hxy).elim
    · have := E.diagram.through_pos_lt ((hf y).trans hv) ((hf x).trans hu) e
      omega
  have hone : ∀ x, φ (x.shift 1) = (φ x).shift 1 := fun x => Point.pos_injective (by
    have h1 := hmono hφ x (x.shift 1) (by rw [Point.pos_shift]; omega)
    have h2 := hmono hψ (φ x) ((φ x).shift 1) (by rw [Point.pos_shift]; omega)
    rw [hψφ] at h2
    rcases (show (x.shift 1).pos ≤ (ψ ((φ x).shift 1)).pos by
      rw [Point.pos_shift]; omega).lt_or_eq with h3 | h3
    · have h4 := hmono hφ _ _ h3
      rw [hφψ] at h4
      rw [Point.pos_shift] at h4 ⊢
      omega
    · rw [Point.pos_injective h3, hφψ])
  have hall : ∀ (x : Point t) (m : ℤ), φ (x.shift m) = (φ x).shift m := by
    intro x m
    induction m using Int.induction_on with
    | zero => rw [Point.shift_zero, Point.shift_zero]
    | succ m ih => rw [← Point.shift_shift, hone, ih, Point.shift_shift]
    | pred m ih =>
      have := hone (x.shift (-(m : ℤ) - 1))
      rw [Point.shift_shift, sub_add_cancel, ih] at this
      have := congrArg (Point.shift (-1)) this
      rwa [Point.shift_shift, Point.shift_shift, add_neg_cancel, Point.shift_zero, eq_comm] at this
  obtain ⟨c, h0, hc⟩ : ∃ c : ℤ, (t = 0 → c = 0) ∧ ∀ x, φ x = x.shift c := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨0, fun _ => rfl, fun x => x.2.elim0⟩
    · refine ⟨(φ (0, ⟨0, ht⟩)).pos, fun h => absurd h ht.ne', fun x => ?_⟩
      have := hall (0, ⟨0, ht⟩) x.pos
      rw [show Point.shift x.pos (0, ⟨0, ht⟩) = x from
        Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos])] at this
      rw [this]
      exact Point.pos_injective (by rw [Point.pos_shift, Point.pos_shift, add_comm])
  have hin : ∀ x, D'.diagram.arc (inl x) = (D.diagram.shiftInner c).arc (inl x) := fun x => by
    obtain ⟨u, hu⟩ := Sum.isRight_iff.1
      ((Diagram.throughCount_eq_iff D'.diagram).1 D'.throughCount_eq x)
    show _ = (D.diagram.arc (inl (x.shift c))).shiftInner (-c)
    rw [← hc, hφ, hu]
    rfl
  refine ⟨c, h0, Diagram.ext (funext fun x => ?_) (D'.loops_eq.trans D.loops_eq.symm)⟩
  rcases x with x | u
  · exact hin x
  · rcases hu : D.diagram.arc (inr u) with y | v
    · have h1 : (D.diagram.shiftInner c).arc (inr u) = inl (y.shift (-c)) := by
        show (D.diagram.arc (inr u)).shiftInner (-c) = _
        rw [hu]
        rfl
      have h2 := hin (y.shift (-c))
      rw [← h1, Diagram.arc_arc, h1] at h2
      rw [h1, ← h2, Diagram.arc_arc]
    · rw [arc_eq_of_opens h hu]
      show _ = (D.diagram.arc (inr u)).shiftInner (-c)
      rw [hu]
      rfl

/-- A line of steps up at the points of `S` and down at the others. -/
theorem exists_height (S : Finset (Fin n)) (hn : 0 < n) : ∃ h : ℤ → ℤ,
    (∀ x : Point n, h (x.pos + 1) = h x.pos + if x.2 ∈ S then 1 else -1) ∧
      ∀ m, h (m + n) = h m + (2 * S.card - n) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨fun m => ∑ i : Fin n, (if i ∈ S then 1 else -1) * ((m - 1 - i) / n), fun x => ?_,
    fun m => ?_⟩
  · obtain ⟨q, j⟩ := x
    have hdiv : ∀ a v : ℤ, v * n ≤ a → a < v * n + n → a / n = v := fun a v h1 h2 =>
      le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hn').2 (by rwa [add_one_mul])))
        ((Int.le_ediv_iff_mul_le hn').2 h1)
    have key : ∀ i : Fin n, (if i ∈ S then (1 : ℤ) else -1) *
          ((Point.pos (q, j) + 1 - 1 - i) / n) =
        (if i ∈ S then 1 else -1) * ((Point.pos (q, j) - 1 - i) / n) +
          if j = i then (if i ∈ S then 1 else -1) else 0 := fun i => by
      have hi := i.isLt
      have hj := j.isLt
      simp only [Point.pos]
      rcases lt_trichotomy i.val j.val with h | h | h
      · rw [hdiv _ q (by omega) (by omega), hdiv _ q (by omega) (by omega),
          if_neg (show ¬ j = i from fun e => by rw [e] at h; exact lt_irrefl _ h), add_zero]
      · rw [hdiv _ q (by omega) (by omega),
          hdiv _ (q - 1) (by rw [sub_one_mul]; omega) (by rw [sub_one_mul]; omega),
          if_pos (Fin.ext h.symm)]
        ring
      · rw [hdiv _ (q - 1) (by rw [sub_one_mul]; omega) (by rw [sub_one_mul]; omega),
          hdiv _ (q - 1) (by rw [sub_one_mul]; omega) (by rw [sub_one_mul]; omega),
          if_neg (show ¬ j = i from fun e => by rw [e] at h; exact lt_irrefl _ h), add_zero]
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · have key : ∀ i : Fin n, (m + n - 1 - i) / (n : ℤ) = (m - 1 - i) / n + 1 := fun i => by
      rw [show m + n - 1 - i = m - 1 - i + 1 * n by ring, Int.add_mul_ediv_right _ _ hn'.ne']
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    simp only [key, mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not, Finset.card_univ_sdiff,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast [Nat.cast_sub this]
    ring

/-- Every number is that of a point. -/
theorem exists_pos_eq (hn : 0 < n) (m : ℤ) : ∃ x : Point n, x.pos = m :=
  ⟨Point.shift m (0, ⟨0, hn⟩), by rw [Point.pos_shift]; simp [Point.pos]⟩

/-- The step up at `a` is matched with the step down at `b`: the line is above its height at `a`
in between. -/
def Matched (h : ℤ → ℤ) (a b : ℤ) : Prop :=
  a < b ∧ h (b + 1) = h a ∧ ∀ c, a < c → c ≤ b → h a < h c

/-- The line reaches the height `v` for the first time with the step at `b`. -/
def Reaches (h : ℤ → ℤ) (v b : ℤ) : Prop :=
  h (b + 1) = v ∧ ∀ c ≤ b, v < h c

section

variable {h : ℤ → ℤ} (hs : ∀ m, h (m + 1) = h m + 1 ∨ h (m + 1) = h m - 1)

include hs

/-- A line that reaches low heights, but not far to the left, reaches each for a first time. -/
theorem exists_reaches {v l m : ℤ} (hl : ∀ c, h c ≤ v → l ≤ c) (hm : h m ≤ v) :
    ∃ b, Reaches h v b := by
  obtain ⟨c, hc, hmin⟩ := Int.exists_least_of_bdd ⟨l, hl⟩ ⟨m, hm⟩
  have hlt : ∀ c' ≤ c - 1, v < h c' := fun c' hc' => by
    by_contra hle
    have := hmin c' (by omega)
    omega
  refine ⟨c - 1, ?_, hlt⟩
  have h1 := hs (c - 1)
  have h2 := hlt (c - 1) le_rfl
  rw [sub_add_cancel] at h1 ⊢
  omega

/-- A step up is matched if the line comes back to its height. -/
theorem exists_matched {a m : ℤ} (ha : h (a + 1) = h a + 1) (hm : a < m) (hm' : h m ≤ h a) :
    ∃ b, Matched h a b := by
  obtain ⟨c, ⟨hac, hc⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun c => a < c ∧ h c ≤ h a)
    ⟨a, fun c hc => hc.1.le⟩ ⟨m, hm, hm'⟩
  have hlt : ∀ c', a < c' → c' ≤ c - 1 → h a < h c' := fun c' h1 h2 => by
    by_contra hle
    have := hmin c' ⟨h1, by omega⟩
    omega
  have hne : c ≠ a + 1 := by rintro rfl; omega
  refine ⟨c - 1, by omega, ?_, hlt⟩
  have h1 := hs (c - 1)
  have h2 := hlt (c - 1) (by omega) le_rfl
  rw [sub_add_cancel] at h1 ⊢
  omega

/-- A step down is matched or reaches a new height. -/
theorem exists_matched_or_reaches {b : ℤ} (hb : h (b + 1) = h b - 1) :
    (∃ a, Matched h a b) ∨ Reaches h (h (b + 1)) b := by
  by_cases hex : ∃ c, c ≤ b ∧ h c ≤ h (b + 1)
  · obtain ⟨a, ⟨hab, ha⟩, hmax⟩ := Int.exists_greatest_of_bdd ⟨b, fun c hc => hc.1⟩ hex
    have hlt : ∀ c, a < c → c ≤ b → h (b + 1) < h c := fun c h1 h2 => by
      by_contra hle
      have := hmax c ⟨h2, by omega⟩
      omega
    have hne : a ≠ b := by rintro rfl; omega
    have h1 := hs a
    have h2 := hlt (a + 1) (by omega) (by omega)
    have h3 : h (b + 1) = h a := by omega
    exact Or.inl ⟨a, by omega, h3, h3 ▸ hlt⟩
  · exact Or.inr ⟨rfl, fun c hc => by
      by_contra hle
      exact hex ⟨c, hc, by omega⟩⟩

end

/-- The curves under a line of steps: steps up are joined to the matching steps down, and the inner
point `j` to the step that reaches the height `-j`. -/
def Joined (h : ℤ → ℤ) : Boundary t n → Boundary t n → Prop
  | inl _, inl _ => False
  | inl x, inr y => Reaches h (-x.pos) y.pos
  | inr y, inl x => Reaches h (-x.pos) y.pos
  | inr x, inr y => Matched h x.pos y.pos ∨ Matched h y.pos x.pos

section

variable {h : ℤ → ℤ}

/-- Two curves under a line that start at the same point are the same. -/
theorem Joined.unique {x y z : Boundary t n} (h1 : Joined h x y) (h2 : Joined h x z) : y = z := by
  have key : ∀ {x : Point t} {y z : Point n}, Reaches h (-x.pos) y.pos →
      ¬ (Matched h y.pos z.pos ∨ Matched h z.pos y.pos) := by
    rintro x y z h1 (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩)
    · have := h6 (y.pos + 1) (by omega) (by omega)
      have := h1.2 y.pos le_rfl
      have := h1.1
      omega
    · have := h1.2 z.pos (by omega)
      have := h1.1
      omega
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · refine congrArg inr (Point.pos_injective ?_)
    have h3 := h1.2 (z.pos + 1)
    have h4 := h2.2 (y.pos + 1)
    have h5 := h1.1
    have h6 := h2.1
    omega
  · refine congrArg inl (Point.pos_injective ?_)
    have h5 := h1.1
    have h6 := h2.1
    omega
  · exact (key h1 h2).elim
  · exact (key h2 h1).elim
  · refine congrArg inr (Point.pos_injective ?_)
    rcases h1 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;> rcases h2 with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩
    · have := h6 (z.pos + 1)
      have := h9 (y.pos + 1)
      omega
    · have := h6 (x.pos + 1)
      have := h9 x.pos
      omega
    · have := h9 (x.pos + 1)
      have := h6 x.pos
      omega
    · have := h6 z.pos
      have := h9 y.pos
      omega

/-- The curves under a line have two ends. -/
theorem Joined.symm {x y : Boundary t n} (h1 : Joined h x y) : Joined h y x := by
  rcases x with x | x <;> rcases y with y | y
  · exact h1
  · exact h1
  · exact h1
  · exact Or.symm h1

/-- The curves under a line do not cross. -/
theorem Joined.noncrossing {x y z w : Boundary t n} (h1 : Joined h x z) (h2 : Joined h y w)
    (h3 : Boundary.Before x y) (h4 : Boundary.Before y z) (h5 : Boundary.Before z w) : False := by
  rcases x with x | x <;> rcases z with z | z
  · exact h1
  · rcases w with w | w
    · exact h5
    rcases y with y | y
    · change x.pos < y.pos at h3
      change w.pos < z.pos at h5
      have := h1.2 (w.pos + 1) (by omega)
      have := h2.1
      omega
    · change z.pos < y.pos at h4
      change w.pos < z.pos at h5
      rcases h2 with h2 | h2
      · have := h2.1
        omega
      · have := h2.2.2 (z.pos + 1) (by omega) (by omega)
        have := h1.2 w.pos (by omega)
        have := h1.1
        omega
  · rcases y with y | y
    · exact h3
    · exact h4
  · rcases w with w | w
    · exact h5
    rcases y with y | y
    · exact h3
    change y.pos < x.pos at h3
    change z.pos < y.pos at h4
    change w.pos < z.pos at h5
    rcases h1 with h1 | h1
    · have := h1.1
      omega
    rcases h2 with h2 | h2
    · have := h2.1
      omega
    have := h1.2.2 (y.pos + 1) (by omega) (by omega)
    have := h2.2.2 z.pos (by omega) (by omega)
    have := h2.2.1
    omega

variable (hp : ∀ m, h (m + n) = h m - t)

include hp

/-- The heights of a periodic line in another period. -/
theorem height_add_mul (q m : ℤ) : h (m + q * n) = h m - q * t := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [add_one_mul, ← add_assoc, hp, ih]; ring
  | pred q ih =>
    have := hp (m + (-(q : ℤ) - 1) * n)
    rw [add_assoc, ← add_one_mul, sub_add_cancel, ih] at this
    linarith

/-- The curves under a periodic line are periodic. -/
theorem Joined.translate {x y : Boundary t n} (h1 : Joined h x y) (c : ℤ) :
    Joined h (x.translate c) (y.translate c) := by
  have hr : ∀ (x : Point t) (y : Point n), Reaches h (-x.pos) y.pos →
      Reaches h (-(x.translate c).pos) (y.translate c).pos := fun x y h1 => by
    rw [Point.pos_translate, Point.pos_translate]
    refine ⟨?_, fun b hb => ?_⟩
    · rw [add_right_comm, height_add_mul hp, h1.1]
      ring
    · have h2 := h1.2 (b - c * n) (by omega)
      have h3 := height_add_mul hp c (b - c * n)
      rw [sub_add_cancel] at h3
      linarith
  have hm : ∀ x y : Point n, Matched h x.pos y.pos →
      Matched h (x.translate c).pos (y.translate c).pos := fun x y h1 => by
    rw [Point.pos_translate, Point.pos_translate]
    refine ⟨by linarith [h1.1], ?_, fun b hb hb' => ?_⟩
    · rw [add_right_comm, height_add_mul hp, height_add_mul hp, h1.2.1]
    · have h2 := h1.2.2 (b - c * n) (by omega) (by omega)
      have h3 := height_add_mul hp c (b - c * n)
      rw [sub_add_cancel] at h3
      rw [height_add_mul hp]
      linarith
  rcases x with x | x <;> rcases y with y | y
  · exact h1
  · exact hr x y h1
  · exact hr y x h1
  · exact Or.imp (hm x y) (hm y x) h1

variable (hs : ∀ m, h (m + 1) = h m + 1 ∨ h (m + 1) = h m - 1) (hn : 0 < n)

include hs hn

/-- The end of each inner point is reached. -/
theorem exists_joined_inl (x : Point t) : ∃ y : Boundary t n, Joined h (inl x) y := by
  have ht : (1 : ℤ) ≤ t := by exact_mod_cast x.2.pos
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hlip : ∀ d : ℕ, h 0 - d ≤ h d := fun d => by
    induction d with
    | zero => simp
    | succ d ih => have := hs d; push_cast; omega
  obtain ⟨b, hb⟩ := exists_reaches hs (v := -x.pos) (l := -|h 0 - n + x.pos| * n)
    (m := 0 + |h 0 + x.pos| * n) (fun c hc => by
      have h1 := height_add_mul hp (c / n) (c % n)
      rw [Int.emod_add_ediv_mul] at h1
      have h2 := Int.emod_nonneg c hn'.ne'
      have h3 := Int.emod_lt_of_pos c hn'
      have h4 := hlip (c % n).toNat
      rw [Int.toNat_of_nonneg h2] at h4
      have h5 : -|h 0 - n + x.pos| ≤ c / n := by
        by_contra h5
        nlinarith [neg_abs_le (h 0 - n + x.pos), abs_nonneg (h 0 - n + x.pos)]
      nlinarith [Int.emod_add_ediv_mul c n]) (by
      rw [height_add_mul hp]
      nlinarith [le_abs_self (h 0 + x.pos), abs_nonneg (h 0 + x.pos)])
  obtain ⟨y, rfl⟩ := exists_pos_eq hn b
  exact ⟨inr y, hb⟩

/-- Each outer point is the end of a curve under the line. -/
theorem exists_joined_inr (x : Point n) : ∃ y : Boundary t n, Joined h (inr x) y := by
  rcases hs x.pos with hx | hx
  · obtain ⟨b, hb⟩ := exists_matched hs hx (m := x.pos + n) (by omega) (by rw [hp]; omega)
    obtain ⟨y, rfl⟩ := exists_pos_eq hn b
    exact ⟨inr y, Or.inl hb⟩
  · rcases exists_matched_or_reaches hs hx with ⟨b, hb⟩ | hb
    · obtain ⟨y, rfl⟩ := exists_pos_eq hn b
      exact ⟨inr y, Or.inr hb⟩
    · have ht : 0 < t := by
        by_contra ht
        have h1 := hb.2 (x.pos + 1 - n) (by omega)
        have h2 := hp (x.pos + 1 - n)
        rw [sub_add_cancel] at h2
        omega
      obtain ⟨y, hy⟩ := exists_pos_eq ht (-h (x.pos + 1))
      exact ⟨inl y, show Reaches h (-y.pos) x.pos by rwa [hy, neg_neg]⟩

/-- The curves under a periodic line of steps form a diagram. -/
theorem exists_diagram : ∃ D : Diagram t n, D.loops = 0 ∧ ∀ x y, D.arc x = y ↔ Joined h x y := by
  have hex : ∀ x : Boundary t n, ∃ y, Joined h x y :=
    Sum.rec (exists_joined_inl hp hs hn) (exists_joined_inr hp hs hn)
  choose f hf using hex
  have hf' : ∀ x y, f x = y ↔ Joined h x y := fun x y => ⟨fun e => e ▸ hf x, (hf x).unique⟩
  have hne : ∀ x : Boundary t n, ¬ Joined h x x := by
    rintro (x | x) h1
    · exact h1
    · exact h1.elim (fun h => lt_irrefl _ h.1) fun h => lt_irrefl _ h.1
  exact ⟨{ arc := f
           arc_arc := fun x => (hf' _ _).2 (hf x).symm
           arc_ne := fun x e => hne x ((hf' _ _).1 e)
           arc_translate := fun c x => (hf' _ _).2 ((hf x).translate hp c)
           noncrossing := fun x y => (hf x).noncrossing (hf y)
           loops := 0
           loops_eq_zero := fun _ _ => rfl }, rfl, hf'⟩

end

/-- Turning the inner circle does not change the starting points. -/
theorem opens_shiftInner (D : Diagram t n) (c : ℤ) (x : Point n) :
    Opens (D.shiftInner c) x ↔ Opens D x := by
  refine exists_congr fun y => and_congr_left fun _ => ?_
  show (D.arc (inr x)).shiftInner (-c) = inr y ↔ _
  rcases D.arc (inr x) with u | u
  · exact ⟨nofun, nofun⟩
  · exact Iff.rfl

/-- A diagram with curves joining the circles is changed by every turn of the inner circle. -/
theorem shiftInner_injective (ht : 0 < t) (D : CellDiagram t n) {c c' : ℤ}
    (h : D.diagram.shiftInner c = D.diagram.shiftInner c') : c = c' := by
  have h1 := (Diagram.throughCount_eq_iff D.diagram).1 D.throughCount_eq
  obtain ⟨u, hu⟩ := Sum.isRight_iff.1 (h1 (Point.shift c (0, ⟨0, ht⟩)))
  obtain ⟨v, hv⟩ := Sum.isRight_iff.1 (h1 (Point.shift c' (0, ⟨0, ht⟩)))
  have h2 : (D.diagram.arc (inl (Point.shift c (0, ⟨0, ht⟩)))).shiftInner (-c) =
      (D.diagram.arc (inl (Point.shift c' (0, ⟨0, ht⟩)))).shiftInner (-c') :=
    congrArg (fun E : Diagram t n => E.arc (inl (0, ⟨0, ht⟩))) h
  rw [hu, hv] at h2
  have h3 := hu.trans ((show (inr u : Boundary t n) = inr v from h2).trans hv.symm)
  have h4 := congrArg D.diagram.arc h3
  rw [Diagram.arc_arc, Diagram.arc_arc] at h4
  have h5 := congrArg Point.pos (inl.inj h4)
  rw [Point.pos_shift, Point.pos_shift] at h5
  omega

/-- Every set of `k` points is the set of starting points of a diagram. -/
theorem exists_opens (S : Finset (Fin (t + 2 * k))) (hS : S.card = k) :
    ∃ D : CellDiagram t (t + 2 * k), ∀ i, i ∈ S ↔ Opens D.diagram (0, i) := by
  rcases Nat.eq_zero_or_pos (t + 2 * k) with h0 | hn
  · obtain ⟨rfl, rfl⟩ : t = 0 ∧ k = 0 := by omega
    exact ⟨⟨Diagram.id 0, rfl, rfl⟩, fun i => i.elim0⟩
  obtain ⟨h, h1, h2⟩ := exists_height S hn
  have hs : ∀ m, h (m + 1) = h m + 1 ∨ h (m + 1) = h m - 1 := fun m => by
    obtain ⟨x, rfl⟩ := exists_pos_eq hn m
    have := h1 x
    split_ifs at this <;> omega
  have hp : ∀ m, h (m + (t + 2 * k : ℕ)) = h m - t := fun m => by
    rw [h2, hS]
    push_cast
    ring
  obtain ⟨D, hl, hD⟩ := exists_diagram hp hs hn
  refine ⟨⟨D, (Diagram.throughCount_eq_iff D).2 fun x => ?_, hl⟩, fun i => ?_⟩
  · rcases hx : D.arc (inl x) with y | y
    · exact ((hD _ _).1 hx).elim
    · rfl
  · have h3 := h1 (0, i)
    constructor
    · intro hi
      rw [if_pos hi] at h3
      obtain ⟨b, hb⟩ := exists_matched hs h3 (m := Point.pos (0, i) + (t + 2 * k : ℕ)) (by omega)
        (by rw [hp]; omega)
      obtain ⟨y, rfl⟩ := exists_pos_eq hn b
      exact ⟨y, (hD _ _).2 (Or.inl hb), hb.1⟩
    · rintro ⟨y, hy, hlt⟩
      rcases (hD _ _).1 hy with h4 | h4
      · by_contra hi
        rw [if_neg hi] at h3
        have := h4.2.2 (Point.pos (0, i) + 1) (by omega) (by omega)
        omega
      · have := h4.1
        omega

/-- Turning the inner circle by `c` points multiplies by `z ^ c`. -/
theorem classOf_eq_zpow_smul (z : ℂˣ) {D D' : CellDiagram t n} {c : ℤ} (h0 : t = 0 → c = 0)
    (h : D'.diagram = D.diagram.shiftInner c) :
    CellModule.classOf z D' = ((z ^ c : ℂˣ) : ℂ) • CellModule.classOf z D := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [h0 rfl, Diagram.shiftInner_zero] at h
    rw [h0 rfl, CellDiagram.ext h, zpow_zero, Units.val_one, one_smul]
  have key : ∀ c : ℤ, CellModule.value z (D.diagram.shiftInner c) =
      ((z ^ c : ℂˣ) : ℂ) • CellModule.value z D.diagram := fun c => by
    induction c using Int.induction_on with
    | zero => rw [Diagram.shiftInner_zero, zpow_zero, Units.val_one, one_smul]
    | succ c ih =>
      rw [← Diagram.shiftInner_shiftInner, CellModule.value_shiftInner ht, ih, smul_smul,
        zpow_add_one, Units.val_mul, mul_comm]
    | pred c ih =>
      have h := CellModule.value_shiftInner (z := z) ht (D.diagram.shiftInner (-c - 1))
      rw [Diagram.shiftInner_shiftInner, sub_add_cancel, ih] at h
      refine smul_right_injective _ z.ne_zero (h.symm.trans ?_)
      show _ = (z : ℂ) • ((z ^ (-(c : ℤ) - 1) : ℂˣ) : ℂ) • CellModule.value z D.diagram
      rw [smul_smul, ← Units.val_mul, ← zpow_one_add, add_sub_cancel]
  rw [← CellModule.value_coe, h, key, CellModule.value_coe]

end FurtherTheory.CellDimension

namespace FurtherTheory

open AnnularTL CellDimension

/-- The cell module with `t` curves joining the circles has dimension `(t + 2 k).choose k` on
`t + 2 k` points. -/
theorem finrank_cellModule (z : ℂˣ) (t k : ℕ) :
    Module.finrank ℂ (AnnularTL.CellModule t z (t + 2 * k)) = (t + 2 * k).choose k := by
  classical
  let K := {S : Finset (Fin (t + 2 * k)) // S.card = k}
  let o : CellDiagram t (t + 2 * k) → K := fun D =>
    ⟨Finset.univ.filter fun i => Opens D.diagram (0, i), card_opens D _ (by simp)⟩
  have ho : ∀ S : K, ∃ D, o D = S := fun S => by
    obtain ⟨D, hD⟩ := exists_opens S.1 S.2
    exact ⟨D, Subtype.ext (by ext i; simp [o, hD])⟩
  choose b hb using ho
  have hopens : ∀ {D D' : CellDiagram t (t + 2 * k)}, o D = o D' →
      ∀ x, Opens D.diagram x ↔ Opens D'.diagram x := fun {D D'} h x => by
    have h1 : ∀ i, Opens D.diagram (0, i) ↔ Opens D'.diagram (0, i) := fun i => by
      simpa [o] using Finset.ext_iff.1 (congrArg Subtype.val h) i
    have h2 : x = Point.translate x.1 (0, x.2) := by simp [Point.translate]
    rw [h2, opens_translate, opens_translate, h1]
  choose c hc0 hc using fun D => exists_shiftInner_eq (hopens (hb (o D)))
  have hrel : cellRelations t z (t + 2 * k) ≤ LinearMap.ker (Finsupp.linearCombination ℂ
      fun D => ((z ^ c D : ℂˣ) : ℂ) • Finsupp.single (o D) (1 : ℂ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ht, D, D', hD, rfl⟩
    rw [(Diagram.comp_rotation D.diagram 1).1] at hD
    have h1 : o D' = o D := Subtype.ext (by ext i; simp [o, hD, opens_shiftInner])
    have h2 : c D' = c D + 1 := shiftInner_injective ht (b (o D)) (by
      rw [← Diagram.shiftInner_shiftInner, ← hc D, ← hD, hc D', h1])
    simp [h1, h2, zpow_add_one₀, mul_comm]
  refine (LinearEquiv.ofLinearMap ((cellRelations t z (t + 2 * k)).liftQ _ hrel)
    (Finsupp.linearCombination ℂ fun S => CellModule.classOf z (b S)) ?_ ?_).finrank_eq.trans ?_
  · refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
    have h1 : c (b S) = 0 := by
      rcases Nat.eq_zero_or_pos t with h0 | ht
      · exact hc0 _ h0
      · refine shiftInner_injective ht (b S) ?_
        have := hc (b S)
        rw [hb S] at this
        rw [← this, Diagram.shiftInner_zero]
    simp [CellModule.classOf, h1, hb]
  · refine CellModule.hom_ext fun D => ?_
    refine Eq.trans ?_ (classOf_eq_zpow_smul z (hc0 D) (hc D)).symm
    simp [CellModule.classOf]
  · rw [Module.finrank_finsupp_self, Fintype.card_finset_len, Fintype.card_fin]

end FurtherTheory
