/-
Compact spaces glued from squares along their sides.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Canon.Lemmas.Surface.ClosedTypes.Gluing

/-!
# Squares glued along their sides

Finitely many copies of the square of side one centred at the origin have their sides glued in
pairs, each side to the other run backwards, so that the orientations agree.  The side `k` is the
side `0`, from `(-1 - i) / 2` to `(1 - i) / 2`, turned `k` quarters.  A corner is named by the
side that starts there, and the corners of one point are the orbit of one permutation.

## Main definitions

* `FloerTheory.BorderedUniqueness.SquareGluing`: the pairings of the sides.
* `FloerTheory.BorderedUniqueness.SquareGluing.Space`, `pt`: the glued space.
* `FloerTheory.BorderedUniqueness.SquareGluing.rot`: the next corner at a point.

## Main results

* `FloerTheory.BorderedUniqueness.SquareGluing.pt_eq_pt_inner`, `pt_eq_pt_side`, `pt_vert_eq`:
  the points that become one.
-/

noncomputable section

open Set Complex

namespace FloerTheory.BorderedUniqueness

/-- A quarter turn, `k` times. -/
def turn (k : ZMod 4) : ℂ :=
  I ^ k.val

/-- The point at the time `t` of the side `k`. -/
def sidePoint (k : ZMod 4) (t : ℝ) : ℂ :=
  turn k * ((t - 1 / 2 : ℂ) - I / 2)

/-- The corner at which the side `k` starts. -/
def vertex (k : ZMod 4) : ℂ :=
  sidePoint k 0

/-- The square. -/
def square : Set ℂ :=
  {z | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2}

/-- The open square. -/
def openSquare : Set ℂ :=
  {z | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2}

theorem turn_add (a b : ZMod 4) : turn (a + b) = turn a * turn b := by
  simp only [turn, ← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4]
  rw [pow_add, pow_mul, I_pow_four, one_pow, mul_one]

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_one : turn 1 = I := by
  rw [turn, show (1 : ZMod 4).val = 1 from rfl, pow_one]

theorem turn_two : turn 2 = -1 := by
  rw [turn, show (2 : ZMod 4).val = 2 from rfl, I_sq]

theorem turn_three : turn 3 = -I := by
  rw [turn, show (3 : ZMod 4).val = 3 from rfl, I_pow_three]

theorem norm_turn (k : ZMod 4) : ‖turn k‖ = 1 := by simp [turn]

theorem turn_ne_zero (k : ZMod 4) : turn k ≠ 0 := pow_ne_zero _ I_ne_zero

theorem zmod_four_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem continuous_sidePoint (k : ZMod 4) : Continuous (sidePoint k) := by
  unfold sidePoint
  fun_prop

/-- A side ends where the next one starts. -/
theorem sidePoint_one (k : ZMod 4) : sidePoint k 1 = vertex (k + 1) := by
  rw [vertex, sidePoint, sidePoint, turn_add, turn_one]
  push_cast
  linear_combination (turn k / 2) * I_sq

theorem sidePoint_mem (k : ZMod 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sidePoint k t ∈ square := by
  have := ht.1
  have := ht.2
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    simp [square, sidePoint, turn_zero, turn_one, turn_two, turn_three, abs_le] <;>
    constructor <;> linarith

theorem sidePoint_notMem_openSquare (k : ZMod 4) (t : ℝ) : sidePoint k t ∉ openSquare := by
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    simp [openSquare, sidePoint, turn_zero, turn_one, turn_two, turn_three]

/-- An inner point of a side is on no other side. -/
theorem sidePoint_inj {k k' : ZMod 4} {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : sidePoint k' u = sidePoint k t) : k' = k ∧ u = t := by
  have := ht.1
  have := ht.2
  have := hu.1
  have := hu.2
  have hre := congrArg re h
  have him := congrArg im h
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases k' with rfl | rfl | rfl | rfl <;>
    simp [sidePoint, turn_zero, turn_one, turn_two, turn_three] at hre him <;>
    first
      | exact ⟨rfl, by linarith⟩
      | (exfalso; linarith)

theorem vertex_injective : Function.Injective vertex := fun k k' h => by
  have hre := congrArg re h
  have him := congrArg im h
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases k' with rfl | rfl | rfl | rfl <;>
    simp [vertex, sidePoint, turn_zero, turn_one, turn_two, turn_three] at hre him <;>
    first
      | rfl
      | (exfalso; linarith)

/-- The boundary of the square is made of the four sides. -/
theorem exists_sidePoint {z : ℂ} (hz : z ∈ square) (hz' : z ∉ openSquare) :
    ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, z = sidePoint k t := by
  obtain ⟨h1, h2⟩ := hz
  rw [abs_le] at h1 h2
  simp only [openSquare, mem_ofPred_eq, not_and_or, not_lt, le_abs] at hz'
  rcases hz' with (h | h) | (h | h)
  · refine ⟨1, z.im + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [sidePoint, turn_one]; linarith
  · refine ⟨3, 1 / 2 - z.im, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [sidePoint, turn_three]; linarith
  · refine ⟨2, 1 / 2 - z.re, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [sidePoint, turn_two]; linarith
  · refine ⟨0, z.re + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [sidePoint, turn_zero]; linarith

theorem openSquare_subset_square : openSquare ⊆ square := fun _ h => ⟨h.1.le, h.2.le⟩

theorem isOpen_openSquare : IsOpen openSquare :=
  (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

theorem isCompact_square : IsCompact square := by
  have h : square = Icc (-(1 / 2 : ℝ)) (1 / 2) ×ℂ Icc (-(1 / 2)) (1 / 2) := by
    ext z
    simp [square, mem_reProdIm, abs_le]
  exact h ▸ isCompact_Icc.reProdIm isCompact_Icc

instance : CompactSpace square :=
  isCompact_iff_compactSpace.1 isCompact_square

/-- A pairing of the sides of copies of the square. -/
structure SquareGluing (Q : Type) where
  /-- The side glued to a side. -/
  pair : Q × ZMod 4 → Q × ZMod 4
  /-- Gluing is an involution. -/
  pair_pair : ∀ s, pair (pair s) = s
  /-- No side is glued to itself. -/
  pair_ne : ∀ s, pair s ≠ s

namespace SquareGluing

variable {Q : Type} (S : SquareGluing Q)

/-- The next corner counterclockwise at the point of a corner. -/
def rot : Equiv.Perm (Q × ZMod 4) :=
  ((Equiv.refl Q).prodCongr (Equiv.subRight 1)).trans
    (Function.Involutive.toPerm S.pair S.pair_pair)

theorem rot_apply (c : Q × ZMod 4) : S.rot c = S.pair (c.1, c.2 - 1) := rfl

theorem rot_end (s : Q × ZMod 4) : S.rot ((S.pair s).1, (S.pair s).2 + 1) = s := by
  show S.pair ((S.pair s).1, (S.pair s).2 + 1 - 1) = s
  rw [add_sub_cancel_right, Prod.mk.eta, S.pair_pair]

/-- The points of the squares. -/
abbrev Point (_ : SquareGluing Q) : Type :=
  Σ _ : Q, square

/-- The point at the time `t` of a side. -/
def side (s : Q × ZMod 4) (t : Icc (0 : ℝ) 1) : S.Point :=
  ⟨s.1, ⟨sidePoint s.2 t, sidePoint_mem _ t.2⟩⟩

/-- The point of a corner. -/
def vert (c : Q × ZMod 4) : S.Point :=
  S.side c ⟨0, left_mem_Icc.2 zero_le_one⟩

theorem vert_coe (c : Q × ZMod 4) : (S.vert c).2.1 = vertex c.2 := rfl

theorem side_coe (c : Q × ZMod 4) (t : Icc (0 : ℝ) 1) : (S.side c t).2.1 = sidePoint c.2 t := rfl

/-- The partner of a point of a side. -/
def flipTime (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩

theorem point_ext {p p' : S.Point} (h1 : p.1 = p'.1) (h2 : p.2.1 = p'.2.1) : p = p' := by
  obtain ⟨q, z⟩ := p
  obtain ⟨q', z'⟩ := p'
  obtain rfl : q = q' := h1
  obtain rfl : z = z' := Subtype.ext h2
  rfl

theorem side_inj {s s' : Q × ZMod 4} {t t' : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h : S.side s' t' = S.side s t) : s' = s ∧ t' = t := by
  obtain ⟨h1, h2⟩ := sidePoint_inj ht t'.2 (congrArg (fun p : S.Point => p.2.1) h)
  exact ⟨Prod.ext (congrArg Sigma.fst h : _) h1, Subtype.ext h2⟩

theorem vert_injective : Function.Injective S.vert := fun _ _ h =>
  Prod.ext (congrArg Sigma.fst h : _)
    (vertex_injective (congrArg (fun p : S.Point => p.2.1) h))

theorem side_ne_vert {s c : Q × ZMod 4} {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    S.side s t ≠ S.vert c := fun h =>
  absurd (congrArg Subtype.val (S.side_inj ht h.symm).2) ht.1.ne

/-- The points that become one. -/
def Related (p p' : S.Point) : Prop :=
  p = p' ∨
    (∃ (s : Q × ZMod 4) (t : Icc (0 : ℝ) 1), (t : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p = S.side s t ∧ p' = S.side (S.pair s) (flipTime t)) ∨
      ∃ c c', S.rot.SameCycle c c' ∧ p = S.vert c ∧ p' = S.vert c'

theorem flipTime_flipTime (t : Icc (0 : ℝ) 1) : flipTime (flipTime t) = t :=
  Subtype.ext (sub_sub_cancel _ _)

theorem flipTime_mem {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (flipTime t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨show (0 : ℝ) < 1 - t by linarith [ht.2], show (1 : ℝ) - t < 1 by linarith [ht.1]⟩

/-- Being glued is an equivalence. -/
theorem related_equivalence : Equivalence S.Related where
  refl p := Or.inl rfl
  symm {p p'} := by
    rintro (rfl | ⟨s, t, ht, rfl, rfl⟩ | ⟨c, c', h, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨S.pair s, flipTime t, flipTime_mem ht, rfl, by
        rw [S.pair_pair, flipTime_flipTime]⟩)
    · exact Or.inr (Or.inr ⟨c', c, h.symm, rfl, rfl⟩)
  trans {p p' p''} := by
    rintro (rfl | ⟨s, t, ht, rfl, rfl⟩ | ⟨c, c', h, rfl, rfl⟩) h2
    · exact h2
    · rcases h2 with e | ⟨s', t', ht', e, rfl⟩ | ⟨c, c', -, e, rfl⟩
      · exact Or.inr (Or.inl ⟨s, t, ht, rfl, e.symm⟩)
      · obtain ⟨rfl, rfl⟩ := S.side_inj ht' e
        exact Or.inl (by rw [S.pair_pair, flipTime_flipTime])
      · exact absurd e (S.side_ne_vert (flipTime_mem ht))
    · rcases h2 with e | ⟨s', t', ht', e, rfl⟩ | ⟨b, b', hb, e, rfl⟩
      · exact Or.inr (Or.inr ⟨c, c', h, rfl, e.symm⟩)
      · exact absurd e.symm (S.side_ne_vert ht')
      · obtain rfl := S.vert_injective e
        exact Or.inr (Or.inr ⟨c, b', h.trans hb, rfl, rfl⟩)

/-- The gluing as a setoid. -/
def rel : Setoid S.Point :=
  ⟨S.Related, S.related_equivalence⟩

/-- The glued space. -/
def Space : Type :=
  Quotient S.rel

instance : TopologicalSpace S.Space :=
  inferInstanceAs (TopologicalSpace (Quotient S.rel))

/-- The point of a point of a square. -/
def pt (p : S.Point) : S.Space :=
  Quotient.mk S.rel p

theorem continuous_pt : Continuous S.pt :=
  continuous_quotient_mk'

theorem surjective_pt : Function.Surjective S.pt :=
  Quotient.mk_surjective

theorem isQuotientMap_pt : Topology.IsQuotientMap S.pt :=
  isQuotientMap_quotient_mk'

theorem pt_eq_pt {p p' : S.Point} : S.pt p = S.pt p' ↔ S.Related p p' :=
  Quotient.eq

/-- A point inside a square is glued to no other. -/
theorem pt_eq_pt_inner {p p' : S.Point} (hp : p.2.1 ∈ openSquare) :
    S.pt p = S.pt p' ↔ p' = p := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases S.pt_eq_pt.1 h with e | ⟨s, t, -, rfl, -⟩ | ⟨c, c', -, rfl, -⟩
  · exact e.symm
  · exact absurd hp (sidePoint_notMem_openSquare _ _)
  · exact absurd hp (sidePoint_notMem_openSquare _ _)

/-- A point inside a side is glued to one other. -/
theorem pt_eq_pt_side {s : Q × ZMod 4} {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1)
    {p' : S.Point} :
    S.pt (S.side s t) = S.pt p' ↔ p' = S.side s t ∨ p' = S.side (S.pair s) (flipTime t) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases S.pt_eq_pt.1 h with e | ⟨s', t', ht', e, rfl⟩ | ⟨c, c', -, e, -⟩
    · exact Or.inl e.symm
    · obtain ⟨rfl, rfl⟩ := S.side_inj ht' e
      exact Or.inr rfl
    · exact absurd e (S.side_ne_vert ht)
  · rintro (rfl | rfl)
    · rfl
    · exact S.pt_eq_pt.2 (Or.inr (Or.inl ⟨s, t, ht, rfl, rfl⟩))

/-- A corner is glued to the corners of its orbit. -/
theorem pt_eq_pt_vert {c : Q × ZMod 4} {p' : S.Point} :
    S.pt (S.vert c) = S.pt p' ↔ ∃ c', S.rot.SameCycle c c' ∧ p' = S.vert c' := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases S.pt_eq_pt.1 h with e | ⟨s, t, ht, e, -⟩ | ⟨b, b', hb, e, rfl⟩
    · exact ⟨c, .refl _ _, e.symm⟩
    · exact absurd e.symm (S.side_ne_vert ht)
    · exact ⟨b', (S.vert_injective e) ▸ hb, rfl⟩
  · rintro ⟨c', h, rfl⟩
    exact S.pt_eq_pt.2 (Or.inr (Or.inr ⟨c, c', h, rfl, rfl⟩))

theorem pt_vert_eq {c c' : Q × ZMod 4} :
    S.pt (S.vert c) = S.pt (S.vert c') ↔ S.rot.SameCycle c c' := by
  rw [S.pt_eq_pt_vert]
  exact ⟨fun ⟨b, hb, e⟩ => S.vert_injective e ▸ hb, fun h => ⟨c', h, rfl⟩⟩

/-- Glued sides have one image, ends included. -/
theorem pt_side_pair (s : Q × ZMod 4) (t : Icc (0 : ℝ) 1) :
    S.pt (S.side (S.pair s) (flipTime t)) = S.pt (S.side s t) := by
  have hend : ∀ u : Q × ZMod 4, S.side u ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      S.vert (u.1, u.2 + 1) := fun u => S.point_ext rfl (sidePoint_one u.2)
  rcases t.2.1.eq_or_lt with h0 | h0
  · obtain rfl : t = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext h0.symm
    rw [show flipTime ⟨0, left_mem_Icc.2 zero_le_one⟩ = ⟨1, right_mem_Icc.2 zero_le_one⟩ from
      Subtype.ext (sub_zero _), hend]
    exact S.pt_vert_eq.2 ⟨1, by simpa using S.rot_end s⟩
  rcases t.2.2.eq_or_lt with h1 | h1
  · obtain rfl : t = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext h1
    rw [show flipTime ⟨1, right_mem_Icc.2 zero_le_one⟩ = ⟨0, left_mem_Icc.2 zero_le_one⟩ from
      Subtype.ext (sub_self _), hend]
    refine S.pt_vert_eq.2 (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
    have e := S.rot_end (S.pair s)
    rw [S.pair_pair] at e
    simpa using e
  · exact ((S.pt_eq_pt_side ⟨h0, h1⟩).2 (Or.inr rfl)).symm

variable [Finite Q]

instance : CompactSpace S.Space :=
  inferInstanceAs (CompactSpace (Quotient S.rel))

theorem isClosed_related : IsClosed {pq : S.Point × S.Point | S.Related pq.1 pq.2} := by
  have heq : {pq : S.Point × S.Point | S.Related pq.1 pq.2} =
      diagonal S.Point ∪ (⋃ s : Q × ZMod 4,
        range fun t => (S.side s t, S.side (S.pair s) (flipTime t))) ∪
      (fun cc : (Q × ZMod 4) × (Q × ZMod 4) => (S.vert cc.1, S.vert cc.2)) ''
        {cc | S.rot.SameCycle cc.1 cc.2} := by
    ext ⟨p, p'⟩
    simp only [mem_ofPred_eq, mem_union, mem_diagonal_iff, mem_iUnion, mem_range, mem_image,
      Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (rfl | ⟨s, t, -, rfl, rfl⟩ | ⟨c, c', h, rfl, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨s.1, s.2, t, rfl, rfl⟩)
      · exact Or.inr ⟨c.1, c.2, c'.1, c'.2, h, rfl, rfl⟩
    · rintro ((rfl | ⟨a, b, t, rfl, rfl⟩) | ⟨a, b, a', b', h, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact S.pt_eq_pt.1 (S.pt_side_pair _ t).symm
      · exact Or.inr (Or.inr ⟨_, _, h, rfl, rfl⟩)
  have hside : ∀ s, Continuous (S.side s) := fun s =>
    continuous_sigmaMk.comp (((continuous_sidePoint s.2).comp continuous_subtype_val).subtype_mk _)
  rw [heq]
  refine (isClosed_diagonal.union (isClosed_iUnion_of_finite fun s => ?_)).union
    (Set.toFinite _).isClosed
  exact (isCompact_range ((hside s).prodMk
    ((hside _).comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)))).isClosed

instance : T2Space S.Space :=
  Surface.t2Space_quotient_of_isClosed_setOf S.rel S.isClosed_related

end SquareGluing

end FloerTheory.BorderedUniqueness

end
