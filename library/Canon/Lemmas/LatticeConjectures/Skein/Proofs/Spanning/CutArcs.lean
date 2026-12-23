/-
The pieces into which boxes cut the ribbons of loose data that run straight through them.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CutCrossings
import Canon.Lemmas.RibbonGraph.Surface.Slicing.SlabCurves

/-!
# Pieces of ribbons outside boxes

When loose data run straight through boxes, the parts of the ribbons outside the boxes are arcs,
which end at crossings of the faces or at coupons, and annuli that meet no box. The parameters of
an arc of an annulus range over an interval of the line, found again after every integer shift.

## Main definitions

* `LatticeConjectures.Skein.IsCutArc`: an arc of a ribbon outside the boxes.
* `LatticeConjectures.Skein.IsCutPiece`: an arc or an annulus outside the boxes.

## Main results

* `LatticeConjectures.Skein.IsCutData.finite_pieces`: there are finitely many pieces.
* `LatticeConjectures.Skein.IsCutData.exists_piece_of_mem`: they cover the outside of the boxes.
* `LatticeConjectures.Skein.IsCutPiece.eq_of_mem`: they meet only in themselves.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open RibbonGraphB.SurfaceDiagram (pieceEnd)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}

section Definitions

variable (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : ι → Boundary C) (S : Shape C)

/-- The parameter `x` of a ribbon is an event: a crossing, or an end of a ribbon that is no
annulus. -/
def IsCutEvent (r : Fin S.graph.ribbons) (x : ℝ) : Prop :=
  IsCrossing σ A (S.strand r x) ∨ (S.graph.annular r = false ∧ (x = 0 ∨ x = 1))

/-- The interval `[u, v]` of parameters is an arc of the ribbon outside the boxes: inside it is
outside the boxes, and both its ends are events. -/
structure IsCutArc (r : Fin S.graph.ribbons) (u v : ℝ) : Prop where
  lt : u < v
  mem_left : u ∈ paramDomain S r
  mem_right : v ∈ paramDomain S r
  outside : ∀ y ∈ Ioo u v, S.strand r y ∉ filledBoxes σ
  end_left : IsCutEvent σ A S r u
  end_right : IsCutEvent σ A S r v

/-- The ribbon is an annulus that meets no box. -/
def IsCutLoop (r : Fin S.graph.ribbons) : Prop :=
  S.graph.annular r = true ∧ ∀ x, S.strand r x ∉ filledBoxes σ

/-- A piece of a ribbon outside the boxes: an annulus with the parameters `[0, 1]`, or an arc,
which starts in `[0, 1)` on an annulus. -/
def IsCutPiece (r : Fin S.graph.ribbons) (p : ℝ × ℝ) : Prop :=
  (IsCutLoop σ S r ∧ p = (0, 1)) ∨
    (IsCutArc σ A S r p.1 p.2 ∧ (S.graph.annular r = true → p.1 ∈ Ico (0 : ℝ) 1))

end Definitions

variable {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A : ι → Boundary C} {η : ℝ} {S : Shape C}
  {r : Fin S.graph.ribbons} {u v u' v' x : ℝ}

/-- A point outside the boxes in the interior of the parameters is no event. -/
theorem not_isCutEvent_of_notMem (hx : S.strand r x ∉ filledBoxes σ)
    (hi : S.graph.annular r = true ∨ x ∈ Ioo (0 : ℝ) 1) : ¬ IsCutEvent σ A S r x := by
  rintro (h | ⟨hr, h | h⟩)
  · exact hx h.mem_filledBoxes
  · exact lt_irrefl (0 : ℝ) (h ▸ (hi.resolve_left (by simp [hr])).1)
  · exact lt_irrefl (1 : ℝ) (h ▸ (hi.resolve_left (by simp [hr])).2)

/-- An arc lies among the parameters. -/
theorem IsCutArc.Icc_subset (h : IsCutArc σ A S r u v) : Icc u v ⊆ paramDomain S r :=
  (ordConnected_paramDomain S r).out h.mem_left h.mem_right

/-- The interior of an arc lies in the interior of the parameters. -/
theorem IsCutArc.interior_mem (h : IsCutArc σ A S r u v) {y : ℝ} (hy : y ∈ Ioo u v) :
    S.graph.annular r = true ∨ y ∈ Ioo (0 : ℝ) 1 := by
  cases hr : S.graph.annular r
  · have hu := h.mem_left
    have hv := h.mem_right
    rw [paramDomain_eq_Icc hr] at hu hv
    exact Or.inr ⟨hu.1.trans_lt hy.1, hy.2.trans_le hv.2⟩
  · exact Or.inl rfl

/-- Inside an arc there is no event. -/
theorem IsCutArc.not_isCutEvent (h : IsCutArc σ A S r u v) {y : ℝ} (hy : y ∈ Ioo u v) :
    ¬ IsCutEvent σ A S r y :=
  not_isCutEvent_of_notMem (h.outside y hy) (h.interior_mem hy)

/-- Two arcs whose interiors meet are equal. -/
theorem IsCutArc.eq_of_interior (h : IsCutArc σ A S r u v) (h' : IsCutArc σ A S r u' v') {y : ℝ}
    (hy : y ∈ Ioo u v) (hy' : y ∈ Ioo u' v') : u = u' ∧ v = v' := by
  have key : ∀ {u v u' v' : ℝ}, IsCutArc σ A S r u v → IsCutArc σ A S r u' v' →
      ∀ y, y ∈ Ioo u v → y ∈ Ioo u' v' → u' ≤ u ∧ v ≤ v' := by
    intro u v u' v' h h' y hy hy'
    exact ⟨le_of_not_gt fun hlt => h.not_isCutEvent ⟨hlt, hy'.1.trans hy.2⟩ h'.end_left,
      le_of_not_gt fun hlt => h.not_isCutEvent ⟨hy.1.trans hy'.2, hlt⟩ h'.end_right⟩
  obtain ⟨h1, h2⟩ := key h h' y hy hy'
  obtain ⟨h3, h4⟩ := key h' h y hy' hy
  exact ⟨le_antisymm h3 h1, le_antisymm h2 h4⟩

/-- An end of an arc is a crossing or an end of the ribbon on the same side. -/
theorem IsCutArc.end_cases (h : IsCutArc σ A S r u v) (e : Bool) :
    IsCrossing σ A (S.strand r (pieceEnd (u, v) e)) ∨
      (S.graph.annular r = false ∧ pieceEnd (u, v) e = level e) := by
  have hend : IsCutEvent σ A S r (pieceEnd (u, v) e) := by
    cases e
    exacts [h.end_left, h.end_right]
  refine hend.imp id fun ⟨hr, h'⟩ => ⟨hr, ?_⟩
  have hu := h.mem_left
  have hv := h.mem_right
  rw [paramDomain_eq_Icc hr] at hu hv
  cases e <;> simp only [pieceEnd, Bool.false_eq_true, ↓reduceIte, level] at h' ⊢ <;>
    rcases h' with rfl | rfl
  · rfl
  · linarith [h.lt, hv.2]
  · linarith [h.lt, hu.1]
  · rfl

/-- A piece is an interval of length greater than zero. -/
theorem IsCutPiece.lt {p : ℝ × ℝ} (h : IsCutPiece σ A S r p) : p.1 < p.2 := by
  rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
  exacts [zero_lt_one, h.lt]

/-- A piece lies among the parameters. -/
theorem IsCutPiece.Icc_subset {p : ℝ × ℝ} (h : IsCutPiece σ A S r p) :
    Icc p.1 p.2 ⊆ paramDomain S r := by
  rcases h with ⟨hl, rfl⟩ | ⟨h, -⟩
  exacts [fun y _ => mem_paramDomain_of_annular hl.1 y, h.Icc_subset]

/-- A ribbon with an arc is no annulus outside the boxes. -/
theorem IsCutArc.not_isCutLoop (h : IsCutArc σ A S r u v) : ¬ IsCutLoop σ S r := fun hl =>
  not_isCutEvent_of_notMem (hl.2 u) (Or.inl hl.1) h.end_left

variable (hS : IsCutData σ A η S)
include hS

/-- The shift of an arc of an annulus by an integer is an arc. -/
theorem IsCutArc.shift (h : IsCutArc σ A S r u v) (hr : S.graph.annular r = true) (n : ℤ) :
    IsCutArc σ A S r (u + n) (v + n) where
  lt := by linarith [h.lt]
  mem_left := mem_paramDomain_of_annular hr _
  mem_right := mem_paramDomain_of_annular hr _
  outside y hy := by
    have h1 := h.outside (y - n) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rwa [← (hS.strand_add_int (r := r) (y - n) (n := n) (by simp [hr])).1, sub_add_cancel] at h1
  end_left := by
    have := h.end_left
    simpa [IsCutEvent, hr, (hS.strand_add_int (r := r) u (n := n) (by simp [hr])).1] using this
  end_right := by
    have := h.end_right
    simpa [IsCutEvent, hr, (hS.strand_add_int (r := r) v (n := n) (by simp [hr])).1] using this

/-- An arc does not end where another begins. -/
theorem IsCutArc.right_ne_left (h : IsCutArc σ A S r u v) (h' : IsCutArc σ A S r u' v') :
    v ≠ u' := by
  rintro rfl
  rcases h.end_cases true with hc | ⟨hr, he⟩
  · obtain ⟨-, e, -, hin⟩ := hS.exists_side h.mem_right hc
    cases e
    · obtain ⟨τ, h2, h3⟩ := (hin.and (Ioo_mem_nhdsGT (sub_pos.2 h'.lt))).exists
      simp only [outward, Bool.false_eq_true, ↓reduceIte] at h2
      exact h'.outside (v + τ) ⟨by linarith [h3.1], by linarith [h3.2]⟩
        (by simpa [sub_neg_eq_add] using h2)
    · obtain ⟨τ, h2, h3⟩ := (hin.and (Ioo_mem_nhdsGT (sub_pos.2 h.lt))).exists
      simp only [outward, ↓reduceIte] at h2
      exact h.outside (v - τ) ⟨by linarith [h3.2], by linarith [h3.1]⟩ (by simpa using h2)
  · have hv := h'.mem_right
    rw [paramDomain_eq_Icc hr] at hv
    simp only [pieceEnd, ↓reduceIte, level] at he
    linarith [h'.lt, hv.2]

/-- **Two arcs with a common point are equal.** -/
theorem IsCutArc.eq_of_mem (h : IsCutArc σ A S r u v) (h' : IsCutArc σ A S r u' v')
    (hx : x ∈ Icc u v) (hx' : x ∈ Icc u' v') : u = u' ∧ v = v' := by
  by_cases hlap : max u u' < min v v'
  · obtain ⟨y, hy1, hy2⟩ := exists_between hlap
    exact h.eq_of_interior h' ⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩
  · exfalso
    rw [not_lt, min_le_iff] at hlap
    rcases hlap with hlap | hlap <;> rcases le_max_iff.1 hlap with h1 | h1
    · exact h1.not_gt h.lt
    · exact h.right_ne_left hS h' (le_antisymm h1 (hx'.1.trans hx.2))
    · exact h'.right_ne_left hS h (le_antisymm h1 (hx.1.trans hx'.2))
    · exact h1.not_gt h'.lt

/-- An arc of an annulus has length at most one. -/
theorem IsCutArc.le_add_one (h : IsCutArc σ A S r u v) (hr : S.graph.annular r = true) :
    v ≤ u + 1 := by
  by_contra hlt
  have h1 := h.shift hS hr 1
  push_cast at h1
  exact h.not_isCutEvent ⟨by linarith, not_le.1 hlt⟩ h1.end_left

/-- **Two pieces with a common point are equal**, up to an integer shift on an annulus. -/
theorem IsCutPiece.eq_of_mem {p p' : ℝ × ℝ} (h : IsCutPiece σ A S r p)
    (h' : IsCutPiece σ A S r p') {y y' : ℝ} (hy : y ∈ Icc p.1 p.2) (hy' : y' ∈ Icc p'.1 p'.2)
    (hn : ∃ n : ℤ, y' = y + n ∧ (S.graph.annular r = false → n = 0)) :
    p = p' ∧ (y = y' ∨ IsCutLoop σ S r ∧ |y - y'| = 1) := by
  obtain ⟨n, rfl, hn⟩ := hn
  rcases h with ⟨hl, rfl⟩ | ⟨h, hu⟩ <;> rcases h' with ⟨hl', rfl⟩ | ⟨h', hu'⟩
  · refine ⟨rfl, ?_⟩
    have h1 : ((n : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith [hy.1, hy'.2]
    have h2 : ((-1 : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; linarith [hy.2, hy'.1]
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by
      have := Int.cast_le.1 h1
      have := Int.cast_le.1 h2
      omega
    exacts [Or.inr ⟨hl, by simp⟩, Or.inl (by simp), Or.inr ⟨hl, by simp⟩]
  · exact absurd hl h'.not_isCutLoop
  · exact absurd hl' h.not_isCutLoop
  · obtain rfl : n = 0 := by
      cases hr : S.graph.annular r
      · exact hn hr
      · have hs := h.shift hS hr n
        obtain ⟨e1, -⟩ := hs.eq_of_mem hS h' (x := y + n)
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy'
        have h1 : ((n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast; linarith [(hu hr).1, (hu' hr).2]
        have h2 : ((-1 : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by
          push_cast; linarith [(hu hr).2, (hu' hr).1]
        have := Int.cast_lt.1 h1
        have := Int.cast_lt.1 h2
        omega
    simp only [Int.cast_zero, add_zero] at hy'
    obtain ⟨e1, e2⟩ := h.eq_of_mem hS h' hy hy'
    exact ⟨Prod.ext e1 e2, Or.inl (by simp)⟩

namespace IsCutData

/-- There are finitely many pieces. -/
theorem finite_pieces [Finite ι] :
    {q : Fin S.graph.ribbons × ℝ × ℝ | IsCutPiece σ A S q.1 q.2}.Finite := by
  have hF : {p : ℝ × ℝ × ℝ | IsCrossing σ A p}.Finite := by
    refine (Set.finite_iUnion fun j => ((A j).finite.image fun a =>
      σ j (facePoint false a.1)).union
        ((A j).finite.image fun a => σ j (facePoint true a.1))).subset ?_
    rintro _ ⟨j, top, a, ha, rfl⟩
    refine mem_iUnion.2 ⟨j, ?_⟩
    cases top
    exacts [Or.inl (mem_image_of_mem _ ha), Or.inr (mem_image_of_mem _ ha)]
  have hunit : ∀ r, {x ∈ Icc (0 : ℝ) 1 | IsCrossing σ A (S.strand r x)}.Finite := by
    intro r
    have h1 : {x ∈ Ico (0 : ℝ) 1 | IsCrossing σ A (S.strand r x)}.Finite := by
      refine Set.Finite.of_finite_image (hF.subset ?_) ?_ (f := S.strand r)
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · intro x hx y hy he
        obtain ⟨-, h2 | ⟨-, h2⟩⟩ := hS.loose.strand_injective r r x (Ico_subset_Icc_self hx.1) y
          (Ico_subset_Icc_self hy.1) he
        · exact h2
        · rcases (abs_eq zero_le_one).1 h2 with h3 | h3 <;>
            linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
    refine (h1.union (finite_singleton (1 : ℝ))).subset ?_
    rintro x ⟨hx, hc⟩
    rcases hx.2.eq_or_lt with h2 | h2
    exacts [Or.inr h2, Or.inl ⟨⟨hx.1, h2⟩, hc⟩]
  have hends : ∀ r, (paramDomain S r ∩ Icc (0 : ℝ) 2 ∩ {x | IsCutEvent σ A S r x}).Finite := by
    intro r
    have h1 := (hunit r).union (toFinite ({0, 1} : Set ℝ))
    refine (h1.union (h1.image fun x => x + 1)).subset ?_
    rintro x ⟨⟨hxd, hx⟩, he⟩
    rcases he with he | ⟨-, he⟩
    · by_cases h : x ≤ 1
      · exact Or.inl (Or.inl ⟨⟨hx.1, h⟩, he⟩)
      · cases hr : S.graph.annular r
        · exact absurd (paramDomain_eq_Icc hr ▸ hxd).2 h
        · refine Or.inr ⟨x - 1, Or.inl ⟨⟨by linarith, by linarith [hx.2]⟩, ?_⟩, by ring⟩
          rw [← (hS.strand_add_int (r := r) (x - 1) (n := 1) (by simp [hr])).1]
          simpa using he
    · exact Or.inl (Or.inr (by simpa using he))
  refine (Set.finite_iUnion fun r => (Set.finite_singleton r).prod
    (((hends r).union (toFinite {0, 1})).prod ((hends r).union (toFinite {0, 1})))).subset ?_
  rintro ⟨r, u, v⟩ h
  refine mem_iUnion.2 ⟨r, rfl, ?_⟩
  rcases h with ⟨-, hp⟩ | ⟨h, hn⟩
  · simp only [Prod.mk.injEq] at hp
    exact ⟨Or.inr (by simp [hp.1]), Or.inr (by simp [hp.2])⟩
  · have hle : u ∈ Icc (0 : ℝ) 2 ∧ v ∈ Icc (0 : ℝ) 2 := by
      cases hr : S.graph.annular r
      · have hu := paramDomain_eq_Icc hr ▸ h.mem_left
        have hv := paramDomain_eq_Icc hr ▸ h.mem_right
        exact ⟨⟨hu.1, by linarith [hu.2]⟩, ⟨hv.1, by linarith [hv.2]⟩⟩
      · have hu := hn hr
        exact ⟨⟨hu.1, by linarith [hu.2]⟩,
          ⟨by linarith [hu.1, h.lt], by linarith [h.le_add_one hS hr, hu.2]⟩⟩
    exact ⟨Or.inl ⟨⟨h.mem_left, hle.1⟩, h.end_left⟩, Or.inl ⟨⟨h.mem_right, hle.2⟩, h.end_right⟩⟩

/-- The set of events is closed. -/
theorem isClosed_setOf_isCutEvent [Finite ι] (r : Fin S.graph.ribbons) :
    IsClosed {x | IsCutEvent σ A S r x} := by
  have hF : IsClosed {p : ℝ × ℝ × ℝ | IsCrossing σ A p} := by
    have : {p : ℝ × ℝ × ℝ | IsCrossing σ A p} =
        ⋃ j, ((fun a => σ j (facePoint false a.1)) '' (A j).pts) ∪
          ((fun a => σ j (facePoint true a.1)) '' (A j).pts) := by
      ext p
      simp only [IsCrossing, mem_ofPred_eq, mem_iUnion, mem_union, mem_image]
      constructor
      · rintro ⟨j, top, a, ha, rfl⟩
        cases top
        exacts [⟨j, Or.inl ⟨a, ha, rfl⟩⟩, ⟨j, Or.inr ⟨a, ha, rfl⟩⟩]
      · rintro ⟨j, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
        exacts [⟨j, false, a, ha, rfl⟩, ⟨j, true, a, ha, rfl⟩]
    rw [this]
    exact isClosed_iUnion_of_finite fun j =>
      (((A j).finite.image _).isClosed).union ((A j).finite.image _).isClosed
  exact (hF.preimage (hS.loose.strand_contDiff r).continuous).union
    (isClosed_const.inter (isClosed_singleton.union isClosed_singleton))

/-- A point outside the boxes in the interior of the parameters lies inside an arc, unless its
ribbon is an annulus outside the boxes. -/
theorem exists_arc_of_outside [Finite ι] (hl : ¬ IsCutLoop σ S r)
    (hx : S.strand r x ∉ filledBoxes σ) (hi : S.graph.annular r = true ∨ x ∈ Ioo (0 : ℝ) 1) :
    ∃ u v, IsCutArc σ A S r u v ∧ x ∈ Ioo u v := by
  have hxd : x ∈ paramDomain S r := by
    rcases hi with hr | hx'
    exacts [mem_paramDomain_of_annular hr x, Icc_subset_paramDomain S r (Ioo_subset_Icc_self hx')]
  have hdcl : IsClosed (paramDomain S r) := by
    unfold paramDomain
    split_ifs
    exacts [isClosed_univ, isClosed_Icc]
  have hcl : IsClosed (paramDomain S r ∩ {y | IsCutEvent σ A S r y}) :=
    hdcl.inter (hS.isClosed_setOf_isCutEvent r)
  have hne : (∃ y, y ≤ x ∧ y ∈ paramDomain S r ∧ IsCutEvent σ A S r y) ∧
      ∃ y, x ≤ y ∧ y ∈ paramDomain S r ∧ IsCutEvent σ A S r y := by
    cases hr : S.graph.annular r
    · have hx' : x ∈ Ioo (0 : ℝ) 1 := hi.resolve_left (by simp [hr])
      exact ⟨⟨0, hx'.1.le, Icc_subset_paramDomain S r (left_mem_Icc.2 zero_le_one),
          Or.inr ⟨hr, Or.inl rfl⟩⟩,
        ⟨1, hx'.2.le, Icc_subset_paramDomain S r (right_mem_Icc.2 zero_le_one),
          Or.inr ⟨hr, Or.inr rfl⟩⟩⟩
    · obtain ⟨y₀, hy₀⟩ : ∃ y, S.strand r y ∈ filledBoxes σ := by
        by_contra hall
        push Not at hall
        exact hl ⟨hr, hall⟩
      obtain ⟨c, -, hc⟩ :=
        hS.exists_crossing_between hxd (mem_paramDomain_of_annular hr y₀) hx hy₀
      have he : ∀ n : ℤ, IsCutEvent σ A S r (c + n) := fun n => Or.inl (by
        rwa [(hS.strand_add_int (r := r) c (n := n) (by simp [hr])).1])
      exact ⟨⟨c + (⌊x - c⌋ : ℤ), by linarith [Int.floor_le (x - c)],
          mem_paramDomain_of_annular hr _, he _⟩,
        ⟨c + (⌈x - c⌉ : ℤ), by linarith [Int.le_ceil (x - c)],
          mem_paramDomain_of_annular hr _, he _⟩⟩
  obtain ⟨⟨y₁, hy₁, hy₁d, hy₁e⟩, ⟨y₂, hy₂, hy₂d, hy₂e⟩⟩ := hne
  set L := paramDomain S r ∩ {y | IsCutEvent σ A S r y} ∩ Iic x
  set R := paramDomain S r ∩ {y | IsCutEvent σ A S r y} ∩ Ici x
  have hLb : BddAbove L := ⟨x, fun y hy => hy.2⟩
  have hRb : BddBelow R := ⟨x, fun y hy => hy.2⟩
  have hu : sSup L ∈ L := (hcl.inter isClosed_Iic).csSup_mem ⟨y₁, ⟨hy₁d, hy₁e⟩, hy₁⟩ hLb
  have hv : sInf R ∈ R := (hcl.inter isClosed_Ici).csInf_mem ⟨y₂, ⟨hy₂d, hy₂e⟩, hy₂⟩ hRb
  have hnx : ¬ IsCutEvent σ A S r x := not_isCutEvent_of_notMem hx hi
  have hux : sSup L < x := lt_of_le_of_ne hu.2 fun h => hnx (h ▸ hu.1.2)
  have hxv : x < sInf R := lt_of_le_of_ne hv.2 fun h => hnx (h ▸ hv.1.2)
  refine ⟨sSup L, sInf R, ⟨hux.trans hxv, hu.1.1, hv.1.1, ?_, hu.1.2, hv.1.2⟩, hux, hxv⟩
  intro y hy hym
  have hdom := (ordConnected_paramDomain S r).out hu.1.1 hv.1.1
  obtain ⟨c, hc, hcc⟩ :=
    hS.exists_crossing_between hxd (hdom (Ioo_subset_Icc_self hy)) hx hym
  have hc' : c ∈ Ioo (sSup L) (sInf R) := ordConnected_Ioo.uIcc_subset ⟨hux, hxv⟩ hy hc
  have hcd := hdom (Ioo_subset_Icc_self hc')
  rcases le_total c x with h | h
  · exact (le_csSup hLb ⟨⟨hcd, Or.inl hcc⟩, h⟩).not_gt hc'.1
  · exact (csInf_le hRb ⟨⟨hcd, Or.inl hcc⟩, h⟩).not_gt hc'.2

/-- **The arcs cover the outside of the boxes.** A point outside the boxes or at a crossing lies
on an arc, unless the ribbon is an annulus outside the boxes. -/
theorem exists_arc_of_mem [Finite ι] (hl : ¬ IsCutLoop σ S r) (hxd : x ∈ paramDomain S r)
    (hx : S.strand r x ∉ filledBoxes σ ∨ IsCrossing σ A (S.strand r x)) :
    ∃ u v, IsCutArc σ A S r u v ∧ x ∈ Icc u v := by
  obtain ⟨d, hd, hev⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      S.strand r (x + d * τ) ∉ filledBoxes σ ∧
        (S.graph.annular r = true ∨ x + d * τ ∈ Ioo (0 : ℝ) 1) := by
    have htend : ∀ d : ℝ, Tendsto (fun τ => x + d * τ) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun d =>
      ((by fun_prop : Continuous fun τ : ℝ => x + d * τ).tendsto' 0 x (by simp)).mono_left
        nhdsWithin_le_nhds
    rcases hx with hx | hc
    · have hout : ∀ d : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), S.strand r (x + d * τ) ∉ filledBoxes σ :=
        fun d => (htend d).eventually
          (((isClosed_iUnion_of_finite fun j =>
            (isCompact_Icc.image (hS.boxes.contDiff j).continuous).isClosed).isOpen_compl.preimage
              (hS.loose.strand_contDiff r).continuous).mem_nhds hx)
      cases hr : S.graph.annular r
      · have hx' := paramDomain_eq_Icc hr ▸ hxd
        rcases hx'.2.eq_or_lt with h1 | h1
        · refine ⟨-1, Or.inr rfl, (hout _).and ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with τ hτ
          exact Or.inr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        · refine ⟨1, Or.inl rfl, (hout _).and ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h1)] with τ hτ
          exact Or.inr ⟨by linarith [hx'.1, hτ.1], by linarith [hτ.2]⟩
      · exact ⟨1, Or.inl rfl, (hout _).mono fun τ h => ⟨h, Or.inl rfl⟩⟩
    · obtain ⟨hdom, e, hout, -⟩ := hS.exists_side hxd hc
      refine ⟨outward e, by cases e <;> simp [outward], hout.and ?_⟩
      cases hr : S.graph.annular r
      · have hint : x ∈ interior (Icc (0 : ℝ) 1) :=
          mem_interior_iff_mem_nhds.2 (paramDomain_eq_Icc hr ▸ hdom)
        rw [interior_Icc] at hint
        exact ((htend _).eventually (isOpen_Ioo.mem_nhds hint)).mono fun τ h => Or.inr h
      · exact Eventually.of_forall fun _ => Or.inl rfl
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  obtain ⟨hy, hyi⟩ := hsub ⟨hδ, le_rfl⟩
  obtain ⟨u, v, huv, hyu⟩ := hS.exists_arc_of_outside hl hy hyi
  have hbetween : ∀ z ∈ uIcc x (x + d * δ), z ≠ x → ¬ IsCutEvent σ A S r z := by
    intro z hz hzx
    obtain ⟨h1, h2⟩ := hsub (show d * (z - x) ∈ Ioc (0 : ℝ) δ by
      rcases hd with rfl | rfl <;> rcases mem_uIcc.1 hz with h | h <;>
        rcases lt_or_gt_of_ne hzx with h' | h' <;>
        constructor <;> linarith [h.1, h.2, mem_Ioi.1 hδ])
    rw [show x + d * (d * (z - x)) = z by rcases hd with rfl | rfl <;> ring] at h1 h2
    exact not_isCutEvent_of_notMem h1 h2
  refine ⟨u, v, huv, le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
  · exact hbetween u (mem_uIcc.2 (Or.inl ⟨hlt.le, hyu.1.le⟩)) hlt.ne' huv.end_left
  · exact hbetween v (mem_uIcc.2 (Or.inr ⟨hyu.2.le, hlt.le⟩)) hlt.ne huv.end_right

/-- **The pieces cover the outside of the boxes.** -/
theorem exists_piece_of_mem [Finite ι] (hxd : x ∈ paramDomain S r)
    (hx : S.strand r x ∉ filledBoxes σ ∨ IsCrossing σ A (S.strand r x)) :
    ∃ p, IsCutPiece σ A S r p ∧
      ∃ n : ℤ, (S.graph.annular r = false → n = 0) ∧ x + n ∈ Icc p.1 p.2 := by
  by_cases hl : IsCutLoop σ S r
  · refine ⟨(0, 1), Or.inl ⟨hl, rfl⟩, -⌊x⌋, fun h => absurd hl.1 (by simp [h]), ?_, ?_⟩ <;>
      push_cast <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  · obtain ⟨u, v, h, hxuv⟩ := hS.exists_arc_of_mem hl hxd hx
    cases hr : S.graph.annular r
    · exact ⟨(u, v), Or.inr ⟨h, fun h' => absurd h' (by simp [hr])⟩, 0, fun _ => rfl,
        by simpa using hxuv⟩
    · refine ⟨(u + (-⌊u⌋ : ℤ), v + (-⌊u⌋ : ℤ)), Or.inr ⟨h.shift hS hr _, fun _ => ⟨?_, ?_⟩⟩,
        -⌊u⌋, fun h' => absurd h' (by simp),
        by linarith [hxuv.1], by linarith [hxuv.2]⟩ <;>
      push_cast <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]

/-- A point of a piece is outside the boxes, or an end of the piece at a crossing. -/
theorem piece_cases {p : ℝ × ℝ} (h : IsCutPiece σ A S r p) {y : ℝ} (hy : y ∈ Icc p.1 p.2) :
    S.strand r y ∉ filledBoxes σ ∨
      (¬ IsCutLoop σ S r ∧ IsCrossing σ A (S.strand r y) ∧ ∃ e, y = pieceEnd p e) := by
  rcases h with ⟨hl, -⟩ | ⟨h, -⟩
  · exact Or.inl (hl.2 y)
  by_cases hin : y ∈ Ioo p.1 p.2
  · exact Or.inl (h.outside y hin)
  obtain ⟨e, rfl⟩ : ∃ e, y = pieceEnd p e := by
    rcases hy.1.eq_or_lt with h1 | h1
    · exact ⟨false, h1.symm⟩
    · exact ⟨true, le_antisymm hy.2 (not_lt.1 fun h2 => hin ⟨h1, h2⟩)⟩
  rcases h.end_cases e with hc | ⟨hr, he⟩
  · exact Or.inr ⟨h.not_isCutLoop, hc, e, rfl⟩
  · exact Or.inl (he ▸ hS.level_notMem_filledBoxes hr e)

end IsCutData

end LatticeConjectures.Skein
