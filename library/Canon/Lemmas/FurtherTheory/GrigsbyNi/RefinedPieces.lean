/-
Lemmas only: a copy of the development in Detection/Balance/RefinedPieces
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.EvenSolution
import Canon.Lemmas.FloerLinks.Detection.Refinement.Sampled

/-!
# Pieces of a refinement

The squares subdividing one square are in one piece.  So a function constant on pieces has one sum
at all pieces of a coarse edge, three squares meet only at pieces of coarse edges with three
squares, and moves at one piece of every such coarse edge and of every edge of the curve are
enough to make all pieces even.

## Main results

* `FurtherTheory.GrigsbyNi.sum_refined_piece_eq`: one sum all along a coarse edge.
* `FurtherTheory.GrigsbyNi.exists_even_moves_refined`
-/

open Grid.Cubical Finset Relation

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Detection

variable {ι : Type*} {k : ℕ} {sq : ι → Square} {τ : ι → ℤˣ} {S : Finset Vertex}
  {next : Equiv.Perm Vertex}

/-- **The subdividing squares of one square are in one piece.** -/
theorem reflTransGen_isPieceStep_refined (hsq : Function.Injective sq) (hS : IsCurve S next)
    {x y : ι × Fin k × Fin k} (h : x.1 = y.1) :
    ReflTransGen (IsPieceStep (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
      fun x => τ x.1) x y := by
  have step : ∀ {t : ι} {i i' j j' : Fin k},
      ((i' : ℕ) = i + 1 ∧ j' = j) ∨ (i' = i ∧ (j' : ℕ) = j + 1) →
        IsPieceStep (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
          (fun x => τ x.1) (t, i, j) (t, i', j') := by
    intro t i i' j j' hn
    obtain ⟨u, v, hp, h₁, h₂⟩ := exists_inner_edge sq t hn
    have h₁' : edgeSign (refinedSquare k sq) (fun x => τ x.1) (t, i, j) u v ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) h₁
    obtain ⟨x', -, -, -, hall⟩ := exists_opposite_of_not_piece hsq hp h₁'
    have h₂' : edgeSign (refinedSquare k sq) (fun x => τ x.1) (t, i', j') u v ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) h₂
    refine ⟨u, v, curveChain_refined_of_not_piece hS hp, h₁', h₂', fun r hr => ?_⟩
    rcases hall _ h₂' with e | rfl
    · simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      omega
    · exact hall r hr
  obtain ⟨t, i, j⟩ := x
  obtain ⟨t', i', j'⟩ := y
  obtain rfl : t = t' := h
  have hk : 0 < k := i.pos
  have horigin : ∀ (n : ℕ) (i j : Fin k), (i : ℕ) + j = n →
      ReflTransGen (IsPieceStep (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
        fun x => τ x.1) (t, i, j) (t, ⟨0, hk⟩, ⟨0, hk⟩) := by
    intro n
    induction n with
    | zero =>
      intro i j e
      rw [show i = ⟨0, hk⟩ from Fin.ext (show (i : ℕ) = 0 by omega),
        show j = ⟨0, hk⟩ from Fin.ext (show (j : ℕ) = 0 by omega)]
    | succ n ih =>
      intro i j e
      by_cases hi : (i : ℕ) = 0
      · exact ReflTransGen.head (IsPieceStep.symm _ _ _ _ (step (i := i) (i' := i)
          (j := ⟨j - 1, by omega⟩) (j' := j) (.inr ⟨rfl, by simp only; omega⟩)))
          (ih i ⟨j - 1, by omega⟩ (by simp only; omega))
      · exact ReflTransGen.head (IsPieceStep.symm _ _ _ _ (step (i := ⟨i - 1, by omega⟩) (i' := i)
          (j := j) (j' := j) (.inl ⟨by simp only; omega, rfl⟩)))
          (ih ⟨i - 1, by omega⟩ j (by simp only; omega))
  exact (horigin _ i j rfl).trans
    (reflTransGen_isPieceStep_symm _ _ _ _ (horigin _ i' j' rfl))

/-- A function constant on pieces is constant on the squares subdividing one square. -/
theorem refined_const (hsq : Function.Injective sq) (hS : IsCurve S next)
    {q : ι × Fin k × Fin k → ZMod 2}
    (hq : ∀ y y', IsPieceStep (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
      (fun x => τ x.1) y y' → q y = q y')
    {x y : ι × Fin k × Fin k} (h : x.1 = y.1) : q x = q y := by
  have hxy := reflTransGen_isPieceStep_refined (τ := τ) hsq hS h
  clear h
  induction hxy with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hq _ _ hstep)

variable [Fintype ι]

open Classical in
/-- The squares at a piece of a coarse edge are one over each square at the edge. -/
theorem refined_filter_piece {a b u v : Vertex} (hp : IsPiece k a b u v) :
    ∃ g : ι → ι × Fin k × Fin k, (∀ t, (g t).1 = t) ∧
      (univ.filter fun y => edgeSign (refinedSquare k sq) (fun x => τ x.1) y u v ≠ 0) =
        (univ.filter fun t => edgeSign sq τ t a b ≠ 0).image g := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
  refine ⟨g, hg₁, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image]
  refine ⟨fun hy => ⟨y.1, ?_, (hg₃ y hy).symm⟩, ?_⟩
  · rwa [← hg₂, ← hg₃ y hy]
  · rintro ⟨t, ht, rfl⟩
    rwa [hg₂]

open Classical in
/-- **One sum all along a coarse edge.** -/
theorem sum_refined_piece_eq (hsq : Function.Injective sq) (hS : IsCurve S next)
    {q : ι × Fin k × Fin k → ZMod 2}
    (hq : ∀ y y', IsPieceStep (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
      (fun x => τ x.1) y y' → q y = q y')
    {a b u v u' v' : Vertex} (hp : IsPiece k a b u v)
    (hp' : IsPiece k a b u' v' ∨ IsPiece k b a u' v') :
    (∑ y ∈ univ.filter fun y => edgeSign (refinedSquare k sq) (fun x => τ x.1) y u v ≠ 0, q y) =
      ∑ y ∈ univ.filter fun y => edgeSign (refinedSquare k sq) (fun x => τ x.1) y u' v' ≠ 0, q y := by
  have hflip : ∀ (y : ι × Fin k × Fin k) (p p' : Vertex),
      edgeSign (refinedSquare k sq) (fun x => τ x.1) y p p' ≠ 0 ↔
        edgeSign (refinedSquare k sq) (fun x => τ x.1) y p' p ≠ 0 := fun y p p' => by
    rw [edgeSign_swap y p' p, neg_ne_zero]
  obtain ⟨u'', v'', hp'', he⟩ : ∃ u'' v'', IsPiece k a b u'' v'' ∧
      (univ.filter fun y => edgeSign (refinedSquare k sq) (fun x => τ x.1) y u' v' ≠ 0) =
        univ.filter fun y => edgeSign (refinedSquare k sq) (fun x => τ x.1) y u'' v'' ≠ 0 := by
    rcases hp' with h | h
    · exact ⟨u', v', h, rfl⟩
    · exact ⟨v', u', h.swap, filter_congr fun y _ => hflip y u' v'⟩
  obtain ⟨g, hg₁, hg⟩ := refined_filter_piece (sq := sq) (τ := τ) hp
  obtain ⟨g', hg₁', hg'⟩ := refined_filter_piece (sq := sq) (τ := τ) hp''
  rw [he, hg, hg', sum_image fun x _ y _ e => by rw [← hg₁ x, e, hg₁],
    sum_image fun x _ y _ e => by rw [← hg₁' x, e, hg₁']]
  exact sum_congr rfl fun t _ => refined_const hsq hS hq ((hg₁ t).trans (hg₁' t).symm)

open Classical in
/-- Three squares meet only at pieces of edges with three squares. -/
theorem exists_piece_of_three (hsq : Function.Injective sq) (hS : IsCurve S next) {u v : Vertex}
    (hc : curveChain (refinedCurve k S next) (refinedNext k hS) u v = 0)
    (h : (univ.filter fun y =>
      edgeSign (refinedSquare k sq) (fun x => τ x.1) y u v ≠ 0).card = 3) :
    ∃ a b, IsPiece k a b u v ∧ curveChain S next a b = 0 ∧
      (univ.filter fun t => edgeSign sq τ t a b ≠ 0).card = 3 := by
  by_cases hp : ∃ a b, IsPiece k a b u v
  · obtain ⟨a, b, hp⟩ := hp
    obtain ⟨g, hg₁, hg⟩ := refined_filter_piece (sq := sq) (τ := τ) hp
    refine ⟨a, b, hp, (curveChain_refined_of_piece hS hp).symm.trans hc, ?_⟩
    rwa [hg, card_image_of_injective _ fun x y e => by rw [← hg₁ x, e, hg₁]] at h
  push Not at hp
  obtain ⟨y, hy⟩ := card_pos.1 (h.symm ▸ (by decide : 0 < 3))
  obtain ⟨y', -, -, -, hall⟩ := exists_opposite_of_not_piece hsq hp (mem_filter.1 hy).2
  have hle := card_le_card (t := ({y, y'} : Finset (ι × Fin k × Fin k)))
    fun r (hr : r ∈ univ.filter fun y =>
      edgeSign (refinedSquare k sq) (fun x => τ x.1) y u v ≠ 0) => by
      simpa using hall r (mem_filter.1 hr).2
  have := hle.trans card_le_two
  omega

/-- The refined curve comes to every point of one of its coarse edges. -/
theorem exists_iterate_eq_edgePoint (hS : IsCurve S next) {v : Vertex}
    (hv : v ∈ refinedCurve k S next) {x : ℕ} (hx : x < k) :
    ∃ n, ∃ a ∈ S, (refinedNext k hS)^[n] v = edgePoint k a (next a) x ∧
      (refinedNext k hS)^[n + 1] v = edgePoint k a (next a) (x + 1) := by
  obtain ⟨c, hc, m, hm, rfl⟩ := mem_refinedCurve.1 hv
  rw [← refinedNext_iterate hS hc hm.le]
  rcases le_or_gt m x with hmx | hmx
  · refine ⟨x - m, c, hc, ?_, ?_⟩ <;> rw [← Function.iterate_add_apply]
    · rw [Nat.sub_add_cancel hmx, refinedNext_iterate hS hc hx.le]
    · rw [show x - m + 1 + m = x + 1 by omega, refinedNext_iterate hS hc hx]
  · have hk := refinedNext_iterate hS hc (le_refl k)
    rw [edgePoint_self] at hk
    have hn := (hS.mem c).1 hc
    refine ⟨k - m + x, next c, hn, ?_, ?_⟩ <;> rw [← Function.iterate_add_apply]
    · rw [show k - m + x + m = x + k by omega, Function.iterate_add_apply, hk,
        refinedNext_iterate hS hn hx.le]
    · rw [show k - m + x + 1 + m = x + 1 + k by omega, Function.iterate_add_apply, hk,
        refinedNext_iterate hS hn hx]

open Classical in
/-- **Moves at coarse edges suffice.**  If every coarse edge off the curve with three squares and
every edge of the coarse curve has a move adding one to the pieces at one of its pieces, then
some of the moves make the owners in every piece of the refinement evenly many. -/
theorem exists_even_moves_refined (hsq : Function.Injective sq) (hS : IsCurve S next)
    {lo hi : Vertex} {lev : ι → ℕ} (hk : 0 < k)
    (h : IsSampledChain lo hi (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
      (fun x : ι × Fin k × Fin k => τ x.1) fun x => lev x.1)
    (own : Vertex → ι × Fin k × Fin k)
    (hown : ∀ v ∈ (univ.biUnion fun y => squareVertices (refinedSquare k sq y)) \
        refinedCurve k S next,
      IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) (own v) v)
    {κ : Type*} [Fintype κ] (m : κ → List (ι × Fin k × Fin k))
    (hrim : ∀ a b, curveChain S next a b = 0 →
      (univ.filter fun t => edgeSign sq τ t a b ≠ 0).card = 3 →
        ∃ i u v, (IsPiece k a b u v ∨ IsPiece k b a u v) ∧ ∀ q : ι × Fin k × Fin k → ZMod 2,
          (∀ y y', IsPieceStep (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
            (fun x => τ x.1) y y' → q y = q y') →
          ((m i).map q).sum = ∑ y ∈ univ.filter fun y =>
            edgeSign (refinedSquare k sq) (fun x => τ x.1) y u v ≠ 0, q y)
    (hbend : ∀ a ∈ S, ∃ i u v, (IsPiece k a (next a) u v ∨ IsPiece k (next a) a u v) ∧
      ∀ q : ι × Fin k × Fin k → ZMod 2,
        (∀ y y', IsPieceStep (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
          (fun x => τ x.1) y y' → q y = q y') →
        ((m i).map q).sum = ∑ y ∈ univ.filter fun y =>
          edgeSign (refinedSquare k sq) (fun x => τ x.1) y u v ≠ 0, q y) :
    ∃ x : κ → Bool, ∀ t, Even
      ((((univ.biUnion fun r => squareVertices (refinedSquare k sq r)) \
            refinedCurve k S next).filter fun v =>
          ReflTransGen (IsPieceStep (refinedCurve k S next) (refinedNext k hS)
            (refinedSquare k sq) fun x => τ x.1) t (own v)).card +
        ∑ i, if x i then
          ((m i).filter fun r => decide (ReflTransGen (IsPieceStep (refinedCurve k S next)
            (refinedNext k hS) (refinedSquare k sq) fun x => τ x.1) t r)).length
        else 0) := by
  refine (IsSampledChain.exists_even_moves h) own hown m (fun u v hc hcard => ?_) fun v hv => ?_
  · obtain ⟨a, b, hp, hc', hcard'⟩ := exists_piece_of_three hsq hS hc hcard
    obtain ⟨i, u', v', hp', hi⟩ := hrim a b hc' hcard'
    exact ⟨i, fun q hq => (hi q hq).trans (sum_refined_piece_eq hsq hS hq hp hp').symm⟩
  · obtain ⟨n, a, ha, e₁, e₂⟩ := exists_iterate_eq_edgePoint hS hv hk
    obtain ⟨i, u', v', hp', hi⟩ := hbend a ha
    refine ⟨n, i, fun q hq => (hi q hq).trans ?_⟩
    rw [e₁, e₂]
    exact (sum_refined_piece_eq hsq hS hq ⟨hS.adjacent a ha, 0, hk, rfl, rfl⟩ hp').symm

end FurtherTheory.GrigsbyNi
