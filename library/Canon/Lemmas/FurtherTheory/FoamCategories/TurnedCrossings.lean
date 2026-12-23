/-
Crossings of foam complexes turned through a cup and a cap.
-/
import Canon.Lemmas.FoamCategories.Comparison.TangleWords
import Canon.Lemmas.FoamCategories.Complexes.RightUnit
import Canon.Lemmas.FoamCategories.Invariance.Interchange
import Canon.Lemmas.FoamCategories.Invariance.InverseSlides
import Canon.Lemmas.FoamCategories.Invariance.MoveReduction
import Canon.Lemmas.FoamCategories.Invariance.TurnSlides
import Canon.Lemmas.FoamCategories.Invariance.ZigZagMoves

/-!
# Crossings turned through a cup and a cap

A crossing of two strands is, up to isotopy, the crossing of one of them with the other one
reversed, between a cup and a cap.  The foam complexes of the two diagrams are homotopy equivalent,
so every crossing may be built from left-directed ones.

* `FurtherTheory.TurnedCrossings.SameComplex`: sequences of layers with the same complex.
* `FurtherTheory.TurnedCrossings.sameComplex_turnLower`,
  `FurtherTheory.TurnedCrossings.sameComplex_turnUpper`: **a crossing may be turned** on either side.
* `FurtherTheory.TurnedCrossings.sameComplex_flatMap`: layers replaced one by one.
* `FurtherTheory.TurnedCrossings.nonempty_ladderComplex_directComplex`: **the complex of a diagram**
  is the one without turned crossings at the stages with room to turn them.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory KacMoody Diagram.Layered FoamCat

namespace FurtherTheory.TurnedCrossings

universe u

variable {k : Type u} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- From the word `w` on, the layers `ls'` lead wherever the layers `ls` lead, and there the two
complexes are homotopy equivalent. -/
def SameComplex (hΦ : IsFoamation n Φ) (w : List (Strand n)) (ls ls' : List (LinkLayer n)) : Prop :=
  ∀ (w' : List (Strand n)) (h : IsTanglePath w ls w'), ∃ h' : IsTanglePath w ls' w',
    Nonempty (HomotopyEquiv (directComplex hΦ ls h).1 (directComplex hΦ ls' h').1)

namespace SameComplex

variable {hΦ : IsFoamation n Φ} {w w₁ : List (Strand n)} {ls ls' ls'' A C : List (LinkLayer n)}

/-- Two sequences of layers between the same words. -/
theorem of_equiv {w' : List (Strand n)} {h : IsTanglePath w ls w'} {h' : IsTanglePath w ls' w'}
    (e : Nonempty (HomotopyEquiv (directComplex hΦ ls h).1 (directComplex hΦ ls' h').1)) :
    SameComplex hΦ w ls ls' := fun v p => by
  obtain rfl := IsTanglePath.target_unique h p
  exact ⟨h', e⟩

theorem refl (hΦ : IsFoamation n Φ) (w : List (Strand n)) (ls : List (LinkLayer n)) :
    SameComplex hΦ w ls ls := fun _ h => ⟨h, ⟨.refl _⟩⟩

theorem symm {w' : List (Strand n)} (h : IsTanglePath w ls w') (e : SameComplex hΦ w ls ls') :
    SameComplex hΦ w ls' ls := by
  obtain ⟨h', ⟨f⟩⟩ := e w' h
  exact of_equiv ⟨f.symm⟩

theorem trans (h : SameComplex hΦ w ls ls') (h' : SameComplex hΦ w ls' ls'') :
    SameComplex hΦ w ls ls'' := fun w' p => by
  obtain ⟨p', ⟨e⟩⟩ := h w' p
  obtain ⟨p'', ⟨e'⟩⟩ := h' w' p'
  exact ⟨p'', ⟨e.trans e'⟩⟩

/-- A change of consecutive layers. -/
theorem inside (A C : List (LinkLayer n)) (hA : IsTanglePath w A w₁)
    (h : SameComplex hΦ w₁ ls ls') : SameComplex hΦ w (A ++ ls ++ C) (A ++ ls' ++ C) :=
  fun v p => by
  obtain ⟨w₂, hAls, hC⟩ := IsTanglePath.exists_of_append p
  obtain ⟨w₁', hA', hls⟩ := IsTanglePath.exists_of_append hAls
  obtain rfl := IsTanglePath.target_unique hA hA'
  obtain ⟨hls', e⟩ := h w₂ hls
  refine ⟨(hA.append hls').append hC, nonempty_pathComplex_congr
    (fun u => completedObj Φ (stageWeight s u)) (layerComplex Φ hΦ.additive hΦ.rickardBounded) p _
    fun w₃ w₄ hw₃ q q' => ?_⟩
  obtain rfl := IsTanglePath.target_unique hA hw₃
  obtain rfl := IsTanglePath.target_unique hls q
  exact e

end SameComplex

variable (hΦ : IsFoamation n Φ)

/-- A cup before the strand `y` and a cap after it may be inserted. -/
theorem sameComplex_zigzag (y : Strand n) (p q : List (Strand n))
    (he : Even (p.length + q.length + 1)) (hs : p.length + q.length + 3 ≤ 2 * s) :
    SameComplex hΦ (p ++ [y] ++ q) []
      [(p, .cup y, y :: q), (p ++ [y], .cap y, q)] := by
  have e : [(([], .cup y, [y]) : LinkLayer n), ([y], .cap y, [])].map (Layer.whisker p q) =
      [(p, .cup y, y :: q), (p ++ [y], .cap y, q)] := by simp [Layer.whisker]
  have h : IsTanglePath (p ++ [y] ++ q) [((p, .cup y, y :: q) : LinkLayer n),
      (p ++ [y], .cap y, q)] (p ++ [y] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod, IsPath]
  refine .symm h ?_
  rw [← e] at h ⊢
  refine .of_equiv (h := h) (h' := rfl) (nonempty_pathComplex_zigzag hΦ y p q _ _ h rfl ?_ ?_)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod]
    omega

/-- A cup after the strand `x` and a cap before it may be inserted. -/
theorem sameComplex_zagzig (x : Strand n) (p q : List (Strand n))
    (he : Even (p.length + q.length + 1)) (hs : p.length + q.length + 3 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x] ++ q) []
      [(p ++ [x], .cup x.reverse, q), (p, .cap x.reverse, x :: q)] := by
  have e : [(([x.reverse.reverse], .cup x.reverse, []) : LinkLayer n),
      ([], .cap x.reverse, [x.reverse.reverse])].map (Layer.whisker p q) =
      [(p ++ [x], .cup x.reverse, q), (p, .cap x.reverse, x :: q)] := by simp [Layer.whisker]
  have h : IsTanglePath (p ++ [x] ++ q) [((p ++ [x], .cup x.reverse, q) : LinkLayer n),
      (p, .cap x.reverse, x :: q)] (p ++ [x] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod, IsPath]
  refine .symm h ?_
  rw [← e] at h ⊢
  refine .of_equiv (h := h) (h' := rfl)
    (nonempty_pathComplex_zagzig hΦ x.reverse p q _ _ h rfl ?_ ?_)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod]
    omega

/-- A cup and a crossing side by side are met in either order. -/
theorem sameComplex_cup_cross (z x y : Strand n) (over : Bool) (p q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 6 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y] ++ q) [(p, .cross x y over, q), (p, .cup z, y :: x :: q)]
      [(p, .cup z, x :: y :: q), (p ++ [z, z.reverse], .cross x y over, q)] := by
  have e : [(([], .cup z, [] ++ Piece.dom Strand.reverse PEmpty.elim (.cross x y over)) :
      LinkLayer n), (Piece.cod Strand.reverse PEmpty.elim (.cup z) ++ [], .cross x y over, [])].map
        (Layer.whisker p q) =
      [(p, .cup z, x :: y :: q), (p ++ [z, z.reverse], .cross x y over, q)] := by
    simp [Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cup]
  have e' : [((Piece.dom Strand.reverse PEmpty.elim (.cup z) ++ [], .cross x y over, []) :
      LinkLayer n), ([], .cup z, [] ++ Piece.cod Strand.reverse PEmpty.elim
        (.cross x y over))].map (Layer.whisker p q) =
      [(p, .cross x y over, q), (p, .cup z, y :: x :: q)] := by
    simp [Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cup]
  have h : IsTanglePath (p ++ [x, y] ++ q) [((p, .cup z, x :: y :: q) : LinkLayer n),
      (p ++ [z, z.reverse], .cross x y over, q)] (p ++ [z, z.reverse, y, x] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod, IsPath]
  have h' : IsTanglePath (p ++ [x, y] ++ q) [((p, .cross x y over, q) : LinkLayer n),
      (p, .cup z, y :: x :: q)] (p ++ [z, z.reverse, y, x] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod, IsPath]
  refine .symm h ?_
  rw [← e] at h ⊢
  rw [← e'] at h' ⊢
  refine .of_equiv (h := h) (h' := h') (nonempty_pathComplex_interchange hΦ
    (fun i j inverse hij nu nu' hl => commutesAlong_killedCrossingPair hij inverse nu nu' hl)
    (.cup z) (.cross x y over) [] p q _ _ h h' ?_ ?_ ?_ ?_)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod]
    omega
  · rw [e']
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod]
    omega
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod]
    omega

/-- A crossing is pushed through a cap from one of its legs to the other. -/
theorem sameComplex_capSlide (z x : Strand n) (over : Bool) (p q : List (Strand n))
    (he : Even (p.length + q.length + 1)) (hs : p.length + q.length + 5 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x.reverse, z, x] ++ q)
      [(p ++ [x.reverse], .cross z x over, q), (p, .cap x, z :: q)]
      [(p, .cross x.reverse z (!over), x :: q), (p ++ [z], .cap x, q)] := by
  have e : [(([x.reverse], .cross z x over, []) : LinkLayer n), ([], .cap x, [z])].map
      (Layer.whisker p q) = [(p ++ [x.reverse], .cross z x over, q), (p, .cap x, z :: q)] := by
    simp [Layer.whisker]
  have e' : [(([], .cross x.reverse z (!over), [x]) : LinkLayer n), ([z], .cap x, [])].map
      (Layer.whisker p q) =
        [(p, .cross x.reverse z (!over), x :: q), (p ++ [z], .cap x, q)] := by
    simp [Layer.whisker]
  have h : IsTanglePath (p ++ [x.reverse, z, x] ++ q)
      [((p ++ [x.reverse], .cross z x over, q) : LinkLayer n), (p, .cap x, z :: q)]
      (p ++ [z] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cap, Piece.cross, Piece.dom, Piece.cod, IsPath]
  have h' : IsTanglePath (p ++ [x.reverse, z, x] ++ q)
      [((p, .cross x.reverse z (!over), x :: q) : LinkLayer n), (p ++ [z], .cap x, q)]
      (p ++ [z] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cap, Piece.cross, Piece.dom, Piece.cod, IsPath]
  rw [← e] at h ⊢
  rw [← e'] at h' ⊢
  refine .of_equiv (h := h) (h' := h')
    (nonempty_pathComplex_capSlide hΦ z x over p q _ _ h h' ?_ ?_)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cap, Piece.cross, Piece.dom, Piece.cod]
    omega

/-- A crossing and a cup side by side are met in either order. -/
theorem sameComplex_cross_cup (x y z : Strand n) (over : Bool) (p q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 6 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y] ++ q) [(p, .cross x y over, q), (p ++ [y, x], .cup z, q)]
      [(p ++ [x, y], .cup z, q), (p, .cross x y over, z :: z.reverse :: q)] := by
  have e : [(([], .cross x y over, [] ++ Piece.dom Strand.reverse PEmpty.elim (.cup z)) :
      LinkLayer n), (Piece.cod Strand.reverse PEmpty.elim (.cross x y over) ++ [], .cup z, [])].map
        (Layer.whisker p q) = [(p, .cross x y over, q), (p ++ [y, x], .cup z, q)] := by
    simp [Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cup]
  have e' : [((Piece.dom Strand.reverse PEmpty.elim (.cross x y over) ++ [], .cup z, []) :
      LinkLayer n), ([], .cross x y over, [] ++ Piece.cod Strand.reverse PEmpty.elim
        (.cup z))].map (Layer.whisker p q) =
      [(p ++ [x, y], .cup z, q), (p, .cross x y over, z :: z.reverse :: q)] := by
    simp [Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cup]
  have h : IsTanglePath (p ++ [x, y] ++ q) [((p, .cross x y over, q) : LinkLayer n),
      (p ++ [y, x], .cup z, q)] (p ++ [y, x, z, z.reverse] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod, IsPath]
  have h' : IsTanglePath (p ++ [x, y] ++ q) [((p ++ [x, y], .cup z, q) : LinkLayer n),
      (p, .cross x y over, z :: z.reverse :: q)] (p ++ [y, x, z, z.reverse] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod, IsPath]
  rw [← e] at h ⊢
  rw [← e'] at h' ⊢
  refine .of_equiv (h := h) (h' := h') (nonempty_pathComplex_interchange hΦ
    (fun i j inverse hij nu nu' hl => commutesAlong_killedCrossingPair hij inverse nu nu' hl)
    (.cross x y over) (.cup z) [] p q _ _ h h' ?_ ?_ ?_ ?_)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod]
    omega
  · rw [e']
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod]
    omega
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom, Piece.cod]
    omega

/-- The words before and after a crossing. -/
theorem isTanglePath_cross (x y : Strand n) (over : Bool) (p q : List (Strand n)) :
    IsTanglePath (p ++ [x, y] ++ q) [((p, .cross x y over, q) : LinkLayer n)]
      (p ++ [y, x] ++ q) := ⟨rfl, rfl⟩

/-- **The lower strand turned.**  The crossing of `x` and `y` has the complex of the crossing of
`y.reverse` and `x` with the other strand in front, after a cup and before a cap of `y`. -/
theorem sameComplex_turnLower (x y : Strand n) (over : Bool) (p q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 6 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y] ++ q) [(p, .cross x y over, q)]
      [(p, .cup y, x :: y :: q), (p ++ [y], .cross y.reverse x (!over), y :: q),
        (p ++ [y, x], .cap y, q)] := by
  have h₁ := (sameComplex_zigzag hΦ y p (x :: q) (by simp; grind) (by simp; omega)).inside
    [(p, .cross x y over, q)] [] (w := p ++ [x, y] ++ q)
    (by simpa using isTanglePath_cross x y over p q)
  have h₂ := (sameComplex_cup_cross hΦ y x y over p q he hs).inside [] [(p ++ [y], .cap y, x :: q)]
    (w := p ++ [x, y] ++ q) rfl
  have h₃ := (sameComplex_capSlide hΦ x y over (p ++ [y]) q (by simp; grind) (by simp; omega)).inside
    [(p, .cup y, x :: y :: q)] [] (w := p ++ [x, y] ++ q)
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.cup, Piece.dom, Piece.cod])
  simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc] at h₁ h₂ h₃ ⊢
  exact (h₁.trans h₂).trans h₃

/-- **The upper strand turned.**  The crossing of `x` and `y` has the complex of the crossing of
`y` and `x.reverse` with the other strand in front, after a cup and before a cap of `x.reverse`. -/
theorem sameComplex_turnUpper (x y : Strand n) (over : Bool) (p q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 6 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y] ++ q) [(p, .cross x y over, q)]
      [(p ++ [x, y], .cup x.reverse, q), (p ++ [x], .cross y x.reverse (!over), x :: q),
        (p, .cap x.reverse, y :: x :: q)] := by
  have h₁ := (sameComplex_zagzig hΦ x (p ++ [y]) q (by simp; grind) (by simp; omega)).inside
    [(p, .cross x y over, q)] [] (w := p ++ [x, y] ++ q)
    (by simpa using isTanglePath_cross x y over p q)
  have h₂ := (sameComplex_cross_cup hΦ x y x.reverse over p q he hs).inside []
    [(p ++ [y], .cap x.reverse, x :: q)] (w := p ++ [x, y] ++ q) rfl
  have h₃ := ((sameComplex_capSlide hΦ y x.reverse (!over) p (x :: q) (by simp; grind)
    (by simp; omega)).symm (w' := p ++ [y, x] ++ q) (by
      refine ⟨?_, ?_, ?_⟩ <;> simp [Layer.dom, Layer.cod, Piece.cap, Piece.cross, Piece.dom, Piece.cod, IsPath])).inside
    [(p ++ [x, y], .cup x.reverse, q)] [] (w := p ++ [x, y] ++ q)
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.cup, Piece.dom, Piece.cod])
  simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc,
    Strand.reverse_reverse, Bool.not_not] at h₁ h₂ h₃ ⊢
  exact (h₁.trans h₂).trans h₃

/-- Layers replaced one by one by sequences of layers with the same complex. -/
theorem sameComplex_flatMap (f : LinkLayer n → List (LinkLayer n)) :
    ∀ (ls : List (LinkLayer n)) {w w' : List (Strand n)}, IsTanglePath w ls w' → Even w.length →
      (∀ l ∈ ls, Even (l.dom Strand.reverse PEmpty.elim).length →
        SameComplex hΦ (l.dom Strand.reverse PEmpty.elim) [l] (f l)) →
      SameComplex hΦ w ls (ls.flatMap f)
  | [], w, _, _, _, _ => .refl hΦ w []
  | l :: ls, _, _, h, he, hf => by
    obtain ⟨rfl, h₂⟩ := h
    have hl : IsTanglePath (l.dom Strand.reverse PEmpty.elim) [l]
        (l.cod Strand.reverse PEmpty.elim) := ⟨rfl, rfl⟩
    have h₃ := (sameComplex_flatMap f ls h₂ ((IsTanglePath.even_length_iff hl).1 he)
      fun l' hl' => hf l' (List.mem_cons_of_mem l hl')).inside [l] [] hl
    have h₄ := (hf l List.mem_cons_self he).inside [] (ls.flatMap f)
      (w := l.dom Strand.reverse PEmpty.elim) rfl
    simp only [List.append_nil, List.nil_append, List.cons_append] at h₃ h₄
    exact h₃.trans h₄

/-- Homotopy equivalent complexes of the layers of a diagram give homotopy equivalent complexes of
the diagram. -/
theorem nonempty_pathComplex_of_layers {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]
    (o : List (Strand n) → B)
    (piece piece' : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) :
    ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v), Even u.length →
      (∀ l ∈ ls, Even (l.dom Strand.reverse PEmpty.elim).length →
        Nonempty (HomotopyEquiv (piece l).1 (piece' l).1)) →
      Nonempty (HomotopyEquiv (pathComplex o piece ls u v h).1 (pathComplex o piece' ls u v h).1)
  | [], _, _, _, _, _ => ⟨.refl _⟩
  | l :: ls, _, v, h, he, hp => by
    obtain ⟨rfl, h₂⟩ := h
    obtain ⟨e⟩ := hp l List.mem_cons_self he
    obtain ⟨e'⟩ := nonempty_pathComplex_of_layers o piece piece' ls _ v h₂
      ((IsTanglePath.even_length_iff (ls := [l]) ⟨rfl, rfl⟩).1 he)
      fun l' hl' => hp l' (List.mem_cons_of_mem l hl')
    exact ⟨hcompComplexHomotopyEquiv e e'⟩

/-- Layers replaced one by one by sequences of layers with the same words. -/
theorem isTanglePath_flatMap (f : LinkLayer n → List (LinkLayer n))
    (hf : ∀ l, IsTanglePath (l.dom Strand.reverse PEmpty.elim) (f l)
      (l.cod Strand.reverse PEmpty.elim)) : ∀ (ls : List (LinkLayer n)) {u v : List (Strand n)},
    IsTanglePath u ls v → IsTanglePath u (ls.flatMap f) v
  | [], _, _, h => h
  | l :: ls, _, _, h => by
    obtain ⟨rfl, h₂⟩ := h
    exact (hf l).append (isTanglePath_flatMap f hf ls h₂)

/-- A crossing has the complex of the layers that build it from a left-directed one. -/
theorem sameComplex_turnedCrossing (p : List (Strand n)) (x y : Strand n) (over : Bool)
    (q : List (Strand n)) (he : Even (p.length + q.length)) (hs : p.length + q.length + 8 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y] ++ q) [(p, .cross x y over, q)] (turnedCrossing p x y over q) := by
  unfold turnedCrossing
  split
  · exact .refl _ _ _
  · exact sameComplex_turnLower hΦ x y over p q he (by omega)
  · exact sameComplex_turnUpper hΦ x y over p q he (by omega)
  · have h₁ := sameComplex_turnLower hΦ x y over p q he (by omega)
    have h₂ := (sameComplex_turnLower hΦ y.reverse x (!over) (p ++ [y]) (y :: q) (by simp; grind)
      (by simp; omega)).inside [(p, .cup y, x :: y :: q)] [(p ++ [y, x], .cap y, q)]
      (w := p ++ [x, y] ++ q)
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup])
    simp only [List.nil_append, List.cons_append, List.append_assoc, Bool.not_not] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- **The complex of a diagram** is the one without turned crossings, at the stages with room to turn
them. -/
theorem nonempty_ladderComplex_directComplex {ls : List (LinkLayer n)} {u v : List (Strand n)}
    (h : IsTanglePath u ls v) (he : Even u.length) (hs : FitsStage (s - 3) ls) :
    Nonempty (HomotopyEquiv (ladderComplex hΦ ls h).1 (directComplex hΦ ls h).1) := by
  refine nonempty_pathComplex_of_layers (fun u => completedObj Φ (stageWeight s u))
    (layerUdotComplex hΦ) (layerComplex Φ hΦ.additive hΦ.rickardBounded) ls u v h he fun l hl he => ?_
  obtain ⟨hd, -⟩ := hs l hl
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · exact ⟨.refl _⟩
  · exact ⟨.refl _⟩
  · by_cases hxy : (x.forward && y.forward) = true
    · exact ⟨.ofIso (eqToIso (congrArg Subtype.val (if_pos hxy)))⟩
    · simp [Layer.dom, Piece.dom] at he hd
      obtain ⟨_, ⟨e⟩⟩ := sameComplex_turnedCrossing hΦ p x y over q (by grind) (by omega) _
        (isTanglePath_cross x y over p q)
      exact ⟨(HomotopyEquiv.ofIso (eqToIso (congrArg Subtype.val (if_neg hxy)))).trans
        (e.symm.trans (.ofIso (hcompComplexRightUnitor _)))⟩

end FurtherTheory.TurnedCrossings

end
