/-
The words of the states of a diagram at a stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.LayerLadders
import Canon.Lemmas.FoamCategories.Comparison.MirrorStates
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The word of a tuple of states of a diagram

A tuple of states of the layers of a diagram is a tuple of states of the layers of its stage, as
these add cups and caps only.  Of the two forms of the term of a crossing take that in which `E`
acts last.  Then the thick word of the concatenated letters of a tuple is the word of the stage at
the same tuple.

* `FoamCat.stageStatesAppend`: states of a concatenation of layers.
* `FoamCat.diagramStateEquiv`: **the states of a diagram are those of its stage**.
* `FoamCat.diagramLetters`: the letters of a tuple, the last layer first.
* `FoamCat.thickWord_diagramLetters`: **their thick word is the word of the stage**.
* `FoamCat.fitting_diagramStateEquiv`: they fit when no crossing has a label above `n`.
* `FoamCat.diagramLetters_mirrorStateEquiv`: the mirrored diagram has the same letters.
* `FoamCat.isZero_layerTerm_of_lt`: the term of a state with a label above `n` is zero.
-/

namespace FoamCat

open CategoryTheory CategoryTheory.Limits Diagram.Layered KacMoody

variable {n : ℕ}

/-- A tuple over a list is its value at the head and a tuple over the tail. -/
def statesCons {α : Type*} (S : α → Type) (a : α) (as : List α) :
    (∀ i : Fin (a :: as).length, S (a :: as)[(i : ℕ)]) ≃
      S a × ∀ i : Fin as.length, S as[(i : ℕ)] :=
  (Fin.consEquiv fun i : Fin (as.length + 1) => S (a :: as)[(i : ℕ)]).symm

/-- There is no index in the empty list, so one tuple over it. -/
instance isEmpty_fin_length_nil {α : Type*} : IsEmpty (Fin ([] : List α).length) :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- The states of two sequences of layers are those of their concatenation. -/
def stageStatesAppend : ∀ ls ls' : List (TokenLayer n),
    StageStates (ls ++ ls') ≃ StageStates ls × StageStates ls'
  | [], _ => (Equiv.uniqueProd _ (StageStates ([] : List (TokenLayer n)))).symm
  | l :: ls, ls' =>
    (statesCons TokenLayer.State l (ls ++ ls')).trans
      (((Equiv.refl _).prodCongr (stageStatesAppend ls ls')).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          ((statesCons TokenLayer.State l ls).symm.prodCongr (Equiv.refl _))))

/-- The word of two sequences of layers, the second one first. -/
theorem stageWord_append : ∀ (ls ls' : List (TokenLayer n)) (τ : StageStates (ls ++ ls')),
    stageWord (ls ++ ls') τ = stageWord ls' (stageStatesAppend ls ls' τ).2 ++
      stageWord ls (stageStatesAppend ls ls' τ).1
  | [], ls', τ => (List.append_nil _).symm
  | l :: ls, ls', τ => by
    refine (congrArg (· ++ TokenLayer.word l (τ ⟨0, Nat.succ_pos _⟩))
      (stageWord_append ls ls' fun i => τ i.succ)).trans ?_
    rw [List.append_assoc]
    rfl

/-- All states of two sequences of layers fit exactly when those of their concatenation do. -/
theorem fitting_stageStatesAppend : ∀ (ls ls' : List (TokenLayer n)) (τ : StageStates (ls ++ ls')),
    (∀ i, TokenLayer.Fitting _ (τ i)) ↔
      (∀ i, TokenLayer.Fitting _ ((stageStatesAppend ls ls' τ).1 i)) ∧
        ∀ i, TokenLayer.Fitting _ ((stageStatesAppend ls ls' τ).2 i)
  | [], ls', τ => ⟨fun h => ⟨fun i => i.elim0, h⟩, fun h => h.2⟩
  | l :: ls, ls', τ => by
    have ih := fitting_stageStatesAppend ls ls' fun i => τ i.succ
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := ih.1 fun i => h i.succ
      exact ⟨Fin.cases (h ⟨0, Nat.succ_pos _⟩) h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact Fin.cases (h₁ ⟨0, Nat.succ_pos _⟩) (ih.2 ⟨fun i => h₁ i.succ, h₂⟩)

/-- A label `n` passes leftwards with one state. -/
@[instance_reducible]
def uniquePassLeft : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n))),
    Unique (StageStates (passLeft pre q post))
  | [], _, _ => inferInstanceAs (Unique (StageStates ([] : List (TokenLayer n))))
  | z :: q, pre, post =>
    letI := uniquePassLeft q (pre ++ [some z]) post
    letI : Unique (StageStates
        [((pre ++ [some z], Piece.cup z.reverse, q.map some ++ post) : TokenLayer n),
          (pre, Piece.cap z.reverse, some z :: q.map some ++ post)]) :=
      ((statesCons TokenLayer.State _ _).trans (((Equiv.refl Unit).prodCongr
        ((statesCons TokenLayer.State _ _).trans (Equiv.prodUnique Unit _))).trans
          (Equiv.prodUnique Unit Unit))).unique
    ((stageStatesAppend _ _).trans (Equiv.prodUnique _ _)).unique

/-- A label `n` passes rightwards with one state. -/
@[instance_reducible]
def uniquePassRight : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n))),
    Unique (StageStates (passRight pre q post))
  | [], _, _ => inferInstanceAs (Unique (StageStates ([] : List (TokenLayer n))))
  | z :: q, pre, post =>
    letI := uniquePassRight q (pre ++ [some z]) post
    letI : Unique (StageStates
        [((pre, Piece.cup z, some z :: q.map some ++ post) : TokenLayer n),
          (pre ++ [some z], Piece.cap z, q.map some ++ post)]) :=
      ((statesCons TokenLayer.State _ _).trans (((Equiv.refl Unit).prodCongr
        ((statesCons TokenLayer.State _ _).trans (Equiv.prodUnique Unit _))).trans
          (Equiv.prodUnique Unit Unit))).unique
    ((stageStatesAppend _ _).trans (Equiv.prodUnique _ _)).unique

/-- The states of a layer are those of its tokens at the stage `s`. -/
def layerStateEquiv (s : ℕ) : ∀ l : LinkLayer n, LayerState l ≃ StageStates (layerTokens s l)
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl x), q) =>
    let post := List.replicate (s - (p.length + q.length) / 2 - 1) none
    letI := uniquePassRight q (p.map some) post
    ((statesCons TokenLayer.State ((p.map some, .inr (.inl x), q.map some ++ post) : TokenLayer n)
      (passRight (p.map some) q post)).trans (Equiv.prodUnique Unit _)).symm
  | (p, .inr (.inr (.inl x)), q) =>
    let post := List.replicate (s - (p.length + q.length) / 2 - 1) none
    letI := uniquePassLeft q (p.map some) post
    ((stageStatesAppend (passLeft (p.map some) q post)
      [((p.map some, .inr (.inr (.inl x)), q.map some ++ post) : TokenLayer n)]).trans
        ((Equiv.uniqueProd _ _).trans
          ((statesCons TokenLayer.State _ _).trans (Equiv.prodUnique Unit _)))).symm
  | (p, .inr (.inr (.inr (x, y, over))), q) =>
    ((statesCons TokenLayer.State ((p.map some, .inr (.inr (.inr (x, y, over))),
      q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) : TokenLayer n)
      []).trans (Equiv.prodUnique (CrossingState y.colour x.colour) _)).symm

/-- **The states of the layers of a diagram are those of the layers of its stage.** -/
def diagramStateEquiv (s : ℕ) : ∀ ls : List (LinkLayer n),
    PathState ls ≃ StageStates (stageLayers s ls)
  | [] => Equiv.ofUnique (PathState ([] : List (LinkLayer n))) (StageStates [])
  | l :: ls =>
    (pathStateEquiv l ls).symm.trans
      (((layerStateEquiv s l).prodCongr (diagramStateEquiv s ls)).trans
        (stageStatesAppend (layerTokens s l) (stageLayers s ls)).symm)

/-- The letters of a layer at a state, of the two forms of a crossing that in which `E` acts
last. -/
def stateLetters (s : ℕ) : ∀ l : LinkLayer n, LayerState l → List (ℤˣ × ℕ × ℕ)
  | (_, .inl f, _), _ => f.elim
  | (p, .inr (.inl x), q), _ => capWord s p x q
  | (p, .inr (.inr (.inl x)), q), _ => cupWord s p x q
  | (p, .inr (.inr (.inr (x, y, _))), _), t =>
    [(1, p.length, y.colour + t.1 - x.colour), (-1, p.length, (t.1 : ℕ))]

/-- The letters of a tuple of states, the last layer first. -/
def diagramLetters (s : ℕ) : ∀ ls : List (LinkLayer n), PathState ls → List (ℤˣ × ℕ × ℕ)
  | [], _ => []
  | l :: ls, σ =>
    diagramLetters s ls (fun i => σ i.succ) ++ stateLetters s l (σ ⟨0, Nat.succ_pos _⟩)

variable {m : ℕ}

/-- The letters of a layer at a state lead between the stages of its ends, and their thick word is
its word among the tokens. -/
theorem thickWord_stateLetters (hn : 0 < n) (s : ℕ) : ∀ (l : LinkLayer n) (t : LayerState l),
    (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s →
    (l.cod Strand.reverse PEmpty.elim).length ≤ 2 * s →
    (∀ i, TokenLayer.Fitting _ (layerStateEquiv s l t i)) →
    (stageObject s (l.dom Strand.reverse PEmpty.elim)).length = m →
    wordLabels n (stateLetters s l t) (stageObject s (l.dom Strand.reverse PEmpty.elim)) =
        some (stageObject s (l.cod Strand.reverse PEmpty.elim)) ∧
      thickWord (nodeWord m (stateLetters s l t))
          (labelsWeight m (stageObject s (l.dom Strand.reverse PEmpty.elim))) =
        stageWord (layerTokens s l) (layerStateEquiv s l t)
  | (_, .inl f, _), _, _, _, _, _ => f.elim
  | (p, .inr (.inl x), q), _, hd, _, _, hm => by
    simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.length_append, List.length_cons,
      List.length_nil, List.append_nil] at hd hm ⊢
    exact ⟨wordLabels_capWord s p x q (by omega), thickWord_capWord hn s p x q (by omega) hm _⟩
  | (p, .inr (.inr (.inl x)), q), _, _, hc, _, hm => by
    simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.length_append, List.length_cons,
      List.length_nil, List.append_nil] at hc hm ⊢
    exact ⟨wordLabels_cupWord s p x q (by omega), thickWord_cupWord hn s p x q (by omega) hm _⟩
  | (p, .inr (.inr (.inr (x, y, over))), q), t, _, _, hfit, hm => by
    obtain ⟨hx, hy, ht⟩ := hfit ⟨0, Nat.one_pos⟩
    exact ⟨wordLabels_crossing s p x y q hx hy t ht,
      (thickWord_crossing s p x y over q _ hx hy t ht hm).trans
        (List.nil_append (TokenLayer.word (p.map some, Piece.cross x y over,
          q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) t)).symm⟩

/-- **The thick word of the letters of a tuple of states is the word of the stage at the tuple**,
and the letters lead between the stages of the two ends. -/
theorem thickWord_diagramLetters (hn : 0 < n) (s : ℕ) : ∀ {ls : List (LinkLayer n)}
    {u v : List (Strand n)}, IsTanglePath u ls v → FitsStage s ls →
    ∀ σ, (∀ i, TokenLayer.Fitting _ (diagramStateEquiv s ls σ i)) →
    (stageObject s u).length = m →
    wordLabels n (diagramLetters s ls σ) (stageObject s u) = some (stageObject s v) ∧
      thickWord (nodeWord m (diagramLetters s ls σ)) (labelsWeight m (stageObject s u)) =
        stageWord (stageLayers s ls) (diagramStateEquiv s ls σ)
  | [], u, v, h, _, σ, _, _ => by
    obtain rfl := h
    exact ⟨rfl, rfl⟩
  | l :: ls, u, v, h, hf, σ, hfit, hm => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hd, hc⟩ := hf l List.mem_cons_self
    have e : stageStatesAppend (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ) =
        (layerStateEquiv s l (σ ⟨0, Nat.succ_pos _⟩),
          diagramStateEquiv s ls fun i => σ i.succ) :=
      Equiv.apply_symm_apply _ _
    obtain ⟨h₁, h₂⟩ := (fitting_stageStatesAppend (layerTokens s l) (stageLayers s ls) _).1 hfit
    rw [e] at h₁ h₂
    obtain ⟨hw, ht⟩ := thickWord_stateLetters hn s l _ hd hc h₁ hm
    obtain ⟨hw', ht'⟩ := thickWord_diagramLetters hn s h
      (fun l' hl' => hf l' (List.mem_cons_of_mem l hl')) _ h₂ (weight_of_wordLabels hm hw).2
    refine ⟨?_, ?_⟩
    · rw [diagramLetters, wordLabels_append, hw, Option.bind_some, hw']
    · refine Eq.trans ?_ (stageWord_append (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ)).symm
      rw [e, diagramLetters, thickWord_nodeWord_append hm hw, ht, ht']

/-- The labels at a state of a layer are at most `n`. -/
def StateBounded : ∀ l : LinkLayer n, LayerState l → Prop
  | (_, .inr (.inr (.inr (_, y, _))), _), t => y.colour + t.1 ≤ n
  | (_, .inl _, _), _ => True
  | (_, .inr (.inl _), _), _ => True
  | (_, .inr (.inr (.inl _)), _), _ => True

/-- A label `n` that passes leftwards fits. -/
theorem fitting_passLeft : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n)))
    (τ : StageStates (passLeft pre q post)) i, TokenLayer.Fitting _ (τ i)
  | [], _, _, _, i => i.elim0
  | z :: q, pre, post, τ, i => by
    refine (fitting_stageStatesAppend (passLeft (pre ++ [some z]) q post) _ τ).2 ⟨?_, ?_⟩ i
    · exact fitting_passLeft q _ _ _
    · exact fun j => match j with
        | ⟨0, _⟩ => trivial
        | ⟨1, _⟩ => trivial

/-- A label `n` that passes rightwards fits. -/
theorem fitting_passRight : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n)))
    (τ : StageStates (passRight pre q post)) i, TokenLayer.Fitting _ (τ i)
  | [], _, _, _, i => i.elim0
  | z :: q, pre, post, τ, i => by
    refine (fitting_stageStatesAppend [((pre, Piece.cup z, some z :: q.map some ++ post) :
      TokenLayer n), (pre ++ [some z], Piece.cap z, q.map some ++ post)] _ τ).2 ⟨?_, ?_⟩ i
    · exact fun j => match j with
        | ⟨0, _⟩ => trivial
        | ⟨1, _⟩ => trivial
    · exact fitting_passRight q _ _ _

/-- The tokens of a forward layer fit at the bounded states. -/
theorem fitting_layerStateEquiv (s : ℕ) : ∀ (l : LinkLayer n), IsForwardLayer l →
    ∀ t : LayerState l, (∀ i, TokenLayer.Fitting _ (layerStateEquiv s l t i)) ↔ StateBounded l t
  | (_, .inl f, _), _, _ => f.elim
  | (p, .inr (.inl x), q), _, _ => ⟨fun _ => trivial, fun _ i => match i with
    | ⟨0, _⟩ => trivial
    | ⟨j + 1, hj⟩ => fitting_passRight q _ _ (fun i => layerStateEquiv s (p, .inr (.inl x), q) ()
        i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩⟩
  | (p, .inr (.inr (.inl _)), q), _, _ => ⟨fun _ => trivial, fun _ =>
    (fitting_stageStatesAppend
      (passLeft (p.map some) q (List.replicate (s - (p.length + q.length) / 2 - 1) none)) _ _).2
      ⟨fitting_passLeft q _ _ _, fun j => match j with
        | ⟨0, _⟩ => trivial⟩⟩
  | (_, .inr (.inr (.inr (_, _, _))), _), hl, _ =>
    ⟨fun h => (h ⟨0, Nat.one_pos⟩).2.2, fun h i => match i with
      | ⟨0, _⟩ => ⟨hl.1, hl.2, h⟩⟩

/-- **The stage fits at a tuple of states of a forward diagram exactly when all are bounded.** -/
theorem fitting_diagramStateEquiv (s : ℕ) : ∀ (ls : List (LinkLayer n)),
    (∀ l ∈ ls, IsForwardLayer l) → ∀ σ : PathState ls,
    (∀ i, TokenLayer.Fitting _ (diagramStateEquiv s ls σ i)) ↔ ∀ i, StateBounded _ (σ i)
  | [], _, _ => ⟨fun _ i => i.elim0, fun _ i => i.elim0⟩
  | l :: ls, hf, σ => by
    have e : stageStatesAppend (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ) =
        (layerStateEquiv s l (σ ⟨0, Nat.succ_pos _⟩),
          diagramStateEquiv s ls fun i => σ i.succ) :=
      Equiv.apply_symm_apply _ _
    refine (fitting_stageStatesAppend (layerTokens s l) (stageLayers s ls) _).trans ?_
    rw [e, fitting_layerStateEquiv s l (hf l List.mem_cons_self),
      fitting_diagramStateEquiv s ls fun l' h' => hf l' (List.mem_cons_of_mem l h')]
    exact ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h ⟨0, Nat.succ_pos _⟩, fun i => h i.succ⟩⟩

/-- The letters of a mirrored layer are those of the layer. -/
theorem stateLetters_layerMirrorEquiv (s : ℕ) : ∀ (l : LinkLayer n) (t : LayerState l),
    stateLetters s (mirrorLayer l) (layerMirrorEquiv l t) = stateLetters s l t
  | (_, .inl f, _), _ => f.elim
  | (_, .inr (.inl _), _), _ => rfl
  | (_, .inr (.inr (.inl _)), _), _ => rfl
  | (_, .inr (.inr (.inr (_, _, _))), _), _ => rfl

/-- **The mirrored diagram has the letters of the diagram**, so the same stage word. -/
theorem diagramLetters_mirrorStateEquiv (s : ℕ) : ∀ (ls : List (LinkLayer n)) (σ : PathState ls),
    diagramLetters s (ls.map mirrorLayer) (mirrorStateEquiv ls σ) = diagramLetters s ls σ
  | [], _ => rfl
  | l :: ls, σ => congrArg₂ (· ++ ·) (diagramLetters_mirrorStateEquiv s ls fun i => σ i.succ)
      (stateLetters_layerMirrorEquiv s l _)

variable (k : Type*) [Field k]

/-- **The term of a crossing at a state with a label above `n` is zero.** -/
theorem isZero_layerTerm_of_lt (s : ℕ) {p q : List (Strand n)} {x y : Strand n} {over : Bool}
    (hx : x.forward = true) (hy : y.forward = true) (hd : (p ++ [x, y] ++ q).length ≤ 2 * s)
    (he : Even (p ++ [x, y] ++ q).length) (t : CrossingState y.colour x.colour)
    (ht : n < y.colour + t.1) :
    IsZero (layerTerm k s ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t) := by
  simp only [List.length_append, List.length_cons, List.length_nil] at hd
  have hp : p.length < 2 * s - 1 := by omega
  obtain ⟨hw, ⟨e⟩⟩ := nonempty_layerTerm_iso (k := k) (s := s)
    ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) ⟨hx, hy⟩
    (by simp [Layer.dom, Piece.dom]; omega) (by simp [Layer.cod, Piece.cod]; omega)
    (by simpa [Layer.dom, Piece.dom] using he) t
  refine IsZero.of_iso ?_ e
  have hco := coroot_stageWeight_forward (q := q) hp hx hy
  obtain ⟨hl, hr⟩ := stageWeight_forward_pair (q := q) hp hx hy
  have h₁ : (t.1 : ℕ) ≤ x.colour := Nat.lt_succ_iff.mp t.1.isLt
  have h₂ := t.2
  have key : ∃ (σ : ℤˣ) (A B : ℕ), nodeWord (2 * s)
      (layerLetters s ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t) =
        twoBlock σ ⟨p.length, hp⟩ A B ∧ (σ : ℤ) * ((x.colour : ℤ) - y.colour) = (B : ℤ) - A ∧
      ¬ IsBounded n (stageWeight s (p ++ [x, y] ++ q) +
        (-((B : ℤ) * (σ : ℤ))) • glRoot (2 * s) ⟨p.length, hp⟩) := by
    simp only [layerLetters]
    split
    · refine ⟨1, y.colour + t.1 - x.colour, t.1, by simp [nodeWord, twoBlock, hp],
        by simp only [Units.val_one, one_mul]; omega, fun hb => ?_⟩
      have := (hb ⟨p.length + 1, by omega⟩).2
      simp only [Units.val_one, mul_one] at this
      rw [add_zsmul_glRoot_apply_right _ _ rfl, hr] at this
      omega
    · refine ⟨-1, t.1, y.colour + t.1 - x.colour, by simp [nodeWord, twoBlock, hp],
        by simp only [Units.val_neg, Units.val_one, neg_one_mul]; omega, fun hb => ?_⟩
      have := (hb ⟨p.length, by omega⟩).2
      simp only [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_neg] at this
      rw [add_zsmul_glRoot_apply_left _ _ rfl, hl] at this
      omega
  obtain ⟨σ, A, B, hword, hab, hbad⟩ := key
  revert hw
  rw [hword]
  exact fun hw _ => isZero_killed_twoBlock (stageWeight_cross p x y q hp) hw
    ((congrArg _ hco).trans hab) _ hbad

end FoamCat
