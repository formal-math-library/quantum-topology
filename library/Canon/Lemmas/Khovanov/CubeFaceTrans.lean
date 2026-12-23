/-
A face of a face of a cube of circles is a face.
-/
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Diagram.StrandCount
import Canon.Diagram.Circle

/-!
# Faces of faces of a cube of circles

A cube of circles that is a face of a second cube, itself a face of a third one, is a face of
the third (`KhovanovB.CubeFace.IsFace`): the crossings, the states and the points are carried
by the composites of the maps of the two faces.  The statement is for faces without a spectator
circle, as they arise when crossings of a diagram are smoothed one after the other or a diagram
is relabelled.

For cubes of circles of diagram codes, a face is usually given on the darts: the circle through
the image of the arc at a dart is the circle through the image of the dart under a relabelling,
which carries over strands to over strands.  These two properties pass to the composite as
well.

## Main results

* `KhovanovB.CubeFace.IsFace.trans`: a face of a face is a face.
* `KhovanovB.CubeFace.dartCircle_relabelDart_trans`, `KhovanovB.CubeFace.isOver_relabelDart_trans`:
  the description on darts of the composite of two faces of cubes of diagram codes.
-/

namespace KhovanovB

namespace CubeFace

open Function

section Trans

variable {ι ι' ι'' X X' X'' : Type*} [DecidableEq ι] [DecidableEq ι'] [DecidableEq ι'']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*} {Circ'' : (ι'' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {circ'' : ∀ s, X'' → Circ'' s} {p'' q'' : ι'' → X''}
  {j₁ : ι → ι'} {ext₁ : (ι → Bool) → ι' → Bool} {φ₁ : X → X'}
  {j₂ : ι' → ι''} {ext₂ : (ι' → Bool) → ι'' → Bool} {φ₂ : X' → X''}

/-- **A face of a face is a face.**  If a cube of circles is a face of a second cube and the
second is a face of a third, both without spectator circle, then the first is a face of the
third: crossings, states and points are carried by the composites. -/
theorem IsFace.trans (h₁ : IsFace circ p q circ' p' q' j₁ ext₁ φ₁ ∅)
    (h₂ : IsFace circ' p' q' circ'' p'' q'' j₂ ext₂ φ₂ ∅) :
    IsFace circ p q circ'' p'' q'' (j₂ ∘ j₁) (ext₂ ∘ ext₁) (φ₂ ∘ φ₁) ∅ where
  surj := h₁.surj
  surj' s := h₂.surj' (ext₁ s)
  inj := h₂.inj.comp h₁.inj
  ext_apply s c := (h₂.ext_apply (ext₁ s) (j₁ c)).trans (h₁.ext_apply s c)
  ext_update s c b := by
    change ext₂ (ext₁ (update s c b)) = update (ext₂ (ext₁ s)) (j₂ (j₁ c)) b
    rw [h₁.ext_update, h₂.ext_update]
  ext_off s t c'' hc'' := by
    change ext₂ (ext₁ s) c'' = ext₂ (ext₁ t) c''
    by_cases h : ∃ c', j₂ c' = c''
    · obtain ⟨c', rfl⟩ := h
      rw [h₂.ext_apply, h₂.ext_apply]
      exact h₁.ext_off s t c' fun c hc => hc'' c (congrArg j₂ hc)
    · exact h₂.ext_off _ _ c'' fun c' hc' => h ⟨c', hc'⟩
  iff s x y := (h₂.iff (ext₁ s) (φ₁ x) (φ₁ y)).trans (h₁.iff s x y)
  cover s x'' _ := by
    obtain ⟨x', hx'⟩ := h₂.cover (ext₁ s) x'' (Set.notMem_empty _)
    obtain ⟨x, hx⟩ := h₁.cover s x' (Set.notMem_empty _)
    exact ⟨x, hx'.trans ((h₂.iff (ext₁ s) x' (φ₁ x)).2 hx)⟩
  spect _ w hw := absurd hw (Set.notMem_empty w)
  notMem _ := Set.notMem_empty _
  marked s c := by
    have key : ∀ x' y, circ' (ext₁ s) x' = circ' (ext₁ s) (φ₁ y) →
        circ'' (ext₂ (ext₁ s)) (φ₂ x') = circ'' (ext₂ (ext₁ s)) (φ₂ (φ₁ y)) :=
      fun x' y hxy => (h₂.iff (ext₁ s) x' (φ₁ y)).2 hxy
    rcases h₂.marked (ext₁ s) (j₁ c) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases h₁.marked s c with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl ⟨a1.trans (key _ _ b1), a2.trans (key _ _ b2)⟩
    · exact Or.inr ⟨a1.trans (key _ _ b1), a2.trans (key _ _ b2)⟩
    · exact Or.inr ⟨a1.trans (key _ _ b2), a2.trans (key _ _ b1)⟩
    · exact Or.inl ⟨a1.trans (key _ _ b2), a2.trans (key _ _ b1)⟩

end Trans

section Darts

open Diagram

variable {D D' D'' : PD} {j₁ : D.Crossing → D'.Crossing} {j₂ : D'.Crossing → D''.Crossing}
  {ext₁ : D.State → D'.State} {ext₂ : D'.State → D''.State} {φ₁ : D.Edge → D'.Edge}
  {φ₂ : D'.Edge → D''.Edge} {r₁ : D.Crossing → ZMod 4} {r₂ : D'.Crossing → ZMod 4}

/-- The relabelling of the darts of a composite of two faces. -/
theorem relabelDart_relabelDart (j₁ : D.Crossing → D'.Crossing) (j₂ : D'.Crossing → D''.Crossing)
    (r₁ : D.Crossing → ZMod 4) (r₂ : D'.Crossing → ZMod 4) (x : D.Dart) :
    PD.relabelDart j₂ r₂ (PD.relabelDart j₁ r₁ x) =
      PD.relabelDart (j₂ ∘ j₁) (fun c => r₁ c + r₂ (j₁ c)) x :=
  Prod.ext rfl (add_assoc _ _ _)

/-- **Darts of a face of a face.**  If two faces of cubes of circles of diagram codes are given
on the darts by relabellings, so is their composite. -/
theorem dartCircle_relabelDart_trans
    (h₂ : IsFace D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
      D''.circleOf (fun c => D''.edgeOf (c, 0)) (fun c => D''.edgeOf (c, 2)) j₂ ext₂ φ₂ ∅)
    (hd₁ : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (ext₁ t) (φ₁ (D.edgeOf x)) = D'.dartCircle (ext₁ t) (PD.relabelDart j₁ r₁ x))
    (hd₂ : ∀ (t : D'.State) (x : D'.Dart),
      D''.circleOf (ext₂ t) (φ₂ (D'.edgeOf x)) = D''.dartCircle (ext₂ t) (PD.relabelDart j₂ r₂ x))
    (t : D.State) (x : D.Dart) :
    D''.circleOf ((ext₂ ∘ ext₁) t) ((φ₂ ∘ φ₁) (D.edgeOf x)) =
      D''.dartCircle ((ext₂ ∘ ext₁) t)
        (PD.relabelDart (j₂ ∘ j₁) (fun c => r₁ c + r₂ (j₁ c)) x) := by
  rw [← relabelDart_relabelDart]
  change D''.circleOf (ext₂ (ext₁ t)) (φ₂ (φ₁ (D.edgeOf x))) =
    D''.dartCircle (ext₂ (ext₁ t)) (PD.relabelDart j₂ r₂ (PD.relabelDart j₁ r₁ x))
  rw [← hd₂ (ext₁ t)]
  exact (h₂.iff (ext₁ t) _ (D'.edgeOf (PD.relabelDart j₁ r₁ x))).2 (hd₁ t x)

/-- **Over strands of a face of a face.**  If the relabellings of the darts of two faces carry
over strands to over strands, so does the relabelling of their composite. -/
theorem isOver_relabelDart_trans
    (ho₁ : ∀ x i, D'.isOver (j₁ x, i + r₁ x) = D.isOver (x, i))
    (ho₂ : ∀ x i, D''.isOver (j₂ x, i + r₂ x) = D'.isOver (x, i)) (x : D.Crossing)
    (i : ZMod 4) : D''.isOver ((j₂ ∘ j₁) x, i + (r₁ x + r₂ (j₁ x))) = D.isOver (x, i) := by
  rw [← add_assoc]
  exact (ho₂ (j₁ x) (i + r₁ x)).trans (ho₁ x i)

end Darts

end CubeFace

end KhovanovB
