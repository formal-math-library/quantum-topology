/-
The relations of a quiver and those of its single arrows.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom

/-!
# The relations of a quiver and those of its single arrows

* `FurtherNotions.QuiverTensor.arrowQuiver a`: the quiver with one arrow `a` and all vertices.
* `FurtherNotions.QuiverTensor.isQuiverFamily_iff`: the relations of `D_q(Mat(Q, d))` are those of the
  single arrows and the exchanges between different arrows.
-/

universe u v

open QuantumGroup.QuiverFrobenius

namespace FurtherNotions.QuiverTensor

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}
  {B : Type*}

/-- The quiver with one arrow `a` of `Q` and all vertices. -/
abbrev arrowQuiver (a : Q.I₁) : SourceTargetQuiver.{u, 0} :=
  ⟨Q.I₀, Unit, fun _ => Q.s a, fun _ => Q.t a⟩

/-- The matrices of the arrow `a`. -/
def arrowFamily (G : Q.MatrixFamily d B) (a : Q.I₁) : (arrowQuiver a).MatrixFamily d B
  | .inl _ => G (.inl a)
  | .inr _ => G (.inr a)

/-- Matrices for every arrow are a family for the quiver. -/
def joinFamily (G : ∀ a : Q.I₁, (arrowQuiver a).MatrixFamily d B) : Q.MatrixFamily d B
  | .inl a => G a (.inl ())
  | .inr a => G a (.inr ())

@[simp]
theorem arrowFamily_joinFamily (G : ∀ a : Q.I₁, (arrowQuiver a).MatrixFamily d B) (a : Q.I₁) :
    arrowFamily (joinFamily G) a = G a := by
  funext x
  rcases x with x | x <;> rfl

variable [Ring B] [Algebra k B] [DecidableEq Q.I₀] [LinearOrder Q.I₁]

/-- **The relations of a quiver** are those of its single arrows and the exchanges between different
arrows. -/
theorem isQuiverFamily_iff {G : Q.MatrixFamily d B} : IsQuiverFamily q G ↔
    (∀ a, IsQuiverFamily q (Q := arrowQuiver a) (arrowFamily G a)) ∧
      ∀ a b, a < b → ∀ x y, IsBraidPair q d (arrowFamily G a x) (arrowFamily G b y) := by
  refine ⟨fun h => ⟨fun a => ⟨fun _ => h.loop a, fun _ => h.edge a, fun x y hxy => ?_⟩,
    fun a b hab x y => ?_⟩, fun h => ⟨fun a => (h.1 a).loop (), fun a => (h.1 a).edge (),
    fun x y hxy => ?_⟩⟩
  · exact absurd hxy (lt_irrefl ())
  · rcases x with x | x <;> rcases y with y | y
    exacts [h.braid (.inl a) (.inl b) hab, h.braid (.inl a) (.inr b) hab,
      h.braid (.inr a) (.inl b) hab, h.braid (.inr a) (.inr b) hab]
  · rcases x with a | a <;> rcases y with b | b
    exacts [h.2 a b hxy (.inl ()) (.inl ()), h.2 a b hxy (.inl ()) (.inr ()),
      h.2 a b hxy (.inr ()) (.inl ()), h.2 a b hxy (.inr ()) (.inr ())]

/-- Matrices of the single arrows that exchange satisfy the relations of the quiver. -/
theorem isQuiverFamily_joinFamily {G : ∀ a : Q.I₁, (arrowQuiver a).MatrixFamily d B}
    (h : ∀ a, IsQuiverFamily q (G a)) (he : ∀ a b, a < b → ∀ x y, IsBraidPair q d (G a x) (G b y)) :
    IsQuiverFamily q (joinFamily G) :=
  isQuiverFamily_iff.2 (by simpa only [arrowFamily_joinFamily] using ⟨h, he⟩)

end FurtherNotions.QuiverTensor
