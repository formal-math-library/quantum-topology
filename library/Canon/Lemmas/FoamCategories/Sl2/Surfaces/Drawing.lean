/-
The surfaces in space of composites of elementary sl2 foams.
-/
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.EdgeDots
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Drawn foams

A ladder is drawn in the plane in rows, each with one rung or none. The uprights are vertical lines
and the web is given by its heights: the height between two uprights is the sum of the labels on the
left. What lies outside the ladder is arbitrary, so the ladder may be closed off in any way.

An elementary foam changes the labels between two rows. It is drawn by the surface in which the
height changes at one brick of the plane, or at two for the exchange of two rungs. A rung can also
move into an empty row. Composites are drawn one above the other.

* `FoamCat.Sl2.Rows`: ladders with empty rows.
* `FoamCat.Sl2.Shows`: the height of a plane web shows a ladder.
* `FoamCat.Sl2.IsMembrane`: the surfaces in which one brick changes its height.
* `FoamCat.Sl2.Draws`: the surfaces of composites, as ways to continue foams upwards.
-/

open PresentedBicategory GlFoam GlFoam.Brick

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ}

/-- The rows of a drawn ladder, listed from the top of the ladder: each has a rung or none. -/
abbrev Rows (m : ℕ) : Type := List (Option (Rung m))

/-- The height `H` of a plane web shows the ladder with the rows `w` over the labels `ℓ`: between
the rows the heights in the columns `0, …, m` rise by the labels of the uprights. The rows are
numbered from the top of the ladder, so that the edges run from its bottom to its top. -/
def Shows (ℓ : Labels m) (w : Rows m) (H : ℤ × ℤ →₀ ℤ) : Prop :=
  ∀ j ≤ w.length, ∃ ℓ', wordAct Rung.act (w.drop j).reduceOption (some ℓ) = some ℓ' ∧
    ∀ i ≤ m, H (i, j) = H (0, 0) + ∑ s : Fin m with s.1 < i, ((ℓ' s : ℕ) : ℤ)

/-- The surfaces between two webs in which one brick is raised or lowered, without decorations. -/
inductive IsMembrane : ∀ {H H' : ℤ × ℤ →₀ ℤ}, FoamBetween (web H) (web H') → Prop
  /-- A brick is raised. -/
  | raise (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) {k : ℕ} (hk : 0 < k) : IsMembrane (brickRaise H p hk 1)
  /-- A brick is lowered. -/
  | lower (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) {k : ℕ} (hk : 0 < k) : IsMembrane (brickLower H p hk 1)

/-- The elementary foams that change the labels between two rows, with the two rows below and
above. -/
inductive IsTwoRow : ∀ {s t : List (Rung m)}, Piece m s t → Rows m → Rows m → Prop
  | create (a : Step m) :
      IsTwoRow (.create a) [none, none] [some (.single a), some (.single a.reverse)]
  | annihilate (a : Step m) :
      IsTwoRow (.annihilate a) [some (.single a), some (.single a.reverse)] [none, none]
  | split (a : Step m) :
      IsTwoRow (.split a) [some (.double a), none] [some (.single a), some (.single a)]
  | merge (a : Step m) :
      IsTwoRow (.merge a) [some (.single a), some (.single a)] [some (.double a), none]

/-- The sign of the surface of an elementary foam that changes the labels between two rows: closing
a rung labelled `2` is minus its surface. -/
def Piece.surfaceSign {s t : List (Rung m)} : Piece m s t → ℤ
  | .merge _ => -1
  | _ => 1

open MvPolynomial in
/-- The value of the sphere with three dots. -/
noncomputable def sphereValue : SymPoly 2 ℤ :=
  ⟨X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2, fun e => by
    have h : e 0 = 0 ∧ e 1 = 1 ∨ e 0 = 1 ∧ e 1 = 0 := by revert e; decide
    rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · simp [h₀, h₁]
    · simp [h₀, h₁]
      ring⟩

/-- A way to continue all foams into the web of `H` upwards to foams into the web of `H'`. -/
abbrev Continuation (H H' : ℤ × ℤ →₀ ℤ) : Type :=
  ∀ Γ : PlaneWeb, FoamBetween Γ (web H) → FoamBetween Γ (web H')

/-- The surface of the diagram `d` of elementary foams, from a web that shows the rows `u` to a web
that shows the rows `v`, is `n` times the continuation `T`. A dot is the variable of its pigment
with the sign changed, and the parameter is the value of the sphere with three dots. -/
inductive Draws (ℓ : Labels m) {H₀ : ℤ × ℤ →₀ ℤ} (u : Rows m) :
    Rows m → List (Layer (Rung m) (Gen m)) → SymPoly 2 ℤ →
      ∀ {H : ℤ × ℤ →₀ ℤ}, Continuation H₀ H → Prop
  /-- The empty diagram. -/
  | refl (h : Shows ℓ u H₀) : Draws ℓ u u [] 1 fun _ X => X
  /-- A rung moves to the empty row above it. -/
  | up {w w' d n} {H H' : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} {S : FoamBetween (web H) (web H')}
      (r : Rung m) (h : Draws ℓ u (w ++ [none, some r] ++ w') d n T) (hS : IsMembrane S)
      (h' : Shows ℓ (w ++ [some r, none] ++ w') H') :
      Draws ℓ u (w ++ [some r, none] ++ w') d n fun Γ X => (T Γ X).stack S
  /-- A rung moves to the empty row below it. -/
  | down {w w' d n} {H H' : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} {S : FoamBetween (web H) (web H')}
      (r : Rung m) (h : Draws ℓ u (w ++ [some r, none] ++ w') d n T) (hS : IsMembrane S)
      (h' : Shows ℓ (w ++ [none, some r] ++ w') H') :
      Draws ℓ u (w ++ [none, some r] ++ w') d n fun Γ X => (T Γ X).stack S
  /-- A creation, an annihilation, or the opening or closing of a rung labelled `2`. -/
  | move {w w' d n p q} {H H' : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H}
      {S : FoamBetween (web H) (web H')} (g : Gen m) (hg : IsTwoRow g.1.2.2.2 p q)
      (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ)) (h : Draws ℓ u (w ++ p ++ w') d n T)
      (hS : IsMembrane S) (h' : Shows ℓ (w ++ q ++ w') H') :
      Draws ℓ u (w ++ q ++ w') (d ++ [(w.reduceOption, g, w'.reduceOption)])
        (g.1.2.2.2.surfaceSign • n) fun Γ X => (T Γ X).stack S
  /-- An exchange of two rungs, both of which are in the upper row in between. -/
  | exchange {w w' d n a b} {H H' H'' : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H}
      {S : FoamBetween (web H) (web H')} {S' : FoamBetween (web H') (web H'')} (g : Gen m)
      (hg : g.1.2 = ⟨_, _, .exchange a b⟩) (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
      (h : Draws ℓ u (w ++ [some (.single a), some (.single b)] ++ w') d n T)
      (hS : IsMembrane S) (hS' : IsMembrane S')
      (hb : ∀ i ≤ m, H' ((i : ℕ), w.length + 1) = H' (i, w.length + 2))
      (h' : Shows ℓ (w ++ [some (.single b), some (.single a)] ++ w') H'') :
      Draws ℓ u (w ++ [some (.single b), some (.single a)] ++ w')
        (d ++ [(w.reduceOption, g, w'.reduceOption)]) n fun Γ X => ((T Γ X).stack S).stack S'
  /-- A dot on an upright. -/
  | dot {w w' d n j} {H : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} (g : Gen m)
      (hg : g.1.2 = ⟨_, _, .dot j⟩)
      (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ)) (h : Draws ℓ u (w ++ w') d n T)
      (e : Fin (web H).numEdges) (he : segmentOf H e = ((((j : ℕ) : ℤ) + 1, (w.length : ℤ)), 1)) :
      Draws ℓ u (w ++ w') (d ++ [(w.reduceOption, g, w'.reduceOption)]) (-n)
        fun Γ X => (T Γ X).withTopDot e
  /-- A dot on a rung. -/
  | rungDot {w w' d n a} {H : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} (g : Gen m)
      (hg : g.1.2 = ⟨_, _, .rungDot a⟩) (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
      (h : Draws ℓ u (w ++ some (.single a) :: w') d n T)
      (e : Fin (web H).numEdges)
      (he : segmentOf H e = ((((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1), 0)) :
      Draws ℓ u (w ++ some (.single a) :: w') (d ++ [(w.reduceOption, g, w'.reduceOption)]) (-n)
        fun Γ X => (T Γ X).withTopDot e
  /-- The parameter. -/
  | param {w w' d n} {H : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} (g : Gen m)
      (hg : g.1.2 = ⟨_, _, .param⟩)
      (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ)) (h : Draws ℓ u (w ++ w') d n T) :
      Draws ℓ u (w ++ w') (d ++ [(w.reduceOption, g, w'.reduceOption)]) (sphereValue * n) T

end FoamCat.Sl2
