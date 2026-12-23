/-
Nets of halves with words of letters in the necks between them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LocalSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MarkedSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialEnds

/-!
# Words in the necks of a net

Finitely many halves are joined by necks `i`.  In each neck there is a word of letters, which are
halves with two ends, with tubes between them.  Solutions on all these halves with the same limits
at the ends of every tube are glued, and the glued solutions have signs.

## Main definitions

* `FurtherProofs.PropertyP.wordLeft`, `FurtherProofs.PropertyP.wordRight`: the halves and the
  letters, and the tubes.
* `FurtherProofs.PropertyP.IsWordNet`: the limits are the same.
* `FurtherProofs.PropertyP.HasWordSigns`: the signs of the glued solutions.
* `FurtherProofs.PropertyP.wordSum`: the sum of the signs over all words of given lengths.
* `FurtherProofs.PropertyP.HasLetters`: surfaces in tubes.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The ends of a half over copies of one three-manifold, as those of a half over several ones. -/
theorem NetPiece.HasEnds.mixed {ϑ N E K : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {σ : E → ℤˣ} {A : E → N → Matrix (Fin 4) (Fin 4) ℝ}
    {c : E → N → ℍ[ℝ]} {p : NetPiece ϑ N E K} (h : p.HasEnds f σ A c) :
    MixedPiece.HasEnds p (fun _ => f) σ A c :=
  ⟨h.isFrameEmbedding, h.bijective.comp (Equiv.sigmaEquivProd E N).bijective, h.turn_eq, h.field_eq⟩

namespace MarkedHalf

variable {ϑ I E' H' : Type} {N : I → Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- The half `p` whose end `e` has the number `P e` in the neck `κ e`. -/
def atEnds {E : Type} (κ : E → I) (P : E → ℤ) (p : MarkedHalf ϑ (fun e => N (κ e)) J) :
    MarkedHalf ϑ (fun x : I × ℤ => N x.1) J :=
  map (N' := fun x : I × ℤ => N x.1) (fun e => (κ e, P e)) p

/-- Halves with two ends in the neck `i`, one after the other.  The ends `1` and `-1` of the half
with the number `n` have the numbers `z + 2 * n` and `z + 2 * n + 1`. -/
def inNeck (i : I) (z : ℤ) (w : List (MarkedHalf ϑ (fun _ : ℤˣ => N i) J)) :
    Multiset (MarkedHalf ϑ (fun x : I × ℤ => N x.1) J) :=
  (w.mapIdx fun n q => atEnds (fun _ => i) (fun s => z + 2 * n + if s = 1 then 0 else 1) q : List _)

end MarkedHalf

open MarkedHalf

variable {ϑ K ι R : Type} [Fintype ϑ] [Fintype ι] [Fintype R] {N : ι → Type} {E : R → Type}
  [∀ r, Fintype (E r)] [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N i)] [∀ i, MulAction (Fin 2 → ℤˣ) (N i)]
  (η : (Σ r, E r) ≃ ι × ℤˣ) (p : ∀ r, MixedPiece ϑ (fun e : E r => N (η ⟨r, e⟩).1) K)
  (a t : ∀ i, NetPiece ϑ (N i) ℤˣ K) (τ : ∀ i, K ≃ (t i).solutions) (s : ℝ≥0)
  (y : ∀ r, (p r).solutions) (w : ∀ i, List (a i).solutions)

/-- The solutions `y r` on the halves `p r`, whose ends are joined by the necks `i`, with the word
`w i` of solutions on letters in the neck `i`. -/
def wordLeft : Multiset (MarkedHalf ϑ (fun x : ι × ℤ => N x.1) (𝓡 3)) :=
  ∑ r, {atEnds (fun e => (η ⟨r, e⟩).1) (fun e => if (η ⟨r, e⟩).2 = 1 then 0 else
    2 * (w (η ⟨r, e⟩).1).length + 1) ((p r).marked s (y r))} +
    ∑ i, inNeck i 1 ((w i).map fun c => (a i).marked s c)

/-- The tubes before, between and after the letters. -/
def wordRight : Multiset (MarkedHalf ϑ (fun x : ι × ℤ => N x.1) (𝓡 3)) :=
  ∑ i, inNeck i 0 (((p _).point (y (η.symm (i, 1)).1) (η.symm (i, 1)).2 ::
    (w i).map fun c => (a i).point c (-1)).map fun k => (t i).marked s (τ i k))

/-- The words `w i` lead from the limits of `y` at the starts of the necks to those at the ends. -/
def IsWordNet : Prop :=
  ∀ i, IsWalk (fun c => (a i).point c 1) (fun c => (a i).point c (-1))
    ((p _).point (y (η.symm (i, 1)).1) (η.symm (i, 1)).2) (w i)
    ((p _).point (y (η.symm (i, -1)).1) (η.symm (i, -1)).2)

/-- `S y w` is the sign of the solution which is glued from the solutions `y r`, the letters `w i`
and the tubes between them. -/
def HasWordSigns (U : Ultrafilter ℝ)
    (S : (∀ r, (p r).solutions) → (∀ i, List (a i).solutions) → ℤ) : Prop :=
  ∀ y w, IsWordNet η p a y w → (S y w = 1 ∨ S y w = -1) ∧
    HasNetSign U (wordLeft η p a s y w) (wordRight η p a t τ s y w) (S y w)

open scoped Classical in
/-- The sum of the signs `S` over the solutions `y` with trivial limits on the torus ends and over
the words with `m i` letters in the neck `i`. -/
def wordSum (S : (∀ r, (p r).solutions) → (∀ i, List (a i).solutions) → ℤ) (m : ι → ℕ) : ℤ :=
  ∑ y with ∀ r, HasTrivialEnds (p r).half.toPiece.frame pairTwist (p r).half.time
      ((p r).value (y r)).1,
    ∑ z : ∀ x : Σ i, Fin (m i), (a x.1).solutions,
      if IsWordNet η p a y (fun i => List.ofFn fun k => z ⟨i, k⟩) then
        S y (fun i => List.ofFn fun k => z ⟨i, k⟩) else 0

section Letters

variable {X : Piece (Fin 2 → ℤˣ) pairTwist}

/-- The surface of the place `p` lies in the tube with the coordinates `Φ`, where it is given by the
function `h` after a change of the time. -/
def Place.IsLetter {N : Type} (Φ : ℝ × N → X) (h : ℝ × N → ℂ) (p : Place X) : Prop :=
  ∃ s r : ℝ, 0 < r ∧ |s| + r < 2 ∧ p.region = Φ '' {z | |z.1 - s| < r} ∧
    ∀ z : ℝ × N, |z.1 - s| < r → p.toFun (Φ z) = h ((z.1 - s) / r, z.2)

/-- The list `l` consists of `m i` surfaces in each tube `Φ i`, which are given by `h i`. -/
def HasLetters (Φ : ∀ i, ℝ × N i → X) (h : ∀ i, ℝ × N i → ℂ) (m : ι → ℕ) (l : List (Place X)) :
    Prop :=
  IsSeparated l ∧ ∃ p : (Σ i, Fin (m i)) → Place X,
    (l : Multiset (Place X)) = Finset.univ.val.map p ∧ ∀ a, (p a).IsLetter (Φ a.1) (h a.1)

end Letters

end FurtherProofs.PropertyP
