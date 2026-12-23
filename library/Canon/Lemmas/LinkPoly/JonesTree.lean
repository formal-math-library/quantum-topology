import Canon.Lemmas.LinkPoly.JonesPotts
import Canon.Lemmas.Combinatorics.MatrixTree

/-!
# The Jones state sum at `δ = 0` as a determinant

If `x ^ 2 = -1` then `δ = -x - x⁻¹ = 0`, and the Jones state sum at `x` of a code with a
checkerboard colouring is a sum over the spanning trees of the graph on the circles of the
checkerboard state with one edge for every crossing (`LinkPoly.jonesAt_eq_sum_trees`).  By the
matrix-tree theorem (`MatrixTree.det_of_ite_laplacian`) the sum is the determinant of an integer
matrix, the Laplacian of that graph with weights `1` and `-1` in which the row and the column of
one circle are those of the identity.

* `LinkPoly.jonesAt_eq_det`: the determinant on labels of the circles that take every value.
* `Diagram.PD.taitMatrix`, `LinkPoly.jonesAt_eq_det_taitMatrix`: the determinant on any labels
  in a finite type, for instance the least dart numbers of the circles; the rows and the columns
  of the indices that are not labels are those of the identity as well.
* `LinkPoly.jonesAt_of_sq_eq_neg_one_of_loops`: the codes with a crossing that the determinant
  does not cover, those with a component without crossings (value `0`).
-/

namespace Diagram

namespace PD

/-- The integer matrix of the Tait graph of a state `t` of a code on labels `r` of its circles,
with root `r₀`: away from the row and the column of `r₀` and from those of the indices that are
not labels it is the Laplacian of the graph with an edge from the label of the dart `0` to the
label of the dart `2` of every crossing `c`, of weight `-1` if `t c` and `1` otherwise; these
rows and columns are those of the identity. -/
def taitMatrix (D : PD) (t : D.State) {I : Type*} [DecidableEq I] (r : D.Dart → I) (r₀ : I) :
    Matrix I I ℤ :=
  Matrix.of fun i j =>
    if i = r₀ ∨ j = r₀ ∨ (∀ d, r d ≠ i) ∨ (∀ d, r d ≠ j) then (if i = j then 1 else 0)
    else MatrixTree.laplacian (fun c => r (c, 0)) (fun c => r (c, 2))
      (fun c => if t c = true then (-1 : ℤ) else 1) i j

end PD

end Diagram

namespace LinkPoly

open Diagram Function

variable {R : Type*} [CommRing R]

/-- **The Jones state sum at `δ = 0` as a determinant.**  Let `χ` be a checkerboard colouring
of a code with `n` crossings, `p` positive and `m` negative, at least one component and no
component without crossings; let `t` be its state and let `r` label the circles of `t` by the
elements of a finite set `V`, every element being a label.  If `x ^ 2 = -1`, the value at `x` of
the Jones polynomial is `(-1) ^ n * x ^ (p - 2 m) * x ^ |t| * x ^ (|V| - 1)` times the
determinant of the integer matrix on `V` that has the row and the column of a chosen label `r₀`
of the identity and is elsewhere the Laplacian of the graph with an edge from the label of the
dart `0` to the label of the dart `2` of every crossing `c`, of weight `-1` if `t c` and `1`
otherwise. -/
theorem jonesAt_eq_det (D : PD) (o : D.Orientation) (hD : 0 < D.numComponentsB)
    (hl : D.loops = 0) {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (x : Rˣ) (hx : (x : R) ^ 2 = -1)
    {V : Type*} [Fintype V] [DecidableEq V] {r : D.Dart → V}
    (hr : D.IsCircleLabel (D.checkerState χ) r) (hs : Surjective r) (r₀ : V) :
    jonesAt x D o =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
          ((x : R) ^ (Fintype.card V - 1) *
            ((Matrix.of fun i j : V => if i = r₀ ∨ j = r₀ then (if i = j then (1 : ℤ) else 0)
              else MatrixTree.laplacian (fun c => r (c, 0)) (fun c => r (c, 2))
                (fun c => if D.checkerState χ c = true then (-1 : ℤ) else 1) i j).det : ℤ))) := by
  classical
  rw [jonesAt_eq_sum_trees D o hD hl h1 h2 x hx hr hs]
  congr 2
  have hP : ∀ T : Finset D.Crossing,
      T.card + 2 * Nat.card (Quotient (Relation.EqvGen.setoid fun a b : V =>
        ∃ c ∈ T, a = r (c, 0) ∧ b = r (c, 2))) = Fintype.card V + 1 ↔
      MatrixTree.IsSpanningTree (fun c => r (c, 0)) (fun c => r (c, 2)) T := fun T =>
    MatrixTree.card_add_two_mul_natCard_quotient_eq_iff
      (by rintro a b ⟨c, hc, rfl, rfl⟩; exact ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩)
      fun e he => Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
  have hdet := MatrixTree.det_of_ite_laplacian (fun c : D.Crossing => r (c, 0))
    (fun c => r (c, 2)) r₀ (fun c => if D.checkerState χ c = true then (-1 : R) else 1)
  have hcast : ((Matrix.of fun i j : V => if i = r₀ ∨ j = r₀ then (if i = j then (1 : ℤ) else 0)
      else MatrixTree.laplacian (fun c => r (c, 0)) (fun c => r (c, 2))
        (fun c => if D.checkerState χ c = true then (-1 : ℤ) else 1) i j).det : R) =
      (Matrix.of fun i j : V => if i = r₀ ∨ j = r₀ then (if i = j then (1 : R) else 0)
        else MatrixTree.laplacian (fun c => r (c, 0)) (fun c => r (c, 2))
          (fun c => if D.checkerState χ c = true then (-1 : R) else 1) i j).det := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, MatrixTree.laplacian]
    split_ifs <;> simp
  rw [hcast, hdet, Finset.mul_sum]
  unfold MatrixTree.spanningTrees
  refine Finset.sum_congr ?_ fun T hT => ?_
  · ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP T
  · have hT' := (Finset.mem_filter.1 hT).2.1
    rw [show T.card = Fintype.card V - 1 by omega]

/-- **The Jones state sum at `δ = 0` as a determinant, on any labels.**  Let `χ` be a
checkerboard colouring of a code with `n` crossings, `p` positive and `m` negative, at least one
component and no component without crossings; let `t` be its state, with `v` circles, and let
`r` label the circles of `t` by elements of a finite set `I`, not all of which need be labels.
If `x ^ 2 = -1`, the value at `x` of the Jones polynomial is
`(-1) ^ n * x ^ (p - 2 m) * x ^ |t| * x ^ (v - 1)` times the determinant of the integer matrix
`D.taitMatrix t r (r d₀)`, for any dart `d₀`. -/
theorem jonesAt_eq_det_taitMatrix (D : PD) (o : D.Orientation) (hD : 0 < D.numComponentsB)
    (hl : D.loops = 0) {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (x : Rˣ) (hx : (x : R) ^ 2 = -1)
    {I : Type*} [Fintype I] [DecidableEq I] {r : D.Dart → I}
    (hr : D.IsCircleLabel (D.checkerState χ) r) (d₀ : D.Dart) :
    jonesAt x D o =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
          ((x : R) ^ (StateCircles.numCircles D.edge (D.smooth (D.checkerState χ)) - 1) *
            ((D.taitMatrix (D.checkerState χ) r (r d₀)).det : ℤ))) := by
  classical
  have hr' : D.IsCircleLabel (D.checkerState χ)
      (fun d => (⟨r d, d, rfl⟩ : {i // ∃ d, r d = i})) := fun d d' => by
    rw [← hr d d', Subtype.mk.injEq]
  have hs' : Surjective (fun d => (⟨r d, d, rfl⟩ : {i // ∃ d, r d = i})) := by
    rintro ⟨i, d, rfl⟩
    exact ⟨d, rfl⟩
  rw [jonesAt_eq_det D o hD hl h1 h2 x hx hr' hs' ⟨r d₀, d₀, rfl⟩, hr'.card_eq hs']
  congr 4
  rw [Matrix.twoBlockTriangular_det (D.taitMatrix (D.checkerState χ) r (r d₀))
    (fun i => ∃ d, r d = i)]
  · have hb : Matrix.toSquareBlockProp (D.taitMatrix (D.checkerState χ) r (r d₀))
        (fun i => ¬ ∃ d, r d = i) = 1 := by
      ext i j
      have hi : ∀ d, r d ≠ i.1 := fun d hd => i.2 ⟨d, hd⟩
      simp [Matrix.toSquareBlockProp, PD.taitMatrix, hi, Matrix.one_apply, Subtype.ext_iff]
    rw [hb, Matrix.det_one, mul_one]
    congr 1
    ext i j
    obtain ⟨i, di, rfl⟩ := i
    obtain ⟨j, dj, rfl⟩ := j
    have hiff : (r di = r d₀ ∨ r dj = r d₀) ↔
        (r di = r d₀ ∨ r dj = r d₀ ∨ (∀ d, r d ≠ r di) ∨ ∀ d, r d ≠ r dj) := by
      constructor
      · rintro (h | h)
        exacts [Or.inl h, Or.inr (Or.inl h)]
      · rintro (h | h | h | h)
        exacts [Or.inl h, Or.inr h, absurd rfl (h di), absurd rfl (h dj)]
    simp only [Matrix.toSquareBlockProp, PD.taitMatrix, Matrix.of_apply, Subtype.mk.injEq]
    refine if_congr hiff rfl ?_
    simp only [MatrixTree.laplacian, MatrixTree.inc, Matrix.of_apply, Subtype.mk.injEq]
  · intro i hi j hj
    have hi' : ∀ d, r d ≠ i := fun d hd => hi ⟨d, hd⟩
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [PD.taitMatrix, hi', hij]

/-- **Free circles at `δ = 0`.**  If `x ^ 2 = -1`, the Jones state sum at `x` of a code with a
crossing and a component without crossings vanishes: every state has at least two circles. -/
theorem jonesAt_of_sq_eq_neg_one_of_loops (x : Rˣ) (hx : (x : R) ^ 2 = -1) (D : PD)
    (o : D.Orientation) (hl : 0 < D.loops) (hn : 0 < D.numCrossings) : jonesAt x D o = 0 := by
  have hinv : ((x⁻¹ : Rˣ) : R) = -(x : R) :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hx)
  have hδ : -(x : R) - ((x⁻¹ : Rˣ) : R) = 0 := by
    rw [hinv]
    ring
  unfold jonesAt
  rw [hδ, Finset.sum_eq_zero, mul_zero]
  intro s _
  have : Nonempty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
    ⟨Quotient.mk _ ((⟨0, hn⟩ : D.Crossing), 0)⟩
  have h1 := Nat.card_pos (α := Quotient (StateCircles.circleSetoid D.edge (D.smooth s)))
  have h2 := D.numCircles_eq s
  rw [StateCircles.numCircles] at h2
  rw [zero_pow (by omega), mul_zero]

end LinkPoly
