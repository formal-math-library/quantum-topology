/-
Values of the Hennings algorithm that do not depend on the diagram.
-/
import Canon.Hennings.Bead
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The Hennings algorithm with the trivial R-matrix

With `1 ⊗ 1` in place of the R-matrix every bead is `1`, so the scalar of a diagram sees only
the Whitney degrees of its components (`Hennings.bracket_one_legs`); with `G = 1` in addition,
it is `λ(1) ^ n` for `n` components, once for every choice of the indices of the crossings
(`Hennings.bracket_one`).  The file also counts the positive and the negative eigenvalues of
the linking matrix of a framed knot, the one by one matrix of its framing, and of a framed link
with two components of framing `0` whose linking number is not zero.
-/

open scoped Manifold

namespace Hennings

open HopfAlgebra

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*} {m : ℕ}

/-- Every power of the antipode fixes `1`. -/
theorem antipodePow_one_right (G : Hˣ) (h : ℤ) : antipodePow k G h (1 : H) = 1 := by
  simp [antipodePow]

/-- With all legs equal to `1`, every word of beads is `1`. -/
theorem word_one_legs (G : Hˣ) (pos : Fin m → Bool) (f : Fin m → ι)
    (l : List (Fin m × Bool × ℤ)) :
    word k G (fun _ : ι => (1 : H)) (fun _ => 1) pos f l = 1 := by
  unfold word
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  simp [bead, antipodePow_one_right]

/-- With all legs equal to `1`, the scalar of a code with `m` crossings is the product of the
`λ(G ^ (1 - W i))` over the components, counted once for every choice of the indices of the
crossings: only the Whitney degrees are seen. -/
theorem bracket_one_legs [Fintype ι] (lam : H →ₗ[k] k) (G : Hˣ) {n : ℕ} (pos : Fin m → Bool)
    (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) :
    bracket lam G (fun _ : ι => (1 : H)) (fun _ => 1) pos W code =
      (Fintype.card ι : k) ^ m * ∏ i, lam ↑(G ^ (1 - W i)) := by
  unfold bracket
  simp [word_one_legs, Finset.card_univ]

/-- With all legs equal to `1` and `G = 1`, the scalar of a code with `n` components and `m`
crossings is `λ(1) ^ n`, counted once for every choice of the indices of the crossings. -/
theorem bracket_one [Fintype ι] (lam : H →ₗ[k] k) {n : ℕ} (pos : Fin m → Bool) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) :
    bracket lam (1 : Hˣ) (fun _ : ι => (1 : H)) (fun _ => 1) pos W code =
      (Fintype.card ι : k) ^ m * lam 1 ^ n := by
  rw [bracket_one_legs]
  simp [Finset.prod_const, Finset.card_univ]

/-- The real linking matrix of a framed knot is the one by one matrix of its framing. -/
theorem linkingMatrix_map_fin_one
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun i => (L.framing i : ℝ) := by
  ext i j
  obtain rfl := Subsingleton.elim i j
  simp [Knot.Link.linkingMatrix]

/-- The linking matrix of a framed knot has one positive eigenvalue if the framing is positive
and none otherwise. -/
theorem posInertia_linkingMatrix_fin_one
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia =
      if 0 < L.framing 0 then 1 else 0 := by
  rw [linkingMatrix_map_fin_one, Matrix.posInertia_diagonal]
  split_ifs with h
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, by exact_mod_cast h⟩, fun y => Subsingleton.elim _ _⟩
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun y => h (by
      have := y.2
      rw [Subsingleton.elim y.1 0] at this
      exact_mod_cast this)⟩

/-- The linking matrix of a framed knot has one negative eigenvalue if the framing is negative
and none otherwise. -/
theorem negInertia_linkingMatrix_fin_one
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia =
      if L.framing 0 < 0 then 1 else 0 := by
  rw [linkingMatrix_map_fin_one, Matrix.negInertia_diagonal]
  split_ifs with h
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, by exact_mod_cast h⟩, fun y => Subsingleton.elim _ _⟩
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun y => h (by
      have := y.2
      rw [Subsingleton.elim y.1 0] at this
      exact_mod_cast this)⟩

/-- The linking matrix of a framed link with two components, both of framing `0`, whose linking
number is not zero, has one positive and one negative eigenvalue. -/
theorem posInertia_negInertia_linkingMatrix_fin_two
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hf : ∀ i, L.framing i = 0) (hl : L.toLink.sphereLinkingNumber 0 1 ≠ 0) :
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = 1 := by
  have hs := L.toLink.linkingMatrix_isSymm L.framing
  refine Matrix.posInertia_negInertia_of_card_two_of_det_neg ?_ (Fintype.card_fin 2) ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.map_apply, hs.apply i j]
    simp
  · have hl' : (L.toLink.sphereLinkingNumber 0 1 : ℝ) ≠ 0 := by exact_mod_cast hl
    rw [Matrix.det_fin_two, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.map_apply, Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self,
      hf, hf, Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
      Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
      Knot.Link.sphereLinkingNumber_symm _ 1 0]
    have := mul_self_pos.2 hl'
    simp only [Int.cast_zero, mul_zero, zero_sub, neg_lt_zero]
    exact this

end Hennings
