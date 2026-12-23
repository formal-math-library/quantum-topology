import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Homology.GradedCancellation

/-!
# Khovanov homology under a cancellation of enhanced states

The invariance of Khovanov homology under a move of link diagrams is proved by cancelling pairs
of enhanced states of the larger diagram that are joined by an entry `1` or `-1` of the matrix
of the differential, until the enhanced states of the smaller diagram are left.  This file turns
such a cancellation into an equivalence of the Khovanov homologies, bidegree by bidegree.

## Main results

* `KhovanovB.bracketHomologyEquivOfMatching`: the homologies of the brackets, with the shift of
  the bidegree given by the position of the surviving enhanced states.
* `KhovanovB.homologyEquivOfMatching`: the Khovanov homologies of the oriented diagrams, when
  the numbers of positive and negative crossings change accordingly.
* `KhovanovB.nonempty_bracketHomologyEquiv_cancelled`: the homology of the bracket of a code as
  the homology of the complex left on any family of enhanced states by a cancellation.
* `KhovanovB.nonempty_bracketHomologyEquiv_of_matchings`: the homologies of the brackets of two
  codes that cancel down to the same complex up to signs.
-/

namespace KhovanovB

open Diagram

universe u

variable {D D' : PD}

/-- **Khovanov homology of the bracket under a cancellation of enhanced states.**  Let `D'` be a
planar code whose enhanced states are divided by `e` into two families indexed by the same type
`K` and a family indexed by the enhanced states of another code `D`, such that the entry of the
matrix of the Khovanov differential of `D'` from `e (inl k)` to `e (inr (inl k'))` is a sign
`ε k` when `k' = k` and zero otherwise.  Suppose that the matrix obtained on the third family by
cancelling the pairs, with entries
`A w w' - ∑ k, A w (e (inr (inl k))) * (ε k)⁻¹ * A (e (inl k)) w'`, is the matrix of the Khovanov
differential of `D` up to signs `u` of the enhanced states, and that the enhanced state of `D'`
that corresponds to an enhanced state of `D` has height larger by `a` and degree larger by `b`.
Then the homology of the bracket of `D'` in height `i' = i + a` and degree `j' = j + b` is
linearly equivalent to the homology of the bracket of `D` in height `i` and degree `j`. -/
noncomputable def bracketHomologyEquivOfMatching (R : Type u) [CommRing R] (hD' : D'.IsPlanar)
    {K : Type*} [Fintype K] [DecidableEq K]
    (e : K ⊕ K ⊕ EnhancedState D ≃ EnhancedState D') (ε : K → ℤˣ)
    (hε : ∀ k k', incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then ((ε k : ℤˣ) : ℤ) else 0)
    (u : EnhancedState D → ℤˣ)
    (hB : ∀ x y, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) -
        ∑ k, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) *
          (((ε k)⁻¹ : ℤˣ) : ℤ) * incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) =
      (u x : ℤ) * (u y : ℤ) * incidence D x y)
    (a b : ℤ)
    (hdeg : ∀ x : EnhancedState D, (e (Sum.inr (Sum.inr x))).height = x.height + a ∧
      (e (Sum.inr (Sum.inr x))).qDegree = x.qDegree + b)
    {i j i' j' : ℤ} (hi : i' = i + a) (hj : j' = j + b) :
    bracketHomology R D' i' j' ≃ₗ[R] bracketHomology R D i j :=
  (Cancellation.matchingPieceHomologyEquiv
    (Matrix.of fun x y => ((incidence D' x y : ℤ) : R))
    (by
      ext x z
      rw [Matrix.mul_apply, Matrix.zero_apply]
      simp only [Matrix.of_apply]
      have h1 := congrArg (Int.cast : ℤ → R) (incidence_comp_self hD' x z)
      rw [Int.cast_sum, Int.cast_zero] at h1
      simpa only [Int.cast_mul] using h1)
    e (fun k => Units.map (Int.castRingHom R).toMonoidHom (ε k))
    (fun k k' => by
      rw [Matrix.of_apply, hε]
      by_cases h : k = k'
      · rw [if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h, Int.cast_zero])
    (Matrix.of fun x y => (((u x : ℤ) * (u y : ℤ) * incidence D x y : ℤ) : R))
    (fun w w' => by
      rw [Matrix.of_apply, ← hB w w', Int.cast_sub, Int.cast_sum]
      simp only [Matrix.of_apply, Int.cast_mul]
      rfl)
    (fun x : EnhancedState D' => (x.height, x.qDegree)) (fun p => (p.1 + 1, p.2))
    (fun p q h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (by simpa using h1) h2)
    (fun x y h => by
      have h1 : incidence D' x y ≠ 0 := fun h0 => h (by rw [Matrix.of_apply, h0, Int.cast_zero])
      obtain ⟨h2, h3⟩ := incidence_ne_zero hD' h1
      exact Prod.ext h2 h3)
    (fun k => by
      have h1 : incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) ≠ 0 := by
        rw [hε, if_pos rfl]
        exact (ε k).ne_zero
      obtain ⟨h2, h3⟩ := incidence_ne_zero hD' h1
      exact Prod.ext h2 h3)
    (i' - 1, j') (i', j') (Prod.ext (sub_add_cancel _ _) rfl)
    (bracketPiece R D' (i' - 1) j') (bracketPiece R D' i' j')
    (bracketPiece R D (i - 1) j) (bracketPiece R D i j)
    (fun x => Iff.rfl.trans (forall_congr' fun g => by rw [Prod.ext_iff]))
    (fun x => Iff.rfl.trans (forall_congr' fun g => by rw [Prod.ext_iff]))
    (fun y => Iff.rfl.trans (forall_congr' fun w => by
      rw [Prod.ext_iff, (hdeg w).1, (hdeg w).2]
      constructor
      · rintro h1 h2
        obtain ⟨h3, h4⟩ := h1 h2
        exact ⟨by simp only; omega, by simp only; omega⟩
      · rintro h1 h2
        obtain ⟨h3, h4⟩ := h1 h2
        simp only at h3 h4
        exact ⟨by omega, by omega⟩))
    (fun y => Iff.rfl.trans (forall_congr' fun w => by
      rw [Prod.ext_iff, (hdeg w).1, (hdeg w).2]
      constructor
      · rintro h1 h2
        obtain ⟨h3, h4⟩ := h1 h2
        exact ⟨by simp only; omega, by simp only; omega⟩
      · rintro h1 h2
        obtain ⟨h3, h4⟩ := h1 h2
        simp only at h3 h4
        exact ⟨by omega, by omega⟩))).trans
  (Cancellation.signPieceHomologyEquiv
    (fun x y => (u x : ℤ) * (u y : ℤ) * incidence D x y) (incidence D)
    (Matrix.vecMulLinear (Matrix.of fun x y =>
      (((u x : ℤ) * (u y : ℤ) * incidence D x y : ℤ) : R)))
    (differential R D) (fun f y => rfl) (fun f y => rfl) (Equiv.refl _)
    (fun x => (u x : ℤ)) (fun x => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one])
    (fun x y => rfl)
    (fun x : EnhancedState D => x.height = i - 1 ∧ x.qDegree = j)
    (fun x : EnhancedState D => x.height = i ∧ x.qDegree = j)
    (bracketPiece R D (i - 1) j) (bracketPiece R D i j)
    (bracketPiece R D (i - 1) j) (bracketPiece R D i j)
    (fun x => Iff.rfl) (fun x => Iff.rfl) (fun x => Iff.rfl) (fun x => Iff.rfl))

/-- **Khovanov homology under a cancellation of enhanced states.**  In the situation of
`bracketHomologyEquivOfMatching`, let `D` and `D'` carry orientations such that `D'` has `a` more
negative crossings and `2 * a - b` more positive crossings than `D`.  Then the Khovanov
homologies of `D'` and `D` are linearly equivalent in every bidegree. -/
noncomputable def homologyEquivOfMatching (R : Type u) [CommRing R] (hD' : D'.IsPlanar)
    {K : Type*} [Fintype K] [DecidableEq K]
    (e : K ⊕ K ⊕ EnhancedState D ≃ EnhancedState D') (ε : K → ℤˣ)
    (hε : ∀ k k', incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then ((ε k : ℤˣ) : ℤ) else 0)
    (u : EnhancedState D → ℤˣ)
    (hB : ∀ x y, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) -
        ∑ k, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) *
          (((ε k)⁻¹ : ℤˣ) : ℤ) * incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) =
      (u x : ℤ) * (u y : ℤ) * incidence D x y)
    (a b : ℤ)
    (hdeg : ∀ x : EnhancedState D, (e (Sum.inr (Sum.inr x))).height = x.height + a ∧
      (e (Sum.inr (Sum.inr x))).qDegree = x.qDegree + b)
    (o : D.Orientation) (o' : D'.Orientation)
    (hneg : ((Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card : ℤ) =
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card + a)
    (hpos : ((Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = 1).card : ℤ) =
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card + 2 * a - b)
    (i j : ℤ) : homology R D' o' i j ≃ₗ[R] homology R D o i j :=
  bracketHomologyEquivOfMatching R hD' e ε hε u hB a b hdeg (by rw [hneg]; ring)
    (by rw [hneg, hpos]; ring)

/-- The functions on a type that vanish outside a given set of indices form a submodule. -/
theorem exists_submodule_forall_ne_zero (R : Type u) [CommRing R] {W : Type*} (P : W → Prop) :
    ∃ Q : Submodule R (W → R), ∀ y, y ∈ Q ↔ ∀ w, y w ≠ 0 → P w := by
  classical
  refine ⟨Submodule.pi {w | ¬ P w} fun _ => ⊥, fun y => ?_⟩
  simp only [Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]
  exact forall_congr' fun w => not_imp_comm

/-- **Khovanov homology of the bracket as the homology of a cancelled complex.**  Let the
enhanced states of the planar code `D` be divided by `e` into two families indexed by the same
type `K`, such that the matrix of the Khovanov differential from the first to the second is
diagonal with entries `1` or `-1`, and a third family indexed by `W`.  Then the homology of the
bracket of `D` in height `i` and degree `j` is the homology, in the same bidegree, of the
functions on `W` with the matrix `C` obtained by cancelling the pairs. -/
theorem nonempty_bracketHomologyEquiv_cancelled (R : Type u) [CommRing R] (hD : D.IsPlanar)
    {K W : Type*} [Fintype K] [DecidableEq K] [Fintype W]
    (e : K ⊕ K ⊕ W ≃ EnhancedState D) (ε : K → ℤˣ)
    (hε : ∀ k k', incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then ((ε k : ℤˣ) : ℤ) else 0)
    (C : W → W → ℤ)
    (hC : ∀ w w', C w w' = incidence D (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, incidence D (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) *
        (((ε k)⁻¹ : ℤˣ) : ℤ) * incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (i j : ℤ) (Q' Q : Submodule R (W → R))
    (hQ' : ∀ y, y ∈ Q' ↔ ∀ w, y w ≠ 0 →
      (e (Sum.inr (Sum.inr w))).height = i - 1 ∧ (e (Sum.inr (Sum.inr w))).qDegree = j)
    (hQ : ∀ y, y ∈ Q ↔ ∀ w, y w ≠ 0 →
      (e (Sum.inr (Sum.inr w))).height = i ∧ (e (Sum.inr (Sum.inr w))).qDegree = j) :
    Nonempty (bracketHomology R D i j ≃ₗ[R]
      (↥(LinearMap.ker (Matrix.vecMulLinear (Matrix.of fun x y => ((C x y : ℤ) : R))) ⊓ Q) ⧸
        (Submodule.map (Matrix.vecMulLinear (Matrix.of fun x y => ((C x y : ℤ) : R))) Q').comap
          (LinearMap.ker (Matrix.vecMulLinear (Matrix.of fun x y => ((C x y : ℤ) : R))) ⊓
            Q).subtype)) :=
  ⟨Cancellation.matchingPieceHomologyEquiv
    (Matrix.of fun x y => ((incidence D x y : ℤ) : R))
    (by
      ext x z
      rw [Matrix.mul_apply, Matrix.zero_apply]
      simp only [Matrix.of_apply]
      have h1 := congrArg (Int.cast : ℤ → R) (incidence_comp_self hD x z)
      rw [Int.cast_sum, Int.cast_zero] at h1
      simpa only [Int.cast_mul] using h1)
    e (fun k => Units.map (Int.castRingHom R).toMonoidHom (ε k))
    (fun k k' => by
      rw [Matrix.of_apply, hε]
      by_cases h : k = k'
      · rw [if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h, Int.cast_zero])
    (Matrix.of fun x y => ((C x y : ℤ) : R))
    (fun w w' => by
      rw [Matrix.of_apply, hC w w', Int.cast_sub, Int.cast_sum]
      simp only [Matrix.of_apply, Int.cast_mul]
      rfl)
    (fun x : EnhancedState D => (x.height, x.qDegree)) (fun p => (p.1 + 1, p.2))
    (fun p q h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (by simpa using h1) h2)
    (fun x y h => by
      have h1 : incidence D x y ≠ 0 := fun h0 => h (by rw [Matrix.of_apply, h0, Int.cast_zero])
      obtain ⟨h2, h3⟩ := incidence_ne_zero hD h1
      exact Prod.ext h2 h3)
    (fun k => by
      have h1 : incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) ≠ 0 := by
        rw [hε, if_pos rfl]
        exact (ε k).ne_zero
      obtain ⟨h2, h3⟩ := incidence_ne_zero hD h1
      exact Prod.ext h2 h3)
    (i - 1, j) (i, j) (Prod.ext (sub_add_cancel _ _) rfl)
    (bracketPiece R D (i - 1) j) (bracketPiece R D i j) Q' Q
    (fun x => Iff.rfl.trans (forall_congr' fun g => by rw [Prod.ext_iff]))
    (fun x => Iff.rfl.trans (forall_congr' fun g => by rw [Prod.ext_iff]))
    (fun y => (hQ' y).trans (forall_congr' fun w => by rw [Prod.ext_iff]))
    (fun y => (hQ y).trans (forall_congr' fun w => by rw [Prod.ext_iff]))⟩

/-- **Khovanov homology of the bracket under two cancellations with the same remainder.**  Let
the enhanced states of each of the planar codes `D` and `D'` be divided into two families that
cancel against each other, the matrix of the Khovanov differential between them being diagonal
with entries `1` or `-1`, and a third family indexed by the same type `W` for both codes.
Suppose that the matrices obtained on the third families by cancelling the pairs agree up to
signs `u` of the indices, and that corresponding enhanced states of the third families have the
same height and the same degree.  Then the homologies of the brackets of `D'` and `D` are
linearly equivalent in every bidegree. -/
theorem nonempty_bracketHomologyEquiv_of_matchings (R : Type u) [CommRing R] (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) {K K' W : Type*} [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K'] [Fintype W]
    (e : K ⊕ K ⊕ W ≃ EnhancedState D) (e' : K' ⊕ K' ⊕ W ≃ EnhancedState D')
    (ε : K → ℤˣ)
    (hε : ∀ k k', incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then ((ε k : ℤˣ) : ℤ) else 0)
    (ε' : K' → ℤˣ)
    (hε' : ∀ k k', incidence D' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inl k'))) =
      if k = k' then ((ε' k : ℤˣ) : ℤ) else 0)
    (u : W → ℤˣ)
    (hB : ∀ w w', incidence D' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
        ∑ k, incidence D' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) *
          (((ε' k)⁻¹ : ℤˣ) : ℤ) * incidence D' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w'))) =
      (u w : ℤ) * (u w' : ℤ) *
        (incidence D (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
          ∑ k, incidence D (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) *
            (((ε k)⁻¹ : ℤˣ) : ℤ) * incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))))
    (hdeg : ∀ w, (e' (Sum.inr (Sum.inr w))).height = (e (Sum.inr (Sum.inr w))).height ∧
      (e' (Sum.inr (Sum.inr w))).qDegree = (e (Sum.inr (Sum.inr w))).qDegree)
    (i j : ℤ) : Nonempty (bracketHomology R D' i j ≃ₗ[R] bracketHomology R D i j) := by
  obtain ⟨B, hBdef⟩ : ∃ B : W → W → ℤ, ∀ w w', B w w' =
      incidence D (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
        ∑ k, incidence D (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) *
          (((ε k)⁻¹ : ℤˣ) : ℤ) * incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B', hB'def⟩ : ∃ B' : W → W → ℤ, ∀ w w', B' w w' =
      incidence D' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
        ∑ k, incidence D' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) *
          (((ε' k)⁻¹ : ℤˣ) : ℤ) * incidence D' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w'))) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q', hQ'⟩ := exists_submodule_forall_ne_zero R fun w : W =>
    (e (Sum.inr (Sum.inr w))).height = i - 1 ∧ (e (Sum.inr (Sum.inr w))).qDegree = j
  obtain ⟨Q, hQ⟩ := exists_submodule_forall_ne_zero R fun w : W =>
    (e (Sum.inr (Sum.inr w))).height = i ∧ (e (Sum.inr (Sum.inr w))).qDegree = j
  obtain ⟨E₁⟩ := nonempty_bracketHomologyEquiv_cancelled R hD e ε hε B hBdef i j Q' Q hQ' hQ
  obtain ⟨E₂⟩ := nonempty_bracketHomologyEquiv_cancelled R hD' e' ε' hε' B' hB'def i j Q' Q
    (fun y => (hQ' y).trans (forall_congr' fun w => by rw [(hdeg w).1, (hdeg w).2]))
    (fun y => (hQ y).trans (forall_congr' fun w => by rw [(hdeg w).1, (hdeg w).2]))
  exact ⟨E₂.trans ((Cancellation.signPieceHomologyEquiv B' B
    (Matrix.vecMulLinear (Matrix.of fun x y => ((B' x y : ℤ) : R)))
    (Matrix.vecMulLinear (Matrix.of fun x y => ((B x y : ℤ) : R)))
    (fun f y => rfl) (fun f y => rfl) (Equiv.refl W) (fun w => (u w : ℤ))
    (fun w => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one])
    (fun w w' => by rw [hB'def, hBdef]; exact hB w w')
    (fun w => (e (Sum.inr (Sum.inr w))).height = i - 1 ∧ (e (Sum.inr (Sum.inr w))).qDegree = j)
    (fun w => (e (Sum.inr (Sum.inr w))).height = i ∧ (e (Sum.inr (Sum.inr w))).qDegree = j)
    Q' Q Q' Q hQ' hQ hQ' hQ).trans E₁.symm)⟩

end KhovanovB
