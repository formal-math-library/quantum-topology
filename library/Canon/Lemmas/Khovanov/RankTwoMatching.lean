/-
Cancelling a matching in a graded cube of circles gives a homotopy equivalence.
-/
import Canon.Lemmas.Homology.GradedMatrixHomotopy
import Canon.Lemmas.Khovanov.CubeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Homotopy equivalences of graded cubes from matchings

A matching of the generators of a large cube of circles along unit incidences that leaves the
generators of a small cube, with the incidences of the small cube up to signs of the states,
gives a homotopy equivalence of the based graded complexes.  No hypothesis on the heights and
degrees of matched pairs is needed: a homogeneous incidence matrix with a unit entry determines
them, and over the zero ring all complexes are homotopy equivalent.

## Main results

* `GradedMatrix.IsHomogeneous.eq_of_isUnit`: the height and degree at the end of a unit entry.
* `GradedMatrix.IsHomotopyEquivalent.of_subsingleton`: the zero ring.
* `GradedMatrix.IsHomotopyEquivalent.of_sign_matching`: cancellation of a matching with signs.
* `GradedMatrix.IsHomotopyEquivalent.of_sign_matchings`: two cancellations with signs.
* `KhovanovB.RankTwo.isHomotopyEquivalent_of_matching`: the statement for cubes of circles.
-/

universe u w

namespace GradedMatrix

variable {K : Type u} [CommRing K] {σ : Type w} [SetLike σ K] [AddSubgroupClass σ K]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G]
  [DecidableEq G'] {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ} {M : Matrix G G K} {M' : Matrix G' G' K}

omit [Fintype G] [DecidableEq G] in
/-- In a nontrivial graded ring, a unit entry of degree zero of a homogeneous matrix joins
generators of the same degree, the height rising by the height of the matrix. -/
theorem IsHomogeneous.eq_of_isUnit [Nontrivial K] {k : ℤ} (hM : IsHomogeneous 𝒜 gr gr k M)
    {x y : G} (h : IsUnit (M x y)) (h0 : M x y ∈ 𝒜 0) :
    gr y = ((gr x).1 + k, (gr x).2) := by
  refine Prod.ext ((hM x y).2 h.ne_zero) ?_
  have := DirectSum.degree_eq_of_mem_mem 𝒜 (hM x y).1 h0 h.ne_zero
  show (gr y).2 = (gr x).2
  omega

omit [GradedRing 𝒜] in
/-- Over the zero ring any two based graded complexes are homotopy equivalent. -/
theorem IsHomotopyEquivalent.of_subsingleton [Subsingleton K] :
    IsHomotopyEquivalent 𝒜 gr M gr' M' :=
  ⟨0, 0, 0, 0, isHomogeneous_zero, isHomogeneous_zero, isHomogeneous_zero, isHomogeneous_zero,
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **Cancellation of a matching with signs.**  A family of pairs joined by signs, with no
entries between different pairs, is cancelled, the heights and degrees of the pairs being
forced. -/
theorem IsHomotopyEquivalent.of_sign_matching {κ W : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype W] [DecidableEq W] (hM : IsHomogeneous 𝒜 gr gr 1 M) (hsq : M * M = 0)
    (e : κ ⊕ κ ⊕ W ≃ G) (z : κ → ℤ) (hz : ∀ k, z k * z k = 1)
    (hε : ∀ k k', M (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (z k : K) else 0)
    (B : Matrix W W K)
    (hB : ∀ w w', B w w' = M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (z k : K) *
        M (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) :
    IsHomotopyEquivalent 𝒜 gr M (fun w => gr (e (Sum.inr (Sum.inr w)))) B := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact IsHomotopyEquivalent.of_subsingleton
  refine IsHomotopyEquivalent.of_matching hM hsq e (fun k => Cancellation.signUnit K (z k) (hz k))
    (fun k => (signUnit_mem (z k) (hz k)).2) hε (fun k => ?_) B hB
  refine hM.eq_of_isUnit ?_ ?_
  · rw [hε, if_pos rfl]
    exact (Cancellation.signUnit K (z k) (hz k)).isUnit
  · rw [hε, if_pos rfl]
    exact SetLike.intCast_mem_graded 𝒜 _

/-- **Two cancellations with signs.**  Two based graded complexes with signed matchings whose
third families are indexed by the same type, with equal heights and degrees, and whose reduced
differentials agree up to signs, are homotopy equivalent. -/
theorem IsHomotopyEquivalent.of_sign_matchings {κ κ' W : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] [Fintype W] [DecidableEq W]
    (hM : IsHomogeneous 𝒜 gr gr 1 M) (hsq : M * M = 0)
    (hM' : IsHomogeneous 𝒜 gr' gr' 1 M') (hsq' : M' * M' = 0)
    (e : κ ⊕ κ ⊕ W ≃ G) (e' : κ' ⊕ κ' ⊕ W ≃ G') (ε : κ → ℤ) (ε' : κ' → ℤ) (η : W → ℤ)
    (hε1 : ∀ k, ε k * ε k = 1) (hε1' : ∀ k, ε' k * ε' k = 1) (hη : ∀ w, η w * η w = 1)
    (hε : ∀ k k', M (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : K) else 0)
    (hε' : ∀ k k', M' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε' k : K) else 0)
    (hW : ∀ w, gr' (e' (Sum.inr (Sum.inr w))) = gr (e (Sum.inr (Sum.inr w))))
    (hB : ∀ w w', (η w : K) * (M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
        ∑ k, M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (ε k : K) *
          M (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) =
      (M' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
        ∑ k, M' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * (ε' k : K) *
          M' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))) * (η w' : K)) :
    IsHomotopyEquivalent 𝒜 gr M gr' M' := by
  have h₁ := IsHomotopyEquivalent.of_sign_matching hM hsq e ε hε1 hε
    (Matrix.of fun w w' => M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (ε k : K) *
        M (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) (fun _ _ => rfl)
  have h₂ := IsHomotopyEquivalent.of_sign_matching hM' hsq' e' ε' hε1' hε'
    (Matrix.of fun w w' => M' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
      ∑ k, M' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * (ε' k : K) *
        M' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))) (fun _ _ => rfl)
  refine h₁.trans ((IsHomotopyEquivalent.of_reindex (Equiv.refl W)
    (fun w => Cancellation.signUnit K (η w) (hη w)) (fun w => (signUnit_mem (η w) (hη w)).1)
    (fun w => (signUnit_mem (η w) (hη w)).2) hW fun x y => ?_).symm.trans h₂.symm)
  exact (hB x y).symm

end GradedMatrix

namespace KhovanovB

namespace RankTwo

open CubeDegree

variable {K : Type u} [CommRing K] {σ : Type w} [SetLike σ K] [AddSubgroupClass σ K]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]
variable {n n' : ℕ} {Circ : (Fin n → Bool) → Type*} {Circ' : (Fin n' → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]

/-- **Cancelling a matching of a cube of circles over a graded ring.**  Let the matrix `inc'` of
the large cube be homogeneous and square to zero, let `e` divide its generators into matched
pairs with sign entries and the generators of the small cube, carrying the matrix `inc` up to
signs `η` of the states, with heights shifted by `a` and degrees by `δ`, and let no zig-zag
through a pair join two generators of the small cube.  Then the large complex is homotopy
equivalent to the small one, with all heights and degrees shifted by the same constants. -/
theorem isHomotopyEquivalent_of_matching {κ : Type*} [Fintype κ] [DecidableEq κ]
    (inc : (Σ s : Fin n → Bool, Circ s → Bool) → (Σ s : Fin n → Bool, Circ s → Bool) → K)
    (inc' : (Σ s : Fin n' → Bool, Circ' s → Bool) → (Σ s : Fin n' → Bool, Circ' s → Bool) → K)
    (hhom : GradedMatrix.IsHomogeneous 𝒜 (fun x => (height x, -qDegree x))
      (fun x => (height x, -qDegree x)) 1 (Matrix.of inc'))
    (hsq : Matrix.of inc' * Matrix.of inc' = 0)
    (e : κ ⊕ κ ⊕ (Σ s : Fin n → Bool, Circ s → Bool) ≃ Σ s : Fin n' → Bool, Circ' s → Bool)
    (z : κ → ℤ) (hz : ∀ k, z k * z k = 1)
    (hd : ∀ k, inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) = (z k : K))
    (hod : ∀ k k', k ≠ k' → inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0)
    (η : (Fin n → Bool) → ℤ) (hη : ∀ s, η s * η s = 1)
    (hw : ∀ w w', inc' (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) =
      (η w.1 : K) * inc w w' * (η w'.1 : K))
    (hx : ∀ k w w', inc' (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) *
      inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))) = 0)
    (a δ : ℤ)
    (hW : ∀ w, height (e (Sum.inr (Sum.inr w))) = height w + a ∧
      qDegree (e (Sum.inr (Sum.inr w))) = qDegree w + δ) (c d : ℤ) :
    GradedMatrix.IsHomotopyEquivalent 𝒜
      (fun x => (height x + (c - a), -qDegree x + (d + δ))) (Matrix.of inc')
      (fun x => (height x + c, -qDegree x + d)) (Matrix.of inc) := by
  classical
  refine (GradedMatrix.IsHomotopyEquivalent.of_sign_matching (hhom.shift (c - a, d + δ)) hsq e
    z hz (fun k k' => ?_) (Matrix.of fun w w' => (η w.1 : K) * inc w w' * (η w'.1 : K))
    (fun w w' => ?_)).trans ?_
  · by_cases h : k = k'
    · subst h
      rw [if_pos rfl]
      exact hd k
    · rw [if_neg h]
      exact hod k k' h
  · simp only [Matrix.of_apply, hw]
    rw [Finset.sum_eq_zero, sub_zero]
    intro k _
    rw [mul_right_comm, hx, zero_mul]
  · refine (GradedMatrix.IsHomotopyEquivalent.of_reindex (Equiv.refl _)
      (fun w => Cancellation.signUnit K (η w.1) (hη w.1))
      (fun w => (GradedMatrix.signUnit_mem (η w.1) (hη w.1)).1)
      (fun w => (GradedMatrix.signUnit_mem (η w.1) (hη w.1)).2) (fun w => ?_) fun x y => ?_)
    · obtain ⟨h1, h2⟩ := hW w
      simp only [Equiv.refl_apply, Prod.mk_add_mk, h1, h2]
      exact Prod.ext (by ring) (by ring)
    · have h1 : (η y.1 : K) * (η y.1 : K) = 1 := by rw [← Int.cast_mul, hη, Int.cast_one]
      simp only [Equiv.refl_apply, Matrix.of_apply, Cancellation.signUnit_val]
      linear_combination ((η x.1 : K) * inc x y) * h1

end RankTwo

end KhovanovB
