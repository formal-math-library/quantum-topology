/-
Matchings of cubes of circles and the actions of marked arcs.
-/
import Canon.Lemmas.Homology.GradedMatching
import Canon.Lemmas.Khovanov.Basepoint.Equiv
import Canon.Lemmas.Khovanov.WeightedMoveEquiv

/-!
# Cancelling matchings that respect marked arcs

Cancelling a matching with unit entries gives an equivalence of homologies which intertwines every
operator that commutes with the differential and has the same block on the two matched families.
For the cubes of circles of two codes this gives equivalences of Khovanov homology that
intertwine the actions of all pairs of arcs whose weights the matchings respect.

## Main results

* `Cancellation.homologyEquivOver_matching`: cancellation with commuting operators.
* `KhovanovB.basepointEquiv_of_matchings`, `KhovanovB.basepointEquiv_of_matching`: two codes with
  matchings, one code with a matching.
-/

open LinearMap Matrix HomogeneousPart

namespace Cancellation

variable {R G K W J : Type*} [CommRing R] [Fintype G] [Fintype K] [DecidableEq K] [Fintype W]
  [DecidableEq W]

/-- **Cancellation with operators.**  Operators that commute with the differential and are block
diagonal for the matching, with the same block on both matched families, induce on the reduced
complex their restrictions to the third family: these commute with the reduced differential, and
the homologies are equivalent compatibly with the operators. -/
theorem homologyEquivOver_matching (A : Matrix G G R) (e : K ⊕ K ⊕ W ≃ G) (ε : K → Rˣ)
    (B : Matrix W W R) (hsq : A * A = 0)
    (hmatch : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0)
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (T : J → Matrix G G R) (hcomm : ∀ j, T j * A = A * T j)
    (hdiag : ∀ j k k', T j (e (Sum.inl k)) (e (Sum.inl k')) =
      T j (e (Sum.inr (Sum.inl k))) (e (Sum.inr (Sum.inl k'))))
    (h₁ : ∀ j k t, T j (e (Sum.inl k)) (e (Sum.inr t)) = 0 ∧
      T j (e (Sum.inr t)) (e (Sum.inl k)) = 0)
    (h₂ : ∀ j k x, T j (e (Sum.inr (Sum.inl k))) (e (Sum.inr (Sum.inr x))) = 0 ∧
      T j (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) = 0) :
    HomologyEquivOver A.vecMulLinear (fun _ => ()) (fun j => (T j).vecMulLinear) B.vecMulLinear
        (fun _ => ()) (fun j => ((T j).submatrix (fun x => e (Sum.inr (Sum.inr x)))
          fun x => e (Sum.inr (Sum.inr x))).vecMulLinear) ∧
      ∀ j, RespectsHomology B.vecMulLinear ((T j).submatrix (fun x => e (Sum.inr (Sum.inr x)))
          fun x => e (Sum.inr (Sum.inr x))).vecMulLinear := by
  have hM : IsGradedMatching A e ε B (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) 1 :=
    { ne := by decide
      two_ne := by decide
      sq := hsq
      matched := hmatch
      reduced := hB
      support := fun _ _ _ => Or.inl rfl
      support_red := fun _ _ _ => Or.inl rfl
      deg_pair := fun _ => rfl
      deg_rest := fun _ => rfl }
  have hA : part (fun _ : G => (0 : ℤ)) 0 A = A := by
    ext x y
    simp [part_apply]
  have hB' : part (fun _ : W => (0 : ℤ)) 0 B = B := by
    ext x y
    simp [part_apply]
  have hP : ∀ j, T j * projMatrix A e ε = projMatrix A e ε *
      (T j).submatrix (fun x => e (Sum.inr (Sum.inr x))) fun x => e (Sum.inr (Sum.inr x)) := by
    intro j
    have h := hM.proj_comm_of_blockDiag (T j)
      ((T j).submatrix (fun x => e (Sum.inr (Sum.inr x))) fun x => e (Sum.inr (Sum.inr x)))
      ((T j).submatrix (fun k => e (Sum.inl k)) fun k => e (Sum.inl k))
      (by ext (k | k | x) (k' | k' | x') <;>
        simp [hdiag, (h₁ _ _ _).1, (h₁ _ _ _).2, (h₂ _ _ _).1, (h₂ _ _ _).2])
      (by rw [hA]; exact hcomm j)
    rwa [hA] at h
  have key := hM.homologyEquivOver (J := J) (fun _ => ()) (fun _ => ()) id Function.injective_id
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) T
    (fun j => (T j).submatrix (fun x => e (Sum.inr (Sum.inr x))) fun x => e (Sum.inr (Sum.inr x)))
    fun j z _ => by
      rw [hA, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hP, sub_self]
      exact zero_mem _
  rw [hA, hB'] at key
  refine ⟨key, fun j => ?_⟩
  have hc : B * (T j).submatrix (fun x => e (Sum.inr (Sum.inr x)))
        (fun x => e (Sum.inr (Sum.inr x))) =
      (T j).submatrix (fun x => e (Sum.inr (Sum.inr x)))
        (fun x => e (Sum.inr (Sum.inr x))) * B := by
    have hinj : ∀ N N' : Matrix W W R, projMatrix A e ε * N = projMatrix A e ε * N' → N = N' := by
      intro N N' hN
      ext x y
      simpa [Matrix.mul_apply, projMatrix_inr_inr] using
        congrFun (congrFun hN (e (Sum.inr (Sum.inr x)))) y
    refine hinj _ _ ?_
    rw [← Matrix.mul_assoc, ← hM.mul_projMatrix, Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc,
      ← hcomm, Matrix.mul_assoc, hM.mul_projMatrix, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]
  exact respectsHomology_of_comm 1 (fun x => by
    rw [one_smul]
    show Matrix.vecMul (Matrix.vecMul x _) _ = Matrix.vecMul (Matrix.vecMul x _) _
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hc]) isUnit_one

end Cancellation

namespace KhovanovB

open Diagram Cancellation WeightedCube
open ReidemeisterII (Gen)

variable {R : Type*} [CommRing R] {D D' : PD}

/-- A matrix of Khovanov's differential squares to zero. -/
theorem khovanovMatrix_sq (D : PD) : khovanovMatrix R D * khovanovMatrix R D = 0 :=
  khovanov_sq R (isLeeCube_planar D (fun _ => 0) fun s C => by
    simp [CircleWeight.circleWeight])

/-- The generators left by a matching that respects a marked arc have the restricted operator. -/
theorem homologyEquivOver_cancel_marks {K W J : Type*} [Fintype K] [DecidableEq K] [Fintype W]
    [DecidableEq W] (e : K ⊕ K ⊕ W ≃ Gen D.Circle) (u : K → ℤ) (hu : ∀ k, u k * u k = 1)
    (hmatch : ∀ k k', CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff (e (Sum.inl k))
      (e (Sum.inr (Sum.inl k'))) = if k = k' then u k else 0)
    (a : J → D.Edge) (hR : ∀ j, Respects (markWeight D (a j)) e) (B : Matrix W W ℤ)
    (hB : ∀ x y, B x y = CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) -
      ∑ k, CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) * u k *
        CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
          (e (Sum.inl k)) (e (Sum.inr (Sum.inr y)))) :
    HomologyEquivOver (khovanovMatrix R D).vecMulLinear (fun _ => ())
        (fun j => (markMatrix R D (a j)).vecMulLinear)
        (B.map fun z : ℤ => (z : R)).vecMulLinear (fun _ => ())
        (fun j => ((markMatrix R D (a j)).submatrix (fun x => e (Sum.inr (Sum.inr x)))
          fun x => e (Sum.inr (Sum.inr x))).vecMulLinear) ∧
      ∀ j, RespectsHomology (B.map fun z : ℤ => (z : R)).vecMulLinear
        ((markMatrix R D (a j)).submatrix (fun x => e (Sum.inr (Sum.inr x)))
          fun x => e (Sum.inr (Sum.inr x))).vecMulLinear := by
  let εR : K → Rˣ := fun k => Units.mkOfMulEqOne (u k : R) (u k : R)
    (by exact_mod_cast congrArg (fun z : ℤ => (z : R)) (hu k))
  have hz : ∀ {z : ℤ}, z = 0 → (z : R) = 0 := fun h => by rw [h, Int.cast_zero]
  refine homologyEquivOver_matching (khovanovMatrix R D) e εR _ (khovanovMatrix_sq D)
    (fun k k' => ?_) (fun x y => ?_) (fun j => markMatrix R D (a j))
    (fun j => markMatrix_comm (a j)) (fun j k k' => ?_) (fun j k t => ?_) fun j k x => ?_
  · simp only [khovanovMatrix, Matrix.of_apply, hmatch]
    split_ifs <;> simp [εR]
  · simp only [khovanovMatrix, Matrix.map_apply, Matrix.of_apply, hB, εR]
    push_cast
    rfl
  · exact congrArg (fun z : ℤ => (z : R)) ((hR j).lower_pair k k')
  · cases t with
    | inl k' => exact ⟨hz ((hR j).inl_mid k k'), hz ((hR j).mid_inl k' k)⟩
    | inr x => exact ⟨hz ((hR j).inl_rest k x), hz ((hR j).rest_inl x k)⟩
  · exact ⟨hz ((hR j).mid_rest k x), hz ((hR j).rest_mid x k)⟩

/-- **Two codes with matchings.**  The remaining generators correspond, with the same reduced
matrices up to signs that depend on the state only.  Then the Khovanov homologies are equivalent,
and the equivalence intertwines every pair of related arcs whose weights the two matchings
respect and for which corresponding remaining generators have the same weights. -/
theorem basepointEquiv_of_matchings {K K' W W' : Type*} [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K'] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (rel : D'.Edge → D.Edge → Prop) (e : K ⊕ K ⊕ W ≃ Gen D.Circle)
    (e' : K' ⊕ K' ⊕ W' ≃ Gen D'.Circle) (u : K → ℤ) (u' : K' → ℤ) (hu : ∀ k, u k * u k = 1)
    (hu' : ∀ k, u' k * u' k = 1)
    (hmatch : ∀ k k', CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff (e (Sum.inl k))
      (e (Sum.inr (Sum.inl k'))) = if k = k' then u k else 0)
    (hmatch' : ∀ k k', CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff (e' (Sum.inl k))
      (e' (Sum.inr (Sum.inl k'))) = if k = k' then u' k else 0)
    (hR : ∀ a' a, rel a' a → Respects (markWeight D a) e)
    (hR' : ∀ a' a, rel a' a → Respects (markWeight D' a') e')
    (B : Matrix W W ℤ) (B' : Matrix W' W' ℤ)
    (hB : ∀ x y, B x y = CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) -
      ∑ k, CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) * u k *
        CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
          (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))))
    (hB' : ∀ x y, B' x y = CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (e' (Sum.inr (Sum.inr x))) (e' (Sum.inr (Sum.inr y))) -
      ∑ k, CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (e' (Sum.inr (Sum.inr x))) (e' (Sum.inr (Sum.inl k))) * u' k *
        CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
          (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr y))))
    (β : W ≃ W') (v : W → ℤ) (hv : ∀ x, v x * v x = 1)
    (hvs : ∀ x y, (e (Sum.inr (Sum.inr y))).1 = (e (Sum.inr (Sum.inr x))).1 → v y = v x)
    (hred : ∀ x y, B' (β x) (β y) = v x * v y * B x y)
    (hS : ∀ a' a, rel a' a → SameWeights (markWeight D a) (markWeight D' a')
      (fun x => e (Sum.inr (Sum.inr x))) fun x => e' (Sum.inr (Sum.inr (β x)))) :
    BasepointEquiv R D' D rel := by
  let sR : W → Rˣ := fun x => Units.mkOfMulEqOne (v x : R) (v x : R)
    (by exact_mod_cast congrArg (fun z : ℤ => (z : R)) (hv x))
  obtain ⟨k', -⟩ := homologyEquivOver_cancel_marks (R := R) e' u' hu' hmatch'
    (fun j : {p : D'.Edge × D.Edge // rel p.1 p.2} => j.1.1) (fun j => hR' _ _ j.2) B' hB'
  obtain ⟨k, hresp⟩ := homologyEquivOver_cancel_marks (R := R) e u hu hmatch
    (fun j : {p : D'.Edge × D.Edge // rel p.1 p.2} => j.1.2) (fun j => hR _ _ j.2) B hB
  refine (k'.trans (homologyEquivOver_scale _ _ _ _ β sR (fun x y => ?_) (fun j x y => ?_) _ _
    fun _ => rfl)).trans (k.symm (fun j => respectsHomology_markMatrix j.1.2) hresp)
  · have h2 : (v y : R) * (v y : R) = 1 := by
      exact_mod_cast congrArg (fun z : ℤ => (z : R)) (hv y)
    simp only [Matrix.map_apply, hred, sR, Units.val_mkOfMulEqOne]
    push_cast
    linear_combination (v x : R) * (B x y : R) * h2
  · simp only [Matrix.submatrix_apply, markMatrix, Matrix.of_apply, sR, Units.val_mkOfMulEqOne]
    rw [(hS _ _ j.2).lower]
    by_cases hst : (e (Sum.inr (Sum.inr y))).1 = (e (Sum.inr (Sum.inr x))).1
    · rw [hvs x y hst, mul_comm]
    · rw [lowerEntry_eq_zero_of_state hst, Int.cast_zero, zero_mul, mul_zero]

/-- **One code with a matching** that leaves the generators of a second code, with its incidence
numbers up to signs of the states and without zig-zags. -/
theorem basepointEquiv_of_matching {K : Type*} [Fintype K] [DecidableEq K]
    (rel : D'.Edge → D.Edge → Prop) (e : K ⊕ K ⊕ Gen D.Circle ≃ Gen D'.Circle) (u : K → ℤ)
    (hu : ∀ k, u k * u k = 1)
    (hmatch : ∀ k k', CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff (e (Sum.inl k))
      (e (Sum.inr (Sum.inl k'))) = if k = k' then u k else 0)
    (hR : ∀ a' a, rel a' a → Respects (markWeight D' a') e)
    (η : D.State → ℤ) (hη : ∀ s, η s * η s = 1)
    (hred : ∀ x y, CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) =
        η x.1 * CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y * η y.1)
    (hcross : ∀ x y k, CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) *
        CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
          (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) = 0)
    (hS : ∀ a' a, rel a' a → SameWeights (markWeight D a) (markWeight D' a')
      (fun x : Gen D.Circle => x) fun x => e (Sum.inr (Sum.inr x))) :
    BasepointEquiv R D' D rel := by
  refine basepointEquiv_of_matchings rel (trivialMatching (Gen D.Circle)) e (fun k => k.elim) u
    (fun k => k.elim) hu (fun k => k.elim) hmatch (fun _ _ _ => respects_trivialMatching _) hR
    (Matrix.of fun x y => CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y)
    (Matrix.of fun x y => CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))))
    (fun x y => ?_) (fun x y => ?_) (Equiv.refl _) (fun x => η x.1) (fun x => hη x.1)
    (fun x y h => congrArg η h) (fun x y => ?_) hS
  · rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ?_, sub_zero, Matrix.of_apply]
    rw [mul_right_comm, hcross x y k, zero_mul]
  · rw [Matrix.of_apply, Matrix.of_apply, Equiv.refl_apply, Equiv.refl_apply, hred]
    ring

end KhovanovB
