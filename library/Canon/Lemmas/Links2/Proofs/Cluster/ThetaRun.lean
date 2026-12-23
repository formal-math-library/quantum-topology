import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Run
import Canon.Lemmas.Links2.Proofs.Cluster.ThetaMutation
import Canon.Published2.Cluster.TropicalRun

/-!
# The labels of theta functions along a sequence of mutations

The proof on Donaldson–Thomas transformations changes the labels of the theta functions step by step
along a sequence of mutations, each time in the coordinates of the new seed. In the lattice of the
labels, which does not depend on the seed, this is the official piecewise linear transformation of
the sequence.

## Main results

* `Published2.Links.ThetaMutation.thetaRun_eq`: the change of the labels.
* `Published2.Links.ThetaMutation.lastCoord_bijective`: the coordinates in the last seed.
-/

open Cluster GarsideBaxter.DonaldsonThomas Published2.QuantumCluster Published2.TropicalMutation

namespace Published2.Links.ThetaMutation

/-- The transformation of a sequence of mutations commutes with a homomorphism of lattices. -/
theorem along_map {I M N : Type*} [DecidableEq I] [AddCommGroup M] [AddCommGroup N] (φ : M →+ N)
    (ks : List I) (v : I → M) (u : I → N →+ ℤ) (x : M) :
    along ks (φ ∘ v) u (φ x) = φ (along ks v (fun i => (u i).comp φ) x) := by
  induction ks generalizing v u x with
  | nil => rfl
  | cons k ks ih =>
    have hv (ε : Matrix I I ℤ) : mutatedBasis ε k (φ ∘ v) = φ ∘ mutatedBasis ε k v := by
      funext i
      by_cases hi : i = k <;> simp [mutatedBasis, hi]
    have hu (ε : Matrix I I ℤ) : (fun i => (mutatedBasis ε k u i).comp φ) =
        mutatedBasis ε k fun i => (u i).comp φ := by
      funext i
      by_cases hi : i = k <;> ext y <;> simp [mutatedBasis, hi]
    have hb : basic ((φ ∘ v) k) (u k) (φ x) = φ (basic (v k) ((u k).comp φ) x) := by
      simp [basic]
    rw [along, along, hv, hb, ih, hu]
    rfl

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The coordinates of a label in the last seed of a sequence of mutations, from those in the first
seed, which has the exchange matrix `η` and principal coefficients. -/
def lastCoord : Matrix J J ℤ → List J → (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ)
  | _, [] => AddMonoidHom.id _
  | η, k :: ks => (lastCoord (matrixMutation id η k) ks).comp (mutatedCoord η k)

/-- The coordinates in the last seed determine the label, and all vectors occur. -/
theorem lastCoord_bijective {ex : Finset J} (ks : List ex) {η : Matrix J J ℤ}
    (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) :
    Function.Bijective (lastCoord η (ks.map Subtype.val)) := by
  induction ks generalizing η with
  | nil => exact Function.bijective_id
  | cons k ks ih =>
    exact (ih (matrixMutation_skew_of_mem hη k)).comp
      (Function.Involutive.bijective (mutatedCoord_mutatedCoord (apply_self_eq_zero_of_mem hη k)))

/-- **Labels of theta functions along a sequence of mutations.** The label of a theta function after
mutations at exchangeable indices is its image under the official transformation of the sequence, in
the coordinates of the last seed. -/
theorem thetaRun_eq {ex : Finset J} (ks : List ex) {η : Matrix J J ℤ}
    (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (g : J ⊕ J → ℤ) :
    thetaRun η (ks.map Subtype.val) g = lastCoord η (ks.map Subtype.val)
      (along (ks.map Subtype.val) (fun i => Sum.elim (η i) (Pi.single i 1))
        (fun i => Pi.evalAddMonoidHom _ (Sum.inl i)) g) := by
  induction ks generalizing η g with
  | nil => rfl
  | cons k ks ih =>
    have h0 := apply_self_eq_zero_of_mem hη k
    rw [List.map_cons, thetaRun, ih (matrixMutation_skew_of_mem hη k), thetaMutation_eq h0, along,
      lastCoord, AddMonoidHom.comp_apply]
    have hv : (fun i => Sum.elim (matrixMutation id η k i) (Pi.single i 1) : J → J ⊕ J → ℤ) =
        mutatedCoord η k ∘ mutatedBasis (Matrix.of fun i j => η i j) k
          fun i => Sum.elim (η i) (Pi.single i 1) := by
      funext i a
      obtain ⟨k, hk⟩ := k
      replace h0 : η k k = 0 := h0
      rcases a with a | a <;> by_cases hi : i = k <;> by_cases ha : a = k
      · subst hi ha
        simp [mutatedBasis, mutatedCoord, matrixMutation_of_eq, h0]
      · subst hi
        simp [mutatedBasis, mutatedCoord, matrixMutation_of_eq, ha, h0]
      · subst ha
        simp [mutatedBasis, mutatedCoord, matrixMutation_of_eq, hi, h0]
      · simp [mutatedBasis, mutatedCoord, matrixMutation_of_ne, ha, hi, h0, mul_comm]
      · subst hi ha
        simp [mutatedBasis, mutatedCoord, Pi.single_apply, h0]
      · subst hi
        simp [mutatedBasis, mutatedCoord, ha]
      · subst ha
        simp [mutatedBasis, mutatedCoord, hi, Pi.single_apply, mul_add, Finset.sum_add_distrib, h0]
      · simp [mutatedBasis, mutatedCoord, ha, hi]
    have hu : (fun i => (Pi.evalAddMonoidHom (fun _ => ℤ) (Sum.inl i)).comp (mutatedCoord η k)) =
        mutatedBasis (Matrix.of fun i j => -η j i) (k : J)
          fun i => Pi.evalAddMonoidHom (fun _ => ℤ) (Sum.inl i) := by
      funext i
      by_cases hi : i = k <;> ext x <;> simp [mutatedBasis, mutatedCoord, hi]
    rw [hv, along_map, hu]
    rfl

end Published2.Links.ThetaMutation
