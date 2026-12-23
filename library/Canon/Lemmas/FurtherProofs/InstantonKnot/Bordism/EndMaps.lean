/-
Maps on the chains of the ends of a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Homotopic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TensorPairing

/-!
# Maps on the chains of the ends

A map of the chains of one end may be composed with the map of a bordism.  If it has even degree and
commutes with the differential, then homotopies go to homotopies.

## Main definition

* `FurtherProofs.InstantonKnot.Entries.endMap e T`: products with the matrix `T` at the end `e`.

## Main results

* `FurtherProofs.InstantonKnot.TensorPairing.signedSum_factorMap`: a map of even degree on one
  factor commutes with the differential of a tensor product.
* `FurtherProofs.InstantonKnot.Entries.endMap_boundary`: boundaries go to boundaries.
-/

open Function Finset Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace TensorPairing

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]

/-- Maps on one factor are linear. -/
theorem factorMap_add (k : ι) (T : Matrix (S k) (S k) ℂ) (f g : (∀ i, S i) → ℂ) (x : ∀ i, S i) :
    factorMap k T (fun x => f x + g x) x = factorMap k T f x + factorMap k T g x := by
  simp only [factorMap, mul_add, sum_add_distrib]

/-- Maps on one factor are linear. -/
theorem factorMap_mul (k : ι) (T : Matrix (S k) (S k) ℂ) (a : ℂ) (f : (∀ i, S i) → ℂ)
    (x : ∀ i, S i) : factorMap k T (fun x => a * f x) x = a * factorMap k T f x := by
  simp only [factorMap, mul_left_comm _ a, mul_sum]

variable [Fintype ι] {D : ∀ i, Matrix (S i) (S i) ℂ} {r : ι → ℕ} {d : ∀ i, S i → ZMod 2}
  {x : ∀ i, S i}

/-- The differential of a tensor product is linear. -/
theorem signedSum_sum_mul {κ : Type*} (s : Finset κ) (a : κ → ℂ) (g : κ → (∀ i, S i) → ℂ) :
    signedSum D (fun y => ∑ k ∈ s, a k * g k y) x r d = ∑ k ∈ s, a k * signedSum D (g k) x r d := by
  simp only [signedSum, mul_sum]
  refine (sum_congr rfl fun i _ => sum_comm).trans (sum_comm.trans ?_)
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

/-- **A map of even degree on one factor**, which commutes with the differential of this factor,
commutes with the differential of the tensor product. -/
theorem signedSum_factorMap {k : ι} {T : Matrix (S k) (S k) ℂ}
    (hT : ∀ s t, T s t ≠ 0 → d k t = d k s) (h : Commute (D k) T) (g : (∀ i, S i) → ℂ) :
    signedSum D (factorMap k T g) x r d = factorMap k T (fun y => signedSum D g y r d) x := by
  have h1 : factorMap k T (fun y => signedSum D g y r d) x =
      ∑ i, factorMap k T (fun y => laterSign r d i y * factorMap i (D i) g y) x := by
    simp only [signedSum_eq, factorMap, mul_sum]
    exact sum_comm
  rw [h1, signedSum_eq]
  refine sum_congr rfl fun i _ => ?_
  have h2 (s) (hs : T (x k) s ≠ 0) : laterSign r d i (update x k s) = laterSign r d i x := by
    refine congrArg degreeSign (sum_congr rfl fun j _ => ?_)
    obtain rfl | hj := eq_or_ne j k
    · rw [update_self, hT _ _ hs]
    · rw [update_of_ne hj]
  have h3 : factorMap k T (fun y => laterSign r d i y * factorMap i (D i) g y) x =
      laterSign r d i x * factorMap k T (factorMap i (D i) g) x := by
    simp only [factorMap, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases hs : T (x k) s = 0
    · simp [hs]
    · rw [h2 s hs, mul_left_comm]
  rw [h3]
  refine congrArg _ ?_
  obtain rfl | hi := eq_or_ne i k
  · rw [factorMap_factorMap, factorMap_factorMap, h.eq]
  · simp only [factorMap, mul_sum, update_of_ne hi, update_of_ne hi.symm, update_comm hi]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

end TensorPairing

namespace Entries

open TensorPairing

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} [DecidableEq ι] [DecidableEq κ]

/-- The product of the matrix of a bordism with the matrix `T` on the chains of the end `e`. -/
def endMap : ∀ e : ι ⊕ κ, Matrix (Sum.elim N N' e).Generator (Sum.elim N N' e).Generator ℂ →
    Entries N N' →ₗ[ℂ] Entries N N'
  | .inl i, T =>
    { toFun := fun c x y => factorMap i T (fun x => c x y) x
      map_add' := fun _ _ => funext₂ fun x _ => factorMap_add i T _ _ x
      map_smul' := fun a _ => funext₂ fun x _ => factorMap_mul i T a _ x }
  | .inr k, T =>
    { toFun := fun c x y => factorMap k Tᵀ (c x) y
      map_add' := fun _ _ => funext₂ fun _ y => factorMap_add k Tᵀ _ _ y
      map_smul' := fun a _ => funext₂ fun _ y => factorMap_mul k Tᵀ a _ y }

/-- **Boundaries go to boundaries** under maps of even degree which commute with the differential of
an end. -/
theorem endMap_boundary [Fintype ι] [Fintype κ] (r : ι → ℕ) (r' : κ → ℕ) (c : Entries N N') :
    ∀ (e : ι ⊕ κ) {T : Matrix (Sum.elim N N' e).Generator (Sum.elim N N' e).Generator ℂ},
      Commute (Sum.elim N N' e).differential T →
      (∀ s t, T s t ≠ 0 → (Sum.elim N N' e).parity t = (Sum.elim N N' e).parity s) →
      endMap e T (boundary r r' c) = boundary r r' (endMap e T c)
  | .inl i, T, hT, hd => by
    refine ((endMap (.inl i) T).map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact funext₂ fun x y => (signedSum_factorMap (S := fun i => (N i).Generator)
        (D := fun i => (N i).differential) (d := fun i => (N i).parity) (k := i) hd hT
          fun x => c x y).symm
    · exact funext₂ fun _ _ => (signedSum_sum_mul univ _ _).symm
  | .inr k, T, hT, hd => by
    refine ((endMap (.inr k) T).map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact funext₂ fun _ _ => (signedSum_sum_mul univ _ _).symm
    · exact funext₂ fun x _ => (signedSum_factorMap (S := fun k => (N' k).Generator)
        (D := fun k => (N' k).differentialᵀ) (d := fun k => (N' k).parity) (k := k)
        (fun s t h => (hd t s h).symm) ((transpose_mul _ _).symm.trans
          ((congrArg _ hT.symm).trans (transpose_mul _ _))) (c x)).symm

end Entries

end FurtherProofs.InstantonKnot
