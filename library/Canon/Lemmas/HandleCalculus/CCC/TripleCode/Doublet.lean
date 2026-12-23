/-
Doublet pairings: products, antipodes and the identity of a bigon.
-/
import Canon.Hopf.Integral
import Canon.Hopf.Triplet
import Canon.Lemmas.Hopf.Antipode
import Canon.Trisection.Code
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Doublet pairings

For a doublet pairing `P` on `A × B` the forms `P x` multiply as the elements `x` do and the
forms `P (·, b)` in the opposite order.  For an involutory second algebra the pairing exchanges
the two antipodes, and two crossings of opposite signs that follow one another on both of their
curves cancel.

## Main results

* `HandleCalculus.apply_antipode_eq`: `P (S x) y = P x (S y)`.
* `HandleCalculus.sum_bigon`: two crossings of opposite signs cancel.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

noncomputable section

namespace HandleCalculus

open Trisection.Code (signMap)

variable {k A B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]

/-- The opposite sign composes with the antipode. -/
theorem signMap_neg (hA : Hopf.IsInvolutory k A) (σ : ℤˣ) (x : A) :
    signMap k (-σ) x = signMap k σ (antipode k x) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMap, hA x]

/-- The opposite sign is followed by the antipode. -/
theorem antipode_signMap (hA : Hopf.IsInvolutory k A) (σ : ℤˣ) (x : A) :
    antipode k (signMap k σ x) = signMap k (-σ) x := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMap, hA x]

/-- In an involutory Hopf algebra the second leg times the antipode of the first is the
counit. -/
theorem sum_right_mul_antipode_left (hA : Hopf.IsInvolutory k A) {ι : Type*} {x : A}
    (s : Finset ι) (l r : ι → A) (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul x) :
    ∑ i ∈ s, r i * antipode k (l i) = counit (R := k) x • 1 := by
  have h := congrArg (antipode k) (HopfAlgebra.sum_mul_antipode_eq_smul (R := k) ⟨s, l, r, hs⟩)
  simpa [map_sum, antipode_mul_antidistrib, hA _, antipode_one] using h

/-- In an involutory Hopf algebra the antipode of the second leg times the first is the
counit. -/
theorem sum_antipode_right_mul_left (hA : Hopf.IsInvolutory k A) {ι : Type*} {x : A}
    (s : Finset ι) (l r : ι → A) (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul x) :
    ∑ i ∈ s, antipode k (r i) * l i = counit (R := k) x • 1 := by
  have h := congrArg (antipode k) (HopfAlgebra.sum_antipode_mul_eq_smul (R := k) ⟨s, l, r, hs⟩)
  simpa [map_sum, antipode_mul_antidistrib, hA _, antipode_one] using h

variable {P : A →ₗ[k] B →ₗ[k] k}

/-- The forms `P x` multiply as the elements do. -/
theorem toConv_apply_mul (h : Hopf.IsDoubletPairing P) (x y : A) :
    toConv (P (x * y)) = toConv (P x) * toConv (P y) :=
  WithConv.ext (LinearMap.ext fun b => (h.mul_left x y b).trans (LinearMap.convMul_apply _ _ b).symm)

/-- The unit gives the counit. -/
theorem toConv_apply_one (h : Hopf.IsDoubletPairing P) : toConv (P 1) = 1 :=
  WithConv.ext (LinearMap.ext fun b => (h.one_left b).trans (by simp [LinearMap.convOne_def]))

/-- The forms `P (·, b)` multiply in the opposite order. -/
theorem toConv_flip_mul (h : Hopf.IsDoubletPairing P) (b c : B) :
    toConv (P.flip (b * c)) = toConv (P.flip c) * toConv (P.flip b) :=
  WithConv.ext (LinearMap.ext fun x => (h.mul_right x b c).trans (LinearMap.convMul_apply _ _ x).symm)

/-- A doublet with an involutory second algebra exchanges the antipodes. -/
theorem apply_antipode_eq (h : Hopf.IsDoubletPairing P) (hB : Hopf.IsInvolutory k B) (x : A)
    (y : B) : P (antipode k x) y = P x (antipode k y) := by
  let F : (A →ₗ[k] B →ₗ[k] k) → WithConv (A →ₗ[k] WithConv (B →ₗ[k] k)) :=
    fun f => toConv ((WithConv.linearEquiv k (B →ₗ[k] k)).symm.toLinearMap ∘ₗ f)
  have hval : ∀ f g a b, (F f * F g) a b = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      f ((ℛ k a).left i) ((ℛ k b).left j) * g ((ℛ k a).right i) ((ℛ k b).right j) := by
    intro f g a b
    rw [(ℛ k a).convMul_apply, WithConv.ofConv_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (ℛ k b).convMul_apply _ _
  have h₁ : F (P ∘ₗ antipode k) * F P = 1 := by
    refine WithConv.ext (LinearMap.ext fun a => WithConv.ext (LinearMap.ext fun b => ?_))
    rw [hval]
    have e : ∀ i, ∑ j ∈ (ℛ k b).index, P (antipode k ((ℛ k a).left i)) ((ℛ k b).left j) *
        P ((ℛ k a).right i) ((ℛ k b).right j) =
          P (antipode k ((ℛ k a).left i) * (ℛ k a).right i) b := fun i => by
      rw [h.mul_left, ← (ℛ k b).eq]
      simp
    simp only [LinearMap.comp_apply, e]
    rw [← LinearMap.sum_apply, ← map_sum, sum_antipode_mul_eq_smul, map_smul]
    simp [LinearMap.convOne_def, h.one_left, Algebra.algebraMap_eq_smul_one]
  have h₂ : F P * F (P.compl₂ (antipode k)) = 1 := by
    refine WithConv.ext (LinearMap.ext fun a => WithConv.ext (LinearMap.ext fun b => ?_))
    rw [hval, Finset.sum_comm]
    have e : ∀ j, ∑ i ∈ (ℛ k a).index, P ((ℛ k a).left i) ((ℛ k b).left j) *
        P ((ℛ k a).right i) (antipode k ((ℛ k b).right j)) =
          P a (antipode k ((ℛ k b).right j) * (ℛ k b).left j) := fun j => by
      rw [h.mul_right, ← (ℛ k a).eq]
      simp
    simp only [LinearMap.compl₂_apply, e]
    rw [← map_sum, sum_antipode_right_mul_left hB _ _ _ (ℛ k b).eq, map_smul]
    simp [LinearMap.convOne_def, h.one_right, Algebra.algebraMap_eq_smul_one, mul_comm]
  exact congrArg (fun G : WithConv (A →ₗ[k] WithConv (B →ₗ[k] k)) => (G x).ofConv y)
    (left_inv_eq_right_inv h₁ h₂)

variable [FiniteDimensional k A]

/-- Two coordinate forms at an element split it into its two legs. -/
theorem sum_coord_mul_coord {M : Type*} [AddCommGroup M] [Module k M] (L : A →ₗ[k] A →ₗ[k] M)
    {ι : Type*} {z : A} (s : Finset ι) (l r : ι → A) (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul z) :
    ∑ a, ∑ a', (toConv ((Module.finBasis k A).coord a) *
        toConv ((Module.finBasis k A).coord a')) z •
          L (Module.finBasis k A a) (Module.finBasis k A a') = ∑ i ∈ s, L (l i) (r i) := by
  set b := Module.finBasis k A
  have e : ∀ a a', (toConv (b.coord a) * toConv (b.coord a')) z =
      ∑ i ∈ s, b.coord a (l i) * b.coord a' (r i) := fun a a' => by
    simp [LinearMap.convMul_apply, ← hs]
  simp only [e, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← b.sum_repr (l i), ← b.sum_repr (r i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    Module.Basis.coord_apply, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Two crossings of opposite signs that follow one another on both curves cancel, in either
order on the second curve. -/
theorem sum_bigon (h : Hopf.IsDoubletPairing P) (hA : Hopf.IsInvolutory k A)
    (Φ : WithConv (A →ₗ[k] k) →ₗ[k] k) (Ψ : WithConv (B →ₗ[k] k) →ₗ[k] k) (σ : ℤˣ)
    (swap : Bool) :
    ∑ a, ∑ a', Φ (toConv ((Module.finBasis k A).coord a) *
        toConv ((Module.finBasis k A).coord a')) *
      Ψ (bif swap then
          toConv (P (signMap k (-σ) (Module.finBasis k A a'))) *
            toConv (P (signMap k σ (Module.finBasis k A a)))
        else
          toConv (P (signMap k σ (Module.finBasis k A a))) *
            toConv (P (signMap k (-σ) (Module.finBasis k A a')))) = Φ 1 * Ψ 1 := by
  obtain ⟨z, hz⟩ : ∃ z : A, ∀ u, Φ u = u z :=
    ⟨(Module.evalEquiv k A).symm (Φ ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).symm.toLinearMap),
      fun u => (Module.apply_evalEquiv_symm_apply k A u.ofConv
      (Φ ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).symm.toLinearMap)).symm⟩
  let ψ : A →ₗ[k] k := Ψ ∘ₗ (WithConv.linearEquiv k (B →ₗ[k] k)).symm.toLinearMap ∘ₗ P
  have hψ : ∀ x y : A, Ψ (toConv (P x) * toConv (P y)) = ψ (x * y) := fun x y => by
    rw [← toConv_apply_mul h]; rfl
  let L : A →ₗ[k] A →ₗ[k] k := bif swap
    then (((LinearMap.mul k A).compr₂ ψ).compl₁₂ (signMap k (-σ)) (signMap k σ)).flip
    else ((LinearMap.mul k A).compr₂ ψ).compl₁₂ (signMap k σ) (signMap k (-σ))
  have hL : ∀ x y, Ψ (bif swap then
      toConv (P (signMap k (-σ) y)) * toConv (P (signMap k σ x))
      else toConv (P (signMap k σ x)) * toConv (P (signMap k (-σ) y))) = L x y := by
    intro x y
    cases swap <;> simp [L, hψ]
  simp only [hL, hz]
  refine (sum_coord_mul_coord L _ _ _ (ℛ k z).eq).trans ?_
  have hz1 : (1 : WithConv (A →ₗ[k] k)) z = counit (R := k) z := by
    simp [LinearMap.convOne_def]
  have h1 : Ψ 1 = ψ 1 := (congrArg Ψ (toConv_apply_one h)).symm
  rw [hz1, h1, ← smul_eq_mul, ← map_smul]
  cases swap <;> rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [L, cond_true, cond_false, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
      LinearMap.compr₂_apply, LinearMap.mul_apply_apply, neg_neg,
      signMap, if_true, show (-1 : ℤˣ) ≠ 1 by decide, if_false, LinearMap.id_apply, ← map_sum]
  · rw [sum_mul_antipode_eq_smul]
  · rw [sum_antipode_mul_eq_smul]
  · rw [sum_antipode_right_mul_left hA _ _ _ (ℛ k z).eq]
  · rw [sum_right_mul_antipode_left hA _ _ _ (ℛ k z).eq]

end HandleCalculus

end
