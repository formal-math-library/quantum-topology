/-
The tensor powers of the two-dimensional spaces of extra basepoints.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tensor powers of the spaces of extra basepoints

`HeegaardFloer.vSpacePower` has the products of basis vectors as a basis.  It is the part of one
bidegree of the tensor product of the two-dimensional spaces.

## Main results

* `HeegaardFloer.nonempty_vSpacePower_equiv_span`
-/

open Module TensorProduct PiTensorProduct

namespace HeegaardFloer

/-- The space `vSpacePower m e s` is the part of bidegree `(e, s)` of the tensor product of `m i`
copies of the two-dimensional space `V i` for every `i`: the span of the products of basis vectors
whose Maslov gradings add up to `e` and whose Alexander multi-gradings add up to `s`, where the two
basis vectors of `V i` have the bidegrees `(0, 0)` and `(-1, -single i 1)`. -/
theorem nonempty_vSpacePower_equiv_span {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (e : ℤ)
    (s : ι → ℚ) :
    Nonempty (vSpacePower m e s ≃ₗ[ZMod 2] Submodule.span (ZMod 2)
      {v : ⨂[ZMod 2] _ : Σ i, Fin (m i), (Fin 2 → ZMod 2) | ∃ f : (Σ i, Fin (m i)) → Fin 2,
        ∑ x, (![0, -1] : Fin 2 → ℤ) (f x) = e ∧
        ∑ x, (![0, -Pi.single x.1 1] : Fin 2 → ι → ℚ) (f x) = s ∧
        (⨂ₜ[ZMod 2] x, Pi.single (f x) 1) = v}) := by
  let b := Basis.piTensorProduct fun _ : Σ i, Fin (m i) => Pi.basisFun (ZMod 2) (Fin 2)
  have hb (f : (Σ i, Fin (m i)) → Fin 2) : b f = ⨂ₜ[ZMod 2] x, Pi.single (f x) 1 := by
    simp [b, Basis.piTensorProduct_apply]
  let g (T : Finset (Σ i, Fin (m i))) (x : Σ i, Fin (m i)) : Fin 2 := if x ∈ T then 1 else 0
  have hg : Function.Injective g := fun T T' h => Finset.ext fun x => by
    have := congrFun h x
    by_cases hx : x ∈ T <;> by_cases hx' : x ∈ T' <;> simp_all [g]
  have hg' (f : (Σ i, Fin (m i)) → Fin 2) : g {x | f x = 1} = f := funext fun x => by
    simp only [g, Finset.mem_filter_univ]
    split_ifs with h <;> omega
  have hdeg (T : Finset (Σ i, Fin (m i))) :
      ∑ x, (![0, -1] : Fin 2 → ℤ) (g T x) = -(T.card : ℤ) := by
    simp [g, apply_ite]
  have halex (T : Finset (Σ i, Fin (m i))) :
      ∑ x : Σ i, Fin (m i), (![0, -Pi.single x.1 1] : Fin 2 → ι → ℚ) (g T x) =
        -∑ x ∈ T, Pi.single x.1 1 := by
    simp [g, apply_ite]
  have hli : LinearIndependent (ZMod 2) fun T : {T : Finset (Σ i, Fin (m i)) //
      -(T.card : ℤ) = e ∧ -(∑ x ∈ T, Pi.single x.1 1) = s} => b (g T) :=
    b.linearIndependent.comp _ (hg.comp Subtype.val_injective)
  have hr : (Set.range fun T : {T : Finset (Σ i, Fin (m i)) //
      -(T.card : ℤ) = e ∧ -(∑ x ∈ T, Pi.single x.1 1) = s} => b (g T)) =
      {v : ⨂[ZMod 2] _ : Σ i, Fin (m i), (Fin 2 → ZMod 2) | ∃ f : (Σ i, Fin (m i)) → Fin 2,
        ∑ x, (![0, -1] : Fin 2 → ℤ) (f x) = e ∧
        ∑ x, (![0, -Pi.single x.1 1] : Fin 2 → ι → ℚ) (f x) = s ∧
        (⨂ₜ[ZMod 2] x, Pi.single (f x) 1) = v} := by
    ext v
    constructor
    · rintro ⟨⟨T, rfl, rfl⟩, rfl⟩
      exact ⟨g T, hdeg T, halex T, (hb _).symm⟩
    · rintro ⟨f, h₁, h₂, rfl⟩
      rw [← hg' f] at h₁ h₂ ⊢
      exact ⟨⟨_, (hdeg _).symm.trans h₁, (halex _).symm.trans h₂⟩, hb _⟩
  rw [← hr]
  exact ⟨hli.linearCombinationEquiv⟩

end HeegaardFloer
