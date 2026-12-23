/-
The maps of instanton homology which belong to bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Finite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Maps from the values of bordisms

The values of a bordism with one outgoing end are a multilinear map from the homologies of the
incoming ends.  The homology has bases of classes with a degree, and linear maps which multiply the
classes of each degree by a number.

## Main results

* `FurtherProofs.InstantonKnot.Values.exists_map`: the multilinear map.
* `FurtherProofs.InstantonKnot.FloerSlice.exists_basis`: bases of classes with a degree.
* `FurtherProofs.InstantonKnot.FloerSlice.exists_smul`: multiplication by numbers in each degree.
-/

open Set Module Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace FloerSlice

variable (N : FloerSlice)

instance : FiniteDimensional ℂ N.homology := N.marked.finiteDimensional_homology N.orientation

private theorem eq_zero_or_eq_one : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide

/-- The homology is the sum of its even and its odd part. -/
theorem isCompl_part (p : ZMod 2) : IsCompl (N.part p) (N.part (p + 1)) := by
  have h := N.orientation.isCompl_parityPart N.marked.isTransverseCurve N.isParity
  obtain rfl | rfl := eq_zero_or_eq_one p
  · exact h
  · exact h.symm

/-- There are bases of classes with a degree.  Their dual bases have the same degrees. -/
theorem exists_basis : ∃ (β : Type) (_ : Fintype β) (b : Basis β ℂ N.homology) (d : β → ZMod 2),
    (∀ i, b i ∈ N.part (d i)) ∧ ∀ i, ∀ v ∈ N.part (d i + 1), b.coord i v = 0 := by
  let e := Submodule.prodEquivOfIsCompl _ _ (N.isCompl_part 0)
  refine ⟨_, inferInstance, ((finBasis ℂ (N.part 0)).prod (finBasis ℂ (N.part (0 + 1)))).map e,
    Sum.elim 0 1, ?_, ?_⟩
  · rintro (i | i)
    · simp [e]
    · simp [e]
  · rintro (i | i) v hv
    · have h : e.symm v = (0, ⟨v, hv⟩) := e.symm_apply_eq.2 (by simp [e])
      simp [h]
    · have h : e.symm v = (⟨v, hv⟩, 0) := e.symm_apply_eq.2 (by simp [e])
      simp [h]

/-- There is a linear map which multiplies the classes of each degree by a given number. -/
theorem exists_smul (c : ZMod 2 → ℂ) :
    ∃ S : End ℂ N.homology, ∀ p, ∀ x ∈ N.part p, S x = c p • x := by
  have h := N.isCompl_part 0
  refine ⟨c 0 • (N.part 0).subtype ∘ₗ Submodule.projectionOnto _ _ h +
    c 1 • (N.part (0 + 1)).subtype ∘ₗ Submodule.projectionOnto _ _ h.symm, fun p x hx => ?_⟩
  show c 0 • (Submodule.projectionOnto _ _ h x : N.homology) +
    c 1 • (Submodule.projectionOnto _ _ h.symm x : N.homology) = c p • x
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [Submodule.projectionOnto_apply_left h ⟨x, hx⟩,
      Submodule.projectionOnto_apply_right h.symm ⟨x, hx⟩, Submodule.coe_zero, smul_zero, add_zero]
  · rw [Submodule.projectionOnto_apply_right h ⟨x, hx⟩,
      Submodule.projectionOnto_apply_left h.symm ⟨x, hx⟩, Submodule.coe_zero, smul_zero, zero_add]

end FloerSlice

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The values of a bordism with one outgoing end make up a multilinear map. -/
theorem Values.exists_map (V : Values) (X : Bordism N N') {k : κ} (hk : ∀ l, l = k) :
    ∃ m : MultilinearMap ℂ (fun i => (N i).homology) (N' k).homology,
      ∀ x ξ, ξ k (m x) = V.value X x ξ := by
  classical
  let Φ : MultilinearMap ℂ (fun k => Dual ℂ (N' k).homology) ℂ →ₗ[ℂ]
      Dual ℂ (Dual ℂ (N' k).homology) :=
    { toFun f := f.toLinearMap 0 k
      map_add' f g := rfl
      map_smul' c f := rfl }
  refine ⟨((evalEquiv ℂ (N' k).homology).symm.toLinearMap ∘ₗ Φ).compMultilinearMap
    (V.value X), fun x ξ => ?_⟩
  refine (apply_evalEquiv_symm_apply ℂ (N' k).homology (ξ k) (Φ (V.value X x))).trans
    (congrArg (V.value X x) (funext fun l => ?_))
  obtain rfl := hk l
  exact update_self _ _ _

end FurtherProofs.InstantonKnot
