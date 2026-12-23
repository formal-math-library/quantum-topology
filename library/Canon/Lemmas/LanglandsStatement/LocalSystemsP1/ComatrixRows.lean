/-
Elements of a comodule as entries of equivariant rows.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.InvariantTheory.Comodule.Basic

/-!
# Every element of a comodule is in an equivariant row

Over a field every element of a comodule lies in a finite-dimensional stable subspace, so it is a
combination, inside any stable subspace that contains it, of the entries of a row `v` with `ρ (v j) = ∑ v i ⊗ c i j` for a matrix of
coefficients `c` (`RightComodule.exists_equivariant_row`). A property of such rows, as that of the
associated bundle, thus passes to every element.
-/

noncomputable section

open TensorProduct Coalgebra

namespace RightComodule

variable {k H L : Type*} [Field k] [CommRing H] [Bialgebra k H] [AddCommGroup L] [Module k L]

/-- **Every element is a combination of the entries of an equivariant row.** -/
theorem exists_equivariant_row (P : RightComodule k H L) {S : Submodule k L} (hS : P.IsStable S)
    {x : L} (hxS : x ∈ S) :
    ∃ (n : ℕ) (c : Fin n → Fin n → H) (v : Fin n → L), FDComod.IsComatrix (k := k) c ∧
      (∀ j, P.coact (v j) = ∑ i, v i ⊗ₜ[k] c i j) ∧ (∀ i, v i ∈ S) ∧
      x ∈ Submodule.span k (Set.range v) := by
  obtain ⟨W₀, hx₀, hW₀, hst₀⟩ := P.exists_finite_stable x
  obtain ⟨W, hWdef⟩ : ∃ W : Submodule k L, W = W₀ ⊓ S := ⟨_, rfl⟩
  have hW : Module.Finite k W := hWdef ▸ Submodule.finiteDimensional_inf_left W₀ S
  have hst : P.IsStable W := hWdef ▸ hst₀.inf hS
  have hx : x ∈ W := hWdef ▸ ⟨hx₀, hxS⟩
  let b := Module.finBasis k W
  set v : Fin (Module.finrank k W) → L := fun i ↦ (b i : L)
  -- coordinates in the basis of `W`
  have hsplit : ∀ {N : Type _} [AddCommGroup N] [Module k N] (y : Fin (Module.finrank k W) → N),
      ∑ i, v i ⊗ₜ[k] y i = 0 → ∀ i, y i = 0 := fun {N} _ _ y hy i ↦ by
    have hinj : Function.Injective (W.subtype.rTensor N) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
    have h0 : ∑ l, b l ⊗ₜ[k] y l = 0 := hinj (by simpa [map_sum] using hy)
    have h := congrArg (fun z ↦ TensorProduct.lid k N ((b.coord i).rTensor N z)) h0
    simpa [Finsupp.single_apply] using h
  have hcoact : ∀ j, ∃ c : Fin (Module.finrank k W) → H,
      P.coact (v j) = ∑ i, v i ⊗ₜ[k] c i := fun j ↦ by
    obtain ⟨w, hw⟩ := hst (v j) (b j).2
    refine ⟨fun i ↦ TensorProduct.lid k H ((b.coord i).rTensor H w), ?_⟩
    have hdec : w = ∑ i, b i ⊗ₜ[k] TensorProduct.lid k H ((b.coord i).rTensor H w) := by
      clear hw
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul m z =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, tmul_smul, smul_tmul',
          ← sum_tmul, Module.Basis.coord_apply, b.sum_repr]
      | add y z hy hz => simp only [map_add, tmul_add, Finset.sum_add_distrib, ← hy, ← hz]
    conv_lhs => rw [← hw, hdec, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ LinearMap.rTensor_tmul ..
  choose c hc using hcoact
  have hv : LinearIndependent k v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  refine ⟨_, fun i j ↦ c j i, v, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, hc, fun i ↦ (hWdef ▸ (b i).2 : v i ∈ W₀ ⊓ S).2, ?_⟩
  · have h := P.assoc_rTensor_coact (v j)
    simp only [hc, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, sum_tmul,
      TensorProduct.assoc_tmul] at h
    rw [Finset.sum_comm] at h
    simp only [← tmul_sum] at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    simp only [← tmul_sub] at h
    exact (sub_eq_zero.1 (hsplit _ h i)).symm
  · have h := P.rid_lTensor_counit_coact (v j)
    simp only [hc, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    have := Fintype.linearIndependent_iff.1 hv
      (fun l ↦ counit (R := k) (c j l) - if l = j then 1 else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib, h, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]) i
    exact sub_eq_zero.1 this
  · have : (⟨x, hx⟩ : W) ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := W.subtype) this
    rwa [Submodule.map_span, ← Set.range_comp] at this

end RightComodule
