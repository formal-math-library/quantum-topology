/-
Reduction in stages after tensoring with a further factor.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Functoriality
import Canon.Lemmas.InvariantTheory.Comodule.InvariantQuotient
import Canon.Lemmas.InvariantTheory.Comodule.Residual

/-!
# Iterated reduction

Let `W` be the reduction of `A` by `H` and let `H'` act on `W` and on `C`.  A reduction of
`W ⊗ C` by `H'` is a quotient of the invariants of `A ⊗ C` under both groups; this compares the
two ways of composing three correspondences.

## Main results

* `RightComodule.IsInvariantQuotient.exists_stages_tensor`: iterated reduction.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

/-- The image of a stable submodule under an equivariant map is stable. -/
theorem IsEquivariant.isStable_map {k H M N : Type*} [CommSemiring k] [AddCommMonoid H]
    [Module k H] [Coalgebra k H] [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    {P : RightComodule k H M} {Q : RightComodule k H N} {f : M →ₗ[k] N}
    (hf : P.IsEquivariant Q f) {V : Submodule k M} (hV : P.IsStable V) :
    Q.IsStable (V.map f) := by
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨y, hy⟩ := hV m hm
  refine ⟨(f.restrict fun x hx ↦ Submodule.mem_map_of_mem hx).rTensor H y, ?_⟩
  rw [← hf.apply, ← hy, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
  rfl

variable {k H H' A C W W' : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H'] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C] [CommRing W]
  [Algebra k W] [CommRing W'] [Algebra k W']

/-- The invariant subalgebra of `A ⊗ C` for a trivial factor `C`. -/
theorem IsAlgebraCoaction.invariantSubalgebra_tensor_trivial {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) :
    (Algebra.TensorProduct.map hP.invariantSubalgebra.val (AlgHom.id k C)).range =
      (hP.isAlgebraCoaction_tensor
        (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := C))).invariantSubalgebra :=
  SetLike.ext fun x ↦ (SetLike.ext_iff.mp (hP.invariants_tensor_trivial (B := C) hμ) x).symm

/-- Iterated reduction: reducing `A` by `H` and then `W ⊗ C` by `H'` is a quotient of the common
invariants on `A ⊗ C`. -/
theorem IsInvariantQuotient.exists_stages_tensor {P : RightComodule k H A}
    {P' : RightComodule k H' A} {Q' : RightComodule k H' C} (hP : P.IsAlgebraCoaction)
    (hP' : P'.IsAlgebraCoaction) (hQ' : Q'.IsAlgebraCoaction) (hcomm : P.Commutes P')
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {ν : H' →ₗ[k] k}
    (hν : IsNormalizedIntegral ν) {I : Ideal A} (hI : P.IsStable (I.restrictScalars k))
    {π : hP.invariantSubalgebra →ₐ[k] W} (h : IsInvariantQuotient hP.invariantSubalgebra I π)
    {T : RightComodule k H' W} (hT : T.IsAlgebraCoaction)
    (hS : P'.IsStable (Subalgebra.toSubmodule hP.invariantSubalgebra))
    (hπT : (hP'.restrict hP.invariantSubalgebra hS).IsEquivariant T π.toLinearMap)
    (t : Set (hP.invariantSubalgebra ⊗[k] C))
    {ρ : (hT.isAlgebraCoaction_tensor hQ').invariantSubalgebra →ₐ[k] W'}
    (hρ : IsInvariantQuotient (hT.isAlgebraCoaction_tensor hQ').invariantSubalgebra
      (Ideal.span (Algebra.TensorProduct.map π (AlgHom.id k C) '' t)) ρ) :
    ∃ σ : ((hP.isAlgebraCoaction_tensor
          (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := C))).invariantSubalgebra ⊓
        (hP'.isAlgebraCoaction_tensor hQ').invariantSubalgebra :
          Subalgebra k (A ⊗[k] C)) →ₐ[k] W',
      IsInvariantQuotient _
        (I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] C) ⊔
          Ideal.span (Algebra.TensorProduct.map hP.invariantSubalgebra.val (AlgHom.id k C) '' t))
        σ ∧
      ∀ x y, Algebra.TensorProduct.map hP.invariantSubalgebra.val (AlgHom.id k C) y = x.1 →
        ∀ hy, σ x = ρ ⟨Algebra.TensorProduct.map π (AlgHom.id k C) y, hy⟩ := by
  have htriv := isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := C)
  set Φ := Algebra.TensorProduct.map hP.invariantSubalgebra.val (AlgHom.id k C)
  have hE := hP.invariantSubalgebra_tensor_trivial (C := C) hμ
  obtain ⟨π', hπ', hπΦ⟩ := h.exists_tensor C
  let φ := Subalgebra.equivOfEq _ _ hE.symm
  have hJ : (hP.tensor htriv).IsStable ((I.map (Algebra.TensorProduct.includeLeft :
      A →ₐ[k] A ⊗[k] C)).restrictScalars k) := by
    have h' := isStable_ideal_span (hP.isAlgebraCoaction_tensor htriv)
      ((hP.isEquivariant_includeLeft htriv).isStable_map hI)
    exact h'
  have hPQ : (hP.tensor htriv).Commutes (hP'.tensor hQ') :=
    hcomm.tensor (commutes_trivialAlgebra Q').symm hP hP' htriv hQ'
  have hS' : (hP'.tensor hQ').IsStable
      (Subalgebra.toSubmodule (hP.isAlgebraCoaction_tensor htriv).invariantSubalgebra) :=
    isStable_invariants_of_commute hPQ
  let q : hP.invariantSubalgebra ⊗[k] C →ₐ[k]
      (hP.isAlgebraCoaction_tensor htriv).invariantSubalgebra :=
    φ.symm.toAlgHom.comp Φ.rangeRestrict
  have hq : ∀ y, (q y : A ⊗[k] C) = Φ y := fun y ↦ rfl
  have hqsurj : Function.Surjective q := φ.symm.surjective.comp Φ.rangeRestrict_surjective
  have hπq : ∀ y, π'.comp φ.toAlgHom (q y) = Algebra.TensorProduct.map π (AlgHom.id k C) y :=
    fun y ↦ (congrArg π' (φ.apply_symm_apply _)).trans (hπΦ y)
  let R := (hP'.isAlgebraCoaction_tensor hQ').restrict
    (hP.isAlgebraCoaction_tensor htriv).invariantSubalgebra hS'
  have hR := (hP'.isAlgebraCoaction_tensor hQ').isEquivariant_val
    (hP.isAlgebraCoaction_tensor htriv).invariantSubalgebra hS'
  have hid : Q'.IsEquivariant Q' (AlgHom.id k C).toLinearMap :=
    LinearMap.ext fun c ↦ by simp
  have hqR : ((hP'.isAlgebraCoaction_restrict _ hS).tensor hQ').IsEquivariant R q.toLinearMap :=
    hR.of_comp_injective (((hP'.isEquivariant_val _ hS).tensor (hQ := hQ') (hQ' := hQ')
      (hP := hP'.isAlgebraCoaction_restrict _ hS) (hP' := hP') hid).congr fun y ↦ hq y)
      Subtype.val_injective
  have hπR : R.IsEquivariant (hT.tensor hQ') (π'.comp φ.toAlgHom).toLinearMap :=
    hqR.of_comp_surjective ((hπT.tensor (hQ := hQ') (hQ' := hQ')
      (hP := hP'.isAlgebraCoaction_restrict _ hS) (hP' := hT) hid).congr fun y ↦ hπq y) hqsurj
  have hρ' : IsInvariantQuotient (hT.isAlgebraCoaction_tensor hQ').invariantSubalgebra
      (Ideal.span (π'.comp φ.toAlgHom '' (q '' t))) ρ := by
    rwa [Set.image_image, Set.image_congr' hπq]
  obtain ⟨σ, hσ, hσρ⟩ := (hπ'.comp φ fun x ↦ Iff.rfl).exists_stages
    (hP.isAlgebraCoaction_tensor htriv) (hP'.isAlgebraCoaction_tensor hQ') hPQ hμ hν hJ
    (hT.isAlgebraCoaction_tensor hQ') hR hπR (q '' t) hρ'
  refine ⟨σ, ?_, fun x y hxy hy ↦ ?_⟩
  · rwa [Set.image_image, Set.image_congr' hq] at hσ
  · have hx : (⟨x.1, x.2.1⟩ : (hP.isAlgebraCoaction_tensor htriv).invariantSubalgebra) = q y :=
      Subtype.ext hxy.symm
    have hmem : π'.comp φ.toAlgHom ⟨x.1, x.2.1⟩ ∈
        (hT.isAlgebraCoaction_tensor hQ').invariantSubalgebra := by
      rw [hx, hπq]; exact hy
    rw [hσρ x hmem]
    exact congrArg ρ (Subtype.ext ((congrArg (π'.comp φ.toAlgHom) hx).trans (hπq y)))

end RightComodule
