/-
The determinant of the trace form of a compact form relative to that of its normalised form.
-/
import Canon.Lemmas.Lie.CartanConjugacy
import Canon.Lemmas.FurtherProofs.VerlindeVolume.GramDet
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.TraceForm

/-!
# The scales of the trace form

On each simple factor of a simply connected compact form the trace form is a positive multiple of
the normalised form.  The ratio of their Gram determinants is the product of the powers of these
multiples.

## Main results

* `FurtherProofs.VerlindeVolume.exists_scales`
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup Finset
open KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator Real DirectSum

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- **The scales of the trace form on the simple factors** and its Gram determinant. -/
theorem exists_scales {L : Type} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
    [FiniteDimensional ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
    {K : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ) {κ : LinearMap.BilinForm ℂ L}
    {ν : Type*} [Fintype ν] [DecidableEq ν] (v : Basis ν ℂ L)
    {H₀ : LieSubalgebra ℂ L} (hB : H₀.IsLongRootNormalized κ) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra) (_ : LieModule.IsTriangularizable ℂ H L)
      (b : (rootSystem H).Base) (J : Type) (_ : Fintype J) (I : J → Type) (_ : ∀ j, Fintype (I j))
      (_ : ∀ j, DecidableEq (I j)) (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support)
      (t : J → ℝ),
      Nonempty (L ≃ₗ⁅ℂ⁆ ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ∧
      IsAdaptedDecomposition K φ H b C e ∧ (∀ j, 0 < t j) ∧
      (∀ j l i, matrixForm φ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L)
        (((rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H) : L) =
          ((t j * ((C j).rootNorm (C j).highestRoot : ℝ) / 2 *
            ((C j).cartan l i / (C j).d i) : ℝ) : ℂ)) ∧
      (∀ j j' l i, j ≠ j' →
        matrixForm φ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L)
          (((rootSystem H).coroot (e ⟨j', i⟩ : H.root) : H) : L) = 0) ∧
      (LinearMap.BilinForm.toMatrix v (matrixForm φ)).det =
        ((∏ j, t j ^ (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard) : ℝ) : ℂ) *
          (LinearMap.BilinForm.toMatrix v κ).det := by
  obtain ⟨H, hH, hHt, b, J, _, _, I, _, _, C, e, ψ, h, hψ, horth, hval⟩ := exists_adaptedSerre hG
  -- the normalised form moved to the adapted Cartan subalgebra
  have := hB.1
  obtain ⟨σ, hσ⟩ := exists_lieEquiv_map_cartan_eq H₀ H
  let κ' : LinearMap.BilinForm ℂ L := κ.comp (σ : L →ₗ[ℂ] L) (σ : L →ₗ[ℂ] L)
  have hκ' : ∀ x y, κ' x y = κ (σ x) (σ y) := fun _ _ => rfl
  have hκs : ∀ x y, κ' x y = κ' y x := fun x y => hB.2.2.1.eq _ _
  have hκi : κ'.lieInvariant L := fun x y z => by
    rw [hκ', hκ', LieEquiv.map_lie, LieEquiv.map_lie]
    exact hB.2.2.2.1 _ _ _
  have hval' := hval H₀ σ hσ κ hB
  obtain ⟨t, ht, hτ⟩ := exists_matrixForm_eq_mul hG h hψ horth hκs hκi hval'
  refine ⟨H, hH, hHt, b, J, inferInstance, I, inferInstance, inferInstance, C, e, t, ⟨ψ.symm⟩, h,
    ht, fun j l i => ?_, fun j j' l i hne => ?_, ?_⟩
  · have h1 := hτ j (CartanMatrix.serreH (C j).cartan l)
      (((rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H) : L)
    rw [hψ ⟨j, l⟩, hκ'] at h1
    have hd : ((C j).d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((C j).d_pos i).ne'
    have h2 := hval' j l i
    rw [h1, ← mul_right_inj' (mul_ne_zero two_ne_zero hd), mul_left_comm, h2]
    push_cast
    field_simp
  · have h1 := horth _ (matrixForm_lieInvariant hG.map_lie) j j' hne
      (CartanMatrix.serreH (C j).cartan l) (CartanMatrix.serreH (C j').cartan i)
    rwa [hψ ⟨j, l⟩, hψ ⟨j', i⟩] at h1
  · have := fun j => finiteDimensional_toLieAlgebra (h.isFiniteType j)
    have h1 := det_toMatrix_eq_prod_mul v ψ.toLinearEquiv (fun j => (t j : ℂ)) hτ
    have h2 : (LinearMap.BilinForm.toMatrix v κ').det = (LinearMap.BilinForm.toMatrix v κ).det :=
      det_toMatrix_comp_eq v (IsKilling.killingForm_nondegenerate ℂ L) (σ : L →ₗ[ℂ] L)
        fun x y => killingForm_of_equiv_apply σ x y
    rw [h1, h2]
    push_cast
    simp only [finrank_toLieAlgebra (h.isFiniteType _)]

end FurtherProofs.VerlindeVolume

end
