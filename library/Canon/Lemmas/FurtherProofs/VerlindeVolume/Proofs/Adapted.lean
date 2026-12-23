/-
The decomposition of a simply connected compact form with Serre's algebras as summands.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.NormalisedDecomposition
import Canon.Lemmas.KTheory.FHT.FactorDecomposition

/-!
# The adapted decomposition

The Cartan subalgebra of a maximal torus of a simply connected compact form has a decomposition into
simple factors whose Serre algebras sum to the Lie algebra, and every normalised form has known
values on the simple coroots.

## Main results

* `FurtherProofs.VerlindeVolume.exists_adaptedSerre`
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup KTheory KTheory.ConjugationTwisting
open LowDimensionalTopology.CartanComponents LowDimensionalTopology.SerreDecomposition
open scoped DirectSum Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- The image of Chevalley generators under an automorphism. -/
def basisMap {ι : Type*} [Finite ι] {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {H H' : LieSubalgebra K L} (B : LieAlgebra.Basis ι H') (σ : L ≃ₗ⁅K⁆ L)
    (hσ : H'.map σ.toLieHom = H) : LieAlgebra.Basis ι H where
  A := B.A
  h := fun i => σ (B.h i)
  e := fun i => σ (B.e i)
  f := fun i => σ (B.f i)
  cartan_eq_lieSpan := by
    have h := congrArg (LieSubalgebra.map σ.toLieHom) B.cartan_eq_lieSpan
    rw [LieSubalgebra.map_lieSpan, ← Set.range_comp, hσ] at h
    exact h
  span_ef := by
    have h := congrArg (LieSubalgebra.map σ.toLieHom) B.span_ef
    rw [LieSubalgebra.map_lieSpan, Set.image_union, ← Set.range_comp, ← Set.range_comp] at h
    refine h.trans (eq_top_iff.2 fun x _ => ?_)
    exact (LieSubalgebra.mem_map _ _ _).2 ⟨σ.symm x, trivial, σ.apply_symm_apply x⟩
  linInd := B.linInd.map' σ.toLinearEquiv.toLinearMap σ.toLinearEquiv.ker
  nondegen := B.nondegen
  sl2 i :=
    { h_ne_zero := fun h => (B.sl2 i).h_ne_zero (σ.injective (h.trans (map_zero σ).symm))
      lie_e_f := by rw [← LieEquiv.map_lie, (B.sl2 i).lie_e_f]
      lie_h_e_nsmul := by rw [← LieEquiv.map_lie, (B.sl2 i).lie_h_e_nsmul, map_nsmul]
      lie_h_f_nsmul := by rw [← LieEquiv.map_lie, (B.sl2 i).lie_h_f_nsmul, map_neg, map_nsmul] }
  lie_h_h i j := by rw [← LieEquiv.map_lie, B.lie_h_h, map_zero]
  lie_h_e i j := by rw [← LieEquiv.map_lie, B.lie_h_e, map_zsmul]
  lie_h_f i j := by rw [← LieEquiv.map_lie, B.lie_h_f, map_zsmul]
  lie_e_f_ne i j hij := by rw [← LieEquiv.map_lie, B.lie_e_f_ne i j hij, map_zero]

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **The adapted decomposition with Serre's algebras.** -/
theorem exists_adaptedSerre (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base) (J : Type) (_ : Fintype J)
      (_ : DecidableEq J) (I : J → Type) (_ : ∀ j, Fintype (I j)) (_ : ∀ j, DecidableEq (I j))
      (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support)
      (ψ : (⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ≃ₗ⁅ℂ⁆ L),
      IsAdaptedDecomposition K φ H b C e ∧
      (∀ p : Σ j, I j, ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) p.1
        (CartanMatrix.serreH (C p.1).cartan p.2)) =
          (((rootSystem H).coroot (e p : H.root) : H) : L)) ∧
      (∀ κ : LinearMap.BilinForm ℂ L, κ.lieInvariant L → ∀ j j', j ≠ j' → ∀ x y,
        κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x))
          (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j' y)) = 0) ∧
      ∀ (H₀ : LieSubalgebra ℂ L) (σ : L ≃ₗ⁅ℂ⁆ L), H.map σ.toLieHom = H₀ →
        ∀ κ : LinearMap.BilinForm ℂ L, H₀.IsLongRootNormalized κ → ∀ j l i,
          2 * ((C j).d i : ℂ) * κ (σ ((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H))
            (σ ((rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H)) =
              ((C j).rootNorm (C j).highestRoot : ℂ) * ((C j).cartan l i : ℂ) := by
  classical
  obtain ⟨H, hH, b₀, B, τ, hA, hBh, hF⟩ := LieStrata.exists_isCompactFrame hG
  obtain ⟨C, hC, hfin⟩ := B.exists_cartanDatum
  have hC' : ∀ i j, C.cartan i j = B.A j i := fun i j => (hC j i).symm
  have hpair : ∀ x y : b₀.support,
      (rootSystem H).pairing (x : H.root) (y : H.root) = (C.cartan y x : ℂ) :=
    fun x y => by
      rw [← hC x y, hA]
      simpa using (b₀.algebraMap_cartanMatrixIn_apply ℤ x y).symm
  let e : (Σ c : Component C, Index C c) ≃ ↥b₀.support := Equiv.sigmaFiberEquiv (componentOf C)
  have he : ∀ p : Σ c : Component C, Index C c, e p = p.2.1 := fun _ => rfl
  have hcr : ∀ p : Σ c : Component C, Index C c,
      (((rootSystem H).coroot (e p : H.root) : H) : L) = B.h p.2.1 := fun p => (hBh _).symm
  have hψ : ∀ p : Σ c : Component C, Index C c, decompositionEquiv hC' hfin
      (DirectSum.of (fun d => Matrix.ToLieAlgebra ℂ (component C d).cartan) p.1
        (CartanMatrix.serreH (component C p.1).cartan p.2)) =
      (((rootSystem H).coroot (e p : H.root) : H) : L) := fun p => by
    rw [decompositionEquiv_of, (serre_eq_gen _ p.2).1, (componentHom_gen hC' p.1 p.2).1, hcr]
  refine ⟨H, hH, inferInstance, b₀, Component C, inferInstance, instDecidableEqComponent C, Index C,
    fun _ => inferInstance, fun _ => inferInstance, component C, e, decompositionEquiv hC' hfin,
    ⟨⟨fun c => isFiniteType_component C hfin c, fun c => isIndecomposable_component C c,
      fun c i i' => hpair _ _, fun c c' i i' hne => ?_⟩, fun x => ?_⟩, hψ, ?_, ?_⟩
  · have h0 : C.cartan i.1 i'.1 = 0 :=
      cartan_eq_zero C fun h => hne (i.2.symm.trans (h.trans i'.2))
    exact (hpair i'.1 i.1).trans (by rw [h0, Int.cast_zero])
  · have h := hF.torusDir_mem (Pi.single (e x) 1)
    rw [LieStrata.torusDir, map_smul] at h
    convert h using 2
    congr 1
    simp [LieStrata.cartanVec, Pi.single_apply, hBh]
  · intro κ hκ c c' hne x y
    rw [decompositionEquiv_of, decompositionEquiv_of]
    exact apply_componentHom_eq_zero hC' hκ hne x y
  · intro H₀ σ hσ κ hκ c l i
    let B' : LieAlgebra.Basis b₀.support H₀ := basisMap B σ hσ
    have hB' : ∀ i j, C.cartan i j = B'.A j i := hC'
    rw [hcr ⟨c, l⟩, hcr ⟨c, i⟩, hκ.2.2.1.eq]
    change 2 * _ * κ (B'.h i.1) (B'.h' l.1) = _
    rw [B'.apply_h_of_lieInvariant hκ.2.2.2.1, B'.baseSupp_apply_h',
      ← two_mul_d_mul_apply_f_e hB' hfin hκ c i]
    have : (component C c).cartan l i = B'.A i.1 l.1 :=
      (rfl : _ = C.cartan l.1 i.1).trans (hB' _ _)
    rw [this]
    ring

end FurtherProofs.VerlindeVolume

end
