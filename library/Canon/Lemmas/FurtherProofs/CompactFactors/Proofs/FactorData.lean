/-
The simple factors of a compact simply connected Lie group and of its complexification.
-/
import Canon.Lemmas.LowDimensionalTopology.LieDecomposition.ComplexifiedLieAlgebra
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.FurtherProofs.CompactFactors.Domain
import Canon.Lemmas.FurtherProofs.CompactFactors.FactorMaps
import Canon.Lemmas.FurtherProofs.CompactFactors.Factors
import Canon.Lemmas.FurtherProofs.CompactFactors.LieAlgebra
import Canon.Lemmas.FurtherProofs.CompactFactors.NormalizedForm
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Dimension
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleEquiv

/-!
# The simple factors of a compact simply connected Lie group

The group is a product of compact groups of matrices, one for each simple factor of its complexified
Lie algebra.  Their complexifications are the factors of the complexification of the group, and the
normalised forms agree.

## Main results

* `FurtherProofs.CompactFactors.exists_factorData`
-/

open HopfAlgebra LieAlgebra.IsKilling WithConv
open scoped ContDiff DirectSum Manifold Matrix.Norms.L2Operator TensorProduct

namespace FurtherProofs.CompactFactors

/-- **The simple factors of the group and of its complexification.** -/
theorem exists_factorData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)}
    (hB : H.IsLongRootNormalized (-(B.baseChange ℂ))) {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
    {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A} (hδ : IsDifferential 𝓘(ℝ, E) ι δ)
    {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)} (hb : ∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ))
    {r : ℕ} {I : Fin r → ℕ} {C : ∀ j, QuantumGroup.CartanDatum (Fin (I j))}
    (hC : ∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable)
    (hL : Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
      ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan)) :
    ∃ (n : ℕ) (K : Fin r → Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (_ : ∀ j, CompactSpace (K j))
      (φ : ∀ j, Matrix.ToLieAlgebra ℂ (C j).cartan →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      (∀ j, IsSimplyConnectedCompactForm
        ((K j).toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) (φ j)) ∧
      ∀ (A' : Fin r → Type) [∀ j, CommRing (A' j)] [∀ j, HopfAlgebra ℂ (A' j)]
        (κ : ∀ j, K j →* WithConv (A' j →ₐ[ℂ] ℂ)) (_ : ∀ j, IsComplexification (κ j))
        (η : ∀ j, Matrix.ToLieAlgebra ℂ (C j).cartan ≃ₗ⁅ℂ⁆ PointDerivation ℂ (A' j))
        (β : ∀ j, LinearMap.BilinForm ℂ (PointDerivation ℂ (A' j))),
        (∀ j, ∃ H' : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ (C j).cartan),
          H'.IsLongRootNormalized ((β j).compl₁₂ (η j).toLinearMap (η j).toLinearMap)) →
        ∃ (p : ∀ j, A' j →ₐc[ℂ] A) (s : ∀ j, A →ₐc[ℂ] A' j),
          (∀ j x, s j (p j x) = x) ∧
          (∀ i j, i ≠ j → ∀ x, s i (p j x) = algebraMap ℂ (A' i) (Coalgebra.counit x)) ∧
          (∀ (R : Type) [CommRing R] [Algebra ℂ R] (u : ∀ j, A' j →ₐ[ℂ] R),
            ∃! v : A →ₐ[ℂ] R, ∀ j, v.comp (p j : A' j →ₐ[ℂ] A) = u j) ∧
          (∀ j, IsDomain (A' j) ∧ LieAlgebra.IsSimple ℂ (PointDerivation ℂ (A' j))) ∧
          ∀ j x y, b (PointDerivation.map (s j) x) (PointDerivation.map (s j) y) = β j x y := by
  have hsimple := fun j => LowDimensionalTopology.SerreSimple.isSimple_toLieAlgebra (hC j).1 (hC j).2
  have hK : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) :=
    LowDimensionalTopology.isKilling_complexifiedLieAlgebra
  obtain ⟨ψ⟩ := hL
  obtain ⟨n, K₀, -, e₀, -, Φ, -, hΦ, -⟩ := VerlindeVolume.exists_complexifiedModel E G
  obtain ⟨K, e, hcomp, -, hφ⟩ := exists_factors hΦ ψ.symm
  refine ⟨n, K, hcomp, _, hφ, fun A' _ _ κ hκ η β hβ => ?_⟩
  obtain ⟨p, s, hp, hps, hps'⟩ := exists_factorMaps hι hκ (e₀.trans e)
  have hv (R : Type) [CommRing R] [Algebra ℂ R] (u : ∀ j, A' j →ₐ[ℂ] R) :
      ∃! v : A →ₐ[ℂ] R, ∀ j, v.comp (p j : A' j →ₐ[ℂ] A) = u j :=
    existsUnique_algHom hι hκ (e₀.trans e) hp u
  refine ⟨p, s, hps, hps', hv,
    fun j => ⟨?_, LieAlgebra.isSimple_of_lieEquiv (η j).symm (hsimple j)⟩, fun j x y => ?_⟩
  · have := KTheory.ConjugationTwisting.simplyConnectedSpace_group (hφ j).simplyConnectedSpace
    exact isDomain_of_isComplexification (hκ j)
  obtain ⟨Δ, hΔ⟩ := exists_lieEquiv_pointDerivation hι hδ
  have hbΔ (u v) : b (Δ u) (Δ v) = (-(B.baseChange ℂ)) u v := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | tmul c u =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | tmul d v =>
        rw [← mul_one c, ← mul_one d, ← smul_eq_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul']
        simp only [map_smul, LinearMap.smul_apply, hΔ, hb]
        simp [LinearMap.BilinForm.baseChange_tmul]
  obtain ⟨I, hI⟩ := exists_lieIdeal_eq_range
    (fun v w h => (hv _ fun j => w.comp (p j : A' j →ₐ[ℂ] A)).unique
      (fun j => AlgHom.ext (h j)) fun _ => rfl) hps hps' j
  have hmap : Function.LeftInverse (PointDerivation.map (p j)) (PointDerivation.map (s j)) :=
    fun ξ => PointDerivation.ext fun a => congrArg (PointDerivation.toForm ℂ _ ξ) (hps j a)
  let S : Matrix.ToLieAlgebra ℂ (C j).cartan →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
    (Δ.symm.toLieHom.comp (PointDerivation.map (s j))).comp (η j).toLieHom
  have hS (z) : Δ (S z) = PointDerivation.map (s j) (η j z) := Δ.apply_symm_apply _
  have hx (ξ) : Δ (S ((η j).symm ξ)) = PointDerivation.map (s j) ξ := by
    rw [hS, LieEquiv.apply_symm_apply]
  have := hsimple j
  have := VerlindeVolume.isKilling_toLieAlgebra (hC j).1
  have := VerlindeVolume.finiteDimensional_toLieAlgebra (hC j).1
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨H₁, hH₁⟩ := exists_isLongRootNormalized_restrict hB S
    (Δ.symm.injective.comp (hmap.injective.comp (η j).injective))
    ⟨I.comap Δ.toLieHom, Set.ext fun u => by
      rw [SetLike.mem_coe, LieIdeal.mem_comap]
      change Δ u ∈ (I : Set _) ↔ _
      rw [hI]
      exact ⟨fun ⟨ξ, hξ⟩ => ⟨(η j).symm ξ, Δ.injective ((hx ξ).trans hξ)⟩,
        fun ⟨z, hz⟩ => ⟨η j z, (hS z).symm.trans (congrArg Δ hz)⟩⟩⟩
  obtain ⟨H₂, hH₂⟩ := hβ j
  have h := LinearMap.congr_fun₂ (eq_of_isLongRootNormalized hH₁ hH₂) ((η j).symm x) ((η j).symm y)
  rw [← hx, ← hx, hbΔ]
  refine h.trans ?_
  exact congrArg₂ (fun x y => β j x y) ((η j).apply_symm_apply x) ((η j).apply_symm_apply y)

end FurtherProofs.CompactFactors
