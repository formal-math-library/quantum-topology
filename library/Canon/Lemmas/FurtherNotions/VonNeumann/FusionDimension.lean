import Canon.Lemmas.FurtherNotions.VonNeumann.StandardFormVector
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# Dimensions of relative tensor products

Over the scalars the elementary tensors of two orthonormal bases form an orthonormal basis of the
relative tensor product, so dimensions multiply. The relative tensor product of the standard
bimodule of a finite-dimensional algebra with itself has the dimension of the algebra.

## Main results

* `FurtherNotions.FusionDimension.exists_orthonormalBasis`: bases over the scalars.
* `FurtherNotions.FusionDimension.finrank_of_isScalar`: the product formula over scalars.
* `FurtherNotions.FusionDimension.finrank_self`: the square of the standard bimodule.
-/

universe u

open VonNeumannAlgebra
open scoped InnerProductSpace

namespace FurtherNotions.FusionDimension

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- The elementary tensors of two orthonormal bases are an orthonormal basis of the relative tensor
product over the scalars. -/
theorem exists_orthonormalBasis [Nontrivial K] (hN : IsScalar N) {S : StandardForm N}
    {X : Bimodule M N} {Y : Bimodule N P} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ X.space) (b' : OrthonormalBasis κ ℂ Y.space)
    (F : RelativeTensorProduct S X Y) :
    Nonempty (OrthonormalBasis (ι × κ) ℂ F.toBimodule.space) := by
  classical
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  let ξ i := hN.vector S X v (b i)
  let w : ι × κ → F.toBimodule.space := fun p => F.tmul (ξ p.1) (b' p.2)
  have hw : Orthonormal ℂ w := orthonormal_iff_ite.2 fun p q => by
    refine (hN.inner_tmul F hv _ _ _ _).trans ?_
    simp [ξ, hv, orthonormal_iff_ite.1 b.orthonormal, orthonormal_iff_ite.1 b'.orthonormal,
      Prod.ext_iff, ← ite_and, and_comm]
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  refine ⟨.mk hw fun z _ => ?_⟩
  rw [← SetLike.mem_coe, ← (Submodule.closed_of_finiteDimensional _).closure_eq]
  refine F.dense_span.mono (Submodule.span_le.2 ?_) z
  rintro _ ⟨⟨θ, η⟩, rfl⟩
  have hθ : θ = ∑ i, ⟪b i, θ.1 v⟫_ℂ • ξ i := Subtype.ext <| ContinuousLinearMap.ext fun u => by
    conv_lhs => rw [hN.eq_inner_smul S hv u, map_smul, ← b.sum_repr' (θ.1 v)]
    simp [ξ, Finset.smul_sum, smul_comm ⟪v, u⟫_ℂ]
  show F.tmulₗ θ η ∈ Submodule.span ℂ (Set.range w)
  rw [hθ, ← b'.sum_repr' η]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ <| sum_mem fun j _ => Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨(j, i), rfl⟩

/-- Over the scalars dimensions multiply under the relative tensor product. -/
theorem finrank_of_isScalar [Nontrivial K] (hN : IsScalar N) {S : StandardForm N}
    {X : Bimodule M N} {Y : Bimodule N P} [FiniteDimensional ℂ X.space]
    [FiniteDimensional ℂ Y.space] (F : RelativeTensorProduct S X Y) :
    Module.finrank ℂ F.toBimodule.space = Module.finrank ℂ X.space * Module.finrank ℂ Y.space := by
  obtain ⟨b⟩ := exists_orthonormalBasis hN (stdOrthonormalBasis ℂ X.space)
    (stdOrthonormalBasis ℂ Y.space) F
  rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The relative tensor product of the standard bimodule of a finite-dimensional algebra with itself
has the dimension of the algebra. -/
theorem finrank_self [FiniteDimensional ℂ M.toStarSubalgebra] {S : StandardForm M}
    (F : RelativeTensorProduct S S.toBimodule S.toBimodule) :
    Module.finrank ℂ F.toBimodule.space = Module.finrank ℂ M.toStarSubalgebra := by
  obtain ⟨i, hi, -⟩ := RelativeTensorProduct.exists_leftUnitor F
  rw [← StandardFormVector.finrank_eq S]
  refine (LinearEquiv.ofBijective i.hom.toCLM.toLinearMap ⟨?_, fun v => ?_⟩).finrank_eq
  · exact (injective_iff_map_eq_zero _).2 fun v hv => norm_eq_zero.1 ((hi v).symm.trans (by
      rw [ContinuousLinearMap.coe_coe] at hv
      rw [hv, norm_zero]))
  · exact ⟨i.inv.toCLM v, congrArg (fun f : Bimodule.Hom _ _ => f.toCLM v) i.inv_hom_id⟩

end FurtherNotions.FusionDimension
