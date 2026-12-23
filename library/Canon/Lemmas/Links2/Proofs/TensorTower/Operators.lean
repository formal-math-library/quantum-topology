import Canon.Lemmas.SmallIndexSubfactors.Composite.TensorTower
import Canon.VonNeumann.SpatialTensor

/-!
# The tensor product of two towers and the spatial tensor products of their levels

The proofs form the tensor product of two towers of von Neumann algebras with trace vectors from the
operators `a ⊠ b` on the Hilbert space tensor product. These operators generate the official spatial
tensor products of the levels. When the trace vectors are cyclic, as they are for Jones towers, the
Hilbert space of the trace of the tensor product is the Hilbert space tensor product, and the levels
of the tensor product are the spatial tensor products of the levels.

## Main results

* `Published2.Links.TensorTower.opTensor_eq`: the operator `a ⊠ b` is the product of the official
  operators `a ⊗ 1` and `1 ⊗ b`.
* `Published2.Links.TensorTower.bicommutant_tensorAlg`: these operators generate the official
  spatial tensor product.
* `Published2.Links.TensorTower.exists_linearIsometryEquiv`: the levels, the Jones projections and
  the trace vector of the tensor product of two towers.
-/

open scoped InnerProductSpace
open SmallIndexSubfactors VonNeumannAlgebra

namespace Published2.Links.TensorTower

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Operators.** The operator `a ⊠ b` is the product of the official operators `a ⊗ 1` and
`1 ⊗ b`. -/
theorem opTensor_eq (a : E →L[ℂ] E) (b : F →L[ℂ] F) : opTensor a b = leftAmp a * rightAmp b :=
  ext_tensorVec fun x y => (opTensor_apply a b x y).trans <|
    ((congrArg (leftAmp a) (rightAmp_tensorVector b x y)).trans (leftAmp_tensorVector a x _)).symm

variable [CompleteSpace E] [CompleteSpace F]

/-- **Algebras.** The operators `a ⊠ b`, with `a` in `M` and `b` in `N`, generate the official
spatial tensor product `M ⊗̄ N`. -/
theorem bicommutant_tensorAlg (M : VonNeumannAlgebra E) (N : VonNeumannAlgebra F) :
    bicommutant (tensorAlg M.toStarSubalgebra N.toStarSubalgebra) = spatialTensor M N := by
  refine le_antisymm (bicommutant_le fun z hz => ?_) (generated_le ?_)
  · refine tensorAlg_induction (fun a ha b hb => ?_) (fun u v hu hv => add_mem hu hv) hz
    rw [opTensor_eq]
    exact mul_mem (leftAmp_mem_spatialTensor ha) (rightAmp_mem_spatialTensor hb)
  · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · have h : leftAmp a = opTensor a (1 : F →L[ℂ] F) := ext_tensorVec fun x y =>
        (leftAmp_tensorVector a x y).trans (opTensor_apply a 1 x y).symm
      exact h ▸ mem_bicommutant_of_mem (opTensor_mem ha (one_mem N.toStarSubalgebra))
    · have h : rightAmp b = opTensor (1 : E →L[ℂ] E) b := ext_tensorVec fun x y =>
        (rightAmp_tensorVector b x y).trans (opTensor_apply 1 b x y).symm
      exact h ▸ mem_bicommutant_of_mem (opTensor_mem (one_mem M.toStarSubalgebra) hb)

/-- **Towers.** When the trace vectors of two towers are cyclic, the Hilbert space of the trace of
their tensor product is the Hilbert space tensor product, with the trace vector `Ω ⊗ Ω'`. Its levels
are the official spatial tensor products of the levels, and its Jones projections are the tensor
products of the Jones projections. -/
theorem exists_linearIsometryEquiv (A : VectorTower E) (B : VectorTower F)
    (hA : Dense {ξ : E | ∃ k, ∃ x ∈ A.level k, x A.vec = ξ})
    (hB : Dense {ξ : F | ∃ k, ∃ x ∈ B.level k, x B.vec = ξ}) :
    ∃ U : (A.tensorData B).Space ≃ₗᵢ[ℂ] HilbertTensor E F,
      U (A.tensorData B).Ω = tensorVector A.vec B.vec ∧
      (∀ k x, x ∈ (A.tensorData B).subAlg (A.tensorLevel B k) ↔
        U.conjStarAlgEquiv x ∈ spatialTensor (A.level k) (B.level k)) ∧
      ∀ k, U.conjStarAlgEquiv ((A.tensorData B).rep (A.tensorProj B k)) =
        leftAmp (A.proj (k + 1)) * rightAmp (B.proj (k + 1)) := by
  obtain ⟨J, hJ, hJi⟩ := A.exists_embedding B
  have hnorm (ξ) : ‖J ξ‖ = ‖ξ‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hJi]
  let I : (A.tensorData B).Space →ₗᵢ[ℂ] HilbertTensor E F := ⟨J.toLinearMap, hnorm⟩
  have hI : Function.Surjective I := by
    have hc : IsClosed (Set.range I) := I.isometry.isClosedEmbedding.isClosed_range
    refine fun ξ => tensorVec_induction (P := (· ∈ Set.range I)) hc ⟨0, map_zero I⟩ (fun x y => ?_)
      (fun _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, by rw [map_add, hu, hv]⟩) ξ
    refine (hA.prod hB).induction (P := fun p => tensorVec p.1 p.2 ∈ Set.range I) ?_
      (hc.preimage (by fun_prop)) (x, y)
    rintro ⟨_, _⟩ ⟨⟨i, a, ha, rfl⟩, j, b, hb, rfl⟩
    exact ⟨_, (hJ (A.pure B (A.mem_union ha) (B.mem_union hb))).trans (opTensor_apply a b _ _)⟩
  let U := LinearIsometryEquiv.ofSurjective I hI
  have hU (c : (A.tensorData B).alg) : U.conjStarAlgEquiv ((A.tensorData B).rep c) = c := by
    have h (η) : J ((A.tensorData B).rep c η) = c.1 (J η) := by
      refine (A.tensorData B).denseRange_vec.induction_on η
        (isClosed_eq (by fun_prop) (by fun_prop)) fun d => ?_
      rw [TracialData.rep_vec, hJ, hJ]
      rfl
    ext ξ
    exact (h _).trans (congrArg _ (U.apply_symm_apply ξ))
  refine ⟨U, (hJ 1).trans rfl, fun k x => ?_, fun k => (hU _).trans (opTensor_eq _ _)⟩
  rw [← bicommutant_tensorAlg, TracialData.subAlg, mem_bicommutant_iff, mem_bicommutant_iff,
    (EquivLike.surjective U.conjStarAlgEquiv).forall]
  refine forall_congr' fun g => imp_congr ?_ ?_
  · simp only [StarSubalgebra.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h z hz
      obtain ⟨c, hc, rfl⟩ := A.exists_mem_tensorLevel B hz
      rw [← hU, ← map_mul, ← map_mul]
      exact congrArg _ (h c hc)
    · intro h c hc
      have h' := h c hc
      rw [← hU, ← map_mul, ← map_mul] at h'
      exact EquivLike.injective U.conjStarAlgEquiv h'
  · rw [← map_mul, ← map_mul, (EquivLike.injective U.conjStarAlgEquiv).eq_iff]

end Published2.Links.TensorTower
