import Canon.Lemmas.Links2.Automorphy.Cosets
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameAction
import Canon.Published2.Automorphy.Factor

/-!
# Transports of fields on hyperbolic space

The proofs use a group of isometries of the upper half-space that acts on fields through a transport
`R` of the fibre, in Euclidean coordinates.  Such a transport is a unitary automorphy factor on the
upper half-space as a manifold, the invariant fields are the automorphic maps, pulling a field back
is the slash action, and the sum of all pullbacks is the Poincaré series.

## Main definitions and results

* `IsSame J R`: the automorphy factor `J` is the transport `R` in coordinates.
* `IsSame.isTransport_iff`, `exists_isSame`: transports are the unitary automorphy factors.
* `IsSame.isInvariantField_iff`: invariant fields are automorphic.
* `IsSame.pullField_toEuclidean`: the pullback is the slash action.
* `IsSame.periodise_eq_iff`: where the sum of all pullbacks is the Poincaré series.
* `IsSame.periodise_toEuclidean`: it is so everywhere for fields with compact support.
-/

open Set Canon Canon.UpperHalfSpace3 Canon.EquivariantForm Published2.Automorphy
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Automorphy

/-- The upper half-space as a manifold, with its Euclidean coordinates as the only chart. -/
@[reducible] def chartedSpace : ChartedSpace Space UpperHalfSpace3 :=
  isOpenEmbedding_toEuclidean.singletonChartedSpace

attribute [local instance] chartedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A map of the half-space is smooth when it is smooth in coordinates. -/
theorem contMDiff_comp_toEuclidean_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} :
    ContMDiff 𝓘(ℝ, Space) 𝓘(ℝ, F) ∞ (fun p : UpperHalfSpace3 => f p.toEuclidean) ↔
      ContDiffOn ℝ ∞ f upperHalf := by
  constructor
  · intro h
    have h1 := h.comp_contMDiffOn (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, Space)) (n := ∞)
      isOpenEmbedding_toEuclidean)
    rw [range_toEuclidean] at h1
    refine (contMDiffOn_iff_contDiffOn.1 h1).congr fun v hv => ?_
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    exact congrArg (fun q : UpperHalfSpace3 => f q.toEuclidean)
      (euclideanChart_symm_toEuclidean p).symm
  · exact fun h => h.contMDiffOn.comp_contMDiff
      (contMDiff_isOpenEmbedding isOpenEmbedding_toEuclidean) toEuclidean_mem_upperHalf

/-- The function `J` is the transport `R`, whose points are given by their coordinates. -/
def IsSame (J : Γ → UpperHalfSpace3 → E ≃L[ℝ] E) (R : Γ → Space → E →L[ℝ] E) : Prop :=
  ∀ γ p, R γ p.toEuclidean = J γ p

/-- Every transport is a function with invertible values. -/
theorem exists_isSame {R : Γ → Space → E →L[ℝ] E} (hR : IsTransport R) : ∃ J, IsSame J R :=
  ⟨fun γ p => ContinuousLinearEquiv.equivOfInverse (R γ p.toEuclidean)
    (R γ⁻¹ (chartMap γ.1 p.toEuclidean)) (hR.inv_apply γ (toEuclidean_mem_upperHalf p)) fun x => by
      have hv := toEuclidean_mem_upperHalf p
      have h := hR.inv_apply γ⁻¹ (mapsTo_chartMap γ.1 hv) x
      rwa [inv_inv, Subgroup.coe_inv, chartMap_inv_apply _ hv] at h, fun _ _ => rfl⟩

namespace IsSame

variable {J : Γ → UpperHalfSpace3 → E ≃L[ℝ] E} {R : Γ → Space → E →L[ℝ] E} (h : IsSame J R)

include h

/-- The values at a vector of the fibre. -/
theorem apply_eq (γ : Γ) (p : UpperHalfSpace3) (x : E) : J γ p x = R γ p.toEuclidean x := by
  rw [h γ p]
  rfl

/-- **Transports are unitary automorphy factors.** -/
theorem isTransport_iff : IsTransport R ↔ IsUnitaryFactor 𝓘(ℝ, Space) J := by
  constructor
  · refine fun hR => ⟨⟨fun γ => ?_, fun γ δ p x => ?_⟩, fun γ p x => ?_⟩
    · simp only [← h γ _]
      exact contMDiff_comp_toEuclidean_iff.2 (hR.contDiffOn γ)
    · rw [h.apply_eq, h.apply_eq, h.apply_eq, hR.map_mul γ δ _ (toEuclidean_mem_upperHalf p),
        chartMap_toEuclidean]
      rfl
    · rw [h.apply_eq, hR.norm_map γ _ (toEuclidean_mem_upperHalf p)]
  · refine fun hJ => ⟨fun γ v hv x => ?_, fun γ δ v hv x => ?_, fun v hv x => ?_, fun γ => ?_⟩
    · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
      rw [← h.apply_eq, hJ.2]
    · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
      rw [← h.apply_eq, ← h.apply_eq, chartMap_toEuclidean, ← h.apply_eq, hJ.1.2]
      rfl
    · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
      have e := hJ.1.2 1 1 p x
      rw [mul_one, one_smul] at e
      rw [← h.apply_eq]
      exact ((J 1 p).injective e).symm
    · refine contMDiff_comp_toEuclidean_iff.1 ?_
      simp only [h γ]
      exact hJ.1.1 γ

/-- **Invariant fields are automorphic maps.** -/
theorem isInvariantField_iff (f : Space → E) :
    IsInvariantField R f ↔ IsAutomorphic J fun p => f p.toEuclidean := by
  refine forall_congr' fun γ => ⟨fun hf p => ?_, fun hf v hv => ?_⟩
  · rw [h.apply_eq, ← hf _ (toEuclidean_mem_upperHalf p), chartMap_toEuclidean]
    rfl
  · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    rw [← h.apply_eq, ← hf p, chartMap_toEuclidean]
    rfl

/-- **The pullback of a field is the slash action.** -/
theorem pullField_toEuclidean (hR : IsTransport R) (γ : Γ) (f : Space → E) (p : UpperHalfSpace3) :
    pullField R γ f p.toEuclidean = slash J γ (fun p => f p.toEuclidean) p := by
  have hv := toEuclidean_mem_upperHalf p
  have e := hR.inv_apply γ⁻¹ (mapsTo_chartMap γ.1 hv) (f (chartMap γ.1 p.toEuclidean))
  rw [inv_inv, Subgroup.coe_inv, chartMap_inv_apply _ hv, h γ p] at e
  rw [slash, ContinuousLinearEquiv.eq_symm_apply]
  refine e.trans ?_
  rw [chartMap_toEuclidean]
  rfl

/-- **The sum of all pullbacks is the Poincaré series** of the trivial subgroup at a point exactly
when only finitely many elements of the group carry it to a point where the field is not `0`, or the
series is `0`. -/
theorem periodise_eq_iff (hR : IsTransport R) (f : Space → E) (p : UpperHalfSpace3) :
    periodise R f p.toEuclidean = poincareSeries J ⊥ (fun p => f p.toEuclidean) p ↔
      {γ : Γ | f (γ • p).toEuclidean ≠ 0}.Finite ∨
        poincareSeries J ⊥ (fun p => f p.toEuclidean) p = 0 := by
  have hs : {γ : Γ | f (γ • p).toEuclidean ≠ 0} =
      Function.support fun γ => slash J γ (fun p => f p.toEuclidean) p := by
    ext γ
    simp [slash]
  rw [periodise, if_pos (toEuclidean_mem_upperHalf p), hs, poincareSeries,
    tsum_out_rightRel_bot fun γ => slash J γ (fun p => f p.toEuclidean) p]
  simp only [h.pullField_toEuclidean hR]
  by_cases hf : (Function.support fun γ => slash J γ (fun p => f p.toEuclidean) p).Finite
  · simp [hf, tsum_eq_finsum hf]
  · simp [hf, finsum_of_infinite_support hf, eq_comm]

/-- For a field with compact support and a group that acts properly discontinuously, as in the
proofs, the sum of all pullbacks is the Poincaré series everywhere. -/
theorem periodise_toEuclidean [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] (hR : IsTransport R)
    {f : Space → E} {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf)
    (hf : ∀ v ∉ K, f v = 0) (p : UpperHalfSpace3) :
    periodise R f p.toEuclidean = poincareSeries J ⊥ (fun p => f p.toEuclidean) p := by
  refine (h.periodise_eq_iff hR f p).2 (Or.inl ((finite_chartMap_mem (Γ := Γ)
    (isCompact_singleton (x := p.toEuclidean))
    (singleton_subset_iff.2 (toEuclidean_mem_upperHalf p)) hK hKu).subset fun γ hγ => ?_))
  refine ⟨_, rfl, by_contra fun h => hγ ?_⟩
  rw [chartMap_toEuclidean] at h
  exact hf _ h

end IsSame

end Published2.Links.Automorphy
