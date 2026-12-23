/-
The space of subspaces of a representation is compact.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The space of subspaces is compact

The subspaces of dimension `r` of a representation of a finite group, up to the group, form a compact
Hausdorff space: the pairs of frames of one subspace are closed, since they span a space of dimension
`r`, and each subspace has an orthonormal frame.

## Main results

* `GromovWitten.FrameBase` is a compact Hausdorff space.
-/

open Set Topology Filter Module

noncomputable section

namespace GromovWitten

variable {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ]
  {ρ : Γ →* (W →L[ℂ] W)} {r : ℕ}

/-- Pairs of frames of the same subspace are closed. -/
theorem isClosed_setOf_exists_aut (γ : Γ) :
    IsClosed {q : Frame ρ r × Frame ρ r | ∃ g : FrameAut r, ∀ y, ρ γ (q.1.1 y) = q.2.1 (g.1 y)} := by
  let T (q : Frame ρ r × Frame ρ r) : (Fin r → ℂ) × (Fin r → ℂ) →L[ℂ] W :=
    ((ρ γ).comp q.1.1).coprod q.2.1
  have h : Continuous T := by
    refine continuous_clm_apply.2 fun y => ?_
    exact ((ρ γ).continuous.comp ((Frame.continuous_val.comp continuous_fst).clm_apply
      continuous_const)).add ((Frame.continuous_val.comp continuous_snd).clm_apply continuous_const)
  convert ((isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (r + 1)).preimage h).isClosed_compl using 1
  ext q
  refine ⟨fun ⟨g, hg⟩ hr => ?_, fun hr => ?_⟩
  · have h1 : (T q).toLinearMap = q.2.1.toLinearMap ∘ₗ
        (g.1.toLinearMap.coprod LinearMap.id) :=
      LinearMap.ext fun y => (congrArg (· + q.2.1 y.2) (hg y.1)).trans (map_add q.2.1 _ _).symm
    have h2 : ((r + 1 : ℕ) : Cardinal) ≤ r := by
      refine (show ((r + 1 : ℕ) : Cardinal) ≤ LinearMap.rank (T q).toLinearMap from hr).trans ?_
      rw [h1]
      refine (LinearMap.rank_comp_le_left _ _).trans ((LinearMap.rank_le_domain _).trans ?_)
      simp
    exact absurd (Nat.cast_le.1 h2) (by omega)
  · refine Frame.exists_aut (A := (ρ γ).comp q.1.1) ((Frame.injective_rep γ).comp q.1.2) q.2.2 fun y => ?_
    have h1 : LinearMap.range q.2.1.toLinearMap ≤ LinearMap.range (T q).toLinearMap := by
      rintro _ ⟨y, rfl⟩
      exact ⟨(0, y), by simp [T]⟩
    have h2 := Submodule.eq_of_le_of_finrank_le h1 ?_
    · exact h2.ge ⟨(y, 0), by simp [T]⟩
    · rw [LinearMap.finrank_range_of_inj q.2.2, finrank_fin_fun]
      have h3 : LinearMap.rank (T q).toLinearMap < (r + 1 : ℕ) := not_le.1 hr
      rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_lt] at h3
      omega

instance [Finite Γ] : T2Space (FrameBase ρ r) := by
  refine (t2Space_iff_of_isOpenQuotientMap FrameBase.isOpenQuotientMap_mk).2 ?_
  simp only [FrameBase.mk_eq_iff, ofPred_exists]
  exact isClosed_iUnion_of_finite fun γ => by simpa only [ofPred_exists] using isClosed_setOf_exists_aut γ

instance [FiniteDimensional ℂ W] : CompactSpace (FrameBase ρ r) := by
  let θ : W ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ W)) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let e : (Fin r → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin r) := (EuclideanSpace.equiv (Fin r) ℂ).symm
  let K : Set ((Fin r → ℂ) →L[ℂ] W) := {A | ∀ y, ‖θ (A y)‖ = ‖e y‖}
  have hK : IsCompact K := by
    have := FiniteDimensional.proper ℂ ((Fin r → ℂ) →L[ℂ] W)
    refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_iff_forall_norm_le.2
      ⟨‖θ.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖, fun A hA => ?_⟩)
    · rw [show K = ⋂ y, {A | ‖θ (A y)‖ = ‖e y‖} by ext; simp [K]]
      exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const
    · refine A.opNorm_le_bound (by positivity) fun y => ?_
      have h1 := θ.symm.toContinuousLinearMap.le_opNorm (θ (A y))
      have h2 := e.toContinuousLinearMap.le_opNorm y
      rw [hA y] at h1
      refine (le_of_eq_of_le (congrArg norm (θ.symm_apply_apply (A y)).symm) h1).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have hinj : ∀ A ∈ K, Function.Injective A := fun A hA => by
    refine (injective_iff_map_eq_zero A).2 fun y hy => ?_
    have := hA y
    rw [hy, map_zero, norm_zero, eq_comm, norm_eq_zero] at this
    exact e.map_eq_zero_iff.1 this
  have := isCompact_iff_compactSpace.1 hK
  let f : K → FrameBase ρ r := fun A => FrameBase.mk ⟨A.1, hinj _ A.2⟩
  have hf : Continuous f := FrameBase.isOpenQuotientMap_mk.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  refine Function.Surjective.compactSpace hf fun x => ?_
  obtain ⟨A, rfl⟩ := FrameBase.isOpenQuotientMap_mk.surjective x
  let L := LinearMap.range (θ.toContinuousLinearMap.comp A.1).toLinearMap
  have hL : finrank ℂ L = r := by
    have h : Function.Injective (θ.toContinuousLinearMap.comp A.1) := θ.injective.comp A.2
    rw [LinearMap.finrank_range_of_inj h, finrank_fin_fun]
  let b := (stdOrthonormalBasis ℂ L).reindex (finCongr hL)
  let A' : (Fin r → ℂ) →L[ℂ] W := θ.symm.toContinuousLinearMap.comp (L.subtypeL.comp
    (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp e.toContinuousLinearMap))
  have hA' : A' ∈ K := fun y => (congrArg norm (θ.apply_symm_apply _)).trans
    (b.repr.symm.norm_map (e y))
  refine ⟨⟨A', hA'⟩, FrameBase.mk_eq_mk_of_forall_mem fun y => ?_⟩
  obtain ⟨z, hz⟩ := (b.repr.symm (e y)).2
  exact ⟨z, θ.injective (hz.trans (θ.apply_symm_apply _).symm)⟩

end GromovWitten
