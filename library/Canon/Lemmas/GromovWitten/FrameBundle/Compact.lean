/-
The space of subspaces up to a finite group is a compact Hausdorff space.
-/
import Canon.Lemmas.GromovWitten.FrameBundle.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The space of subspaces up to a group is compact

## Main results

* `GromovWitten.FrameSpace.t2Space`, `GromovWitten.FrameSpace.compactSpace`.
-/

open Set Topology Filter

noncomputable section

namespace GromovWitten

variable {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Group Γ]
  (ρ : Γ →* (W ≃L[ℂ] W)) {v : ℕ}

omit [Group Γ] in
/-- An injective map has a left inverse. -/
theorem exists_leftInverse (F : InjectiveMap W v) :
    ∃ R : W →L[ℂ] (Fin v → ℂ), ∀ y, R (F.1 y) = y := by
  obtain ⟨R, hR⟩ := (F.1 : (Fin v → ℂ) →ₗ[ℂ] W).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 F.2)
  exact ⟨LinearMap.toContinuousLinearMap R, LinearMap.congr_fun hR⟩

/-- An injective endomorphism is invertible. -/
theorem exists_equiv {A : (Fin v → ℂ) →L[ℂ] (Fin v → ℂ)} (hA : Function.Injective A) :
    ∃ A' : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ), ∀ y, A' y = A y :=
  ⟨(LinearEquiv.ofInjectiveEndo (A : (Fin v → ℂ) →ₗ[ℂ] (Fin v → ℂ)) hA).toContinuousLinearEquiv,
    fun _ => rfl⟩

namespace FrameSpace

variable {κ : Type} [IsEmpty κ]

/-- **The space of subspaces** up to a finite group is a Hausdorff space. -/
theorem t2Space [Finite Γ] : T2Space (FrameSpace ρ v κ) := by
  refine (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk ρ v κ)).2 ?_
  rw [show {q : (InjectiveMap W v × (κ → Fin v → ℂ)) × (InjectiveMap W v × (κ → Fin v → ℂ)) |
      mk ρ q.1.1 q.1.2 = mk ρ q.2.1 q.2.2} = ⋃ γ : Γ, {q | ∃ A : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ),
        ∀ y, ρ γ (q.1.1.1 y) = q.2.1.1 (A y)} by
    ext q
    rw [mem_iUnion]
    exact mk_eq_mk_iff.trans (exists_congr fun γ => exists_congr fun A =>
      and_iff_left fun k => isEmptyElim k)]
  refine isClosed_iUnion_of_finite fun γ =>
    isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
  obtain ⟨R, hR⟩ := exists_leftInverse q.2.1
  let T : (InjectiveMap W v × (κ → Fin v → ℂ)) × (InjectiveMap W v × (κ → Fin v → ℂ)) →
      ((Fin v → ℂ) →L[ℂ] (Fin v → ℂ)) := fun p => R.comp p.2.1.1
  have hT : Continuous T := by fun_prop
  have hTq : T q = 1 := ContinuousLinearMap.ext hR
  let Φ : (InjectiveMap W v × (κ → Fin v → ℂ)) × (InjectiveMap W v × (κ → Fin v → ℂ)) →
      ((Fin v → ℂ) →L[ℂ] W) := fun p => (ρ γ : W →L[ℂ] W).comp p.1.1.1 -
        p.2.1.1.comp ((Ring.inverse (T p)).comp (R.comp ((ρ γ : W →L[ℂ] W).comp p.1.1.1)))
  have hΦ : ContinuousAt Φ q := by
    have h1 : ContinuousAt (Ring.inverse ∘ T) q := .comp (by
      rw [hTq]
      exact NormedRing.inverse_continuousAt 1) hT.continuousAt
    have h2 : ContinuousAt (fun p : (InjectiveMap W v × (κ → Fin v → ℂ)) ×
        (InjectiveMap W v × (κ → Fin v → ℂ)) => p.2.1.1) q := by fun_prop
    have h3 : ContinuousAt (fun p : (InjectiveMap W v × (κ → Fin v → ℂ)) ×
        (InjectiveMap W v × (κ → Fin v → ℂ)) => (ρ γ : W →L[ℂ] W).comp p.1.1.1) q := by fun_prop
    exact h3.sub (h2.clm_comp (h1.clm_comp (continuousAt_const.clm_comp h3)))
  have h0 : Φ q ≠ 0 := fun h0 => by
    have h1 : ∀ y, ρ γ (q.1.1.1 y) = q.2.1.1 (R (ρ γ (q.1.1.1 y))) := fun y => by
      have h2 := sub_eq_zero.1 (DFunLike.congr_fun h0 y)
      rw [hTq, Ring.inverse_one] at h2
      exact h2
    obtain ⟨A, hA⟩ := exists_equiv (A := R.comp ((ρ γ : W →L[ℂ] W).comp q.1.1.1))
      fun y y' h => q.1.1.2 ((ρ γ).injective
        ((h1 y).trans ((congrArg q.2.1.1 h).trans (h1 y').symm)))
    exact hq ⟨A, fun y => (h1 y).trans (congrArg q.2.1.1 (hA y).symm)⟩
  have hu : ∀ᶠ p in 𝓝 q, IsUnit (T p) :=
    hT.continuousAt.eventually (by
      rw [hTq]
      exact Units.isOpen.mem_nhds isUnit_one)
  filter_upwards [hΦ.eventually_ne h0, hu] with p hp hpu ⟨A, hA⟩
  refine hp (ContinuousLinearMap.ext fun y => sub_eq_zero.2 ?_)
  have h1 : Ring.inverse (T p) (R (ρ γ (p.1.1.1 y))) = A y := by
    rw [hA]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hpu) (A y)
  exact (hA y).trans (congrArg p.2.1.1 h1.symm)

/-- **The space of subspaces** up to a group is compact. -/
theorem compactSpace : CompactSpace (FrameSpace ρ v κ) := by
  let e : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) := .ofFinrankEq (by simp)
  let f : (Fin v → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin v) := .ofFinrankEq (by simp)
  let S : Set ((Fin v → ℂ) →L[ℂ] W) := {G | ∀ y, ‖e (G y)‖ = ‖f y‖}
  have hSi : ∀ G ∈ S, Function.Injective G := fun G hG =>
    (injective_iff_map_eq_zero G).2 fun y hy => by
      have h := hG y
      rw [hy, map_zero, norm_zero, eq_comm, norm_eq_zero] at h
      exact f.map_eq_zero_iff.1 h
  have : ProperSpace ((Fin v → ℂ) →L[ℂ] W) := FiniteDimensional.proper ℂ _
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [S, ofPred_forall]
      exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const
    · let e' : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →L[ℂ] W := e.symm
      let f' : (Fin v → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin v) := f
      refine isBounded_iff_forall_norm_le.2 ⟨‖e'‖ * ‖f'‖, fun G hG =>
        G.opNorm_le_bound (by positivity) fun y => ?_⟩
      calc ‖G y‖ = ‖e' (e (G y))‖ := congrArg norm (e.symm_apply_apply _).symm
        _ ≤ ‖e'‖ * ‖f' y‖ := (e'.le_opNorm _).trans_eq (congrArg _ (hG y))
        _ ≤ ‖e'‖ * ‖f'‖ * ‖y‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (f'.le_opNorm y) (norm_nonneg _)
  have := isCompact_iff_compactSpace.1 hS
  let φ : S → FrameSpace ρ v κ := fun G => mk ρ ⟨G.1, hSi G.1 G.2⟩ fun k => isEmptyElim k
  have hφ : Continuous φ := (isOpenQuotientMap_mk ρ v κ).continuous.comp
    ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)
  refine Function.Surjective.compactSpace hφ fun x => ?_
  obtain ⟨F, y, rfl⟩ := exists_mk x
  let L : (Fin v → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) := e.toLinearMap ∘ₗ F.1
  let i : (Fin v → ℂ) ≃ₗ[ℂ] L.range := .ofInjective L (e.injective.comp F.2)
  have hv : Module.finrank ℂ L.range = v := i.finrank_eq.symm.trans (by simp)
  let b : L.range ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin v) :=
    ((stdOrthonormalBasis ℂ L.range).reindex (finCongr hv)).repr
  let G : (Fin v → ℂ) →L[ℂ] W := LinearMap.toContinuousLinearMap
    (e.symm.toLinearMap ∘ₗ L.range.subtype ∘ₗ b.symm.toLinearMap ∘ₗ f.toLinearMap)
  have hG : ∀ y, e (G y) = b.symm (f y) := fun y => e.apply_symm_apply _
  let A : (Fin v → ℂ) ≃ₗ[ℂ] (Fin v → ℂ) :=
    f.toLinearEquiv.trans (b.symm.toLinearEquiv.trans i.symm)
  refine ⟨⟨G, fun y => (congrArg norm (hG y)).trans (b.symm.norm_map (f y))⟩,
    mk_eq_mk_iff.2 ⟨1, A.toContinuousLinearEquiv, fun y => ?_, fun k => isEmptyElim k⟩⟩
  rw [map_one]
  exact e.injective ((hG y).trans (congrArg Subtype.val (i.apply_symm_apply (b.symm (f y)))).symm)

end FrameSpace

end GromovWitten
