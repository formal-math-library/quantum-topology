/-
Weak gradients of functions supported in the open set where they are known.
-/
import Canon.Lemmas.Gauge.NahmPole.WeakChain
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.DiracSystem.WeakDeriv

/-!
# Extension of weak gradients by zero and pairing with vector test functions

A function with a weak gradient on an open set `O` that vanishes, with its gradient, off a closed
set `S` has this weak gradient on every open set `U` with `S ∩ U ⊆ O`.  Tested against functions
with values in an inner product space it gives the weak derivatives of the systems of Dirac type.

## Main results

* `KapustinWitten.IsWeakGradientOn.extend`: the extension by zero.
* `KapustinWitten.IsWeakGradientOn.integral_inner`: the pairing with vector test functions.
* `KapustinWitten.IsWeakGradientOn.hasWeakDeriv`: compactly supported functions.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten

namespace IsWeakGradientOn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O U S : Set Coord}
  {f : Coord → V} {g : Fin 4 → Coord → V}

/-- **Extension by zero.**  A weak gradient on `O` of a function that vanishes with it off a
closed set `S` is one on `U` as soon as `S ∩ U` lies in `O`. -/
theorem extend (hO : IsOpen O) (h : IsWeakGradientOn O f g) (hS : IsClosed S)
    (hSU : S ∩ U ⊆ O) (hf : ∀ z ∉ S, f z = 0) (hg : ∀ μ, ∀ z ∉ S, g μ z = 0) :
    IsWeakGradientOn U f g := by
  intro χ hχ hc hs μ
  obtain ⟨θ, hθ, -, hθO, -, W, hW, hSW, hθ1⟩ :=
    DiracSystem.exists_cutoff (hc.isCompact.inter_right hS) hO
      fun z hz => hSU ⟨hz.2, hs hz.1⟩
  have ht : tsupport (fun z => θ z * χ z) ⊆ O := tsupport_mul_subset_left.trans hθO
  have key := h (fun z => θ z * χ z) (hθ.mul hχ) hc.mul_left ht μ
  have e1 : ∀ z, fderiv ℝ (fun w => θ w * χ w) z (Pi.single μ 1) • f z =
      fderiv ℝ χ z (Pi.single μ 1) • f z := fun z => by
    by_cases hzS : z ∈ S
    · by_cases hzχ : z ∈ tsupport χ
      · have he : (fun w => θ w * χ w) =ᶠ[𝓝 z] χ := by
          filter_upwards [hW.mem_nhds (hSW ⟨hzχ, hzS⟩)] with w hw
          rw [hθ1 w hw, one_mul]
        rw [he.fderiv_eq]
      · have hz2 : z ∉ tsupport fun w => θ w * χ w := fun h' =>
          hzχ (tsupport_mul_subset_right h')
        rw [fderiv_of_notMem_tsupport ℝ hz2, fderiv_of_notMem_tsupport ℝ hzχ]
    · simp [hf z hzS]
  have e2 : ∀ z, (θ z * χ z) • g μ z = χ z • g μ z := fun z => by
    by_cases hzS : z ∈ S
    · by_cases hzχ : z ∈ tsupport χ
      · rw [hθ1 z (hSW ⟨hzχ, hzS⟩), one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hzχ]
    · simp [hg μ z hzS]
  simpa only [e1, e2] using key

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f' : Coord → F} {g' : Fin 4 → Coord → F}

/-- **Pairing with vector test functions.** -/
theorem integral_inner (h : IsWeakGradientOn O f' g') (hf : LocallyIntegrableOn f' O)
    (hg : ∀ μ, LocallyIntegrableOn (g' μ) O) {ψ : Coord → F} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) (μ : Fin 4) :
    ∫ z, ⟪fderiv ℝ ψ z (Pi.single μ 1), f' z⟫ = -∫ z, ⟪ψ z, g' μ z⟫ := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set b := stdOrthonormalBasis ℝ F
  set p : Fin (Module.finrank ℝ F) → Coord → ℝ := fun k z => ⟪b k, ψ z⟫
  have hp : ∀ k, ContDiff ℝ ∞ (p k) := fun k => contDiff_const.inner ℝ hψ
  have hpc : ∀ k, HasCompactSupport (p k) := fun k =>
    hψc.comp_left (g := fun x => ⟪b k, x⟫) (inner_zero_right _)
  have hps : ∀ k, tsupport (p k) ⊆ O := fun k =>
    (closure_mono (Function.support_subset_iff'.2 fun z hz => by
      simp [p, Function.notMem_support.1 hz])).trans hψO
  have hdp : ∀ k z, fderiv ℝ (p k) z (Pi.single μ 1) = ⟪b k, fderiv ℝ ψ z (Pi.single μ 1)⟫ :=
    fun k z => by
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) ((hψ.differentiable (by simp)) z)]
    simp
  have i1 : ∀ k, Integrable fun z => fderiv ℝ (p k) z (Pi.single μ 1) • f' z := fun k =>
    integrable_test_smul (((hp k).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hpc k).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (hps k)) hf
  have i2 : ∀ k, Integrable fun z => p k z • g' μ z := fun k =>
    integrable_test_smul (hp k).continuous (hpc k) (hps k) (hg μ)
  have hsum : ∀ x y : F, ⟪x, y⟫ = ∑ k, ⟪b k, ⟪b k, x⟫ • y⟫ := fun x y => by
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_smul_right, real_inner_comm (b k) x]
  calc ∫ z, ⟪fderiv ℝ ψ z (Pi.single μ 1), f' z⟫
      = ∫ z, ∑ k, ⟪b k, fderiv ℝ (p k) z (Pi.single μ 1) • f' z⟫ :=
        integral_congr_ae (Eventually.of_forall fun z => by simp only [hdp]; exact hsum _ _)
    _ = ∑ k, ⟪b k, ∫ z, fderiv ℝ (p k) z (Pi.single μ 1) • f' z⟫ := by
        rw [integral_finsetSum _ fun k _ => (i1 k).const_inner _]
        exact Finset.sum_congr rfl fun k _ => _root_.integral_inner (i1 k) _
    _ = -∑ k, ⟪b k, ∫ z, p k z • g' μ z⟫ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          rw [h (p k) (hp k) (hpc k) (hps k) μ, inner_neg_right]
    _ = -∫ z, ⟪ψ z, g' μ z⟫ := by
        congr 1
        rw [Finset.sum_congr rfl fun k _ => (_root_.integral_inner (i2 k) (b k)).symm,
          ← integral_finsetSum _ fun k _ => (i2 k).const_inner _]
        exact integral_congr_ae (Eventually.of_forall fun z => (hsum _ _).symm)

/-- A weak gradient on `O` of a function that vanishes with it off a compact subset of `O` gives
the weak derivatives along the coordinate vectors on the whole space. -/
theorem hasWeakDeriv (hO : IsOpen O) (h : IsWeakGradientOn O f' g') {K : Set Coord}
    (hK : IsCompact K) (hKO : K ⊆ O) (hf0 : ∀ z ∉ K, f' z = 0)
    (hg0 : ∀ μ, ∀ z ∉ K, g' μ z = 0) (hf : MemLp f' 2 volume)
    (hg : ∀ μ, MemLp (g' μ) 2 volume) (μ : Fin 4) :
    DiracSystem.HasWeakDeriv volume f' (Pi.single μ 1) (g' μ) := fun _ hψ hψc =>
  (h.extend hO hK.isClosed (inter_subset_left.trans hKO) hf0 hg0).integral_inner
    ((hf.locallyIntegrable one_le_two).locallyIntegrableOn univ)
    (fun ν => ((hg ν).locallyIntegrable one_le_two).locallyIntegrableOn univ) hψ hψc
    (subset_univ _) μ

end IsWeakGradientOn

end KapustinWitten

end
