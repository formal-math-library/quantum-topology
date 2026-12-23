/-
Strict inequalities for a path of structures hold for the paths nearby.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Paths of structures nearby

On a compact set a strict inequality between the non-zero tangent vectors and their images under a
path of endomorphisms, if it is homogeneous, holds for the smooth paths nearby.

## Main results

* `SeidelSmith.eventually_forall_neg`: these inequalities are open.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis.PathSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Inequalities are open.**  A strict quadratic inequality between the non-zero tangent vectors
over a compact set and their images under a path holds for the smooth paths nearby. -/
theorem eventually_forall_neg {Q : Set (EndomorphismPath 𝓘(ℝ, E) X)}
    (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x)) {J₀ : Q} {e : X → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {g : W × W → ℝ} (hg : Continuous g)
    (hg' : ∀ (t : ℝ) a b, g (t • a, t • b) = t ^ 2 * g (a, b)) {C : Set X} (hC : IsCompact C)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
      g (derivAt e x v, derivAt e x (J₀.1 s x v)) < 0) :
    ∀ᶠ J : Q in 𝓝 J₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
      g (derivAt e x v, derivAt e x (J.1 s x v)) < 0 := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hK : IsCompact ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ C) := isCompact_univ.prod hC
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := J₀)
    (P := fun (J : Q) (c : Icc (0 : ℝ) 1 × X) => ∀ v : TangentSpace 𝓘(ℝ, E) c.2, v ≠ 0 →
      g (derivAt e c.2 v, derivAt e c.2 (J.1 c.1 c.2 v)) < 0) fun c hc => ?_
  · exact hev.mono fun J hJ s hs x hx => hJ (⟨s, hs⟩, x) ⟨mem_univ _, hx⟩
  set τ := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c.2 with hτ
  have hmem : c.2 ∈ τ.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) c.2
  have ht : Continuous fun a : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X =>
      g (derivAt e a.2.1 a.2.2, derivAt e a.2.1 (a.1.1.1 a.1.2 a.2.1 a.2.2)) :=
    hg.comp (((continuous_derivAt he).comp continuous_snd).prodMk
      ((continuous_derivAt he).comp (continuous_action hQ)))
  have hS := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := (J₀, c))
    (P := fun (z : Q × (Icc (0 : ℝ) 1 × X)) (u : E) =>
      g (derivAt e z.2.2 (τ.symm z.2.2 u),
        derivAt e z.2.2 (z.1.1 z.2.1 z.2.2 (τ.symm z.2.2 u))) < 0)
    fun u hu => ?_
  · have hb : ∀ᶠ z : Q × (Icc (0 : ℝ) 1 × X) in 𝓝 (J₀, c), z.2.2 ∈ τ.baseSet :=
      (continuous_snd.comp continuous_snd).continuousAt.eventually (τ.open_baseSet.mem_nhds hmem)
    filter_upwards [hS, hb] with z hz hzb v hv
    set u := τ.continuousLinearMapAt ℝ z.2.2 v with hu
    have h1 : τ.symmL ℝ z.2.2 u = v := τ.symmL_continuousLinearMapAt hzb v
    have h2 : u ≠ 0 := fun h => hv (by rw [← h1, h, map_zero])
    have h3 := hz (‖u‖⁻¹ • u) (by simp [norm_smul, h2])
    have h4 : τ.symm z.2.2 (‖u‖⁻¹ • u) = ‖u‖⁻¹ • v := by
      rw [← τ.symmL_apply (R := ℝ) hzb, map_smul, h1]
    rw [h4, map_smul, map_smul, map_smul, hg'] at h3
    exact (pos_iff_neg_of_mul_neg h3).1 (by positivity)
  · have h1 : ContinuousAt (fun z : (Q × (Icc (0 : ℝ) 1 × X)) × E =>
        (((z.1.1, z.1.2.1), ⟨z.1.2.2, τ.symm z.1.2.2 z.2⟩) :
          (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X)) ((J₀, c), u) := by
      refine (by fun_prop : ContinuousAt (fun z : (Q × (Icc (0 : ℝ) 1 × X)) × E =>
        (z.1.1, z.1.2.1)) _).prodMk ?_
      exact ContinuousAt.comp (f := fun z : (Q × (Icc (0 : ℝ) 1 × X)) × E => (z.1.2.2, z.2))
        (τ.continuousOn_symm.continuousAt ((τ.open_baseSet.prod isOpen_univ).mem_nhds
          ⟨hmem, mem_univ _⟩)) (by fun_prop)
    have h2 : τ.symm c.2 u ≠ 0 := fun h0 => by
      have h3 := τ.continuousLinearMapAt_symmL (R := ℝ) hmem u
      rw [τ.symmL_apply (R := ℝ) hmem, h0, map_zero] at h3
      simp [← h3] at hu
    exact (ht.continuousAt.comp h1).eventually (gt_mem_nhds (h c.1 c.1.2 c.2 hc.2 _ h2))

end SeidelSmith
