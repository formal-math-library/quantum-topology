/-
One-forms changed in a chart.
-/
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Forms changed in a chart

A form on the model space that vanishes off a compact subset of the domain of a chart can be added
to a form on the manifold.

## Main results

* `FurtherProofs.TautFoliation.exists_add_in_chart`
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {k : ℕ}

/-- **A form changed in a chart.** -/
theorem exists_add_in_chart {φ : OpenPartialHomeomorph V M}
    (hφ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ.symm φ.target)
    {l : (x : M) → TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ} (hl : Manifold.IsSmoothForm 𝓘(ℝ, V) l)
    {γ : (y : V) → TangentSpace 𝓘(ℝ, V) y [⋀^Fin k]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm 𝓘(ℝ, V) γ)
    {K : Set V} (hK : IsCompact K) (hKφ : K ⊆ φ.source) (h0 : ∀ y ∉ K, γ y = 0) :
    ∃ l' : (x : M) → TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ, Manifold.IsSmoothForm 𝓘(ℝ, V) l' ∧
      (∀ p ∉ φ '' K, l' p = l p ∧
        Manifold.extDeriv 𝓘(ℝ, V) l' p = Manifold.extDeriv 𝓘(ℝ, V) l p) ∧
      ∀ y ∈ φ.source, Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ l' y =
          Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ l y + γ y ∧
        Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ (Manifold.extDeriv 𝓘(ℝ, V) l') y =
          Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ (Manifold.extDeriv 𝓘(ℝ, V) l) y +
            Manifold.extDeriv 𝓘(ℝ, V) γ y := by
  classical
  have hKc : IsClosed (φ '' K) := (hK.image_of_continuousOn (φ.continuousOn.mono hKφ)).isClosed
  have hKt : φ '' K ⊆ φ.target := (image_mono hKφ).trans φ.image_source_eq_target.subset
  set b : (x : M) → TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
    if x ∈ φ.target then Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm γ x else 0 with hb
  have hb1 : ∀ x ∈ φ.target, b x = Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm γ x :=
    fun x hx => if_pos hx
  have hb0 : ∀ x ∉ φ '' K, b x = 0 := fun x hx => by
    by_cases h : x ∈ φ.target
    · rw [hb1 x h]
      ext v
      rw [Manifold.pullback_apply, h0 _ fun h1 => hx ⟨_, h1, φ.right_inv h⟩]
      rfl
    · exact if_neg h
  have hbs : Manifold.IsSmoothForm 𝓘(ℝ, V) b :=
    Manifold.isSmoothForm_of_pullback_on_open φ.open_target hKc hKt hφ' hγ hb1 hb0
  have hd := Manifold.extDeriv_add hl hbs
  have hsymm : ∀ {m : ℕ} (ν : (y : V) → TangentSpace 𝓘(ℝ, V) y [⋀^Fin m]→L[ℝ] ℝ), ∀ y ∈ φ.source,
      Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ (Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm ν) y = ν y :=
    fun {m} ν y hy => by
    have h1 : φ.MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) :=
      ⟨hφ.mdifferentiableOn (by simp), hφ'.mdifferentiableOn (by simp)⟩
    have h2 : ∀ y' : V, y' = y → ∀ v : Fin m → V, ν y' v = ν y v := by
      rintro _ rfl _
      rfl
    ext v
    rw [Manifold.pullback_apply, Manifold.pullback_apply]
    refine (h2 _ (φ.left_inv hy) _).trans (congrArg (ν y) (funext fun i => ?_))
    exact DFunLike.congr_fun (h1.symm_comp_deriv hy) (v i)
  refine ⟨l + b, hl.add hbs, fun p hp => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rw [Pi.add_apply, hb0 p hp, add_zero]
  · refine Manifold.extDeriv_congr_of_eventuallyEq
      (eventually_of_mem (hKc.isOpen_compl.mem_nhds hp) fun q hq => ?_)
    rw [Pi.add_apply, hb0 q hq, add_zero]
  · rw [Manifold.pullback_add, Pi.add_apply, ← hsymm γ y hy]
    congr 1
    ext v
    rw [Manifold.pullback_apply, Manifold.pullback_apply, hb1 _ (φ.map_source hy)]
  · rw [hd, Manifold.pullback_add, Pi.add_apply, ← hsymm (Manifold.extDeriv 𝓘(ℝ, V) γ) y hy]
    congr 1
    ext v
    rw [Manifold.pullback_apply, Manifold.pullback_apply, Manifold.extDeriv_congr_of_eqOn
      φ.open_target hb1 (φ.map_source hy), Manifold.extDeriv_pullback_apply
        (eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hy)) fun q hq =>
          hφ'.contMDiffAt (φ.open_target.mem_nhds hq)) (hγ.differentiableWithinAt _)]

end FurtherProofs.TautFoliation

end
