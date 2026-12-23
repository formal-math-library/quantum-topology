/-
Hamiltonian isotopies move exact submanifolds through exact submanifolds.
-/
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Hamiltonian isotopies are exact motions

The flow of a Hamiltonian with compact support on a regular fibre is a family of diffeomorphisms of
every manifold that is embedded with the fibre as its image.  It moves an exact Lagrangian
submanifold through exact submanifolds.

## Main result

* `SeidelSmith.exists_isExactMotion`
-/

open EmbeddedKahler Function HeegaardFloer Set
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {L : Set E} {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E}

/-- The flow of a Hamiltonian with compact support moves an exact submanifold through exact
submanifolds. -/
theorem exists_isExactMotion (hY : IsRegularFibre G (range ι)) (hι : IsKahlerEmbedding (d := d) ι)
    {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsHamiltonianFlow (range ι) H Φ) (hLY : L ⊆ range ι)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfθ : ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ f y v = liouvilleForm y v) :
    ∃ F F' : ℝ → M → M, IsExactMotion (d := d) ι F F' (ι ⁻¹' L) ∧
      ∀ r m, ι (F r m) = Φ (Real.smoothTransition r) (ι m) := by
  obtain ⟨H, χ, Θ, hH, hΘ, hΘH, hΦΘ⟩ := hY.exists_isCutoffFlow hΦ
  obtain ⟨K, hK, hKθ⟩ := hY.exists_primitive_flow hH hΘ hΘH
  have hιd := hι.1.contMDiff
  have hinj : Injective ι := hι.1.isEmbedding.injective
  have hmaps : ∀ s t m, ∃ m', ι m' = Θ s t (ι m) := fun s t m => by
    rw [← mem_range, hY.mem_iff, hΘ.map_eq, ← hY.mem_iff]
    exact mem_range_self m
  choose g hg using hmaps
  -- smoothness of the motion
  have hgs : ∀ {a b : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (uncurry fun r => g (a r) (b r)) := fun ha hb => by
    refine FloerAnalysis.MOV.contMDiff_of_smoothEmbedding_comp hι.1 ?_
    have h1 := hΘ.contDiff.contMDiff.comp ((ha.contMDiff.comp contMDiff_fst).prodMk_space
      ((hb.contMDiff.comp contMDiff_fst).prodMk_space (hιd.comp contMDiff_snd)))
    exact h1.congr fun p => hg _ _ _
  have hgg : ∀ s t m, g t s (g s t m) = m := fun s t m => hinj (by
    rw [hg, hg, hΘ.trans, hΘ.self])
  -- the chain rule
  have hch : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : E → V},
      Differentiable ℝ u → ∀ (m : M) (v : Fin d → ℂ),
      (show V from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) (fun m => u (ι m)) m v) =
        fderiv ℝ u (ι m) (differentialAt ι m v) := fun {V} _ _ {u} hu m v => by
    have h1 := mfderiv_comp m (hu (ι m)).mdifferentiableAt ((hιd m).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    exact congrArg (fun T : (Fin d → ℂ) →L[ℝ] V => T v) h1
  have hφ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨fun r => g 0 (Real.smoothTransition r), fun r => g (Real.smoothTransition r) 0,
    ⟨hgs contDiff_const hφ, hgs hφ contDiff_const, fun r m => hgg _ _ m, fun r m => hgg _ _ m,
      fun r m => f (ι m) + K (Real.smoothTransition r) (ι m), ?_, fun r _ m hm v hv => ?_⟩,
    fun r m => ?_⟩
  · have h1 := hK.contMDiff.comp
      ((hφ.contMDiff.comp contMDiff_fst).prodMk_space (hιd.comp contMDiff_snd))
    exact (hf.contMDiff.comp (hιd.comp contMDiff_snd)).add h1
  · set s := Real.smoothTransition r
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
    have hv' := differentialAt_mem_tangent hι hv
    have h1 : Differentiable ℝ (Θ 0 s) := (hΘ.contDiff.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp)
    have h2 : Differentiable ℝ (K s) := (hK.comp (contDiff_prodMk_right s)).differentiable (by simp)
    have h3 : differentialAt (d := d) (fun m => ι (g 0 s m)) m v =
        fderiv ℝ (Θ 0 s) (ι m) (differentialAt ι m v) := by
      simp only [hg]
      exact hch h1 m v
    have h4 : derivAt (fun m => f (ι m) + K s (ι m)) m v =
        fderiv ℝ (fun y => f y + K s y) (ι m) (differentialAt ι m v) :=
      hch ((hf.differentiable (by simp)).add h2) m v
    rw [h3, h4, hg, fderiv_fun_add (hf.differentiable (by simp) _) (h2 _), add_apply,
      hfθ _ hm _ hv', ← hKθ s hs _ (hLY hm) _ (Submodule.span_mono (tangentConeAt_mono hLY) hv')]
    ring
  · rw [hg, hΦΘ _ (mem_range_self m) _
      ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩]

end SeidelSmith
