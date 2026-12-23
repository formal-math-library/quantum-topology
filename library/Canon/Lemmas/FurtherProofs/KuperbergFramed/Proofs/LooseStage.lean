/-
The stage of a loosely presented framing.
-/
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.AngleCrossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BaseArc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CrossingParameters
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LevelSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SurfaceStage

/-!
# Stages of loosely presented framings

The circles of a Heegaard diagram which presents a framing loosely are smooth circles with other
parameters, and they cross transversally. So the diagram is a stage, with the singular point of the
combing as its marked point.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isStageValue_of_isLooseElement`: the scalar of a loosely
  presented framing is the scalar of a stage.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Kuperberg FloerAnalysis.MOV
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F F' : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {z : End (𝟙_ C)}
  {h : X.carrier → ℝ} {g : ℕ} {α β : Fin g → Circle → X.carrier}
  {χ : EuclideanSpace ℝ (Fin 3) → X.carrier}

/-- **The stage of a loosely presented framing.** -/
theorem exists_isStageValue_of_isLooseElement (hg : 0 < g)
    (hF : Manifold.FramingHomotopic (.ofOther X.orientation) F F')
    (hz : IsLooseElement P (.ofOther X.orientation) F' h α β χ z) :
    ∃ A : Stage X, A.IsAtPoint (χ 0) ∧ IsStageValue P F A z := by
  have hz' := hz
  obtain ⟨hp, θl, ϑl, ψl, θu, ϑu, ψu, hC, c, lower, upper, n, t, ⟨i, j, s, u, hx, -, hall, -, -⟩,
    -⟩ := hz
  have hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    rw [frameGradient, h0] at hi
    exact hi rfl
  have hD := hC.isHeegaardDiagram
  obtain ⟨S, _, _, _, _, ι, hι⟩ := exists_isSurfaceComplexStructure (.ofOther X.orientation)
    hC.contMDiff hreg hD.isHeegaardSplitting
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_forall_mem_Ioo (fun x => (hx x).1) fun x => (hx x).2.1
  obtain ⟨G₁, Θ₁, -, hΘ₁⟩ := hp.lower
  obtain ⟨G₂, Θ₂, -, hΘ₂⟩ := hp.upper
  have hα : ∀ i, ∃ ψ₀, IsCircleRotation F' h (α i) (-1) (ϑl i) (ψl i) (θl i) ψ₀ := fun i => by
    obtain ⟨ψ₀, -, h1, -⟩ := hC.lower i
    exact ⟨ψ₀, h1⟩
  have hβ : ∀ j, ∃ ψ₀, IsCircleRotation F' h (β j) 1 (ϑu j) (ψu j) (θu j) ψ₀ := fun j => by
    obtain ⟨ψ₀, -, h1, -⟩ := hC.upper j
    exact ⟨ψ₀, h1⟩
  choose a ha har haα using fun i => exists_isSmoothEmbedding_of_isFan hΘ₁ (by norm_num)
    hC.contMDiff hreg i (hD.lower_isEmbedding i).injective (hα i).choose_spec.1
    (fun s hs => mfderiv_ne_zero_of_isCircleRotation (hα i).choose_spec hs) hδ
  choose b hb hbr hbβ using fun j => exists_isSmoothEmbedding_of_isFan hΘ₂ (by norm_num)
    hC.contMDiff hreg j (hD.upper_isEmbedding j).injective (hβ j).choose_spec.1
    (fun s hs => mfderiv_ne_zero_of_isCircleRotation (hβ j).choose_spec hs) hδ
  have h0 : h (χ 0) = 0 := by
    have := hp.chart.2.2.2 0
    simpa using this
  have hcross : ∀ i j s t, a i s = b j t → ∃ ε, Manifold3.IsHeegaardCrossing
      (.ofOther X.orientation) {p | h p ≤ 0} {p | 0 ≤ h p} (a i) (b j) s t ε := by
    intro i₀ j₀ s₀ t₀ e
    obtain ⟨z₁, hz₁⟩ := (har i₀).le (mem_range_self s₀)
    obtain ⟨z₂, hz₂⟩ := (hbr j₀).le (mem_range_self t₀)
    obtain ⟨x, hx₁⟩ := hall i₀ j₀ z₁ z₂ (hz₁.trans (e.trans hz₂.symm))
    obtain ⟨hs, hu, hαβ, hn₁, hn₂, -⟩ := hx x
    have hax := haα (i x) _ (le_abs_arg_exp (hδx x).1 hδ)
    have hbx := hbβ (j x) _ (le_abs_arg_exp (hδx x).2 hδ)
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_disjoint (fun i => (ha i).isEmbedding.injective)
      (by simpa only [har] using hD.lower_disjoint) (hax.trans (hx₁.trans hz₁))
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_disjoint (fun j => (hb j).isEmbedding.injective)
      (by simpa only [hbr] using hD.upper_disjoint)
      (hbx.trans (hαβ.symm.trans (hx₁.trans (hz₁.trans e))))
    have hva : frameVelocity F' (a (i x)) (s x) = frameVelocity F' (α (i x)) (s x) :=
      frameVelocity_congr ((isOpen_Ioo.eventually_mem (hδx x).1).mono fun s' hs' =>
        haα _ _ (le_abs_arg_exp hs' hδ)) rfl
    have hvb : frameVelocity F' (b (j x)) (u x) = frameVelocity F' (β (j x)) (u x) :=
      frameVelocity_congr ((isOpen_Ioo.eventually_mem (hδx x).2).mono fun s' hs' =>
        hbβ _ _ (le_abs_arg_exp hs' hδ)) rfl
    refine exists_isHeegaardCrossing_of_isAngle (F := F') (h := h) hι (ha _) (hb _)
      (har _ ▸ hD.lower_subset _) (hbr _ ▸ hD.upper_subset _) e
      (by rw [hva, hax]; exact ((hα (i x)).choose_spec.2.2.2.1 _ hs).1)
      (by rw [hvb, hbx]; exact ((hβ (j x)).choose_spec.2.2.2.1 _ hu).1) fun m hm => ?_
    rw [← hm] at hn₁ hn₂
    have h1 : n x < m := by exact_mod_cast hn₁
    have h2 : m < n x + 1 := by exact_mod_cast hn₂
    omega
  obtain ⟨A, rfl, hAχ, hA₁, hA₂, hAl, hAu⟩ := exists_stage (a := a) (b := b) (p := χ 0) hι hg ha hb
    (fun i u => hD.lower_subset i (har i ▸ mem_range_self u))
    (fun j u => hD.upper_subset j (hbr j ▸ mem_range_self u))
    (by simpa only [har] using hD.lower_disjoint) (by simpa only [hbr] using hD.upper_disjoint)
    (by simpa only [har] using hD.lower_connected.isPreconnected)
    (by simpa only [hbr] using hD.upper_connected.isPreconnected)
    hcross
    (fun i => exists_disc_of_range_eq (hD.lower_isEmbedding i) (ha i).isEmbedding.continuous
      (har i).le (by
        obtain ⟨D, hD1, hD2, -, hD3⟩ := hD.lower_bounds i
        exact ⟨⟨D, hD1.continuous⟩, hD2, hD3⟩))
    (fun j => exists_disc_of_range_eq (hD.upper_isEmbedding j) (hb j).isEmbedding.continuous
      (hbr j).le (by
        obtain ⟨D, hD1, hD2, -, hD3⟩ := hD.upper_bounds j
        exact ⟨⟨D, hD1.continuous⟩, hD2, hD3⟩))
    ⟨h0.le, h0.ge⟩
    (fun i u e => by
      obtain ⟨z, hz⟩ := (har i).le (mem_range_self u)
      exact (hp.off 0 (by simp) i z).1 (e.trans hz.symm))
    (fun j u e => by
      obtain ⟨z, hz⟩ := (hbr j).le (mem_range_self u)
      exact (hp.off 0 (by simp) j z).2 (e.trans hz.symm))
  exact ⟨A, hAχ, F', h, α, β, χ, hF, hA₁, hA₂, by rw [hAl]; simp only [har],
    by rw [hAu]; simp only [hbr], hAχ, hz'⟩

end FurtherProofs.KuperbergFramed
