/-
The framing of a turned gluing is presented by its Heegaard diagram.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ChartInclusion
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.FanInclusion
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedGluing

/-!
# Turned gluings and their diagrams

The circles and the fans of the open book with trivial monodromy are carried to every turned gluing.
So its Heegaard diagram presents its framing.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurnedGluing.isPresented`
-/

open Set Kuperberg
open scoped Manifold ContDiff
open Kuperberg.IsPresentedFraming
open Kuperberg.Integrals.IsFramedValue (IsPresented)

noncomputable section

namespace FurtherProofs.KuperbergHennings.TrivialBookDiagram

variable {n : ℕ} {D : TrivialBookDiagram n} {Ψ : PageIsotopy n} {ε : ℝ}
  {G : D.space.carrier → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {N : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : D.space.carrier → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

/-- A fan depends only on the half of its chart on its own side. -/
theorem isFan_congr {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {B S : Set M} {g : ℕ}
    {γ : Fin g → Circle → M} {σ : ℝ} {e e' Θ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFan F B S γ σ e Θ) (he : ∀ v, 0 ≤ σ * v 2 → e v = e' v) : IsFan F B S γ σ e' Θ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun v hv hv' => (h6 v hv hv').trans (he _ ?_), h7⟩
  have h8 : fanInversion v 2 = (‖v‖ ^ 2)⁻¹ * v 2 := by simp [fanInversion]
  rw [h8, mul_left_comm]
  exact mul_nonneg (by positivity) hv

/-- **The Heegaard diagram of a turned gluing presents its framing**, if the turned framing has a
fan in the upper half of the open book with trivial monodromy. -/
theorem IsTurnedGluing.isPresented (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F)
    (hΘ : ∃ Θ, IsFan (fun y => (G y).trans (D.frame y)) {y | 0 ≤ D.level y} {y | D.level y ≤ 0}
      D.upper 1 (fun q => D.chart (!₂[0, 1 / 2, 0] + q)) Θ) :
    IsPresented N.orientation F {q | k q ≤ 0} {q | 0 ≤ k q} (fun i => j₁ ∘ D.lower i)
      fun j => j₂ ∘ D.upper j := by
  have hε := H.pos
  have hL := H.isLevelGluing
  obtain ⟨J, U, hU, hU', hJ, hinj, ho, hF, hk, hJ₁, hJ₂⟩ := H.exists_inclusion
  have hχU : ∀ v, D.chart v ∈ U := fun v => hU' (D.chart_notMem v)
  have hχ := D.isIndexTwoChart.1
  have hs := isSurfaceChart_comp hJ hinj ho hk hχU hχ
  have hlev : ∀ v, (D.level (D.chart v) ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ D.level (D.chart v) ↔ 0 ≤ v 2) :=
    fun v => by
    rw [← sign_nonpos_iff, hχ.2.2.2 v, sign_nonpos_iff, ← sign_nonneg_iff, hχ.2.2.2 v,
      sign_nonneg_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hc := D.contMDiff_level.continuous
  refine ⟨fun v => J (D.chart v), hs.1, hs.2.1, hs.2.2.1, fun v => ?_, fun v hv i z => ⟨?_, ?_⟩,
    fun v hv => ?_, ?_, ?_⟩
  · simp only [mem_ofPred_eq, hk _ (hχU v)]
    exact hlev v
  · intro he
    change J (D.chart v) = j₁ (D.lower i z) at he
    have h1 : D.level (D.chart v) = 0 := by
      rw [← hk _ (hχU v), he, hL.apply_fst _ (by rw [D.level_lower]; linarith), D.level_lower]
    rw [hJ₁ _ (hχU v) h1.le] at he
    exact (D.chart_ne v hv i z).1 (hL.injOn_fst (by simp [h1, hε]) (by simp [D.level_lower, hε]) he)
  · intro he
    change J (D.chart v) = j₂ (D.upper i z) at he
    have h1 : D.level (D.chart v) = 0 := by
      rw [← hk _ (hχU v), he, hL.apply_snd _ (by rw [D.level_upper]; linarith), D.level_upper]
    rw [hJ₂ _ (hχU v) h1.ge] at he
    exact (D.chart_ne v hv i z).2 (hL.injOn_snd (by simp [h1, hε]) (by simp [D.level_upper, hε]) he)
  · obtain ⟨c, hc0, hc⟩ := D.frame_chart v hv
    refine ⟨c, hc0, (hF _ (hχU v) _).trans ?_⟩
    have h1 := mfderiv_comp v ((hJ _ (hχU v)).mdifferentiableAt (by simp))
      (hχ.1.mdifferentiableAt (by simp))
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) J (D.chart v)) hc).trans ((map_smul _ _ _).trans ?_)
    exact congrArg (c • ·) (DFunLike.congr_fun h1 (modelCombing v)).symm
  · obtain ⟨Θ, hΘ⟩ := hΘ
    refine ⟨j₂ ∘ Θ, isFan_congr (hΘ.map_injOn (G := F) (isOpen_lt continuous_const hc)
      hL.isLocalDiffeomorphAt_snd hL.injOn_snd H.frame_snd (fun y hy => ?_) ?_ (fun y hy => ?_)
      one_ne_zero) fun v hv => ?_⟩
    · exact lt_of_lt_of_le (by linarith) (show 0 ≤ D.level y from hy)
    · refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := hL.exists_snd q (by linarith [show 0 ≤ k q from hq])
        exact ⟨y, (hL.apply_snd y hy).le.trans' hq, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hL.apply_snd y (by linarith [show 0 ≤ D.level y from hy])).ge.trans' hy
    · rw [mem_ofPred_eq, mem_ofPred_eq, hL.apply_snd y hy]
    · refine (hJ₂ _ (hχU _) ((hlev _).2.2 ?_)).symm
      simpa using hv
  · obtain ⟨Θ, hΘ⟩ := D.lower_fan
    refine ⟨j₁ ∘ Θ, isFan_congr (hΘ.map_injOn (G := F) (isOpen_lt hc continuous_const)
      hL.isLocalDiffeomorphAt_fst hL.injOn_fst H.frame_fst (fun y hy => ?_) ?_ (fun y hy => ?_)
      (by norm_num)) fun v hv => ?_⟩
    · exact lt_of_le_of_lt (show D.level y ≤ 0 from hy) (by linarith)
    · refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := hL.exists_fst q (by linarith [show k q ≤ 0 from hq])
        exact ⟨y, (hL.apply_fst y hy).symm.trans_le hq, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hL.apply_fst y (by linarith [show D.level y ≤ 0 from hy])).trans_le hy
    · rw [mem_ofPred_eq, mem_ofPred_eq, hL.apply_fst y hy]
    · refine (hJ₁ _ (hχU _) ((hlev _).1.2 ?_)).symm
      simpa using hv

end FurtherProofs.KuperbergHennings.TrivialBookDiagram
