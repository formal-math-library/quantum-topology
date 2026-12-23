/-
Sequences of discs with a subsequence that converges to a broken strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.ChainLimit
import Canon.Lemmas.Links2.Proofs.HolomorphicStrip.Solution
import Canon.Published2.BrokenStrip

/-!
# Sequences of discs with a subsequence that converges to a broken strip

The proofs on compactness use sequences of discs, read as maps of the strip, with a subsequence that
converges to a chain of holomorphic strips, `FloerAnalysis.HasChainSubseq`.  They measure the
convergence in a metric space in which the target is embedded.  It does not depend on the embedding:
it is the official convergence of a subsequence to a broken holomorphic strip,
`Published2.BrokenStrip.HasBrokenLimit`, for paths in the space of the maps of `[0, 1]`.

## Main results

* `Published2.Links.BrokenTrajectory.hasChainSubseq_iff_hasBrokenLimit`: the two notions agree.
-/

open Filter Set Metric Topology FloerAnalysis HeegaardFloer Published2.HolomorphicStrip
open scoped Manifold ContDiff

namespace Published2.Links.BrokenTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [MetricSpace W] {T₁ T₀ : Set X}
  {e : X → W} {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)}

/-- **Chain subsequences.**  Let `J` be a path of almost complex structures and `e` an embedding of
the target in a metric space.  A sequence of discs has a chain subsequence in the sense of the
proofs exactly if a subsequence converges to a broken trajectory in the official sense, whose
components are official holomorphic strips and whose points lie in both tori. -/
theorem hasChainSubseq_iff (he : IsEmbedding e) (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) :
    HasChainSubseq T₁ T₀ e J u ↔ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (k : ℕ) (g : Fin (k + 1) → X) (w : Fin k → ℝ × ℝ → X)
        (hw : ∀ i, IsStripOn 𝓘(ℝ, E) J T₁ T₀ (Icc 0 1 ×ˢ univ) (w i)), (∀ j, g j ∈ T₁ ∩ T₀) ∧
          BrokenTrajectory.ConvergesToBroken (fun _ => univ)
            (fun n => levels (StripDisc.continuousOn_stripForm (u (σ n)))) (fun j => .const _ (g j))
            fun i => levels (hw i).2.1.continuousOn := by
  have hc {f : ℝ × ℝ → X} (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) :
      ContinuousOn (fun z => e (f z)) (Icc 0 1 ×ˢ univ) := he.continuous.comp_continuousOn hf
  have key (σ : ℕ → ℕ) (k : ℕ) (g : Fin (k + 1) → X) (w : Fin k → ℝ × ℝ → X)
      (hw : ∀ i, ContinuousOn (w i) (Icc 0 1 ×ˢ univ)) :
      ((∀ i, ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ g i.castSucc) ∧ ∃ c,
        IsChainLimit (fun n z => e (stripForm (u (σ n)) z)) k (e ∘ g) (fun i z => e (w i z)) c) ↔
      BrokenTrajectory.ConvergesToBroken (fun _ => univ)
        (fun n => levels (StripDisc.continuousOn_stripForm (u (σ n)))) (fun j => .const _ (g j))
        fun i => levels (hw i) := by
    have h := exists_isChainLimit_iff (p := e ∘ g)
      (fun n => hc (StripDisc.continuousOn_stripForm (u (σ n)))) fun i => hc (hw i)
    simp only [Function.comp_apply, he.injective.ne_iff] at h
    exact h.trans (convergesToBroken_comp_iff (g := fun j => .const _ (g j))
      (u := fun n => levels (StripDisc.continuousOn_stripForm (u (σ n))))
      (w := fun i => levels (hw i)) (ContinuousMap.isEmbedding_postcomp ⟨e, he.continuous⟩ he))
  have hD : univ ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) = Icc 0 1 ×ˢ univ := univ_inter _
  have hs (w : ℝ × ℝ → X) : IsStripSolution T₀ T₁ (fun z => J z.1) univ w ↔
      IsStripOn 𝓘(ℝ, E) J T₁ T₀ (Icc 0 1 ×ˢ univ) w := by
    rw [HolomorphicStrip.isStripSolution_iff hJ isOpen_univ, hD]
  constructor
  · rintro ⟨σ, k, g, w, c, hσ, hg, hw, hlim⟩
    exact ⟨σ, hσ, k, g, w, fun i => (hs _).1 (hw i).1, hg,
      (key σ k g w _).1 ⟨fun i => (hw i).2, c, hlim⟩⟩
  · rintro ⟨σ, hσ, k, g, w, hw, hg, hlim⟩
    obtain ⟨hne, c, h⟩ := (key σ k g w _).2 hlim
    exact ⟨σ, k, g, w, c, hσ, hg, fun i => ⟨(hs _).2 (hw i), hne i⟩, h⟩

/-- A path in the space of the maps of `[0, 1]`, read as a map of the strip, is near a constant map
for late or early times if the path is. -/
theorem tendsto_strip {w : ℝ → C(unitInterval, X)} {x : X} {l : Filter ℝ}
    (h : Tendsto w l (𝓝 (.const _ x))) (S : Set (ℝ × ℝ)) :
    Tendsto (fun p : ℝ × ℝ => w p.2 (projIcc 0 1 zero_le_one p.1)) (comap Prod.snd l ⊓ 𝓟 S)
      (𝓝 x) := by
  refine tendsto_nhds.2 fun V hV hx => mem_inf_of_left ⟨_, h ((ContinuousMap.isOpen_setOfPred_mapsTo
    isCompact_univ hV).mem_nhds fun _ _ => hx), fun p hp => hp (mem_univ _)⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Only the values on its domain matter for a holomorphic strip. -/
theorem isStripOn_of_eqOn {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → X} (h : EqOn f g S)
    (hf : IsStripOn 𝓘(ℝ, E) J T₁ T₀ S f) : IsStripOn 𝓘(ℝ, E) J T₁ T₀ S g := by
  refine ⟨hf.1, hf.2.1.congr h.symm, fun p hp => ?_⟩
  have h' := hf.2.2 p hp
  rwa [mfderivWithin_congr h (h hp), h hp] at h'

/-- **Chain subsequences.**  For a path `J` of almost complex structures and an embedding `e` of the
target in a metric space, a sequence of discs has a chain subsequence in the sense of the proofs
exactly if a subsequence converges to a broken holomorphic strip in the official sense. -/
theorem hasChainSubseq_iff_hasBrokenLimit (he : IsEmbedding e)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) : HasChainSubseq T₁ T₀ e J u ↔
      BrokenStrip.HasBrokenLimit 𝓘(ℝ, E) J T₁ T₀
        fun n => levels (StripDisc.continuousOn_stripForm (u n)) := by
  rw [hasChainSubseq_iff he hJ]
  refine exists_congr fun σ => and_congr_right fun _ => exists_congr fun k => exists_congr fun g =>
    ⟨?_, ?_⟩
  · rintro ⟨w, hw, hg, h⟩
    refine ⟨fun i => levels (hw i).2.1.continuousOn, hg, fun i => ⟨isStripOn_of_eqOn
      (fun p hp => ?_) (hw i), tendsto_strip (h.2.1 i).2.1 _, tendsto_strip (h.2.1 i).2.2 _⟩, h⟩
    rw [levels_apply, projIcc_of_mem _ hp.1]
  · rintro ⟨w, hg, hw, h⟩
    refine ⟨fun i p => w i p.2 (projIcc 0 1 zero_le_one p.1), fun i => (hw i).1, hg, ?_⟩
    have hw' (i : Fin k) : ⇑(levels (hw i).1.2.1.continuousOn) = w i := by
      ext t s
      rw [levels_apply, projIcc_val]
    exact (congrArg (BrokenTrajectory.ConvergesToBroken _ _ _) (funext hw')).mpr h

end Published2.Links.BrokenTrajectory
