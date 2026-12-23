/-
Strips of the plane that are cut out transversally, and strips of open subsets.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FloerApplications.Sutured.SystemRestriction
import Canon.Lemmas.FloerTheory.StripExamples.PlaneBigon

/-!
# Strips of the plane that are cut out

Between the real axis and the unit circle without `-i` the constant strips at the corners are cut
out transversally with index zero and the translates of the bigon with index one.  A strip of an
open subset is cut out when it is in the whole space, with the same index.

## Main results

* `SeidelSmith.isCutOutWithIndex_restrictPath`: strips of open subsets.
* `SeidelSmith.isCutOutWithIndex_const`: the corners of the plane.
* `SeidelSmith.isCutOutWithIndex_bigonDisk`: the bigon of the plane.
-/

open Set Metric Filter HeegaardFloer EmbeddedKahler FarFloer.Sutured PlaneModel
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section OpenSubset

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Whether the operator is the linearised equation depends on the map only on the strip. -/
theorem isLinearization_congr {r r₁ : StripRep d X}
    (hm : ∀ p ∈ HeegaardFloer.strip, r.map p = r₁.map p) (he : r.2 = r₁.2)
    (h : r₁.IsLinearization J) : r.IsLinearization J := by
  intro ξ hξ p hp
  have hev : r.map =ᶠ[𝓝 p] r₁.map := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
    exact hm q ⟨Ioo_subset_Icc_self hq.1, trivial⟩
  have h1 : ∀ z : X, (fun q => r.frameInChart z q (ξ q)) =ᶠ[𝓝 p]
      fun q => r₁.frameInChart z q (ξ q) :=
    fun z => hev.mono fun q hq => DFunLike.congr_fun (frameInChart_congr_map hq he _) _
  have h2 : ∀ z : X, (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) =ᶠ[𝓝 p]
      fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r₁.map q) :=
    fun z => hev.mono fun q hq => congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) hq
  rw [operator_congr_map hev.self_of_nhds he, show r.frame = r₁.frame from congrArg Prod.fst he,
    (h1 _).fderiv_eq, (h2 _).fderiv_eq, hev.self_of_nhds]
  exact h ξ hξ p hp

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **A strip of an open subset is cut out when it is in the whole space.** -/
theorem isCutOutWithIndex_restrictPath {W : TopologicalSpace.Opens X} {Tα Tβ : Set X} {x y : W}
    {u : C(closedBall (0 : ℂ) 1, W)} {ψ : WhitneyClass Tα Tβ (x : X) y} {n : ℕ}
    (h : IsCutOutWithIndex J ψ (inclDisk u) n)
    (hu : IsWhitneyDisk (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) x y u) :
    IsCutOutWithIndex (restrictPath W J) (Quot.mk _ ⟨u, hu⟩) u n := by
  obtain ⟨r₁, b, hr, hmap, hlin, hm, hn, hb⟩ := h
  set r : StripRep d W := (fun p => diskExtension u (stripPoint p), r₁.2)
  have heq : ∀ p ∈ HeegaardFloer.strip, (r.map p : X) = r₁.map p := fun p hp => by
    rw [hmap p hp, MaslovTransport.diskExtension_comp]
    rfl
  refine ⟨r, b, isOver_of_eqOn hr hu rfl heq rfl fun _ _ => rfl, fun _ _ => rfl,
    (isLinearization_inclRep J).1 (isLinearization_congr heq rfl hlin), hm, hn, ?_⟩
  have hop : (inclRep r).operator J = r₁.operator J := by
    funext ξ p
    by_cases hp : p ∈ HeegaardFloer.strip
    · exact operator_congr_map (r := inclRep r) (heq p hp) rfl J ξ
    · simp only [StripRep.operator, if_neg hp]
  rw [← operator_inclRep, hop]
  exact hb

end OpenSubset

/-- **Constants at the corners of the plane are cut out with index zero.** -/
theorem isCutOutWithIndex_const {c : ℂ} (hc : c = -1 ∨ c = 1)
    (hW : IsWhitneyDisk realAxisTorus puncturedCircleTorus (single c) (single c)
      (ContinuousMap.const _ (single c))) :
    IsCutOutWithIndex (d := 1) (complexStructurePath (Fin 1 → ℂ)) (Quot.mk _ ⟨_, hW⟩)
      (ContinuousMap.const _ (single c)) 0 := by
  set r := planeRep (fun _ => c) crossingFrame crossingCoefficient.toFun
  have hend : ∀ σ : ℤˣ, r.HasEnd (single c) σ := fun σ => by
    obtain ⟨l, l', h1, h2, -, h4, h5, h6⟩ := hasEnd_crossingRep σ
    rw [frameInChart_eq_line] at h5
    refine ⟨l, l', h1, h2, ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩, fun n => ?_, ?_, h6⟩
    · obtain ⟨δ, hδ, C, R, h⟩ := h4 n
      refine ⟨δ, hδ, C, R, fun p hp hR => ?_⟩
      simpa [chartAt_self_eq, r, crossingRep] using h p hp hR
    · rw [frameInChart_eq_line]
      exact h5
  have hstrip : ∀ p ∈ HeegaardFloer.strip, diskExtension
      (ContinuousMap.const (closedBall (0 : ℂ) 1) (single c)) (stripPoint p) = single c :=
    fun p _ => by unfold diskExtension; split <;> rfl
  have hover : r.IsSmoothlyOver (Quot.mk _ ⟨_, hW⟩ :
      WhitneyClass realAxisTorus puncturedCircleTorus (single c) (single c)) := by
    refine isSmoothlyOver_planeRep _ hW rfl hstrip contDiffOn_const
      contDiff_crossingFrame.contDiffOn contDiff_const (fun _ _ => Complex.exp_ne_zero _)
      (fun t => ?_) (hend _) (hend _) fun σ => ⟨fun s => crossingFrame (s, 0),
        contDiff_crossingFrame.comp (contDiff_id.prodMk contDiff_const),
        fun n => ⟨1, one_pos, 0, 0, fun p _ _ => by simp [crossingFrame]⟩⟩
    rw [crossingFrame_one, crossingFrame_zero, scalarMul_image_realVectors one_ne_zero,
      scalarMul_image_realVectors (neg_ne_zero.2 Complex.I_ne_zero)]
    rcases hc with rfl | rfl <;>
    · rw [tangentVectors_realAxisTorus (by simp), tangentVectors_puncturedCircleTorus (by simp)
        fun h => by simpa using congrArg Complex.re h]
      simp
  exact ⟨r, noBorder 1, hover.1, fun p hp => (hstrip p hp).symm,
    isLinearization_planeRep (fun _ _ => Complex.exp_ne_zero _)
      (fun p _ => (hasFDerivAt_crossingFrame p).differentiableAt) (fun p _ => by
        rw [(hasFDerivAt_crossingFrame p).fderiv]
        simp [crossingCoefficient]
        ring), rfl, rfl, isFraming_crossingRep⟩

/-- The operator of the bigon is framed by one evaluation. -/
theorem exists_isFraming_bigonRep : ∃ b : StripBorder 1, b.m = 0 ∧ b.n = 1 ∧
    b.IsFraming (bigonRep.operator standardStructure) (stripSections 1) (stripTargets 1)
      (stripForms 1) := by
  set D : (ℝ × ℝ → Fin 1 → ℂ) → ℝ × ℝ → Fin 1 → ℂ := bigonRep.operator standardStructure
  have hD : IsLinearMap ℝ fun ξ : sectionSubmodule 1 => D ξ := isLinearMap_operator bigonRep _
  obtain ⟨hs, hk⟩ := bigon_rigid
  have hv : bigonVelocity ∈ sectionSubmodule 1 := bigonVelocity_mem
  have hv0 : D bigonVelocity = 0 := isTranslationVelocity_bigon.2
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ HeegaardFloer.strip := ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
  have hv1 : (bigonVelocity (0, 0) 0).re = 1 := by simp [bigonVelocity, toSection, h0]
  refine ⟨⟨0, 1, Fin.elim0, fun ξ _ => (ξ (0, 0) 0).re, 0⟩, rfl, rfl, fun j => j.elim0,
    fun _ => ⟨(0, 0), Complex.reCLM.comp coord, h0, rfl⟩, fun _ _ _ _ => rfl,
    fun a ξ _ => funext fun _ => by simp [SingularInstanton.Border.Q], fun f hf w => ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := hs hf
  have hadd : ∀ a : ℝ, D (ξ + a • bigonVelocity) = D ξ := fun a => by
    have h1 := hD.map_add ⟨ξ, hξ⟩ (a • ⟨bigonVelocity, hv⟩)
    rw [hD.map_smul] at h1
    exact h1.trans (by simp [hv0])
  refine ⟨(ξ + (w 0 - (ξ (0, 0) 0).re) • bigonVelocity, Fin.elim0),
    ⟨(sectionSubmodule 1).add_mem hξ ((sectionSubmodule 1).smul_mem _ hv), Prod.ext ?_
      (funext fun i => ?_)⟩, ?_⟩
  · exact (add_zero _).trans (hadd _)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [SingularInstanton.Border.extend, SingularInstanton.Border.Q, SingularInstanton.Border.M,
      hv1]
  · rintro ⟨η, q⟩ ⟨hη, hηe⟩
    have h1 : D η = D ξ := (add_zero _).symm.trans (congrArg Prod.fst hηe)
    have h2 : (η (0, 0) 0).re = w 0 := by
      simpa [SingularInstanton.Border.extend, SingularInstanton.Border.Q,
        SingularInstanton.Border.M] using congrFun (congrArg Prod.snd hηe) 0
    obtain ⟨e, he⟩ := hk (η - ξ) ((sectionSubmodule 1).sub_mem hη hξ)
      ((hD.map_sub ⟨η, hη⟩ ⟨ξ, hξ⟩).trans (sub_eq_zero.2 h1))
    obtain rfl : η = ξ + e • bigonVelocity := by rw [← he]; abel
    have : e = w 0 - (ξ (0, 0) 0).re := by
      rw [← h2]
      simp [hv1]
    rw [this]
    exact Prod.ext rfl (funext fun i => i.elim0)

/-- **Translates of the bigon of the plane are cut out with index one.** -/
theorem isCutOutWithIndex_bigonDisk {v : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hv : IsTranslate (planeDisk bigonDisk) v)
    (hW : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) v) :
    IsCutOutWithIndex (d := 1) (complexStructurePath (Fin 1 → ℂ)) (Quot.mk _ ⟨v, hW⟩) v 1 := by
  obtain ⟨r, hr, hmap, hlin, -⟩ := FloerTheory.StripExamples.exists_stripRep_translate hW hv
  obtain ⟨b, hm, hn, hb⟩ := exists_isFraming_bigonRep
  obtain ⟨c, hc⟩ := exists_time_of_isTranslate_pair (.refl _) hv
  rw [← hv.whitneyClass_eq isWhitneyDisk_planeDisk_bigonDisk hW] at hr ⊢
  refine ⟨r, b.transport (bigonRep.reframe r c) (r.reframe bigonRep (-c)), hr, hmap, hlin, hm, hn,
    isFraming_transport isSmoothlyOver_bigonRep (isSmoothlyOver_of_isOver hr) (c := c)
      (fun p hp => ?_) isAlmostComplexPath_standardStructure isLinearization_bigonRep hlin hb⟩
  rw [hmap p hp, hc p hp]
  exact bigonMap_stripPoint ⟨hp.1, trivial⟩

end SeidelSmith
