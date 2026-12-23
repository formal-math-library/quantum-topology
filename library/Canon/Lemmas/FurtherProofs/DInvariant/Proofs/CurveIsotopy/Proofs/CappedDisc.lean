import Canon.Bridge.Proofs.RogerYang.Disc.PlaneChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Collapse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Homotopic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.SingularDisc

/-!
# Discs in the capped surface

A simple closed curve off a band that is homotopic to its core bounds an embedded disc in the
surface cut along the core and capped.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.Capping.exists_isDiscMap`
-/

noncomputable section

open Set Function Filter Metric Topology Surface Canon

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

/-- Off the new points the capped surface maps back to the surface. -/
theorem Capping.exists_inverse (K : Capping e) (hc : IsClosed (core e)) :
    ∃ g : K.surface → F, (∀ y, (∀ i, y ≠ K.disc i 0) → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g y ∧
      g y ∉ core e ∧ K.toFun (g y) = y) ∧ ∀ x ∉ core e, g (K.toFun x) = x := by
  have : Nonempty F := ⟨e 0⟩
  let Φ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (I := 𝓡 2) (J := 𝓡 2) (n := ∞)
    (f := K.toFun) (U := (core e)ᶜ) (fun x => K.isLocalDiffeomorphAt_toFun x x.2) K.injOn_toFun
    hc.isOpen_compl
  refine ⟨Φ.symm, fun y hy => ?_, fun x hx => Φ.left_inv hx⟩
  have hyt : y ∈ Φ.target := K.image_toFun.superset fun h => h.elim (hy true) (hy false)
  exact ⟨⟨Φ.symm, hyt, fun _ _ => rfl⟩, Φ.map_target hyt, Φ.right_inv hyt⟩

/-- A null-homotopic simple closed curve bounds a disc. -/
theorem exists_isDiscMap_of_null {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : HasPlaneCharts X) {γ : ℝ → X} (hi : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) {z : X}
    (h : LoopHomotopic γ fun _ => z) : ∃ G : ℂ → X, IsDiscMap G ∧ G '' sphere 0 1 = range γ := by
  obtain ⟨f, hf, hfγ⟩ := exists_singularDisc h
  have hsphere : sphere (0 : ℂ) 1 = range fun t : ℝ => circleMap 0 1 (2 * π * t) := by
    have hs : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
    rw [← abs_one (α := ℝ), ← range_circleMap, abs_one, ← hs.range_comp]
    rfl
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hX hf (by
    rw [hsphere]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    simp only [hfγ] at hst
    obtain ⟨m, hm⟩ := hi s t hst
    show circleMap 0 1 (2 * π * s) = circleMap 0 1 (2 * π * t)
    rw [hm, mul_add, mul_comm (2 * π) (m : ℝ)]
    exact ((periodic_circleMap 0 1).int_mul m _).symm)
  refine ⟨G, hG, hGs.trans ?_⟩
  rw [hsphere, ← range_comp]
  exact congrArg range (funext hfγ)

/-- A simple closed curve off the band that is homotopic to the core bounds a disc in the capped
surface. -/
theorem Capping.exists_isDiscMap [T2Space F] (K : Capping e) (he : IsAnnularBand (𝓡 2) e)
    {a b : SimpleClosedCurve (𝓡 2) F} (hb : ∀ t, e (t, 0) = b t)
    (ha : Disjoint a.range (range e)) (h : IsHomotopicTo a b) :
    ∃ G : ℂ → K.surface, IsDiscMap G ∧ G '' sphere 0 1 = K.toFun '' a.range := by
  have hoff : ∀ t, a t ∉ range e := fun t => disjoint_left.1 ha ⟨t, rfl⟩
  obtain ⟨ε, -, hh⟩ := h
  obtain ⟨z, hz⟩ := K.loopHomotopic_const he (c := a.toFun) hoff (ε := ε)
    (by simpa only [hb] using hh)
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_null hasPlaneCharts_of_chartedSpace_euclidean
    (fun s t hst => a.injective_mod s t (K.injOn_toFun (fun ⟨u, hu⟩ => hoff s ⟨_, hu⟩)
      (fun ⟨u, hu⟩ => hoff t ⟨_, hu⟩) hst)) hz
  exact ⟨G, hG, hGs.trans (range_comp K.toFun a.toFun)⟩

/-- A loop in an embedded disc is null-homotopic, also after a map defined on the disc only. -/
theorem loopHomotopic_const_of_isDiscMap {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {G : ℂ → X} (hG : IsDiscMap G) {γ : ℝ → X} (hγ : Continuous γ)
    (hp : Periodic γ 1) (hm : ∀ t, γ t ∈ G '' closedBall 0 1) {g : X → Y}
    (hg : ContinuousOn g (G '' closedBall 0 1)) :
    LoopHomotopic (fun t => g (γ t)) fun _ => g (G 0) := by
  have hinv := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hG.continuousOn hG.injOn
  set v : X → ℂ := invFunOn G (closedBall 0 1)
  have hv : ∀ t, v (γ t) ∈ closedBall (0 : ℂ) 1 := fun t => invFunOn_mem (hm t)
  have hGv : ∀ t, G (v (γ t)) = γ t := fun t => invFunOn_eq (hm t)
  let r : ℝ → ℝ := fun u => max 0 (min 1 (1 - u))
  have hr : ∀ u, r u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hball : ∀ q : ℝ × ℝ, r q.1 • v (γ q.2) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hr _).1]
    exact mul_le_one₀ (hr _).2 (norm_nonneg _) (mem_closedBall_zero_iff.1 (hv _))
  refine ⟨fun q => g (G (r q.1 • v (γ q.2))), (hg.comp hG.continuousOn fun z hz =>
    mem_image_of_mem G hz).comp_continuous ?_ hball, fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · exact (show Continuous fun q : ℝ × ℝ => r q.1 by fun_prop).smul
      (hinv.comp_continuous (hγ.comp continuous_snd) fun q => hm q.2)
  · simp [r, hGv]
  · simp [r]
  · simp only [hp t]

/-- The disc of a curve that is not null-homotopic contains one of the new points. -/
theorem Capping.exists_disc_mem (K : Capping e) (hc : IsClosed (core e))
    {a : SimpleClosedCurve (𝓡 2) F} (ha : Disjoint a.range (core e))
    (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) {G : ℂ → K.surface} (hG : IsDiscMap G)
    (hGs : G '' sphere 0 1 = K.toFun '' a.range) : ∃ i, K.disc i 0 ∈ G '' ball 0 1 := by
  have hoff : ∀ t, a t ∉ core e := fun t => disjoint_left.1 ha ⟨t, rfl⟩
  have hrim : ∀ i, K.disc i 0 ∉ G '' sphere 0 1 := fun i h => by
    rw [hGs] at h
    obtain ⟨x, hx, hxi⟩ := h
    refine K.image_toFun.subset ⟨x, disjoint_left.1 ha hx, rfl⟩ ?_
    cases i
    exacts [.inr hxi, .inl hxi]
  by_contra! hnot
  have hD : ∀ y ∈ G '' closedBall 0 1, ∀ i, y ≠ K.disc i 0 := by
    rintro _ ⟨z, hz, rfl⟩ i h
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h' | h'
    · exact hnot i (h ▸ mem_image_of_mem G (mem_ball_zero_iff.2 h'))
    · exact hrim i (h ▸ mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h'))
  obtain ⟨g, hg, hgK⟩ := K.exists_inverse hc
  have := loopHomotopic_const_of_isDiscMap hG (γ := fun t => K.toFun (a t))
    (continuous_iff_continuousAt.2 fun t => (K.isLocalDiffeomorphAt_toFun _
      (hoff t)).contMDiffAt.continuousAt.comp a.contMDiff_toFun.continuous.continuousAt)
    (fun t => congrArg K.toFun (a.periodic t))
    (fun t => image_mono sphere_subset_closedBall (hGs ▸ mem_image_of_mem _ ⟨t, rfl⟩))
    (g := g) fun y hy => (hg y (hD y hy)).1.contMDiffAt.continuousAt.continuousWithinAt
  simp only [hgK _ (hoff _)] at this
  exact hn _ this

end FurtherProofs.DInvariant.CurveIsotopy
