/-
Curves that meet once, transversally, and the official curves that cross once.
-/
import Canon.Lemmas.Surface.CrossOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# Smooth curves that meet once

`Canon.SimpleClosedCurve.MeetsOnce` asks that two smooth closed curves of a surface be transverse
and have one common point.  The official `Surface.CrossOnce` is topological: some chart at the only
common point carries the curves to the two axes.  It allows smooth curves that are tangent where
they cross.

## Main result

* `Published2.Links.MeetsOnce.meetsOnce_iff`: on transverse curves the two notions agree.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.MeetsOnce

section Chart

variable {X : Type*} [TopologicalSpace X]

/-- Sets that cross once in a chart around their common points cross once. -/
theorem crossOnce_of_chart (ψ : OpenPartialHomeomorph X (ℝ × ℝ)) {a b : Set X}
    (hab : a ∩ b ⊆ ψ.source)
    (h : Surface.CrossOnce (ψ '' (ψ.source ∩ a)) (ψ '' (ψ.source ∩ b))) :
    Surface.CrossOnce a b := by
  have hf : IsOpenEmbedding fun y : ψ.target => ψ.symm y :=
    ψ.open_source.isOpenEmbedding_subtypeVal.comp ψ.toHomeomorphSourceTarget.symm.isOpenEmbedding
  have hr : range (fun y : ψ.target => ψ.symm y) = ψ.source := by
    rw [← image_eq_range]
    exact ψ.symm_image_target_eq_source
  have hpre : ∀ c : Set X, (fun y : ψ.target => ψ.symm y) ⁻¹' c =
      Subtype.val ⁻¹' (ψ '' (ψ.source ∩ c)) := fun c => by
    ext y
    constructor
    · exact fun hy => ⟨ψ.symm y, ⟨ψ.map_target y.2, hy⟩, ψ.right_inv y.2⟩
    · rintro ⟨x, ⟨hx, hxc⟩, hxy⟩
      show ψ.symm y ∈ c
      rwa [← hxy, ψ.left_inv hx]
  rw [← Surface.crossOnce_preimage_iff hf (hab.trans hr.ge), hpre, hpre,
    Surface.crossOnce_preimage_iff ψ.open_target.isOpenEmbedding_subtypeVal]
  · exact h
  · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨⟨_, ψ.map_source hx.1⟩, rfl⟩

end Chart

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Near one of its points a closed curve is, in a chart, a short arc of one parametrised curve. -/
theorem exists_germ (γ : Canon.SimpleClosedCurve (𝓡 2) F) (ψ : OpenPartialHomeomorph F (ℝ × ℝ))
    {s₀ : ℝ} (hs : γ s₀ ∈ ψ.source) :
    ∃ f : ℝ → ℝ × ℝ, (f =ᶠ[𝓝 0] fun s => ψ (γ (s₀ + s))) ∧ f 0 = ψ (γ s₀) ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 (ψ (γ s₀)),
        (y ∈ ψ '' (ψ.source ∩ γ.range) ↔ y ∈ f '' Ioo (-ε) ε) := by
  have hγ : Continuous γ := γ.contMDiff_toFun.continuous
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ s, |s| < r → γ (s₀ + s) ∈ ψ.source := by
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), γ (s₀ + s) ∈ ψ.source :=
      (hγ.comp (continuous_const.add continuous_id)).continuousAt.eventually
        (ψ.open_source.mem_nhds (by simpa using hs))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r, hr, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  obtain ⟨q, hq⟩ := exists_ne (ψ (γ s₀))
  let f : ℝ → ℝ × ℝ := fun s => if |s| < r then ψ (γ (s₀ + s)) else q
  refine ⟨f, ?_, by simp [f, hr], fun ε hε => ?_⟩
  · filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr))]
      with s hs
    simp [f, hs]
  set ρ := min (min ε r) (1 / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  -- away from the parameter the curve stays away from the point
  have hfar : γ s₀ ∉ γ.toFun '' Icc (s₀ + ρ) (s₀ + 1 - ρ) := by
    rintro ⟨u, hu, hγu⟩
    obtain ⟨m, hm⟩ := γ.injective_mod s₀ u hγu.symm
    have h2 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hm1 : 0 < m := by exact_mod_cast h2.1
    have hm2 : m < 1 := by exact_mod_cast h2.2
    omega
  have hψ : ContinuousAt ψ.symm (ψ (γ s₀)) := ψ.continuousAt_symm (ψ.map_source hs)
  filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hs), eventually_ne_nhds hq.symm,
    hψ.eventually ((((isCompact_Icc.image hγ).isClosed.isOpen_compl)).mem_nhds
      (by rwa [ψ.left_inv hs]))] with y hy hyq hyfar
  constructor
  · rintro ⟨_, ⟨hx, u, rfl⟩, rfl⟩
    rw [ψ.left_inv hx] at hyfar
    obtain ⟨v, hv, hγv⟩ := γ.periodic.exists_mem_Ico one_pos u (s₀ - ρ)
    have hv2 : v < s₀ + ρ := by
      by_contra hcon
      exact hyfar ⟨v, ⟨not_lt.1 hcon, by linarith [hv.2]⟩, hγv.symm⟩
    rcases hv.1.eq_or_lt with hv1 | hv1
    · refine absurd ⟨v + 1, ⟨?_, by linarith⟩, (γ.periodic v).trans hγv.symm⟩ hyfar
      linarith [min_le_right (min ε r) (1 / 2)]
    · have hvρ : |v - s₀| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
      have hvr : |v - s₀| < r := hvρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      refine ⟨v - s₀, abs_lt.1 (hvρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))), ?_⟩
      simp only [f, hvr, if_true, add_sub_cancel]
      exact congrArg ψ hγv.symm
  · rintro ⟨s, -, rfl⟩
    by_cases hsr : |s| < r
    · simp only [f, hsr, if_true]
      exact ⟨_, ⟨hball s hsr, _, rfl⟩, rfl⟩
    · simp [f, hsr] at hyq

/-- The plane of the charts as a product. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The preferred chart at a point, with values in the product. -/
def planeChart (p : F) : OpenPartialHomeomorph F (ℝ × ℝ) :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) p).trans planeEquiv.toHomeomorph.toOpenPartialHomeomorph

omit [T2Space F] in
/-- In the preferred chart at one of its points a curve has its velocity as derivative. -/
theorem hasStrictDerivAt_planeChart [IsManifold (𝓡 2) ∞ F] (γ : Canon.SimpleClosedCurve (𝓡 2) F)
    {s₀ : ℝ} {p : F} (hp : γ s₀ = p) :
    HasStrictDerivAt (fun s => planeChart p (γ (s₀ + s))) (planeEquiv (γ.velocity s₀)) 0 := by
  subst hp
  have h1 : ContDiffAt ℝ ∞ (fun s => extChartAt (𝓡 2) (γ s₀) (γ s)) (s₀ + 0) := by
    rw [add_zero]
    exact ((contMDiffAt_extChartAt (n := ∞)).comp s₀ γ.contMDiff_toFun.contMDiffAt).contDiffAt
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun s₀
  have h2 : HasFDerivAt (fun s => extChartAt (𝓡 2) (γ s₀) (γ s)) D (s₀ + 0) := by
    have := (γ.contMDiff_toFun.mdifferentiableAt (by simp) (x := s₀)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id] at this
    rw [add_zero]
    exact hasFDerivWithinAt_univ.1 this
  exact planeEquiv.hasStrictFDerivAt.comp_hasStrictDerivAt 0
    ((h1.comp (0 : ℝ) (contDiffAt_const.add contDiffAt_id)).hasStrictDerivAt'
      (h2.hasDerivAt.comp_const_add s₀ 0) (by simp))

/-- Vectors that span the plane are independent. -/
theorem det_ne_zero_of_span {v w : EuclideanSpace ℝ (Fin 2)}
    (h : Submodule.span ℝ {v, w} = ⊤) :
    (planeEquiv v).1 * (planeEquiv w).2 - (planeEquiv v).2 * (planeEquiv w).1 ≠ 0 := by
  intro h0
  have key : ∀ a b : ℝ, (∀ z ∈ ({v, w} : Set (EuclideanSpace ℝ (Fin 2))),
      a * (planeEquiv z).1 + b * (planeEquiv z).2 = 0) → a = 0 ∧ b = 0 := fun a b hab => by
    let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ) ∘ₗ planeEquiv.toLinearEquiv.toLinearMap
    have hφ : φ = 0 := LinearMap.ext_on h fun z hz => hab z hz
    have h1 := DFunLike.congr_fun hφ (planeEquiv.symm (1, 0))
    have h2 := DFunLike.congr_fun hφ (planeEquiv.symm (0, 1))
    exact ⟨by simpa [φ] using h1, by simpa [φ] using h2⟩
  obtain ⟨h1, h2⟩ := key (-(planeEquiv v).2) (planeEquiv v).1 (by
    rintro z (rfl | rfl)
    · ring
    · linarith)
  obtain ⟨h3, h4⟩ := key (-(planeEquiv w).2) (planeEquiv w).1 (by
    rintro z (rfl | rfl)
    · linarith
    · ring)
  have := key 1 0 (by
    rintro z (rfl | rfl)
    · simp [h2]
    · simp [h4])
  exact one_ne_zero this.1

/-- Transverse smooth curves with one common point cross once in the official sense. -/
theorem crossOnce_of_isTransverse [IsManifold (𝓡 2) ∞ F] {γ δ : Canon.SimpleClosedCurve (𝓡 2) F}
    (ht : γ.IsTransverse δ) (h1 : (γ.range ∩ δ.range).ncard = 1) :
    Surface.CrossOnce γ.range δ.range := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs⟩, t₀, ht₀⟩ : p ∈ γ.range ∩ δ.range := hp ▸ mem_singleton p
  have hpψ : p ∈ (planeChart p).source := by simp [planeChart]
  refine crossOnce_of_chart (planeChart p) (hp ▸ singleton_subset_iff.2 hpψ) ?_
  obtain ⟨f, hf, hf0, hfa⟩ := exists_germ γ (planeChart p) (s₀ := s₀) (hs ▸ hpψ)
  obtain ⟨g, hg, hg0, hga⟩ := exists_germ δ (planeChart p) (s₀ := t₀) (ht₀ ▸ hpψ)
  refine Surface.crossOnce_of_transverse (x := planeChart p p) ?_
    ((hasStrictDerivAt_planeChart γ hs).congr_of_eventuallyEq hf.symm)
    ((hasStrictDerivAt_planeChart δ ht₀).congr_of_eventuallyEq hg.symm) (hs ▸ hf0) (ht₀ ▸ hg0)
    (det_ne_zero_of_span (ht s₀ t₀ (hs.trans ht₀.symm))) (by rwa [hs] at hfa) (by rwa [ht₀] at hga)
  rw [← (planeChart p).injOn.image_inter inter_subset_left inter_subset_left,
    ← inter_inter_distrib_left, hp, inter_eq_right.2 (singleton_subset_iff.2 hpψ), image_singleton]

/-- Two smooth closed curves of a surface meet once, transversally, exactly when they are transverse
and cross once in the official sense.  So the notions agree on transverse curves; tangent curves may
cross once, but they do not meet once in the first sense. -/
theorem meetsOnce_iff {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (γ δ : Canon.SimpleClosedCurve (𝓡 2) F) :
    γ.MeetsOnce δ ↔ γ.IsTransverse δ ∧ Surface.CrossOnce γ.range δ.range :=
  and_congr_right fun ht => ⟨crossOnce_of_isTransverse ht, fun h => by
    rw [ncard_def, h.encard_inter, ENat.toNat_one]⟩

end Published2.Links.MeetsOnce
