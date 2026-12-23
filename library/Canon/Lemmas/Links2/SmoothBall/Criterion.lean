/-
Criteria for smoothly embedded closed balls.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Lemmas.Links2.SmoothBall.Extension
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published2.SmoothBall

/-!
# Criteria for smoothly embedded closed balls

## Main results

* `Published2.SmoothBall.isSmoothBall_iff_exists_contMDiffOn`: in a manifold without boundary the
  embedding of the closed unit ball extends to a neighbourhood.
* `Published2.SmoothBall.isSmoothBall_iff_exists_isSmoothEmbedding`: the embedding even extends to a
  smooth embedding of the whole space.
* `Published2.SmoothBall.isSmoothBall_iff_exists_diffeomorph`: the smooth closed balls of full
  dimension of Euclidean space are the images of the closed unit ball under the diffeomorphisms of
  the space.
-/

open Function Manifold Metric Module Set Topology
open scoped ContDiff

namespace Published2.SmoothBall

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- An immersion at a point is injective near the point. -/
theorem exists_injOn_of_isImmersionAt {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] {f : N → M} {x : N}
    (h : IsImmersionAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f x) : ∃ u ∈ 𝓝 x, InjOn f u := by
  obtain ⟨F, _, _, h⟩ := h
  refine ⟨h.domChart.source, h.domChart.open_source.mem_nhds h.mem_domChart_source,
    fun y hy z hz hyz => ?_⟩
  have key : ∀ w ∈ h.domChart.source, h.codChart (f w) = h.equiv (h.domChart w, 0) := fun w hw => by
    have := h.writtenInCharts (show h.domChart w ∈ (h.domChart.extend 𝓘(ℝ, E')).target by
      simpa using h.domChart.map_source hw)
    simpa [h.domChart.left_inv hw] using this
  have h1 : h.equiv (h.domChart y, 0) = h.equiv (h.domChart z, 0) := by
    rw [← key y hy, ← key z hz, hyz]
  exact h.domChart.injOn hy hz (congrArg Prod.fst (h.equiv.injective h1))

/-- A map on the closed unit ball has at most one differential at each point of the ball. -/
theorem uniqueMDiffWithinAt_closedBall {k : ℕ} {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ closedBall 0 1) : UniqueMDiffWithinAt (𝓡 k) (closedBall 0 1) x :=
  (uniqueDiffOn_convex (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall
    (mem_ball_self one_pos)⟩ x hx).uniqueMDiffWithinAt

/-- On the closed unit ball the differential of a map that is smooth near the ball is the one of its
restriction. -/
theorem mfderivWithin_closedBall_eq {k : ℕ} {f g : EuclideanSpace ℝ (Fin k) → M}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hDU : closedBall 0 1 ⊆ U)
    (hf : ContMDiffOn (𝓡 k) 𝓘(ℝ, E) ∞ f U) (hgf : EqOn g f (closedBall 0 1))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ closedBall 0 1) :
    mfderivWithin (𝓡 k) 𝓘(ℝ, E) g (closedBall 0 1) x = mfderiv (𝓡 k) 𝓘(ℝ, E) f x :=
  (mfderivWithin_congr hgf (hgf hx)).trans
    (mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_closedBall hx)
      ((hf.contMDiffAt (hU.mem_nhds (hDU hx))).mdifferentiableAt (by simp)))

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {k : ℕ}

/-- A map that is smooth near the closed unit ball, and injective with injective differentials on
it, agrees on this ball with a smooth embedding of the whole space. -/
theorem exists_isSmoothEmbedding_eqOn {f : EuclideanSpace ℝ (Fin k) → M}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hDU : closedBall 0 1 ⊆ U)
    (hf : ContMDiffOn (𝓡 k) 𝓘(ℝ, E) ∞ f U) (hinj : InjOn f (closedBall 0 1))
    (hd : ∀ x ∈ closedBall 0 1, Injective (mfderiv (𝓡 k) 𝓘(ℝ, E) f x)) :
    ∃ g : EuclideanSpace ℝ (Fin k) → M, IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, E) ∞ g ∧
      EqOn g f (closedBall 0 1) := by
  have himm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      IsImmersionAt (𝓡 k) 𝓘(ℝ, E) ∞ f x := fun x hx =>
    isImmersionAt_of_injective_mfderiv (by simp) (hU.mem_nhds (hDU hx)) hf (hd x hx)
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet (isCompact_closedBall 0 1)
    (fun x hx => hf.continuousOn.continuousAt (hU.mem_nhds (hDU hx)))
    (fun x hx => exists_injOn_of_isImmersionAt (himm x hx))
  -- the map is an injective immersion on a slightly larger ball
  obtain ⟨δ, hδ, hδV⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).exists_cthickening_subset_open
      ((hU.inter isOpen_interior).inter IsOpen.isImmersionAt)
      (subset_inter (subset_inter hDU (subset_interior_iff_mem_nhdsSet.2 ht)) himm)
  rw [cthickening_closedBall hδ.le zero_le_one] at hδV
  -- the whole space is squashed into this ball
  obtain ⟨r, hr, hrinj, hrlt, hr1⟩ := BordismPresentation.Handle.exists_squash
    (EuclideanSpace ℝ (Fin k)) (ρ := (1 + δ) ^ 2) (by nlinarith)
  have hrV : ∀ x, r x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ + 1) := fun x => by
    rw [mem_closedBall_zero_iff]
    exact (abs_le_of_sq_le_sq' ((hrlt x).le.trans_eq (by ring)) (by positivity)).2
  have himm' : ∀ x, IsImmersionAt (𝓡 k) 𝓘(ℝ, E) ∞ f (r x) := fun x => (hδV (hrV x)).2
  refine ⟨f ∘ r, ⟨isImmersion_of_injective_mfderiv (by simp) (fun x => ?_) fun x => ?_, ?_⟩, ?_⟩
  · exact (himm' x).contMDiffAt.comp x (hr x).contMDiffAt
  · rw [mfderiv_comp x ((himm' x).contMDiffAt.mdifferentiableAt (by simp))
      ((hr x).contMDiffAt.mdifferentiableAt (by simp))]
    exact ((himm' x).injective_mfderiv (by simp)).comp
      ((hr x).mfderivToContinuousLinearEquiv (by simp)).injective
  · have hK : IsEmbedding ((closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ + 1)).domRestrict f) := by
      have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ + 1)) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      exact ((hf.continuousOn.mono fun x hx => (hδV hx).1.1).domRestrict.isClosedEmbedding
        (injOn_iff_injective.1 (htinj.mono fun x hx => interior_subset (hδV hx).1.2))).isEmbedding
    exact hK.comp ((IsOpenEmbedding.of_continuous_injective_isOpenMap hr.contMDiff.continuous hrinj
      hr.isOpenMap).isEmbedding.codRestrict _ hrV)
  · exact fun x hx => congrArg f (hr1 x (mem_closedBall_zero_iff.1 hx))

/-- **Criterion.**  In a manifold without boundary the smooth closed balls are the images of the
closed unit ball under the maps that are smooth near this ball, and injective with injective
differentials on it. -/
theorem isSmoothBall_iff_exists_contMDiffOn {B : Set M} :
    IsSmoothBall 𝓘(ℝ, E) k B ↔
      ∃ (f : EuclideanSpace ℝ (Fin k) → M) (U : Set (EuclideanSpace ℝ (Fin k))),
        IsOpen U ∧ closedBall 0 1 ⊆ U ∧ ContMDiffOn (𝓡 k) 𝓘(ℝ, E) ∞ f U ∧
        InjOn f (closedBall 0 1) ∧
        (∀ x ∈ closedBall 0 1, Injective (mfderiv (𝓡 k) 𝓘(ℝ, E) f x)) ∧
        f '' closedBall 0 1 = B := by
  constructor
  · rintro ⟨f, hf, hd, hemb, rfl⟩
    obtain ⟨F, U, hU, hDU, hF, hFf⟩ := exists_contMDiffOn_extension_closedBall hf
    refine ⟨F, U, hU, hDU, hF, (injOn_iff_injective.2 hemb.injective).congr hFf.symm,
      fun x hx => ?_, image_congr hFf⟩
    rw [← mfderivWithin_closedBall_eq hU hDU hF hFf.symm hx]
    exact hd x hx
  · rintro ⟨f, U, hU, hDU, hf, hinj, hd, rfl⟩
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine ⟨f, hf.mono hDU, fun x hx => ?_,
      ((hf.continuousOn.mono hDU).domRestrict.isClosedEmbedding
        (injOn_iff_injective.1 hinj)).isEmbedding, rfl⟩
    rw [mfderivWithin_closedBall_eq hU hDU hf (fun _ _ => rfl) hx]
    exact hd x hx

/-- In a manifold without boundary the smooth closed balls are the images of the closed unit ball
under the smooth embeddings of the whole space. -/
theorem isSmoothBall_iff_exists_isSmoothEmbedding {B : Set M} :
    IsSmoothBall 𝓘(ℝ, E) k B ↔ ∃ f : EuclideanSpace ℝ (Fin k) → M,
      IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, E) ∞ f ∧ f '' closedBall 0 1 = B := by
  rw [isSmoothBall_iff_exists_contMDiffOn]
  constructor
  · rintro ⟨f, U, hU, hDU, hf, hinj, hd, rfl⟩
    obtain ⟨g, hg, hgf⟩ := exists_isSmoothEmbedding_eqOn hU hDU hf hinj hd
    exact ⟨g, hg, image_congr hgf⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, univ, isOpen_univ, subset_univ _, hf.contMDiff.contMDiffOn,
      hf.isEmbedding.injective.injOn, fun x _ => hf.isImmersion.injective_mfderiv (by simp) x, rfl⟩

end Criterion

section Euclidean

variable {n : ℕ}

/-- A Euclidean space of positive dimension has a linear isometry of determinant `-1`. -/
theorem exists_linearIsometryEquiv_det_eq_neg_one (hn : n ≠ 0) :
    ∃ r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      LinearMap.det (r.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        -1 := by
  have : NeZero n := ⟨hn⟩
  refine ⟨(Submodule.span ℝ {EuclideanSpace.single (0 : Fin n) (1 : ℝ)})ᗮ.reflection, ?_⟩
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)]
  norm_num

/-- **Balls of full dimension.**  The smooth closed balls of dimension `n` of `ℝⁿ` are the images of
the closed unit ball under the diffeomorphisms of `ℝⁿ`. -/
theorem isSmoothBall_iff_exists_diffeomorph {B : Set (EuclideanSpace ℝ (Fin n))} :
    IsSmoothBall (𝓡 n) n B ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n), φ '' closedBall 0 1 = B := by
  rw [isSmoothBall_iff_exists_isSmoothEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hinj : ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ g → ∀ x, Injective (fderiv ℝ g x) := fun g hg x => by
      have h := hg.isImmersion.injective_mfderiv (by simp) x
      rwa [mfderiv_eq_fderiv] at h
    have key : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ g → 0 < (fderiv ℝ g 0).det →
        ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n),
          φ '' closedBall 0 1 = g '' closedBall 0 1 := fun g hg hdet => by
      obtain ⟨φ, -, -, -, hφ⟩ := exists_compactlySupported_diffeomorph_eqOn_ball isOpen_univ
        (subset_univ _) hg.contMDiff.contDiff.contDiffOn hg.isEmbedding.injective.injOn
        (fun x _ => ⟨hinj g hg x, LinearMap.injective_iff_surjective.1 (hinj g hg x)⟩) hdet
      exact ⟨φ, image_congr hφ⟩
    have hd : (fderiv ℝ f 0).det ≠ 0 := fun h =>
      (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2 (hinj f hf 0))
    rcases hd.lt_or_gt with h | h
    · have hn : n ≠ 0 := by
        rintro rfl
        rw [ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton] at h
        linarith
      obtain ⟨r, hr⟩ := exists_linearIsometryEquiv_det_eq_neg_one hn
      have hc : fderiv ℝ (f ∘ r) 0 =
          (fderiv ℝ f 0).comp (r : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
        rw [fderiv_comp _ (hf.contMDiff.contDiff.differentiable (by simp) _)
          r.differentiable.differentiableAt, r.fderiv, map_zero]
      have hm : (fderiv ℝ (f ∘ r) 0).det = (fderiv ℝ f 0).det * -1 := by
        rw [hc, ← hr]
        exact LinearMap.det_comp _ _
      obtain ⟨φ, hφ⟩ := key (f ∘ r)
        (hf.comp_diffeomorph r.toContinuousLinearEquiv.toDiffeomorph) (by linarith)
      exact ⟨φ, by rw [hφ, image_comp, r.image_closedBall, map_zero]⟩
    · exact key f hf h
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, IsSmoothEmbedding.id.diffeomorph_comp φ, rfl⟩

end Euclidean

end Published2.SmoothBall
