/-
Charts of manifolds with a surface of cone angle `π`.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Cone
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootCoordinates

/-!
# Charts near singular surfaces

Near each point of a manifold with local equations there is a branched double cover by a vector
space: the quotient by a linear involution.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.exists_chart_of_eq_zero`: the involution near the surface.
* `FurtherProofs.Orbifold.ConeStructure.exists_chart`: all points.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold Metric OpenPartialHomeomorph

noncomputable section

namespace FurtherProofs.Orbifold

/-- The square is an open map of the complex plane. -/
private theorem isOpenMap_sq : IsOpenMap fun z : ℂ => z ^ 2 := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ => z ^ 2) univ := fun z _ => analyticAt_id.pow 2
  refine fun s hs => ((h1.is_constant_or_isOpen isPreconnected_univ).resolve_left ?_) s
    (subset_univ s) hs
  rintro ⟨w, hw⟩
  have h2 := (hw 0 (mem_univ _)).trans (hw 1 (mem_univ _)).symm
  simp at h2

section Ball

variable {P T : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup T]
  [InnerProductSpace ℝ T]

private theorem isLocalDiffeomorphAt_univBall {c : P} {r : ℝ} (hr : 0 < r) (v : P) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ (univBall c r) v := by
  refine isLocalDiffeomorphAt_of_symm_contMDiffOn _ contDiff_univBall.contMDiff.contMDiffOn ?_
    (by simp)
  rw [univBall_target c hr]
  exact contDiffOn_univBall_symm.contMDiffOn

private theorem univBall_mem {c : P} {r : ℝ} (hr : 0 < r) (v : P) : univBall c r v ∈ ball c r := by
  rw [← univBall_target c hr]
  exact (univBall c r).map_source (by simp)

private theorem univBall_eq_iff {c a b : P} {r : ℝ} : univBall c r a = univBall c r b ↔ a = b :=
  (univBall c r).injOn.eq_iff (by simp) (by simp)

private theorem univBall_neg {r : ℝ} (a : P) : univBall (0 : P) r (-a) = -univBall (0 : P) r a := by
  unfold univBall
  split_ifs <;> simp [univUnitBall, unitBallBall]

private theorem isOpenMap_univBall {c : P} {r : ℝ} : IsOpenMap (univBall c r) :=
  ((univBall c r).isOpenEmbedding (by simp)).isOpenMap

end Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] {x : M}
  {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

/-- The diffeomorphism of a product with a product of balls. -/
private def balls (t : T) (r s : ℝ) : OpenPartialHomeomorph (ℂ × T) (ℂ × T) :=
  (univBall 0 r).prod (univBall t s)

omit [FiniteDimensional ℝ T] in
private theorem isLocalDiffeomorphAt_balls {t : T} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (q : ℂ × T) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × T) 𝓘(ℝ, ℂ × T) ∞ (balls t r s) q := by
  refine isLocalDiffeomorphAt_of_symm_contMDiffOn _
    (contDiff_univBall.prodMap contDiff_univBall).contMDiff.contMDiffOn ?_ (by simp [balls])
  have h1 := (contDiffOn_univBall_symm (n := ⊤) (c := (0 : ℂ)) (r := r)).prodMap
    (contDiffOn_univBall_symm (n := ⊤) (c := t) (r := s))
  rw [← univBall_target (0 : ℂ) hr, ← univBall_target t hs] at h1
  exact h1.contMDiffOn

namespace ConeStructure

variable (D : ConeStructure J M)

/-- **Charts near a point of the surface**: a branched cover by a product with the complex plane,
which is the quotient by the change of the sign there. -/
theorem exists_chart_of_eq_zero {k : D.Index} (hT : finrank ℝ F = finrank ℝ T + 2)
    (hk : x ∈ D.source k) (h0 : D.equation k x = 0) :
    ∃ p : ℂ × T → M, IsOpenMap p ∧ p 0 = x ∧
      (∀ q r, p q = p r ↔ (r.1 = q.1 ∨ r.1 = -q.1) ∧ r.2 = q.2) ∧
      ∀ q, D.IsCoverAt 𝓘(ℝ, ℂ × T) p q := by
  obtain ⟨t, ht, ht0⟩ := exists_coordinates hT (D.surjective_mfderiv hk h0)
  obtain ⟨Φ, hx, hΦ⟩ := isLocalDiffeomorphAt_prodMk hT (D.eventually_contMDiffAt hk) ht ht0
  have hO := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm (D.isEquationSystem.isOpen k)
  have hxc : Φ x = (0, t x) := (hΦ hx).symm.trans (Prod.ext h0 rfl)
  have hxO : ((0 : ℂ), t x) ∈ Φ.target ∩ Φ.symm ⁻¹' D.source k := by
    rw [← hxc]
    exact ⟨Φ.map_source hx, (congrArg (· ∈ D.source k) (Φ.left_inv hx)).mpr hk⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hxO
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  have hB (q : ℂ × T) : ((balls (t x) (min r 1) r q).1 ^ 2, (balls (t x) (min r 1) r q).2) ∈
      Φ.target ∩ Φ.symm ⁻¹' D.source k := by
    refine hrO ?_
    rw [← ball_prod_same]
    refine ⟨?_, univBall_mem hr q.2⟩
    have h1 := univBall_mem (c := 0) hr1 q.1
    rw [mem_ball_zero_iff, lt_min_iff] at h1
    rw [mem_ball_zero_iff, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) h1.2.le two_ne_zero).trans_lt h1.1
  refine ⟨fun q => Φ.symm (univBall 0 (min r 1) q.1 ^ 2, univBall (t x) r q.2), fun U hU => ?_,
    ?_, fun q q' => ?_, fun q => ⟨k, _, (hB q).2, (isRootAt_fst (fun u hu =>
      congrArg Prod.fst (hΦ hu).symm) (hB q).1).comp (isLocalDiffeomorphAt_balls hr1 hr q)⟩⟩
  · have h1 := (isOpenMap_sq.comp (isOpenMap_univBall (c := 0) (r := min r 1))).prodMap
      (isOpenMap_univBall (c := t x) (r := r)) U hU
    have h2 := Φ.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source h1 (by
      rintro _ ⟨q, -, rfl⟩
      exact (hB q).1)
    rwa [image_image] at h2
  · show Φ.symm (univBall 0 (min r 1) 0 ^ 2, univBall (t x) r 0) = x
    rw [univBall_apply_zero, univBall_apply_zero, zero_pow two_ne_zero, ← hxc]
    exact Φ.left_inv hx
  · refine (Φ.toPartialEquiv.symm.injOn.eq_iff (hB q).1 (hB q').1).trans ?_
    rw [Prod.ext_iff, sq_eq_sq_iff_eq_or_eq_neg]
    have h1 (q : ℂ × T) : balls (t x) (min r 1) r q =
      (univBall 0 (min r 1) q.1, univBall (t x) r q.2) := rfl
    simp only [h1, ← univBall_neg, univBall_eq_iff, eq_comm (a := q.2), neg_eq_iff_eq_neg,
      eq_comm (a := q.1)]

/-- **Charts**: near each point a branched cover by a vector space which is the quotient by a linear
involution or the identity. -/
theorem exists_chart (x : M) : ∃ (τ : F ≃ₗ[ℝ] F) (p : F → M), τ * τ = 1 ∧ IsOpenMap p ∧
    x ∈ range p ∧ (∀ u v, p u = p v ↔ v = u ∨ v = τ u) ∧ ∀ v, D.IsCoverAt 𝓘(ℝ, F) p v := by
  obtain ⟨k, hk⟩ := D.exists_mem_source x
  by_cases h0 : D.equation k x = 0
  · obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (D.surjective_mfderiv hk h0)
    obtain ⟨p, h1, rfl, h3, h4⟩ := D.exists_chart_of_eq_zero hm hk h0
    let A : F ≃L[ℝ] ℂ × EuclideanSpace ℝ (Fin m) := .ofFinrankEq (by
      rw [hm, finrank_prod, Complex.finrank_real_complex, add_comm])
    refine ⟨A.toLinearEquiv.trans (((LinearEquiv.neg ℝ).prodCongr (.refl ℝ _)).trans
      A.symm.toLinearEquiv), p ∘ A, LinearEquiv.ext fun v => by simp,
      h1.comp A.toHomeomorph.isOpenMap, ⟨0, by simp⟩, fun u v => (h3 _ _).trans ?_,
      fun v => (h4 _).comp (A.toDiffeomorph.isLocalDiffeomorph v)⟩
    rw [← A.injective.eq_iff (a := v), ← A.injective.eq_iff (a := v), Prod.ext_iff, Prod.ext_iff]
    simp [or_and_right]
  · have hU : IsOpen (D.source k ∩ D.equation k ⁻¹' {0}ᶜ) :=
      (D.isEquationSystem.contMDiffOn k).continuousOn.isOpen_inter_preimage
        (D.isEquationSystem.isOpen k) isOpen_compl_singleton
    let A : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := toEuclidean
    obtain ⟨Φ, hx, hΦ⟩ : IsLocalDiffeomorphAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) ∞
        (A ∘ extChartAt J x) x := by
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ ?_
      · filter_upwards [chart_source_mem_nhds K x] with z hz
        exact A.contDiff.contMDiff.contMDiffAt.comp z (contMDiffAt_extChartAt' hz)
      · rw [mfderiv_comp x A.differentiableAt.mdifferentiableAt
          ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)), mfderiv_extChartAt_self]
        rw [mfderiv_eq_fderiv, A.fderiv]
        exact A.bijective
    have hO := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (Φ x) ⟨Φ.map_source hx, (congrArg (· ∈
      D.source k ∩ D.equation k ⁻¹' {0}ᶜ) (Φ.left_inv hx)).mpr ⟨hk, h0⟩⟩
    have hB (v : F) := hrO (univBall_mem hr (A v))
    refine ⟨1, fun v => Φ.symm (univBall (Φ x) r (A v)), one_mul 1, fun U hU => ?_, ⟨0, ?_⟩,
      fun u v => ?_, fun v => ?_⟩
    · have h2 := Φ.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source
        ((isOpenMap_univBall (c := Φ x) (r := r)).comp A.toHomeomorph.isOpenMap U hU) (by
          rintro _ ⟨q, -, rfl⟩
          exact (hB q).1)
      rwa [image_image] at h2
    · show Φ.symm (univBall (Φ x) r (A 0)) = x
      rw [map_zero, univBall_apply_zero]
      exact Φ.left_inv hx
    · refine (Φ.toPartialEquiv.symm.injOn.eq_iff (hB u).1 (hB v).1).trans ?_
      rw [univBall_eq_iff]
      simp [eq_comm]
    · obtain ⟨w, hw⟩ := exists_isRootAt_of_ne_zero (((A.toDiffeomorph.isLocalDiffeomorph v).comp
        (hg := isLocalDiffeomorphAt_univBall hr (A v))).comp (hg := ⟨Φ.symm, (hB v).1,
          eqOn_refl _ _⟩)) (D.eventually_contMDiffAt (hB v).2.1) (hB v).2.2
      exact ⟨k, w, (hB v).2.1, hw⟩

end ConeStructure

end FurtherProofs.Orbifold
