/-
Thin families meet the lower circles in the windows of the coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCrossing
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleLocal
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleNear

/-!
# The windows of the surgery triangle

The lower circles with the coarse picture have far data.  For small `ε` the thin families miss its
compact set and meet every lower circle only in the windows: the middle family once in each, the
third family once in those of the cores and the longitude and never in those of the meridian.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_coarseFarData`: the far data.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.TriangleFrame

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The lower circles meet the longitude only off the origin. -/
theorem ne_intCast_of_longitude {u : ℝ} (h : F.torus (u, 0) ∈ circleSet F.lower) (m : ℤ) :
    u ≠ m := by
  rintro rfl
  refine F.lower_avoids (0, 0) (by simp [F.radius_pos.le]) (by simp [F.radius_pos.le]) ?_
  rw [← F.torus_periodic (0, 0) m 0]
  simpa using h

/-- A point of a core is off the meridian and the longitude. -/
theorem band_notMem_axes (i : Fin t) (s : ℝ) :
    F.band i (s, 0) ∉ range (graphCircle F.meridianChart 0) ∧
      F.band i (s, 0) ∉ range (graphCircle F.longitudeChart 0) := by
  rw [range_meridian, range_longitude]
  exact ⟨fun ⟨v, hv⟩ => F.band_ne_torus i (s, 0) (by simp) _ (F.meridian_mem_cross v) hv.symm,
    fun ⟨u, hu⟩ => F.band_ne_torus i (s, 0) (by simp) _ (F.longitude_mem_cross u) hu.symm⟩

/-- The crossings of the lower circles with the meridian are off the longitude. -/
theorem notMem_longitude {p : S} (hp : p ∈ circleSet F.lower ∩ circleSet F.meridianSystem) :
    p ∉ range (graphCircle F.longitudeChart 0) := by
  rw [circleSet_meridianSystem] at hp
  rcases hp.2 with h | ⟨v, rfl⟩
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact (F.band_notMem_axes i s).2
  · rw [range_longitude]
    rintro ⟨u, hu⟩
    obtain ⟨⟨m, hm⟩, -⟩ :=
      F.torus_injective _ (F.longitude_mem_cross u) _ (F.meridian_mem_cross v) hu
    simp only at hm
    refine F.ne_intCast_of_longitude (u := u) ?_ m (by linarith)
    show F.torus (u, 0) ∈ circleSet F.lower
    rw [show F.torus (u, 0) = F.torus (0, v) from hu]
    exact hp.1

/-- The crossings of the lower circles with the longitude are off the meridian. -/
theorem notMem_meridian {p : S} (hp : p ∈ circleSet F.lower ∩ circleSet F.coreLongitude) :
    p ∉ range (graphCircle F.meridianChart 0) := by
  intro hm
  refine F.notMem_longitude (p := p) ⟨hp.1, ?_⟩ ?_
  · rw [circleSet_meridianSystem, ← range_meridian]
    exact Or.inr hm
  · rw [circleSet_coreLongitude, ← range_longitude] at hp
    refine hp.2.resolve_left fun h => ?_
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact (F.band_notMem_axes i s).1 hm

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- The longitude repeats with the period. -/
theorem periodic_longitude :
    Periodic (fun s => F.longitudeChart (s, (0 : ℝ → ℝ) s)) (2 * Real.pi) :=
  F.periodic_longitudeChart (h := fun _ => 0) fun _ => ⟨0, by simp⟩

/-- The longitude is an embedded circle. -/
theorem isSmoothEmbedding_longitude :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle F.longitudeChart 0) :=
  F.isSmoothEmbedding_longitudeChart (h := fun _ => 0) contDiff_const (fun _ => ⟨0, by simp⟩)
    F.longitude_mem_cross

/-- The cores and the longitude are a family of curves. -/
theorem isCurveFamily_coreLongitude : IsCurveFamily F.coreLongitude :=
  Diag.isCurveFamily_of_isSmoothEmbedding (fun k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [coreLongitude, Fin.snoc_last]
      exact F.isSmoothEmbedding_longitude
    | cast i =>
      simp only [coreLongitude, Fin.snoc_castSucc]
      exact (F.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp)
    (F.disjoint_snoc (fun _ _ => ⟨(_, 0), by simp, rfl⟩)
      fun u => ⟨(Complex.arg (u : ℂ) / (2 * Real.pi), 0), F.longitude_mem_cross _, rfl⟩)

/-- The cores and the meridian are a family of curves. -/
theorem isCurveFamily_meridianSystem : IsCurveFamily F.meridianSystem :=
  Diag.isCurveFamily_of_isSmoothEmbedding F.isSmoothEmbedding_meridianSystem
    F.disjoint_meridianSystem

omit [RiemannSurface S] in
/-- A translation by integers does not change the differential of the coordinates. -/
theorem bandDeriv_torus_translate {x y : ℝ × ℝ} (hx : x ∈ cross F.radius) (m n : ℤ)
    (hy : y = (x.1 + m, x.2 + n)) :
    Isotopy.bandDeriv F.torus y = Isotopy.bandDeriv F.torus x := by
  subst hy
  have hT : HasFDerivAt (fun z : ℝ × ℝ => (z.1 + (m : ℝ), z.2 + (n : ℝ)))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).add_const ((m : ℝ), (n : ℝ))
  have hmem : ((x.1 + m, x.2 + n) : ℝ × ℝ) ∈ cross F.radius :=
    mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨k, h⟩ => ⟨k + m, by push_cast; simpa using h⟩)
      fun ⟨k, h⟩ => ⟨k + n, by push_cast; simpa using h⟩)
  refine ContinuousLinearMap.ext fun v => ?_
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.torus ∘ fun z => (z.1 + (m : ℝ), z.2 + (n : ℝ))) x v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (x.1 + m, x.2 + n)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => (z.1 + (m : ℝ), z.2 + (n : ℝ))) x v) :=
    mfderiv_comp_apply x ((F.torus_isLocalDiffeomorphAt _ hmem).mdifferentiableAt (by simp))
      hT.differentiableAt.mdifferentiableAt v
  rw [hT.hasMFDerivAt.mfderiv,
    show (F.torus ∘ fun z => (z.1 + (m : ℝ), z.2 + (n : ℝ))) = F.torus from
      funext fun z => F.torus_periodic z m n] at h
  exact h.symm

/-- The velocity of a circle that runs as a graph of height zero. -/
theorem velocity_graphCircle_zero {G : ℝ × ℝ → S}
    (hper : Periodic (fun s => G (s, (0 : ℝ → ℝ) s)) (2 * Real.pi))
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => graphCircle G 0 (Circle.exp θ)) {s : ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0)) :
    velocity (graphCircle G 0) (Circle.exp s) =
      Isotopy.bandDeriv G (s, 0) ((1 : ℝ), (0 : ℝ)) := by
  rw [← RegionIndex.curveVelocity_comp_exp hc s]
  exact curveVelocity_comp (q := fun u => (u, (0 : ℝ))) hG
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ (0 : ℝ)))
    (Eventually.of_forall fun u => circleDescent_exp hper u)

/-- The lower circles cross the cores, the meridian and the longitude transversally. -/
theorem crosses_lower_axes :
    Crosses F.lower F.meridianSystem ∧ Crosses F.lower F.coreLongitude := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have core : ∀ (i : Fin t) (k : Fin (t + 1)) (θ φ : ℝ),
      F.lower k (Circle.exp θ) = graphCircle (F.band i) 0 (Circle.exp φ) →
      (conj (velocity (F.lower k) (Circle.exp θ)) *
        velocity (graphCircle (F.band i) 0) (Circle.exp φ)).im ≠ 0 := by
    intro i k θ φ h
    have hper := (F.isBand i).periodic_graph (h := 0) fun _ => rfl
    rw [graphCircle, circleDescent_exp hper] at h
    rw [velocity_graphCircle_zero hper (by
        have := (F.isCurveFamily_meridianSystem).contMDiff (Fin.castSucc i)
        simpa only [meridianSystem, Fin.snoc_castSucc] using this)
      (((F.isBand i).contMDiff _).mdifferentiableAt (by simp)), im_conj_mul_eq_signedArea,
      ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k)]
    exact F.lower_transverse_core k θ i φ h
  constructor <;> intro k j s u h <;>
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s <;> obtain ⟨φ, rfl⟩ := Circle.exp_surjective u <;>
    induction j using Fin.lastCases with
    | cast i =>
      simp only [meridianSystem, coreLongitude, Fin.snoc_castSucc] at h ⊢
      exact core i k θ φ h
    | last => ?_
  · have hc := (F.isCurveFamily_meridianSystem).contMDiff (Fin.last t)
    simp only [meridianSystem, Fin.snoc_last] at h hc ⊢
    rw [graphCircle, circleDescent_exp F.periodic_meridianChart] at h
    rw [velocity_graphCircle_zero F.periodic_meridianChart hc
      ((F.isLocalDiffeomorphAt_meridianChart (F.meridian_mem_cross _)).mdifferentiableAt (by simp)),
      im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k)]
    have hd := F.mfderiv_meridianChart (φ / (2 * Real.pi))
    rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at hd
    rw [show Isotopy.bandDeriv F.meridianChart (φ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd]
    exact (signedArea_smul_right _ _ _).trans_ne (mul_ne_zero (inv_ne_zero Real.two_pi_pos.ne')
      (F.lower_transverse_meridian k θ (φ / (2 * Real.pi)) h))
  · have hper := F.periodic_longitude
    have hc := (F.isCurveFamily_coreLongitude).contMDiff (Fin.last t)
    simp only [coreLongitude, Fin.snoc_last] at h hc ⊢
    rw [graphCircle, circleDescent_exp hper] at h
    rw [velocity_graphCircle_zero hper hc
      ((F.isLocalDiffeomorphAt_longitudeChart (F.longitude_mem_cross _)).mdifferentiableAt
        (by simp)),
      im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k)]
    have hd := F.mfderiv_longitudeChart (φ / (2 * Real.pi))
    rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at hd
    rw [show Isotopy.bandDeriv F.longitudeChart (φ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd]
    exact (signedArea_smul_right _ _ _).trans_ne (mul_ne_zero (inv_ne_zero Real.two_pi_pos.ne')
      (F.lower_transverse_longitude k θ (φ / (2 * Real.pi)) h))

/-- Meridian and longitude cross transversally. -/
theorem crosses_meridian_longitude (j : Fin (t + 1)) (s u : Circle)
    (h : F.meridianSystem j s = graphCircle F.longitudeChart 0 u) :
    (conj (velocity (F.meridianSystem j) s) * velocity (graphCircle F.longitudeChart 0) u).im ≠
      0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  induction j using Fin.lastCases with
  | cast i =>
    have hper := (F.isBand i).periodic_graph (h := 0) fun _ => rfl
    simp only [meridianSystem, Fin.snoc_castSucc] at h
    rw [show graphCircle (F.band i) 0 (Circle.exp θ) = F.band i (θ, 0) from
      circleDescent_exp hper θ] at h
    exact absurd ⟨_, h.symm⟩ (F.band_notMem_axes i θ).2
  | last =>
    have hper := F.periodic_longitude
    have hc := (F.isCurveFamily_meridianSystem).contMDiff (Fin.last t)
    have hc' := (F.isCurveFamily_coreLongitude).contMDiff (Fin.last t)
    simp only [meridianSystem, Fin.snoc_last] at h hc ⊢
    simp only [coreLongitude, Fin.snoc_last] at hc'
    rw [graphCircle, circleDescent_exp F.periodic_meridianChart, graphCircle,
      circleDescent_exp hper] at h
    set v := θ / (2 * Real.pi) with hv
    set w := φ / (2 * Real.pi) with hw
    change F.torus (0, v) = F.torus (w, 0) at h
    obtain ⟨⟨m, hm⟩, n, hn⟩ :=
      F.torus_injective _ (F.meridian_mem_cross v) _ (F.longitude_mem_cross w) h
    simp only at hm hn
    have hd := F.mfderiv_meridianChart v
    have hd' := F.mfderiv_longitudeChart w
    rw [div_mul_cancel₀ θ Real.two_pi_pos.ne'] at hd
    rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at hd'
    rw [velocity_graphCircle_zero F.periodic_meridianChart hc
        ((F.isLocalDiffeomorphAt_meridianChart (F.meridian_mem_cross _)).mdifferentiableAt
          (by simp)),
      velocity_graphCircle_zero hper hc'
        ((F.isLocalDiffeomorphAt_longitudeChart (F.longitude_mem_cross _)).mdifferentiableAt
          (by simp)), im_conj_mul_eq_signedArea,
      show Isotopy.bandDeriv F.meridianChart (θ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd,
      show Isotopy.bandDeriv F.longitudeChart (φ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd']
    -- both velocities are read at the same point through one translation
    have key : Isotopy.bandDeriv F.torus (w, 0) = Isotopy.bandDeriv F.torus (0, v) :=
      F.bandDeriv_torus_translate (F.meridian_mem_cross v) (-m) (-n) (by
        ext <;> simp <;> linarith)
    show signedArea ((2 * Real.pi)⁻¹ • Isotopy.bandDeriv F.torus (0, v) ((0 : ℝ), (1 : ℝ)))
      ((2 * Real.pi)⁻¹ • Isotopy.bandDeriv F.torus (w, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0
    rw [key, ← map_smul, ← map_smul, Isotopy.signedArea_map]
    refine mul_ne_zero ?_ (Isotopy.signedArea_unit_ne_zero
      ((F.torus_isLocalDiffeomorphAt _ (F.meridian_mem_cross v)).bijective_mfderiv (by simp)).1)
    simp

variable [CompactSpace S]

/-- **Finitely many points meet every coarse region**, with given finitely many ones. -/
theorem exists_finite_meets_coarse {W : Set S} (hW : W.Finite)
    (hWoff : Disjoint W (circleSet F.lower ∪ circleSet F.coarseSystem)) :
    ∃ B : Set S, B.Finite ∧ W ⊆ B ∧ Disjoint B (circleSet F.lower ∪ circleSet F.coarseSystem) ∧
      ∀ x ∉ circleSet F.lower ∪ circleSet F.coarseSystem, ∃ z ∈ B,
        z ∈ connectedComponentIn (circleSet F.lower ∪ circleSet F.coarseSystem)ᶜ x := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hLc : IsClosed (range (graphCircle F.longitudeChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_longitude.isEmbedding.continuous).isClosed
  have hMc : IsClosed (range (graphCircle F.meridianChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_meridianChart.isEmbedding.continuous).isClosed
  have hac : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hcoarse : circleSet F.coarseSystem =
      circleSet F.meridianSystem ∪ range (graphCircle F.longitudeChart 0) := circleSet_snoc _ _
  have hlon : circleSet F.coarseSystem ⊆
      circleSet F.coreLongitude ∪ range (graphCircle F.meridianChart 0) := by
    rw [circleSet_coarseSystem, circleSet_meridianSystem, range_meridian]
    rintro y ((hy | hy) | hy)
    · exact Or.inl (by rw [circleSet_coreLongitude]; exact Or.inl hy)
    · exact Or.inr hy
    · exact Or.inl hy
  refine Diag.exists_finite_meets_compl (fun p => ?_) hW hWoff
  by_cases hpL : p ∈ range (graphCircle F.longitudeChart 0)
  · by_cases hpM : p ∈ range (graphCircle F.meridianChart 0)
    · have hpa : p ∉ circleSet F.lower := by
        intro hpa
        refine F.notMem_longitude ⟨hpa, ?_⟩ hpL
        rw [circleSet_meridianSystem, ← range_meridian]
        exact Or.inr hpM
      refine Diag.exists_preconnected_cover_of_eventually F.isCurveFamily_meridianSystem
        (b := fun _ : Fin 1 => graphCircle F.longitudeChart 0)
        (Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => F.isSmoothEmbedding_longitude)
          fun i j hij => absurd (Subsingleton.elim i j) hij)
        (fun i _ s u h => F.crosses_meridian_longitude i s u h) ?_
      filter_upwards [hac.isOpen_compl.mem_nhds hpa] with y hy hyC
      rw [hcoarse] at hyC
      rcases hyC with h | h | h
      · exact absurd h hy
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨0, h⟩)
    · refine Diag.exists_preconnected_cover_of_eventually ha F.isCurveFamily_coreLongitude
        F.crosses_lower_axes.2 ?_
      filter_upwards [hMc.isOpen_compl.mem_nhds hpM] with y hy hyC
      exact hyC.imp id fun h => (hlon h).resolve_right hy
  · refine Diag.exists_preconnected_cover_of_eventually ha F.isCurveFamily_meridianSystem
      F.crosses_lower_axes.1 ?_
    filter_upwards [hLc.isOpen_compl.mem_nhds hpL] with y hy hyC
    exact hyC.imp id fun h => (hcoarse ▸ h).resolve_right hy

/-- **Far data of the coarse picture**, with given finitely many points among the far ones. -/
theorem exists_coarseFarData {E : Set S} (hE : E.Finite)
    (hEoff : E ⊆ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) :
    ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      E ⊆ Q ∧ HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hLc : IsClosed (range (graphCircle F.longitudeChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_longitude.isEmbedding.continuous).isClosed
  have hMc : IsClosed (range (graphCircle F.meridianChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_meridianChart.isEmbedding.continuous).isClosed
  have hac : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hcoarse : circleSet F.coarseSystem =
      circleSet F.meridianSystem ∪ range (graphCircle F.longitudeChart 0) := circleSet_snoc _ _
  have hlon : circleSet F.coarseSystem ⊆
      circleSet F.coreLongitude ∪ range (graphCircle F.meridianChart 0) := by
    rw [circleSet_coarseSystem, circleSet_meridianSystem, range_meridian]
    rintro y ((hy | hy) | hy)
    · exact Or.inl (by rw [circleSet_coreLongitude]; exact Or.inl hy)
    · exact Or.inr hy
    · exact Or.inl hy
  refine HS.exists_farData_union (κ := Bool)
    (c := fun b => cond b F.meridianSystem F.coreLongitude) ha
    (fun b => by cases b <;> [exact F.isCurveFamily_coreLongitude;
      exact F.isCurveFamily_meridianSystem])
    (fun b => by cases b <;> [exact F.crosses_lower_axes.2; exact F.crosses_lower_axes.1])
    (by
      rw [circleSet_coarseSystem, union_eq_iUnion]; exact iUnion_congr
        fun b => by cases b <;> rfl) ?_ ?_ hE hEoff
  · intro b p hp
    cases b
    · filter_upwards [hMc.isOpen_compl.mem_nhds (F.notMem_meridian hp)] with y hy hyb
      exact (hlon hyb).resolve_right hy
    · filter_upwards [hLc.isOpen_compl.mem_nhds (F.notMem_longitude hp)] with y hy hyb
      exact (hcoarse ▸ hyb).resolve_right hy
  · intro W hW hWoff
    exact F.exists_finite_meets_coarse hW hWoff

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.TriangleFrame
