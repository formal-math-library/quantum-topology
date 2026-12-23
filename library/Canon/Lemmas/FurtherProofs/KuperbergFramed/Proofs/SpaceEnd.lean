/-
Diffeomorphisms of the ends of space extend over space.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.EscapeBalls
import Canon.Bridge.Proofs.CassonGordon.Balls
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.KnotFloer.Proofs.Fibred.Inclusions

/-!
# The end of space

A proper diffeomorphism of neighbourhoods of infinity in Euclidean three-space carries a large round
sphere to a sphere that bounds a ball, by Alexander's theorem, and every diffeomorphism of spheres
extends over the balls.  So near infinity the map agrees with a diffeomorphism of space.

## Main results

* `FurtherProofs.KuperbergFramed.exists_diffeomorph_eqOn_exterior_space`.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

open Canon.Chartwise

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- In a connected space a function with connected zeros is nonnegative on a connected set. -/
theorem isConnected_nonneg {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {h : X → ℝ}
    (hh : Continuous h) (h0 : IsConnected {x | h x = 0}) : IsConnected {x | 0 ≤ h x} := by
  obtain ⟨z, hz⟩ := h0.nonempty
  refine ⟨⟨z, (show h z = 0 from hz).ge⟩, ?_⟩
  have hA : IsClosed {x | 0 ≤ h x} := isClosed_le continuous_const hh
  have key : ∀ u v : Set X, IsClosed u → IsClosed v → {x | 0 ≤ h x} ⊆ u ∪ v → Disjoint u v →
      {x | h x = 0} ⊆ u → {x | 0 ≤ h x} ⊆ u := by
    intro u v hu hv hs hd h0u
    have hB : {x | 0 ≤ h x} ∩ v = {x | 0 < h x} ∩ uᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hxv⟩
        have hxu : x ∉ u := fun hxu => disjoint_left.1 hd hxu hxv
        exact ⟨lt_of_le_of_ne hx fun e => hxu (h0u e.symm), hxu⟩
      · rintro ⟨hx, hxu⟩
        have hx' : x ∈ {x | 0 ≤ h x} := (show 0 < h x from hx).le
        exact ⟨hx', (hs hx').resolve_left hxu⟩
    have hcl : IsClopen ({x | 0 ≤ h x} ∩ v) := ⟨hA.inter hv, by
      rw [hB]
      exact (isOpen_lt continuous_const hh).inter hu.isOpen_compl⟩
    rcases isClopen_iff.1 hcl with he | he
    · exact fun x hx => (hs hx).resolve_right fun hxv =>
        (eq_empty_iff_forall_notMem.1 he) x ⟨hx, hxv⟩
    · exact absurd (he.superset (mem_univ z)).2 (disjoint_left.1 hd (h0u hz))
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed hA).2 fun u v hu hv hs hd => ?_
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_eq hh continuous_const)).1
    h0.isPreconnected u v hu hv (Subset.trans (fun x (hx : h x = 0) => hx.ge) hs) hd with h1 | h1
  · exact .inl (key u v hu hv hs hd h1)
  · exact .inr (key v u hv hu (union_comm u v ▸ hs) hd.symm h1)

/-- A map which is proper at infinity carries closed sets on which it is continuous to closed
sets. -/
theorem isClosed_image_of_tendsto_cocompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [WeaklyLocallyCompactSpace Y] {g : X → Y}
    (hinf : Tendsto g (cocompact X) (cocompact Y)) {A : Set X} (hA : IsClosed A)
    (hg : ContinuousOn g A) : IsClosed (g '' A) := by
  have hp : IsProperMap (A.domRestrict g) := isProperMap_iff_tendsto_cocompact.2
    ⟨hg.domRestrict, hinf.comp hA.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩
  have := hp.isClosedMap.isClosed_range
  rwa [range_domRestrict] at this

/-- A smooth function of space, constant near a round ball, whose zeros are regular and form a round
sphere about the ball. -/
theorem exists_height {R : ℝ} (hR : 0 ≤ R) :
    ∃ k : E3 → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, ‖x‖ ≤ R + 1 → k x = 1) ∧
      (∀ x, 0 < k x ↔ ‖x‖ < R + 2) ∧ (∀ x, k x = 0 ↔ ‖x‖ = R + 2) ∧
      ∀ x, k x = 0 → fderiv ℝ k x ≠ 0 := by
  let θ : E3 → ℝ := fun x => Real.smoothTransition (‖x‖ ^ 2 - (R + 1) ^ 2)
  have hθ : ∀ x, (R + 1) ^ 2 + 1 ≤ ‖x‖ ^ 2 → θ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hfar : ∀ x : E3, R + 2 ≤ ‖x‖ → θ x = 1 := fun x hx => hθ x (by nlinarith)
  let k : E3 → ℝ := fun x => 1 - θ x + θ x * ((R + 2) ^ 2 - ‖x‖ ^ 2)
  have hpos : ∀ x, 0 < k x ↔ ‖x‖ < R + 2 := fun x => by
    refine ⟨fun h => not_le.1 fun hx => ?_, fun hx => ?_⟩
    · simp only [k, hfar x hx] at h
      nlinarith
    · have h0 : 0 ≤ θ x := Real.smoothTransition.nonneg _
      have h1 : θ x ≤ 1 := Real.smoothTransition.le_one _
      have h2 : 0 < (R + 2) ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      rcases h0.eq_or_lt with h0 | h0
      · simp [k, ← h0]
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 h2)
  have hzero : ∀ x, k x = 0 ↔ ‖x‖ = R + 2 := fun x => by
    refine ⟨fun h => ?_, fun hx => by simp [k, hx, hfar x hx.ge]⟩
    have h1 : R + 2 ≤ ‖x‖ := not_lt.1 fun hx => ((hpos x).2 hx).ne' h
    simp only [k, hfar x h1] at h
    nlinarith
  refine ⟨k, ?_, fun x hx => ?_, hpos, hzero, fun x hx hd => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : E3 => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
    have h2 : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (h1.sub contDiff_const)
    exact (contDiff_const.sub h2).add (h2.mul (contDiff_const.sub h1))
  · have h1 : θ x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x])
    simp [k, h1]
  · have hx2 : ‖x‖ = R + 2 := (hzero x).1 hx
    have hev : k =ᶠ[𝓝 x] fun y => (R + 2) ^ 2 - ‖y‖ ^ 2 := by
      have : ∀ᶠ y : E3 in 𝓝 x, (R + 1) ^ 2 + 1 < ‖y‖ ^ 2 :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
          show _ < ‖x‖ ^ 2
          rw [hx2]
          nlinarith)
      filter_upwards [this] with y hy
      simp [k, hθ y hy.le]
    have h2 : HasFDerivAt (fun y : E3 => (R + 2) ^ 2 - ‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub _
    rw [hev.fderiv_eq, h2.fderiv] at hd
    have h3 := DFunLike.congr_fun hd x
    simp [hx2] at h3
    linarith

/-- A diffeomorphism that is proper at infinity carries the outside of a large ball to the outside
of a compact side in which spheres bound balls. -/
theorem exists_side {g : OpenPartialHomeomorph E3 E3} (hg : ContDiffOn ℝ ∞ g g.source)
    (hg' : ContDiffOn ℝ ∞ g.symm g.target) (hinf : Tendsto g (cocompact E3) (cocompact E3))
    {R : ℝ} (hR : 0 ≤ R) (hs : {x | R < ‖x‖} ⊆ g.source) {k : E3 → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk1 : ∀ x, ‖x‖ ≤ R + 1 → k x = 1) (hkpos : ∀ x, 0 < k x ↔ ‖x‖ < R + 2)
    (hk0 : ∀ x, k x = 0 ↔ ‖x‖ = R + 2) (hkd : ∀ x, k x = 0 → fderiv ℝ k x ≠ 0) :
    ∃ h : E3 → ℝ, IsRegularSide h ∧ SpheresBoundBalls {y | 0 < h y} ∧
      (∀ x, R < ‖x‖ → h (g x) = k x) ∧ ∀ y, h y ≤ 0 → ∃ x, R + 2 ≤ ‖x‖ ∧ g x = y := by
  classical
  have hclosed : ∀ r, R < r → IsClosed (g '' {x | r ≤ ‖x‖}) := fun r hr =>
    isClosed_image_of_tendsto_cocompact hinf (isClosed_le continuous_const continuous_norm)
      (g.continuousOn.mono fun x hx => hs (hr.trans_le hx))
  have hopen : ∀ r, R ≤ r → IsOpen (g '' {x | r < ‖x‖}) := fun r hr =>
    g.isOpen_image_of_subset_source (isOpen_lt continuous_const continuous_norm)
      fun x hx => hs (hr.trans_lt hx)
  let h : E3 → ℝ := fun y => if y ∈ g '' {x | R < ‖x‖} then k (g.symm y) else 1
  have hgk : ∀ x, R < ‖x‖ → h (g x) = k x := fun x hx => by
    simp only [h, if_pos (mem_image_of_mem g (show x ∈ {x | R < ‖x‖} from hx)), g.left_inv (hs hx)]
  have hout : ∀ y, h y ≤ 0 → ∃ x, R + 2 ≤ ‖x‖ ∧ g x = y := fun y hy => by
    by_cases hW : y ∈ g '' {x | R < ‖x‖}
    · obtain ⟨x, hx, rfl⟩ := hW
      rw [hgk x hx] at hy
      exact ⟨x, not_lt.1 fun h1 => hy.not_gt ((hkpos x).2 h1), rfl⟩
    · simp only [h, if_neg hW] at hy
      linarith
  have hsm : ContDiff ℝ ∞ h := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hW : y ∈ g '' {x | R < ‖x‖}
    · have ht : y ∈ g.target := by
        obtain ⟨x, hx, rfl⟩ := hW
        exact g.map_source (hs hx)
      refine ContDiffAt.congr_of_eventuallyEq
        (hk.contDiffAt.comp y (hg'.contDiffAt (g.open_target.mem_nhds ht))) ?_
      filter_upwards [(hopen R le_rfl).mem_nhds hW] with z hz
      simp only [h, if_pos hz, Function.comp_apply]
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      have hC : y ∈ (g '' {x | R + 1 ≤ ‖x‖})ᶜ := fun hy =>
        hW (image_mono (fun x (hx : R + 1 ≤ ‖x‖) => show R < ‖x‖ by linarith) hy)
      filter_upwards [(hclosed (R + 1) (by linarith)).isOpen_compl.mem_nhds hC] with z hz
      by_cases hzW : z ∈ g '' {x | R < ‖x‖}
      · obtain ⟨x, hx, rfl⟩ := hzW
        rw [hgk x hx]
        exact hk1 x (not_lt.1 fun h1 => hz ⟨x, h1.le, rfl⟩)
      · simp only [h, if_neg hzW]
  have hzero : {y | h y = 0} = g '' sphere 0 (R + 2) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hout y (le_of_eq hy)
      refine ⟨x, mem_sphere_zero_iff_norm.2 ((hk0 x).1 ?_), rfl⟩
      rw [← hgk x (by linarith)]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      have hx := mem_sphere_zero_iff_norm.1 hx
      show h (g x) = 0
      rw [hgk x (by linarith)]
      exact (hk0 x).2 hx
  have hsph : ContinuousOn g (sphere 0 (R + 2)) := g.continuousOn.mono fun x hx =>
    hs (show R < ‖x‖ by linarith [mem_sphere_zero_iff_norm.1 hx])
  have hconn : IsConnected {y | h y = 0} := by
    rw [hzero]
    exact (isConnected_sphere one_lt_rank 0 (by linarith)).image _ hsph
  -- the image contains the outside of a ball
  obtain ⟨B, hB⟩ : ∃ B, {y | B ≤ ‖y‖} ⊆ g '' {x | R + 2 < ‖x‖} := by
    obtain ⟨B, hB⟩ :=
      ((isCompact_sphere 0 (R + 2)).image_of_continuousOn hsph).isBounded.subset_ball 0
    refine ⟨B, (Manifold3.isPreconnected_setOf_le_norm one_lt_rank B).subset_left_of_subset_union
      (hopen (R + 2) (by linarith)) (hclosed (R + 2) (by linarith)).isOpen_compl ?_ ?_ ?_⟩
    · exact disjoint_compl_right.mono_left (image_mono fun x (hx : R + 2 < ‖x‖) => hx.le)
    · intro y hy
      refine or_iff_not_imp_right.2 fun hyC => ?_
      obtain ⟨x, hx, rfl⟩ := not_not.1 hyC
      refine ⟨x, show R + 2 < ‖x‖ from lt_of_le_of_ne hx fun e => ?_, rfl⟩
      exact (mem_ball_zero_iff.1 (hB ⟨x, mem_sphere_zero_iff_norm.2 e.symm, rfl⟩)).not_ge hy
    · have h1 : ∀ᶠ x in cocompact E3, B ≤ ‖g x‖ :=
        hinf.eventually (tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop B))
      have h2 : ∀ᶠ x in cocompact E3, R + 2 < ‖x‖ :=
        tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (R + 2))
      obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
      exact ⟨g x, hx1, x, hx2, rfl⟩
  have hneg : ∀ x, R + 2 ≤ ‖x‖ → h (g x) ≤ 0 := fun x hx => by
    rw [hgk x (by linarith)]
    exact not_lt.1 fun h1 => ((hkpos x).1 h1).not_ge hx
  refine ⟨h, ⟨hsm.contMDiff, fun y hy hd => ?_, ?_, hconn, isConnected_nonneg hsm.continuous hconn⟩,
    ?_, hgk, hout⟩
  · obtain ⟨x, hx, rfl⟩ := hzero.subset hy
    have hx := mem_sphere_zero_iff_norm.1 hx
    have hxR : R < ‖x‖ := by linarith
    refine hkd x ((hk0 x).2 hx) ?_
    have hev : k =ᶠ[𝓝 x] h ∘ g := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxR] with z hz
      exact (hgk z hz).symm
    rw [mfderiv_eq_fderiv] at hd
    rw [hev.fderiv_eq, fderiv_comp x (hsm.contDiffAt.differentiableAt (by simp))
      ((hg.contDiffAt (g.open_source.mem_nhds (hs hxR))).differentiableAt (by simp)), hd]
    exact ContinuousLinearMap.zero_comp _
  · refine (isCompact_closedBall (0 : E3) B).of_isClosed_subset
      (isClosed_le continuous_const hsm.continuous) fun y hy => ?_
    refine mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => ?_)
    obtain ⟨x, hx, rfl⟩ := hB h1.le
    have hx : R + 2 < ‖x‖ := hx
    have h2 : k x = 0 := le_antisymm (by rw [← hgk x (by linarith)]; exact hneg x hx.le)
      (by rw [← hgk x (by linarith)]; exact hy)
    exact hx.ne' ((hk0 x).1 h2)
  · refine SpheresBoundBalls.of_not_subset_ball (P := univ)
      (CassonGordon.BallsIn.spheresBoundBalls (CassonGordon.ballsIn_of_chart
        (φ := OpenPartialHomeomorph.refl E3) contMDiffOn_id contMDiffOn_id rfl))
      (subset_univ _) fun y _ hy => ?_
    obtain ⟨x, hx, rfl⟩ := hout y (not_lt.1 hy)
    refine ⟨g '' {x | R + 2 ≤ ‖x‖}, (Manifold3.isPreconnected_setOf_le_norm one_lt_rank _).image _
      (g.continuousOn.mono fun x hx => hs (show R < ‖x‖ by linarith [show R + 2 ≤ ‖x‖ from hx])),
      ⟨x, hx, rfl⟩, ?_, fun Φ hΦ _ hsub => ?_⟩
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact (hneg z hz).not_gt
    · have hb := (((isCompact_closedBall (0 : E3) 1).image_of_continuousOn
        (Φ.continuousOn_symm.mono (hΦ ▸ subset_univ _))).isBounded).subset
        (hsub.trans (image_mono ball_subset_closedBall))
      have h1 : {y : E3 | B ≤ ‖y‖} ⊆ g '' {x | R + 2 ≤ ‖x‖} :=
        hB.trans (image_mono fun x (hx : R + 2 < ‖x‖) => hx.le)
      refine NormedSpace.unbounded_univ ℝ E3
        (((hb.subset h1).union (isBounded_closedBall (x := 0) (r := B))).subset fun y _ => ?_)
      exact (le_total B ‖y‖).imp id mem_closedBall_zero_iff.2

/-- A proper diffeomorphism of neighbourhoods of infinity in space agrees near infinity with a
diffeomorphism of space. -/
theorem exists_diffeomorph_eqOn_exterior_space
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKg : Kᶜ ⊆ g.source)
    (hinf : Tendsto g (cocompact (EuclideanSpace ℝ (Fin 3)))
      (cocompact (EuclideanSpace ℝ (Fin 3)))) :
    ∃ (H : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (K' : Set (EuclideanSpace ℝ (Fin 3))), IsCompact K' ∧ ∀ x ∉ K', H x = g x := by
  classical
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  have hs : {x | R < ‖x‖} ⊆ g.source := fun x hx => hKg fun hxK =>
    (mem_ball_zero_iff.1 (hKR hxK)).not_gt hx
  obtain ⟨k, hk, hk1, hkpos, hk0, hkd⟩ := exists_height hR.le
  obtain ⟨h, hh, hb, hhk, hhout⟩ := exists_side (g := OpenPartialHomeomorph.refl E3)
    contDiffOn_id contDiffOn_id tendsto_id hR.le (subset_univ _) hk hk1 hkpos hk0 hkd
  obtain ⟨h', hh', hb', hhk', hhout'⟩ := exists_side hg hg' hinf hR.le hs hk hk1 hkpos hk0 hkd
  have hin : ∀ x, 0 < h x ↔ ‖x‖ < R + 2 := fun x => by
    refine ⟨fun hx => not_le.1 fun h1 => ?_, fun hx => not_le.1 fun h1 => ?_⟩
    · have : h x = k x := hhk x (by linarith)
      exact h1.not_gt ((hkpos x).1 (this ▸ hx))
    · obtain ⟨x', hx', e⟩ := hhout x h1
      exact hx'.not_gt (show ‖x'‖ < R + 2 from (show x' = x from e) ▸ hx)
  have hzero : ∀ x, h x = 0 ↔ ‖x‖ = R + 2 := fun x => by
    rcases lt_or_ge ‖x‖ (R + 2) with h1 | h1
    · exact iff_of_false ((hin x).2 h1).ne' h1.ne
    · rw [show h x = k x from hhk x (by linarith), hk0]
  let φ := g.restrOpen {x | R < ‖x‖} (isOpen_lt continuous_const continuous_norm)
  have hφ : IsSideGerm h h' φ :=
    { contMDiffOn := (hg.mono inter_subset_left).contMDiffOn
      contMDiffOn_symm := (hg'.mono inter_subset_left).contMDiffOn
      subset_source := fun x hx => by
        have hx : R < ‖x‖ := by linarith [(hzero x).1 hx]
        exact ⟨hs hx, hx⟩
      image_eq := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx := (hzero x).1 hx
          exact (hhk' x (by linarith)).trans ((hk0 x).2 hx)
        · intro hy
          obtain ⟨x, hx, rfl⟩ := hhout' y (le_of_eq hy)
          refine ⟨x, (hzero x).2 ((hk0 x).1 ?_), rfl⟩
          exact (hhk' x (by linarith)).symm.trans hy
      pos_iff := fun x hx => by
        rw [hin, ← hkpos, ← hhk' x hx.2]
        rfl }
  have hS : Nonempty ({x | h x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have hR2 : (0 : ℝ) < R + 2 := by linarith
    refine ⟨(Homeomorph.smulOfNeZero (R + 2)⁻¹ (inv_ne_zero hR2.ne')).subtype fun x => ?_⟩
    show h x = 0 ↔ (R + 2)⁻¹ • x ∈ sphere (0 : E3) 1
    rw [hzero, mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR2.le,
      inv_mul_eq_one₀ hR2.ne']
    exact eq_comm
  obtain ⟨Ψ, hΨ, hΨ', hΨs, hΨi, hΨφ⟩ := exists_extension_ball hh hh' hS hb hb' hφ
  let H : E3 → E3 := fun x => if ‖x‖ < R + 2 then Ψ x else g x
  have hHΨ : ∀ x, ‖x‖ < R + 2 → H x = Ψ x := fun x hx => if_pos hx
  have hHg : ∀ x, R + 2 ≤ ‖x‖ → H x = g x := fun x hx => if_neg hx.not_gt
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := fun x => by
    rcases lt_or_ge ‖x‖ (R + 2) with h1 | h1
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn Ψ hΨ hΨ' (hΨs ((hin x).2 h1).le)) ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with z hz
      exact (hHΨ z hz).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn g hg.contMDiffOn hg'.contMDiffOn
          (hs (show R < ‖x‖ by linarith))) ?_
      rcases h1.eq_or_lt with h2 | h2
      · have h3 : x ∈ {x | h x = 0} := (hzero x).2 h2.symm
        filter_upwards [hΨφ.filter_mono (nhds_le_nhdsSet h3)] with z hz
        rcases lt_or_ge ‖z‖ (R + 2) with h3 | h3
        · exact hz.symm.trans (hHΨ z h3).symm
        · exact (hHg z h3).symm
      · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with z hz
        exact (hHg z (le_of_lt hz)).symm
  have hΨ0 : ∀ x, h x = 0 → Ψ x = g x := fun x hx =>
    (hΨφ.self_of_nhdsSet x hx :)
  have hside : ∀ x, 0 < h' (H x) ↔ ‖x‖ < R + 2 := fun x => by
    rcases lt_or_ge ‖x‖ (R + 2) with h1 | h1
    · refine iff_of_true ?_ h1
      have h2 : 0 < h x := (hin x).2 h1
      rw [hHΨ x h1]
      refine lt_of_le_of_ne (hΨi.subset ⟨x, h2.le, rfl⟩) fun h0 => ?_
      obtain ⟨z, hz, hzx⟩ := hφ.image_eq.superset h0.symm
      have hz : h z = 0 := hz
      have h3 : z = x := Ψ.injOn (hΨs hz.ge) (hΨs h2.le) ((hΨ0 z hz).trans hzx)
      exact h2.ne' (h3 ▸ hz)
    · refine iff_of_false ?_ h1.not_gt
      rw [hHg x h1, hhk' x (by linarith), hkpos]
      exact h1.not_gt
  have hbij : Function.Bijective H := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h1 : ‖x‖ < R + 2 ↔ ‖y‖ < R + 2 := by rw [← hside, ← hside, hxy]
      rcases lt_or_ge ‖x‖ (R + 2) with hx | hx
      · rw [hHΨ x hx, hHΨ y (h1.1 hx)] at hxy
        exact Ψ.injOn (hΨs ((hin x).2 hx).le) (hΨs ((hin y).2 (h1.1 hx)).le) hxy
      · have hy : R + 2 ≤ ‖y‖ := not_lt.1 fun hy => hx.not_gt (h1.2 hy)
        rw [hHg x hx, hHg y hy] at hxy
        exact g.injOn (hs (show R < ‖x‖ by linarith)) (hs (show R < ‖y‖ by linarith)) hxy
    · rcases lt_or_ge 0 (h' y) with hy | hy
      · obtain ⟨x, hx, rfl⟩ := hΨi.superset hy.le
        rcases (show 0 ≤ h x from hx).eq_or_lt with h0 | h0
        · exact ⟨x, (hHg x ((hzero x).1 h0.symm).ge).trans (hΨ0 x h0.symm).symm⟩
        · exact ⟨x, hHΨ x ((hin x).1 h0)⟩
      · obtain ⟨x, hx, rfl⟩ := hhout' y hy
        exact ⟨x, hHg x hx⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, closedBall 0 (R + 2), isCompact_closedBall _ _,
    fun x hx => hHg x (not_le.1 fun h1 => hx (mem_closedBall_zero_iff.2 h1)).le⟩

end FurtherProofs.KuperbergFramed

end
