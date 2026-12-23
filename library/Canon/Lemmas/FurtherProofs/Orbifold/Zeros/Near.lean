/-
The zeros of sections over orbifolds near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Singular
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Equivariant
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.LinearModel

/-!
# The zeros of sections near a point

Near a point of a four-dimensional orbifold whose local group has order at most two the zeros of a
section of a quaternionic bundle can be moved.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.proj_mem_singularSet_iff`: the singular
  points are those below fixed points.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_ne_zero_near`: moving the zeros near a point.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter Metric Module Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- If the moves `e` and `m` act on an open set and `e` is the identity, then the singular points
are those below the fixed points of the other move. -/
theorem OrbifoldSpace.IsUniformized.proj_mem_singularSet_iff {W : Set (Cover I X)}
    {s : Finset (Move I X)} (hW : IsUniformized W s) {e m : Move I X}
    (hs : ∀ k, k ∈ s ↔ k = e ∨ k = m) (he : ∀ u ∈ W, move e u = u) {u : Cover I X} (hu : u ∈ W) :
    proj u ∈ singularSet I X ↔ m ≠ e ∧ move m u = u := by
  have hm : m ∈ s := (hs m).2 (.inr rfl)
  have hmc : ContinuousAt (move m) u := (move m).continuousAt (hW.subset_source hm hu)
  rw [proj_mem_singularSet]
  constructor
  · intro h
    by_contra! h'
    have h1 : ∀ᶠ q : Cover I X × Cover I X in 𝓝 u ×ˢ 𝓝 u, m ≠ e → move m q.1 ≠ q.2 :=
      eventually_imp_distrib_left.2 fun hme =>
        ((hmc.tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (h' hme))
    obtain ⟨t, ht, ht'⟩ := eventually_prod_self_iff'.1 h1
    refine h (W ∩ t) (inter_mem (hW.isOpen.mem_nhds hu) ht) fun v hv w hw hvw => ?_
    obtain ⟨k, hk, hkw⟩ := hW.surjOn hv.1 ⟨hw.1, hvw.symm⟩
    have h2 : k = e := ((hs k).1 hk).elim id fun hkm => by_contra fun hke =>
      ht' v hv.2 w hw.2 (hkm ▸ hke) (hkm ▸ hkw)
    exact (he v hv.1).symm.trans (h2 ▸ hkw)
  · rintro ⟨hme, hmu⟩ N hN hi
    have h1 : ∀ᶠ v in 𝓝 u, v ∈ W ∧ v ∈ N ∧ move m v ∈ N :=
      (hW.isOpen.eventually_mem hu).and
        (Filter.Eventually.and hN (hmc.eventually (p := (· ∈ N)) (by rwa [hmu])))
    obtain ⟨v, hv, hvW, hvN, hmv⟩ := dense_regular.inter_nhds_nonempty h1
    have h2 := hi hmv hvN (proj_move m (hW.subset_source hm hvW))
    exact hme (hW.injOn hvW hv hm ((hs e).2 (.inl rfl)) (h2.trans (he v hvW).symm))

/-- **The zeros of a section near a point can be moved** to any other point near it which is
singular or not like the given one.  The section is changed near the point, and no such zeros appear
in the closed set `L`. -/
theorem QuaternionBundle.exists_ne_zero_near [T2Space X] {T : MetricFrame I X 4}
    (F : QuaternionBundle T) {x : X} (h : IsDoubleAt I (lift x : Cover I X)) {O : Set X}
    (hO : O ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ O ∧ ∀ y ∈ K, (y ∈ singularSet I X ↔ x ∈ singularSet I X) → ∀ N ∈ 𝓝 y,
      ∀ f : X → ℍ[ℝ], (∀ z ∈ O, F.IsSmoothAt f z) → ∀ L, IsClosed L →
        (∀ z ∈ L ∩ O, (z ∈ singularSet I X ↔ x ∈ singularSet I X) → f z ≠ 0) →
          ∃ (f' : X → ℍ[ℝ]) (C : Set X), IsCompact C ∧ C ⊆ O ∧
            (x ∉ singularSet I X → Disjoint C (singularSet I X)) ∧ EqOn f' f Cᶜ ∧
            (∀ z ∈ O, F.IsSmoothAt f' z) ∧ ∀ z ∈ O, z ∈ L ∪ K → z ∉ N →
              (z ∈ singularSet I X ↔ x ∈ singularSet I X) → f' z ≠ 0 := by
  classical
  obtain ⟨y₀, hy, rfl⟩ : ∃ y₀ : Cover I X, IsDoubleAt I y₀ ∧ proj y₀ = x := ⟨_, h, proj_lift x⟩
  obtain ⟨s, e, m, D, hDO, hy₀, h0, hW, hs, he, hm, hrank⟩ := F.exists_linearModel hy
    (continuous_proj.continuousAt.preimage_mem_nhds hO)
  set W := D.chart.source
  have hms : m ∈ s := (hs m).2 (.inr rfl)
  have hmW {u} (hu : u ∈ W) : move m u ∈ W := hW.mapsTo hms hu
  have hpm {u} (hu : u ∈ W) : proj (move m u) = proj u := proj_move m (hW.subset_source hms hu)
  -- the points like the given one are those below fixed points
  have hkind {u} (hu : u ∈ W) : (proj u ∈ singularSet I X ↔ proj y₀ ∈ singularSet I X) ↔
      D.onBase (D.chart u) = D.chart u := by
    rw [hW.proj_mem_singularSet_iff hs he hu, hW.proj_mem_singularSet_iff hs he hy₀,
      ← D.chart_move hu, D.chart.injOn.eq_iff (hmW hu) hu]
    by_cases hme : m = e
    · simp [hme, he u hu]
    · simp [hme, hm.resolve_left hme]
  have hball {u} (hu : u ∈ W) : D.chart u ∈ ball 0 D.radius := D.target_eq ▸ D.chart.map_source hu
  refine ⟨proj '' (W ∩ D.chart ⁻¹' ball 0 (D.radius / 4)), isOpenMap_proj.image_mem_nhds
    (inter_mem (hW.isOpen.mem_nhds hy₀) ((D.chart.continuousAt hy₀).preimage_mem_nhds ?_)), ?_, ?_⟩
  · rw [h0]
    exact ball_mem_nhds 0 (div_pos (nonempty_ball.1 ⟨_, hball hy₀⟩) four_pos)
  · rintro _ ⟨u, hu, rfl⟩
    exact hDO hu.1
  rintro _ ⟨v, ⟨hv, hvR⟩, rfl⟩ hvk N hN f hf L hL hfL
  -- the section in the coordinates
  let q (u : Cover I X) : ℍ[ℝ] := D.turn u (f (proj u))
  have hq {u} (hu : u ∈ W) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ q u :=
    (D.isSmoothAt_iff hu).1 (MetricBundle.isSmoothAt_proj.1 (hf _ (hDO hu)))
  have hqm {u} (hu : u ∈ W) : q (move m u) = D.onFibre (q u) := by
    refine eq_of_eventually_regular (f := fun u => q (move m u)) (g := fun u => D.onFibre (q u))
      ((hq (hmW hu)).continuousAt.comp ((move m).continuousAt (hW.subset_source hms hu)))
      (D.onFibre.continuous.continuousAt.comp (hq hu).continuousAt) ?_
    filter_upwards [hW.isOpen.mem_nhds hu] with w hw hwr
    rw [← D.turn_move hw hwr, ← hpm hw]
  have hp {p} (hp : p ∈ ball 0 D.radius) : D.chart.symm p ∈ W ∧ D.chart (D.chart.symm p) = p := by
    rw [← D.target_eq] at hp
    exact ⟨D.chart.map_target hp, D.chart.right_inv hp⟩
  have hsymm {p} (hp : p ∈ ball 0 D.radius) :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ D.chart.symm p := by
    rw [← D.target_eq] at hp
    exact D.contMDiffOn_symm.contMDiffAt (D.chart.open_target.mem_nhds hp)
  have hL' {p} (hpL : p ∈ closure (D.chart '' (W ∩ proj ⁻¹' L))) (hpR : p ∈ ball 0 D.radius) :
      proj (D.chart.symm p) ∈ L := by
    have h1 := (hsymm hpR).continuousAt.continuousWithinAt.mem_closure_image hpL
    refine (hL.preimage continuous_proj).closure_subset_iff.2 ?_ h1
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [D.chart.left_inv hu.1]
    exact hu.2
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ u ∈ W, ‖D.chart u - D.chart v‖ < ε → proj u ∈ N := by
    have h1 : ∀ᶠ p in 𝓝 (D.chart v), proj (D.chart.symm p) ∈ N :=
      ((continuous_proj.tendsto _).comp (hsymm (hball hv)).continuousAt).eventually
        (by rwa [D.chart.left_inv hv])
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε, hε, fun u hu huv => ?_⟩
    have h3 := h2 (by rwa [dist_eq_norm])
    rwa [D.chart.left_inv hu] at h3
  obtain ⟨r, ρ, hρ, hr, hrm, hrq, hr0⟩ := exists_equivariant_ne_zero (ι := Unit)
    (A := fun _ => D.onBase) (B := fun _ => D.onFibre) (R := D.radius)
    (r := fun p => q (D.chart.symm p)) (L := closure (D.chart '' (W ∩ proj ⁻¹' L)))
    (by rwa [iInf_const, iInf_const]) (fun p hpR => (contMDiffAt_iff_contDiffAt.1
      ((hq (hp hpR).1).comp p (hsymm hpR))).contDiffWithinAt)
    (fun _ p hpR => by
      rw [← hqm (hp hpR).1, ← D.chart.left_inv (hmW (hp hpR).1), D.chart_move (hp hpR).1,
        (hp hpR).2])
    isClosed_closure (fun p hpL hpm => (map_ne_zero_iff _ (D.turn _).injective).2
      (hfL _ ⟨hL' hpL.1 hpL.2, hDO (hp hpL.2).1⟩ ((hkind (hp hpL.2).1).2
        (by rw [(hp hpL.2).2]; exact hpm ()))))
    (fun _ => (hkind hv).1 hvk) (by simpa using hvR) hε
  -- the new section over the manifold
  let t (u : Cover I X) : ℍ[ℝ] := (D.turn u).symm (r (D.chart u))
  have htu (u) : D.turn u (t u) = r (D.chart u) := (D.turn u).apply_symm_apply _
  have ht {u} (hu : u ∈ W) : F.cover.IsSmoothAt t u := by
    refine (D.isSmoothAt_iff hu).2 ?_
    simp only [htu]
    exact (hr.contDiffAt (isOpen_ball.mem_nhds (hball hu))).contMDiffAt.comp u
      (D.contMDiffOn_chart.contMDiffAt (hW.isOpen.mem_nhds hu))
  have htm {u} (hu : u ∈ W) (hur : u ∈ regular) : t (move m u) = t u := by
    refine (D.turn (move m u)).injective ?_
    rw [htu, D.chart_move hu, hrm () _ (hball hu), D.turn_move hu hur, htu]
  have htp {u w} (hu : u ∈ W) (hw : w ∈ W) (huw : proj u = proj w) : t u = t w := by
    refine F.toMetricBundle.eq_of_proj_eq hW.isOpen (fun _ => ht) (fun u hu w hw huw => ?_)
      hu hw huw
    obtain ⟨k, hk, hkw⟩ := hW.surjOn hu.1 ⟨hw, huw.symm⟩
    obtain rfl | rfl := (hs k).1 hk
    · exact congrArg t ((he u hu.1).symm.trans hkw)
    · exact (htm hu.1 hu.2).symm.trans (congrArg t hkw)
  -- the new section
  let f' (z : X) : ℍ[ℝ] := if hz : z ∈ proj '' W then t hz.choose else f z
  have hf' {u} (hu : u ∈ W) : f' (proj u) = t u := by
    have hz : proj u ∈ proj '' W := ⟨u, hu, rfl⟩
    exact (dif_pos hz).trans (htp hz.choose_spec.1 hu hz.choose_spec.2)
  have hf0 {z} (hz : z ∉ proj '' W) : f' z = f z := dif_neg hz
  have hCR : closedBall 0 ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin 4)) D.radius :=
    closedBall_subset_ball hρ
  have hC : IsCompact (proj '' (D.chart.symm '' closedBall 0 ρ)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn fun p h =>
      (hsymm (hCR h)).continuousAt.continuousWithinAt).image continuous_proj
  have hCW : proj '' (D.chart.symm '' closedBall 0 ρ) ⊆ proj '' W :=
    image_mono (image_subset_iff.2 fun p h => (hp (hCR h)).1)
  have hfC : EqOn f' f (proj '' (D.chart.symm '' closedBall 0 ρ))ᶜ := fun z hz => by
    by_cases hzW : z ∈ proj '' W
    · obtain ⟨u, hu, rfl⟩ := hzW
      refine (hf' hu).trans ((D.turn u).injective ((htu u).trans ((hrq _ ?_).trans ?_)))
      · by_contra! h1
        exact hz ⟨_, ⟨_, mem_closedBall_zero_iff.2 h1.le, rfl⟩, congrArg proj (D.chart.left_inv hu)⟩
      · rw [D.chart.left_inv hu]
    · exact hf0 hzW
  refine ⟨f', _, hC, hCW.trans (image_subset_iff.2 hDO), fun hx => ?_, hfC, fun z hz => ?_,
    fun z hz hzL hzN hzk => ?_⟩
  · refine disjoint_left.2 fun z hz hzS => hx ?_
    obtain ⟨u, hu, rfl⟩ := hCW hz
    have h1 := (hW.proj_mem_singularSet_iff hs he hu).1 hzS
    exact (hW.proj_mem_singularSet_iff hs he hy₀).2 ⟨h1.1, hm.resolve_left h1.1⟩
  · by_cases hzW : z ∈ proj '' W
    · obtain ⟨u, hu, rfl⟩ := hzW
      refine MetricBundle.isSmoothAt_proj.2 ((ht hu).congr_of_eventuallyEq ?_)
      filter_upwards [hW.isOpen.mem_nhds hu] with w hw using hf' hw
    · refine (hf z hz).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds (mt (@hCW z) hzW)] with w hw using hfC hw
  · have key {u} (hu : u ∈ W) (huz : proj u = z)
        (h1 : D.chart u ∈ closure (D.chart '' (W ∩ proj ⁻¹' L)) ∨ ‖D.chart u‖ ≤ D.radius / 4) :
        f' z ≠ 0 := by
      subst huz
      rw [hf' hu]
      refine (map_ne_zero_iff _ (D.turn u).symm.injective).2 (hr0 _ (hball hu) h1
        (fun _ => (hkind hu).1 hzk) (not_lt.1 fun h2 => hzN (hεN u hu h2)))
    rcases hzL with hzL | ⟨u, hu, huz⟩
    · by_cases hzW : z ∈ proj '' W
      · obtain ⟨u, hu, huz⟩ := hzW
        exact key hu huz (.inl (subset_closure ⟨u, ⟨hu, by rwa [mem_preimage, huz]⟩, rfl⟩))
      · exact hf0 hzW ▸ hfL z ⟨hzL, hz⟩ hzk
    · exact key hu.1 huz (.inr (mem_ball_zero_iff.1 hu.2).le)

end FurtherProofs.Orbifold
