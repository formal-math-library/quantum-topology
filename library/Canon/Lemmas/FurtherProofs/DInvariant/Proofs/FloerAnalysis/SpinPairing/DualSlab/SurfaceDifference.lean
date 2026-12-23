import Canon.Lemmas.FloerAnalysis.SpinClass.BandShrink
import Canon.Lemmas.FloerAnalysis.SpinClass.TurnLog
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.DualSlab.LevelLift

/-!
# The difference on the surface

Let an integer function be constant on the regions and jump by `a i` across the circle `i` of
one side and by `b j` across the circle `j` of the other.  The lift of the first side less that
of the second, with `-b`, less the function is locally a continuous function beside every circle,
and an integer near every crossing, so it extends to a continuous function of the manifold.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_const_beside`
* `FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_surface_difference`
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Topology Manifold3 FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.SpinAdmissible
  FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- The region of a point of the level is a neighbourhood of it in the level. -/
theorem eventually_mem_region (F : LowerFlow w g) {C : Set M} (hC : IsClosed C) {x : M}
    (hx : x ∈ F.level \ C) :
    ∀ᶠ y in 𝓝[F.level] x, y ∈ connectedComponentIn (F.level \ C) x := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace R3 M
  have hO : IsOpen (F.crossing ∩ F.exit ⁻¹' Cᶜ) :=
    F.continuousOn_exit.isOpen_inter_preimage F.isOpen_crossing hC.isOpen_compl
  set O := F.crossing ∩ F.exit ⁻¹' Cᶜ
  have hxO : x ∈ O := ⟨F.mem_crossing_of_level hx.1, by
    rw [mem_preimage, F.exit_level hx.1]
    exact hx.2⟩
  have hW := hO.connectedComponentIn (x := x)
  have hsub : F.exit '' connectedComponentIn O x ⊆ connectedComponentIn (F.level \ C) x := by
    refine IsPreconnected.subset_connectedComponentIn (isPreconnected_connectedComponentIn.image _
      (F.continuousOn_exit.mono ((connectedComponentIn_subset _ _).trans inter_subset_left)))
      ⟨x, mem_connectedComponentIn hxO, F.exit_level hx.1⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨F.exit_mem_level (connectedComponentIn_subset _ _ hy).1,
      (connectedComponentIn_subset _ _ hy).2⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (mem_connectedComponentIn hxO)),
    self_mem_nhdsWithin] with y hy hyl
  exact hsub ⟨y, hy, F.exit_level hyl⟩

/-- **Beside one circle** the lift less a function jumping with it is constant. -/
theorem exists_const_beside (B : F.Bands L) (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) {C' : Set M} (hC' : IsClosed C') {φ : M → ℤ}
    (hφ : ∀ x ∈ F.level \ ((⋃ i, F.circle i) ∪ C'),
      ∀ y ∈ connectedComponentIn (F.level \ ((⋃ i, F.circle i) ∪ C')) x, φ y = φ x)
    (a : Fin g → ℤ) {i : Fin g} {θ : ℝ} (hq : B.param i (0, θ) ∉ C')
    (hjump : ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ (B.param i (δ, θ)) - φ (B.param i (-δ, θ)) = a i) :
    B.param i (0, θ) ∈ closure (F.level \ ((⋃ i, F.circle i) ∪ C')) ∧
      ∃ m : ℝ, ∀ᶠ x in 𝓝[F.level \ ((⋃ i, F.circle i) ∪ C')] B.param i (0, θ),
        levelLift B a x - φ x = m := by
  set A := F.level \ ((⋃ i, F.circle i) ∪ C')
  set q := B.param i (0, θ) with hqdef
  have hε := B.ε_pos i
  have hqi : q ∈ F.circle i := (B.mem_circle_iff_param hC hne).2 ⟨θ, rfl⟩
  obtain ⟨r, hrW, hr0, hrε, hrπ⟩ := ((B.eventually_rect_subset i (θ := θ)
    (hC'.union ((Set.toFinite ({i}ᶜ : Set (Fin g))).isClosed_biUnion
      fun j _ => (hC j).isClosed)).isOpen_compl (fun h => h.elim hq fun h => by
        obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
        exact hj (F.injective (tendsto_nhds_unique hj'.2 hqi.2)))).and
    (eventually_mem_nhdsWithin.and ((eventually_le_nhds (show (0 : ℝ) < B.ε i / 4 by linarith)
      |>.filter_mono nhdsWithin_le_nhds).and
        (eventually_le_nhds Real.pi_div_two_pos |>.filter_mono nhdsWithin_le_nhds)))).exists
  rw [mem_Ioi] at hr0
  have hstrip : ∀ {δ t : ℝ}, |δ| ≤ r → (δ, t) ∈ B.strip i := fun {δ t} h =>
    ⟨abs_le.1 (by linarith), mem_univ _⟩
  have hmemA : ∀ {δ t : ℝ}, |δ| ≤ r → |t - θ| ≤ r → δ ≠ 0 → B.param i (δ, t) ∈ A := by
    intro δ t hδ ht h0
    have hW := hrW δ t hδ ht
    refine ⟨F.exit_mem_level (B.crossing i δ t (by linarith)), fun h => h.elim (fun h => ?_)
      fun h => hW (Or.inl h)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases e : j = i
    · obtain ⟨t', ht'⟩ := (B.mem_circle_iff_param hC hne).1 (e ▸ hj)
      exact h0 (B.eq_of_param i (hstrip hδ) ⟨⟨by linarith, hε.le⟩, mem_univ _⟩ ht'.symm).1
    · exact hW (Or.inr (mem_iUnion₂.2 ⟨j, e, hj⟩))
  have hpre : ∀ I : Set ℝ, IsPreconnected I → (∀ δ ∈ I, |δ| ≤ r ∧ δ ≠ 0) → ∀ δ ∈ I, ∀ δ' ∈ I,
      ∀ t ∈ Ioo (θ - r) (θ + r), φ (B.param i (δ, t)) = φ (B.param i (δ', θ)) := by
    intro I hI hIs δ hδ δ' hδ' t ht
    have hsub : B.param i '' (I ×ˢ Ioo (θ - r) (θ + r)) ⊆ A := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact hmemA (hIs x hx).1 (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (hIs x hx).2
    have hθm : θ ∈ Ioo (θ - r) (θ + r) := ⟨by linarith, by linarith⟩
    refine hφ _ (hsub ⟨(δ', θ), ⟨hδ', hθm⟩, rfl⟩) _ ?_
    exact ((hI.prod isPreconnected_Ioo).image _ ((B.continuousOn_param i).mono fun p hp =>
      hstrip (hIs p.1 hp.1).1)).subset_connectedComponentIn ⟨(δ', θ), ⟨hδ', hθm⟩, rfl⟩ hsub
      ⟨(δ, t), ⟨hδ, ht⟩, rfl⟩
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 r := Ioo_mem_nhdsGT hr0
  refine ⟨?_, ?_⟩
  · have ht : Tendsto (fun δ => B.param i (δ, θ)) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
      have hcont : ContinuousAt (fun δ : ℝ => B.param i (δ, θ)) 0 :=
        ((B.continuousOn_param i).continuousAt (prod_mem_nhds (Icc_mem_nhds (by linarith) hε)
          univ_mem)).comp (f := fun δ : ℝ => (δ, θ)) (x := 0) (by fun_prop)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ht (hIoo.mono fun δ h => hmemA
      (by rw [abs_of_pos h.1]; exact h.2.le) (by simpa using hr0.le) h.1.ne')
  obtain ⟨δ₀, hδ₀, hj⟩ := (hIoo.and hjump).exists
  refine ⟨-(φ (B.param i (-δ₀, θ)) : ℝ), ?_⟩
  obtain ⟨-, -, -, -, -, ⟨U, hU, hUeq⟩, -⟩ := F.exists_band_disc i (B.isRadius i) hr0
    (by linarith [B.ε_le i]) (fun δ t h => B.crossing i δ t (by linarith))
    (fun δ t δ' t' h h' => B.inj i δ t δ' t' (by linarith) (by linarith))
    (θ₀ := θ) hr0 (by linarith [Real.pi_pos])
  have hqU : q ∈ U := (hUeq.le
    ⟨(0, θ), ⟨⟨by linarith, hr0⟩, by linarith, by linarith⟩, rfl⟩).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU), self_mem_nhdsWithin]
    with x hxU hxA
  obtain ⟨⟨δ, t⟩, ⟨hδ, ht⟩, rfl⟩ := hUeq.ge ⟨hxU, hxA.1⟩
  change levelLift B a (B.param i (δ, t)) - φ (B.param i (δ, t)) = _
  have h0 : δ ≠ 0 := fun h => hxA.2 (Or.inl (mem_iUnion.2
    ⟨i, (B.mem_circle_iff_param hC hne).2 ⟨t, h ▸ rfl⟩⟩))
  rw [levelLift_param_small B a i (p := (δ, t)) ((abs_lt.2 hδ).le.trans hrε)]
  rcases h0.lt_or_gt with h | h
  · rw [if_neg (not_lt.2 h.le), hpre (Ioo (-r) 0) isPreconnected_Ioo
      (fun x hx => ⟨abs_le.2 ⟨hx.1.le, by linarith [hx.2]⟩, hx.2.ne⟩) δ ⟨hδ.1, h⟩ (-δ₀)
      ⟨by linarith [hδ₀.2], by linarith [hδ₀.1]⟩ t ht]
    simp
  · rw [if_pos h, hpre (Ioo 0 r) isPreconnected_Ioo
      (fun x hx => ⟨abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩, hx.1.ne'⟩) δ ⟨h, hδ.2⟩ δ₀ hδ₀ t ht,
      ← hj]
    push_cast
    ring

end

/-- A punctured disc is preconnected. -/
theorem isPreconnected_punctured_disc {r : ℝ} (hr : 0 < r) :
    IsPreconnected {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r} := by
  have e : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r} = (fun z => r • z) '' {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨r⁻¹ • z, ?_, smul_inv_smul₀ hr.ne' z⟩
      rw [mem_ofPred_eq, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
      exact ⟨div_pos h0 hr, (div_lt_one hr).2 h1⟩
    · rintro ⟨z, ⟨h0, h1⟩, rfl⟩
      rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hr.le]
      exact ⟨mul_pos hr h0, by nlinarith⟩
  rw [e]
  exact Surface.PuncturedPlane.isPreconnected_punctured_ball.image _
    (continuous_const_smul r).continuousOn

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **The difference on the surface.** -/
theorem exists_surface_difference {S : Set M} {α β : Fin g → Circle → M}
    (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ j, IsEmbedding (β j))
    (hcross : ∀ p ∈ circleSet α ∩ circleSet β,
      ∃ c, IsCrossingChart S (circleSet α) (circleSet β) p c)
    {F : LowerFlow w g} (hFl : F.level = S) (hFc : ∀ i, F.circle i = range (α i))
    {G : LowerFlow w' g} (hGl : G.level = S) (hGc : ∀ j, G.circle j = range (β j))
    {L L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L) (B' : G.Bands L')
    {φ : M → ℤ}
    (hφ : ∀ x ∈ S \ (circleSet α ∪ circleSet β),
      ∀ y ∈ connectedComponentIn (S \ (circleSet α ∪ circleSet β)) x, φ y = φ x)
    {a b : Fin g → ℤ}
    (ha : ∀ i θ, B.param i (0, θ) ∉ circleSet β →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ (B.param i (δ, θ)) - φ (B.param i (-δ, θ)) = a i)
    (hb : ∀ j θ, B'.param j (0, θ) ∉ circleSet α →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ (B'.param j (δ, θ)) - φ (B'.param j (-δ, θ)) = b j) :
    ∃ h : M → ℝ, Continuous h ∧ S ⊆ closure (S \ (circleSet α ∪ circleSet β)) ∧
      ∀ q ∈ S \ (circleSet α ∪ circleSet β),
        h q = levelLift B a q - levelLift B' (-b) q - φ q := by
  classical
  have hC : ∀ i, IsCompact (F.circle i) := fun i => hFc i ▸ isCompact_range (hα i).continuous
  have hC' : ∀ j, IsCompact (G.circle j) := fun j => hGc j ▸ isCompact_range (hβ j).continuous
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hne' : ∀ j, (G.circle j).Nonempty := fun j => hGc j ▸ range_nonempty _
  have hA₁ : (⋃ i, F.circle i) = circleSet α := iUnion_congr hFc
  have hA₂ : (⋃ j, G.circle j) = circleSet β := iUnion_congr hGc
  have hcl₁ : IsClosed (circleSet α) := hA₁ ▸ isClosed_iUnion_of_finite fun i => (hC i).isClosed
  have hcl₂ : IsClosed (circleSet β) := hA₂ ▸ isClosed_iUnion_of_finite fun j => (hC' j).isClosed
  set A := S \ (circleSet α ∪ circleSet β)
  have hSc : IsClosed S := hFl ▸ F.isClosed_level
  set d : M → ℝ := fun q => levelLift B a q - levelLift B' (-b) q - φ q
  have hlA : ∀ x, x ∉ circleSet α → ContinuousWithinAt (levelLift B a) S x := fun x h =>
    hFl ▸ continuousWithinAt_levelLift B a fun i hi => h (hA₁ ▸ mem_iUnion.2 ⟨i, hi⟩)
  have hlB : ∀ x, x ∉ circleSet β → ContinuousWithinAt (levelLift B' (-b)) S x := fun x h =>
    hGl ▸ continuousWithinAt_levelLift B' (-b) fun i hi => h (hA₂ ▸ mem_iUnion.2 ⟨i, hi⟩)
  have hdA : ∀ x ∈ A, ContinuousWithinAt d A x := fun x hx => by
    refine (((hlA x fun h => hx.2 (Or.inl h)).mono sdiff_subset).sub
      ((hlB x fun h => hx.2 (Or.inr h)).mono sdiff_subset)).sub
      (continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => (φ x : ℝ)) ?_ rfl)
    have h := eventually_mem_region F (hcl₁.union hcl₂) (x := x) (by rw [hFl]; exact hx)
    rw [hFl] at h
    filter_upwards [h.filter_mono (nhdsWithin_mono _ sdiff_subset)] with y hy
    rw [hφ x hx y hy]
  -- one circle at most
  set S₁ := {x | x ∈ S ∧ (x ∉ circleSet α ∨ x ∉ circleSet β)}
  have hone : ∀ x ∈ S₁, x ∈ closure A ∧ ∃ y, Tendsto d (𝓝[A] x) (𝓝 y) := by
    rintro x ⟨hxS, hor⟩
    by_cases hx₁ : x ∈ circleSet α
    · have hx₂ : x ∉ circleSet β := hor.resolve_left (not_not_intro hx₁)
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hA₁.ge hx₁)
      obtain ⟨θ, rfl⟩ := (B.mem_circle_iff_param hC hne).1 hi
      obtain ⟨h1, m, hm⟩ := exists_const_beside B hC hne hcl₂ (φ := φ)
        (by rw [hA₁, hFl]; exact hφ) a hx₂ (ha i θ hx₂)
      rw [hA₁, hFl] at h1 hm
      refine ⟨h1, _, ((tendsto_const_nhds (x := m)).sub
        (((hlB _ hx₂).mono sdiff_subset).tendsto)).congr' (hm.mono fun y hy => ?_)⟩
      simp only [d]
      rw [← hy]
      ring
    by_cases hx₂ : x ∈ circleSet β
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hA₂.ge hx₂)
      obtain ⟨θ, rfl⟩ := (B'.mem_circle_iff_param hC' hne').1 hj
      obtain ⟨h1, m, hm⟩ := exists_const_beside B' hC' hne' hcl₁ (φ := φ)
        (by rw [hA₂, hGl, union_comm]; exact hφ) b hx₁ (hb j θ hx₁)
      rw [hA₂, hGl, union_comm] at h1 hm
      refine ⟨h1, _, (((hlA _ hx₁).mono sdiff_subset).tendsto.add
        (tendsto_const_nhds (x := m))).congr' (hm.mono fun y hy => ?_)⟩
      simp only [d]
      rw [levelLift_neg, ← hy]
      ring
    have hxA : x ∈ A := ⟨hxS, fun h => h.elim hx₁ hx₂⟩
    exact ⟨subset_closure hxA, _, (hdA x hxA).tendsto⟩
  set e := extendFrom A d
  have he : ContinuousOn e S₁ :=
    continuousOn_extendFrom (fun x hx => (hone x hx).1) fun x hx => (hone x hx).2
  have heA : ∀ q ∈ A, e q = d q := fun q hq => extendFrom_eq (subset_closure hq) (hdA q hq).tendsto
  -- every point
  have hall : ∀ x ∈ S, x ∈ closure A ∧ ∃ y, Tendsto d (𝓝[A] x) (𝓝 y) := by
    intro p hp
    by_cases hor : p ∉ circleSet α ∨ p ∉ circleSet β
    · exact hone p ⟨hp, hor⟩
    simp only [not_or, not_not] at hor
    obtain ⟨c, hc⟩ := hcross p hor
    have hint : ∀ᶠ q in 𝓝[S] p, ∃ m : ℤ, d q = m := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hA₁.ge hor.1)
      obtain ⟨θ, rfl⟩ := (B.mem_circle_iff_param hC hne).1 hi
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hA₂.ge hor.2)
      obtain ⟨θ', hθ'⟩ := (B'.mem_circle_iff_param hC' hne').1 hj
      filter_upwards [hFl ▸ eventually_levelLift_int B a (i := i) (θ := θ),
        hθ' ▸ hGl ▸ eventually_levelLift_int B' (-b) (i := j) (θ := θ')] with q ⟨m, hm⟩ ⟨m', hm'⟩
      exact ⟨m - m' - φ q, by simp only [d, hm, hm']; push_cast; ring⟩
    obtain ⟨W, hW, hpW, hWint⟩ := mem_nhdsWithin.1 hint
    obtain ⟨r, hr, hr1, hψc, hψW⟩ := exists_ball_mapsTo hc hW hpW
    set ψ : ℂ → M := fun z => ((c.symm z : S) : M)
    set X := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r}
    have hXb : X ⊆ Metric.ball 0 r := fun z hz => mem_ball_zero_iff.2 hz.2
    have hψX : ∀ z ∈ X, ψ z ∈ S₁ := fun z hz => by
      refine ⟨(c.symm z).2, ?_⟩
      by_contra hcon
      simp only [not_or, not_not] at hcon
      have hzb : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1 (hXb hz)
      exact norm_pos_iff.1 hz.1
        (Complex.ext ((hc.2.2 z hzb).2.1 hcon.2) ((hc.2.2 z hzb).1.1 hcon.1))
    have heint : ∀ z ∈ X, ∃ m : ℤ, e (ψ z) = m := fun z hz => by
      obtain ⟨hcl, y, hy⟩ := hone _ (hψX z hz)
      have := mem_closure_iff_nhdsWithin_neBot.1 hcl
      obtain ⟨m, hm⟩ := exists_int_of_tendsto (l := 𝓝[A] ψ z) (by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hψW z (hXb hz))),
          self_mem_nhdsWithin] with q hqW hqA using hWint ⟨hqW, hqA.1⟩) hy
      refine ⟨m, (extendFrom_eq hcl hy).trans ?_⟩
      exact tendsto_nhds_unique hy ((tendsto_const_nhds (x := (m : ℝ))).congr'
        (hm.mono fun q hq => hq.symm))
    have hz₀ : ((r / 2 : ℝ) : ℂ) ∈ X := by
      show 0 < ‖_‖ ∧ ‖_‖ < r
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r / 2)]
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, e (ψ (r / 2 : ℝ)), ?_⟩
    · refine closure_minimal (fun x hx => (hone x hx).1) isClosed_closure
        (?_ : p ∈ closure S₁)
      have h0 : (0 : ℂ) ∈ closure X := by
        refine Metric.mem_closure_iff.2 fun ε hε => ⟨((min ε r / 2 : ℝ) : ℂ), ?_, ?_⟩
        · show 0 < ‖_‖ ∧ ‖_‖ < r
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact ⟨by positivity, by linarith [min_le_right ε r]⟩
        · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [min_le_left ε r]
      have h := ((hψc.continuousAt (Metric.ball_mem_nhds 0 hr)).continuousWithinAt
        (s := X)).mem_closure h0 fun z hz => hψX z hz
      rwa [show ψ 0 = p from hc.2.1] at h
    have hnb : ψ '' Metric.ball 0 r ∈ 𝓝[S] p := by
      rw [← hc.2.1, nhdsWithin_eq_map_subtype_coe (c.symm 0).2, mem_map]
      have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ Metric.mem_ball_self one_pos
      refine mem_of_superset ((c.symm.isOpen_image_of_subset_source Metric.isOpen_ball
        ((Metric.ball_subset_ball hr1).trans hc.1.ge)).mem_nhds
          ⟨0, Metric.mem_ball_self hr, rfl⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    refine (tendsto_const_nhds (x := e (ψ (r / 2 : ℝ)))).congr' ?_
    filter_upwards [nhdsWithin_mono p (sdiff_subset : A ⊆ S) hnb, self_mem_nhdsWithin]
      with q ⟨z, hz, hzq⟩ hqA
    subst hzq
    have hzX : z ∈ X := ⟨norm_pos_iff.2 fun h => hqA.2 (Or.inl (by
      show ψ z ∈ circleSet α
      rw [h, show ψ 0 = p from hc.2.1]
      exact hor.1)), mem_ball_zero_iff.1 hz⟩
    rw [← heA _ hqA]
    exact eq_of_isPreconnected_of_intValued (isPreconnected_punctured_disc hr)
      (he.comp (hψc.mono hXb) hψX) heint hz₀ hzX
  obtain ⟨h, hh⟩ := ContinuousMap.exists_restrict_eq hSc
    ⟨_, (continuousOn_extendFrom (fun x hx => (hall x hx).1) fun x hx => (hall x hx).2).domRestrict⟩
  refine ⟨h, h.continuous, fun x hx => (hall x hx).1, fun q hq => ?_⟩
  exact (DFunLike.congr_fun hh ⟨q, hq.1⟩).trans (heA q hq)

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
