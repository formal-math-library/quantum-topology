/-
Filling in bubbles along a family of connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FillCut
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ShellEnergy

/-!
# Filling in bubbles

The energy of a family of connections concentrates at finitely many points. The connections are
changed near the orbits of these points, so that little energy is left there.

## Main results

* `FurtherProofs.PropertyP.exists_isCut_near`: one orbit.
* `FurtherProofs.PropertyP.exists_isCut_finset`: finitely many orbits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The error of the filling tends to zero with the radius. -/
theorem tendsto_fillError {K : ℝ} (hK : 0 ≤ K) (C : ℝ) : Tendsto (fun s : ℝ =>
    C * ((√(K * s) + s ^ 2) * s ^ (-1 / 3 : ℝ) + s ^ (2 / 3 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ a : ℝ, 0 < a → Tendsto (fun s : ℝ => s ^ a) (𝓝[>] 0) (𝓝 0) := fun a ha => by
    have h := (Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 := ((((h1 (1 / 6) (by norm_num)).const_mul √K).add (h1 (5 / 3) (by norm_num))).add
    (h1 (2 / 3) (by norm_num))).const_mul C
  simp only [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Real.sqrt_mul hK, add_mul, mul_assoc, Real.sqrt_eq_rpow s, ← Real.rpow_add hs,
    ← Real.rpow_natCast s 2, ← Real.rpow_add hs]
  norm_num

/-- Bounds near the points of a compact set. -/
theorem eventually_forall_of_isCompact {κ X : Type*} [TopologicalSpace X] {l : Filter κ}
    {p : κ → X → Prop} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, p n y) : ∀ᶠ n in l, ∀ y ∈ K, p n y := by
  choose! V hV hVn using h
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover V hV
  filter_upwards [(eventually_all_finset t).2 fun x hx => hVn x (htK x hx)] with n hn y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  exact hn x hx y hyx

/-- **Filling in the bubbles of one orbit.** -/
theorem exists_isCut_near (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (ht : IsTwist e q) {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ n, IsConnection I q (A n)) {x : M} (hx : HasOuterExtension I q x)
    (hann : ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    {N : Set M} (hN : N ∈ 𝓝 x) {Λ : ℝ} (hΛ : ∀ y ∈ N, y ≠ x → ∃ V ∈ 𝓝 y, ∀ᶠ n in l, ∀ z ∈ V,
      ∀ i, ‖selfDualCurvature he (A n) i z‖ ≤ Λ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ D ∈ 𝓝 x, D ⊆ N ∧ ∀ᶠ n in l, ∀ A', IsConnection I q A' →
      (∀ y ∈ N, energyDensity he A' y = energyDensity he (A n) y ∧
        ∀ i, ‖selfDualCurvature he A' i y‖ = ‖selfDualCurvature he (A n) i y‖) →
      ∃ A'', IsCut he P A' A'' (⋃ g : G, (fun y => g • y) '' D) η := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨θ₀, hθ₀, hshell⟩ := exists_shell_energy_le (q := q) he
  obtain ⟨p, r, R, C, ε, s₀, hp, rfl, hpN, hε, hs₀, hs₀R, hfill⟩ :=
    exists_isCut_of_shell he ht P hx hθ₀ Λ hN
  obtain ⟨V, hV, hVN, hVc⟩ := local_compact_nhds hN
  obtain ⟨K, s₁, hs₁, hK⟩ := hshell hp le_rfl hA ⟨Λ, V, hV, fun W hW =>
    (eventually_forall_of_isCompact (hVc.diff isOpen_interior) fun y hy =>
      hΛ y (hVN hy.1) fun h => hy.2 (h ▸ mem_interior_iff_mem_nhds.2 hW)).mono
        fun n hn y hy => hn y ⟨hy.1, fun h => hy.2 (interior_subset h)⟩⟩ hann
  obtain ⟨s, hs, ⟨hss₀, hss₁⟩, hsε, hsη⟩ : ∃ s : ℝ, 0 < s ∧ (s < s₀ ∧ s < s₁) ∧ |K| * s ≤ ε ∧
      ENNReal.ofReal (C * ((√(|K| * s) + s ^ 2) * s ^ (-1 / 3 : ℝ) + s ^ (2 / 3 : ℝ))) ≤ η := by
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, |K| * s ≤ ε := by
      have h2 : Tendsto (fun s : ℝ => |K| * s) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul |K|).tendsto 0).mono_left nhdsWithin_le_nhds
      exact h2.eventually (ge_mem_nhds hε)
    have h2 := ENNReal.tendsto_ofReal (tendsto_fillError (abs_nonneg K) C)
    rw [ENNReal.ofReal_zero] at h2
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 (min s₀ s₁) := Ioo_mem_nhdsGT (lt_min hs₀ hs₁)
    obtain ⟨s, ⟨h3, h4⟩, h5, h6⟩ := (h3.and (h1.and (h2.eventually (ge_mem_nhds hη)))).exists
    exact ⟨s, h3, lt_min_iff.1 h4, h5, h6⟩
  have hsR : closedBall (0 : E₄) s ⊆ ball 0 R := closedBall_subset_ball (hss₀.trans hs₀R)
  have hshellN : ∀ y ∈ closedBall (0 : E₄) s, p y ∈ N := fun y hy =>
    hpN (mem_image_of_mem p (hsR hy))
  have hT : IsCompact (closedBall (0 : E₄) s \ ball 0 (s / 10000)) :=
    (isCompact_closedBall 0 s).diff isOpen_ball
  have hΛs := eventually_forall_of_isCompact (l := l) (hT.image_of_continuousOn
    (hp.contMDiffOn.continuousOn.mono (sdiff_subset.trans hsR))) (p := fun n z => ∀ i,
      ‖selfDualCurvature he (A n) i z‖ ≤ Λ) (by
    rintro _ ⟨y, hy, rfl⟩
    refine hΛ _ (hshellN y hy.1) fun h => hy.2 ?_
    have h1 := congrArg r h
    rw [hp.left_inv y (hsR hy.1), hp.left_inv 0 (mem_ball_self hp.pos)] at h1
    rw [h1]
    exact mem_ball_self (by positivity))
  refine ⟨p '' closedBall 0 s, mem_of_superset (hp.image_ball_mem_nhds hs (hss₀.trans hs₀R).le)
    (image_mono ball_subset_closedBall), image_subset_iff.2 hshellN, ?_⟩
  filter_upwards [hK s ⟨hs, hss₁⟩, hΛs] with n hn hn' A' hA' h1
  refine (hfill A' s (|K| * s) hA' hs hss₀.le (by positivity) hsε (fun y hy i => ?_) ?_).imp
    fun A'' h => h.mono hsη
  · rw [(h1 _ (hshellN y hy.1)).2]
    exact hn' _ (mem_image_of_mem p ⟨hy.1, fun h => hy.2 (ball_subset_closedBall h)⟩) i
  · have h2 := ((hA n).continuous_energyDensity (he := he)).measurable.ennreal_ofReal
    refine (setLIntegral_mono h2 ?_).trans (hn.trans (ENNReal.ofReal_le_ofReal (by
      gcongr
      exact le_abs_self K)))
    rintro _ ⟨y, hy, rfl⟩
    rw [(h1 _ (hshellN y (ball_subset_closedBall hy.1))).1]

/-- **Filling in the bubbles of finitely many orbits.** -/
theorem exists_isCut_finset (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (ht : IsTwist e q) {κ ν : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ n, IsConnection I q (A n)) {x : ν → M} (hx : ∀ k, HasOuterExtension I q (x k))
    (hann : ∀ k, ∀ ε > 0, ∃ V ∈ 𝓝 (x k), ∀ W ∈ 𝓝 (x k), ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    {N : ν → Set M} (hN : ∀ k, N k ∈ 𝓝 (x k)) {Λ : ℝ} (hΛ : ∀ k, ∀ y ∈ N k, y ≠ x k → ∃ V ∈ 𝓝 y,
      ∀ᶠ n in l, ∀ z ∈ V, ∀ i, ‖selfDualCurvature he (A n) i z‖ ≤ Λ)
    (hNN : ∀ k m, k ≠ m → ∀ y ∈ N k, ∀ g : G, g • y ∉ N m) {η : ℝ≥0∞} (hη : 0 < η)
    (F : Finset ν) :
    ∃ Z, (∀ k ∈ F, ∀ g : G, Z ∈ 𝓝 (g • x k)) ∧ Z ⊆ ⋃ k ∈ F, ⋃ g : G, (fun y => g • y) '' N k ∧
      ∀ᶠ n in l, ∃ A', IsCut he P (A n) A' Z (F.card * η) := by
  classical
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, Eventually.of_forall fun n => ⟨A n, by
      simpa using IsCut.refl (hA n) ht.ne_zero⟩⟩
  | insert k F hk ih =>
    obtain ⟨Z, hZx, hZN, hZ⟩ := ih
    obtain ⟨D, hD, hDN, hDn⟩ := exists_isCut_near he P ht hA (hx k) (hann k) (hN k) (hΛ k) hη
    refine ⟨Z ∪ ⋃ g : G, (fun y => g • y) '' D, fun m hm g => ?_, ?_, ?_⟩
    · have hgD : ∀ g : G, (fun y => g • y) '' D ∈ 𝓝 (g • x k) := fun g =>
        (Homeomorph.smul g).isOpenMap.image_mem_nhds hD
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact mem_of_superset (hgD g) ((subset_iUnion (fun g : G => (fun y => g • y) '' D)
          g).trans subset_union_right)
      · exact mem_of_superset (hZx m hm g) subset_union_left
    · rw [Finset.set_biUnion_insert]
      exact union_subset (hZN.trans subset_union_right) ((iUnion_mono fun g =>
        image_mono hDN).trans subset_union_left)
    · filter_upwards [hZ, hDn] with n ⟨A', hA'⟩ hn
      have hNZ : ∀ y ∈ N k, y ∉ Z := fun y hy hyZ => by
        obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 (hZN hyZ)
        obtain ⟨g, z, hz, rfl⟩ := mem_iUnion.1 hym
        exact hNN m k (ne_of_mem_of_not_mem hm hk) z hz g hy
      obtain ⟨A'', hA''⟩ := hn A' hA'.isConnection fun y hy =>
        ⟨hA'.energyDensity_eq (hA n) (hNZ y hy),
          hA'.norm_selfDualCurvature_eq (hA n) (hNZ y hy)⟩
      refine ⟨A'', (hA'.trans hA'' ht.ne_zero).mono (le_of_eq ?_)⟩
      rw [Finset.card_insert_of_notMem hk]
      push_cast
      rw [add_mul, one_mul]

/-- **Filling in all bubbles.** -/
theorem exists_isCut_of_finite (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (ht : IsTwist e q) {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ n, IsConnection I q (A n)) {S : Set M} (hS : S.Finite)
    (hSG : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hx : ∀ x ∈ S, HasOuterExtension I q x)
    (hann : ∀ x ∈ S, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    {Λ : ℝ} (hΛ : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖selfDualCurvature he (A n) i y‖ ≤ Λ) {η : ℝ≥0∞} (hη : 0 < η) {W : Set M} (hW : W ∈ 𝓝ˢ S) :
    ∃ Z, S ⊆ interior Z ∧ Z ⊆ W ∧ ∀ᶠ n in l, ∃ A', IsCut he P (A n) A' Z η := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  have : T2Space (Quotient (MulAction.orbitRel G M)) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  set π : M → Quotient (MulAction.orbitRel G M) := Quotient.mk _ with hπ
  have hπc : Continuous π := continuous_quotient_mk'
  have hπg : ∀ (g : G) x, π (g • x) = π x := fun g x => Quotient.sound ⟨g, rfl⟩
  obtain ⟨V, hV, hVd⟩ := (hS.image π).t2_separation
  choose ρ hρS hρ using fun s : π '' S => s.2
  have : Fintype (π '' S) := (hS.image π).fintype
  set N : π '' S → Set M := fun s => {y | ∀ g : G, g • y ∈ W} ∩ (π ⁻¹' (V s) ∩ (S \ {ρ s})ᶜ)
  have hN : ∀ s, N s ∈ 𝓝 (ρ s) := fun s => by
    refine inter_mem (eventually_all.2 fun g => ?_) (inter_mem
      (((hV s).2.preimage hπc).mem_nhds (by rw [mem_preimage, hρ]; exact (hV s).1))
      ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)))
    exact (continuous_const_smul g).continuousAt.eventually
      (mem_nhdsSet_iff_forall.1 hW _ (hSG g _ (hρS s)))
  obtain ⟨Z, hZS, hZN, hZ⟩ := exists_isCut_finset he P ht hA (x := ρ)
    (η := η / Fintype.card (π '' S)) (fun s => hx _ (hρS s)) (fun s => hann _ (hρS s)) hN
    (fun s y hy hys => hΛ y fun hyS => hy.2.2 ⟨hyS, hys⟩)
    (fun s s' hss y hy g hgy => disjoint_left.1 (hVd s.2 s'.2 fun h => hss (Subtype.ext h)) hy.2.1
      (hπg g y ▸ hgy.2.1)) (ENNReal.div_pos hη.ne' (by simp)) Finset.univ
  refine ⟨Z, fun x hxS => ?_, fun z hz => ?_, hZ.mono fun n ⟨A', hA'⟩ => ⟨A', hA'.mono ?_⟩⟩
  · obtain ⟨g, hg⟩ := Quotient.exact (hρ ⟨π x, mem_image_of_mem π hxS⟩).symm
    exact mem_interior_iff_mem_nhds.2 (hg ▸ hZS _ (Finset.mem_univ _) g)
  · obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (hZN hz)
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 hs
    exact hy.1 g
  · exact ENNReal.mul_div_le

end FurtherProofs.PropertyP
