/-
Limits of normalised functions with poles over a closed surface.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.PolarTuple
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit

/-!
# Compactness for functions with poles over a closed surface

Tuples of functions on the half-plane, with poles of bounded order on finitely many orbits of a
cocompact group that changes their absolute values at most by a factor, have convergent
subsequences, up to scalars, with limits other than zero.

## Main results

* `LaszloVacuum.exists_compact_bound`: the values on a compact set control the others.
* `LaszloVacuum.exists_limit`: limits along an ultrafilter.
-/

open Complex Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {Γ J α : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {P : Set ℂ} {n : ℂ → ℕ} {f : ℂ → J → ℂ}
  {z : ℂ} {r : ℝ}

/-- Multiplied with a power, the functions are holomorphic on a disc. -/
theorem IsPolarTuple.exists_extension (hf : IsPolarTuple ι P n f) (hP : P ⊆ upperHalfPlaneSet)
    (hz : z ∈ P ∪ offOrbits ι P) (hr : ∀ w ∈ closedBall z r, w ≠ z → w ∈ offOrbits ι P) (j : J) :
    ∃ b : ℂ → ℂ, (∀ w ∈ closedBall z r, DifferentiableAt ℂ b w) ∧
      ∀ w ∈ offOrbits ι P, b w = (w - z) ^ n z * f w j := by
  have hd : ∀ w ∈ offOrbits ι P, DifferentiableAt ℂ (fun w => (w - z) ^ n z * f w j) w :=
    fun w hw => (by fun_prop : DifferentiableAt ℂ (fun w => (w - z) ^ n z) w).mul
      (hf.differentiableAt w hw j)
  rcases hz with hz | hz
  · obtain ⟨b, hb, hfb⟩ := hf.exists_analyticAt z hz j
    refine ⟨Function.update (fun w => (w - z) ^ n z * f w j) z (b z), fun w hw => ?_,
      fun w hw => ?_⟩
    · by_cases hwz : w = z
      · subst hwz
        refine hb.differentiableAt.congr_of_eventuallyEq ?_
        filter_upwards [eventually_nhdsWithin_iff.1 hfb] with v hv
        by_cases hvz : v = w
        · rw [hvz, Function.update_self]
        · rw [Function.update_of_ne hvz, hv hvz]
      · refine (hd w (hr w hw hwz)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hwz] with v hv using Function.update_of_ne hv _ _
    · exact Function.update_of_ne (fun e => notMem_offOrbits hP hz (e ▸ hw)) _ _
  · refine ⟨_, fun w hw => ?_, fun w _ => rfl⟩
    by_cases hwz : w = z
    · exact hd w (hwz ▸ hz)
    · exact hd w (hr w hw hwz)

/-- The values on a circle bound the values inside. -/
theorem norm_extension_le {b : ℂ → ℂ} (hr : 0 < r)
    (hb : ∀ w ∈ closedBall z r, DifferentiableAt ℂ b w) {M : ℝ}
    (hM : ∀ w ∈ sphere z r, ‖b w‖ ≤ M) {w : ℂ} (hw : w ∈ closedBall z r) : ‖b w‖ ≤ M := by
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball (f := b) (U := ball z r)
    (DifferentiableOn.diffContOnCl fun w hw => ?_) (fun w hw => ?_) ?_
  · rw [closure_ball _ hr.ne'] at hw
    exact (hb w hw).differentiableWithinAt
  · rw [frontier_ball _ hr.ne'] at hw
    exact hM w hw
  · rwa [closure_ball _ hr.ne']

/-- Finitely many discs meet all orbits. -/
theorem exists_discs (h : IsProperCocompact ι) (hP : P.Finite) (hPU : P ⊆ upperHalfPlaneSet) :
    ∃ (t : Finset ℂ) (r : ℂ → ℝ), (∀ z ∈ t, z ∈ P ∪ offOrbits ι P ∧ 0 < r z ∧
      ∀ w ∈ closedBall z (r z), w ≠ z → w ∈ offOrbits ι P) ∧
        ∀ w ∈ upperHalfPlaneSet, ∃ z ∈ t, ∃ γ, moebius (ι γ) w ∈ ball z (r z) := by
  choose! r hr0 hr using fun z (hz : z ∈ upperHalfPlaneSet) => exists_radius h hP hPU hz
  have h1 : ∀ w ∈ upperHalfPlaneSet, ∃ γ, moebius (ι γ) w ∈ P ∪ offOrbits ι P := fun w hw => by
    by_cases hw' : ∀ p ∈ P, ∀ γ, moebius (ι γ) p ≠ w
    · exact ⟨1, Or.inr (by rw [map_one, moebius_one hw]; exact ⟨hw, hw'⟩)⟩
    · push Not at hw'
      obtain ⟨p, hp, γ, rfl⟩ := hw'
      exact ⟨γ⁻¹, Or.inl (by rwa [map_inv, moebius_inv_moebius _ (hPU hp)])⟩
  choose! γ hγ using h1
  obtain ⟨-, K, hK, hKU, hcov⟩ := h
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover
    (fun w => moebius (ι (γ w)) ⁻¹' ball (moebius (ι (γ w)) w) (r (moebius (ι (γ w)) w)))
    fun w hw => (analyticAt_moebius _ (hKU hw)).1.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (hr0 _ (moebius_mem _ (hKU hw))))
  refine ⟨t.image fun w => moebius (ι (γ w)) w, r, fun z hz => ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    have hwU := hKU (ht w hw)
    exact ⟨hγ w hwU, hr0 _ (moebius_mem _ hwU), hr _ (moebius_mem _ hwU)⟩
  · obtain ⟨δ, hδ⟩ := hcov w hw
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (hKt hδ)
    refine ⟨_, Finset.mem_image_of_mem _ hv, γ v * δ, ?_⟩
    rwa [map_mul, moebius_mul _ _ hw]

variable [Fintype J]

/-- **The values on a compact set control the others**, locally uniformly. -/
theorem exists_compact_bound (h : IsProperCocompact ι) (hP : P.Finite)
    (hPU : P ⊆ upperHalfPlaneSet) (hn : ∀ z ∈ offOrbits ι P, n z = 0) {C : ℝ} (hC : 0 ≤ C) :
    ∃ T ⊆ offOrbits ι P, IsCompact T ∧ T.Nonempty ∧ ∀ z ∈ offOrbits ι P, ∃ B, ∀ᶠ w in 𝓝 z,
      ∀ f : ℂ → J → ℂ, IsPolarTuple ι P n f →
        (∀ γ, ∀ w ∈ offOrbits ι P, ‖f w‖ ≤ C * ‖f (moebius (ι γ) w)‖) →
          ∀ M, (∀ x ∈ T, ‖f x‖ ≤ M) → ‖f w‖ ≤ B * M := by
  obtain ⟨t, r, ht, hcov⟩ := exists_discs h hP hPU
  have hT : (⋃ z ∈ t, sphere z (r z)).Nonempty := by
    obtain ⟨z, hz, -⟩ := hcov I (by simp [upperHalfPlaneSet])
    obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := z)).2 (ht z hz).2.1.le
    exact ⟨w, mem_iUnion₂.2 ⟨z, hz, hw⟩⟩
  refine ⟨⋃ z ∈ t, sphere z (r z), iUnion₂_subset fun z hz w hw => (ht z hz).2.2 w
    (sphere_subset_closedBall hw) (ne_of_mem_sphere hw (ht z hz).2.1.ne'),
    t.finite_toSet.isCompact_biUnion fun z _ => isCompact_sphere _ _, hT, fun z hz => ?_⟩
  obtain ⟨x, hx, γ, hγ⟩ := hcov z hz.1
  have hy := moebius_mem_offOrbits hPU γ hz
  have hne : (moebius (ι γ) z - x) ^ n x ≠ 0 := by
    rcases (ht x hx).1 with hxP | hxO
    · exact pow_ne_zero _ (sub_ne_zero.2 fun e => notMem_offOrbits hPU hxP (e ▸ hy))
    · rw [hn x hxO, pow_zero]
      exact one_ne_zero
  have hc := (analyticAt_moebius (ι γ) hz.1).1.continuousAt
  have hc' : ContinuousAt (fun w => ‖(moebius (ι γ) w - x) ^ n x‖) z :=
    ((hc.sub continuousAt_const).pow _).norm
  refine ⟨C * (r x ^ n x / (‖(moebius (ι γ) z - x) ^ n x‖ / 2)), ?_⟩
  filter_upwards [eventually_nhds_mem_offOrbits h hP hPU hz, hc.preimage_mem_nhds
    (isOpen_ball.mem_nhds hγ), hc'.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hne)))]
    with w hwO hwx hwn f hf hfC M hM
  have hM0 : 0 ≤ M := hT.elim fun v hv => (norm_nonneg _).trans (hM v hv)
  have h0 := half_pos (norm_pos_iff.2 hne)
  have hr0 := (ht x hx).2.1
  refine (hfC γ w hwO).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_) hC
  obtain ⟨b, hb, hfb⟩ := hf.exists_extension hPU (ht x hx).1 (ht x hx).2.2 j
  have h1 := norm_extension_le hr0 hb (M := r x ^ n x * M) (fun v hv => ?_)
    (ball_subset_closedBall hwx)
  · rw [hfb _ (moebius_mem_offOrbits hPU γ hwO), norm_mul] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm]
    exact (mul_le_mul_of_nonneg_right hwn.le (norm_nonneg _)).trans h1
  · rw [hfb _ ((ht x hx).2.2 v (sphere_subset_closedBall hv) (ne_of_mem_sphere hv hr0.ne')),
      norm_mul, norm_pow, mem_sphere_iff_norm.1 hv]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans (hM v (mem_iUnion₂.2 ⟨x, hx, hv⟩)))
      (by positivity)

/-- **Normalised functions with poles have limits** other than zero, and locally common bounds. -/
theorem exists_limit (h : IsProperCocompact ι) (hP : P.Finite) (hPU : P ⊆ upperHalfPlaneSet)
    (hn : ∀ z ∈ offOrbits ι P, n z = 0) (u : Ultrafilter α) {f : α → ℂ → J → ℂ}
    (hf : ∀ a, IsPolarTuple ι P n (f a)) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ a γ, ∀ w ∈ offOrbits ι P, ‖f a w‖ ≤ C * ‖f a (moebius (ι γ) w)‖)
    (hne : ∀ a, ∃ z ∈ offOrbits ι P, f a z ≠ 0) :
    ∃ (c : α → ℂ) (F : ℂ → J → ℂ), IsPolarTuple ι P n F ∧ (∃ z ∈ offOrbits ι P, F z ≠ 0) ∧
      (∀ z ∈ offOrbits ι P, Tendsto (fun a => c a • f a z) u (𝓝 (F z))) ∧
        ∀ z ∈ offOrbits ι P, ∃ B, ∀ᶠ w in 𝓝 z, ∀ a, ‖c a • f a w‖ ≤ B := by
  obtain ⟨T, hTO, hT, hT0, hB⟩ := exists_compact_bound (J := J) h hP hPU hn hC
  have hopen := fun {z} hz => eventually_nhds_mem_offOrbits h hP hPU (z := z) hz
  -- normalisation
  have hcont : ∀ a, ContinuousOn (fun z => ‖f a z‖) T := fun a z hz =>
    (continuousAt_pi.2 fun j => ((hf a).differentiableAt z (hTO hz) j).continuousAt
      ).norm.continuousWithinAt
  choose x hxT hx using fun a => hT.exists_isMaxOn hT0 (hcont a)
  have hx0 : ∀ a, ‖f a (x a)‖ ≠ 0 := fun a h0 => by
    obtain ⟨z, hz, hfz⟩ := hne a
    obtain ⟨B, hB⟩ := hB z hz
    refine hfz (norm_le_zero_iff.1 ?_)
    simpa using hB.self_of_nhds (f a) (hf a) (hfC a) 0 fun y hy => h0 ▸ hx a hy
  set c : α → ℂ := fun a => ((‖f a (x a)‖⁻¹ : ℝ) : ℂ) with hc
  have hcn : ∀ a, ‖c a‖ = ‖f a (x a)‖⁻¹ := fun a => by
    rw [hc, Complex.norm_real, norm_inv, norm_norm]
  have hg : ∀ a, IsPolarTuple ι P n fun z => c a • f a z := fun a => (hf a).const_smul (c a)
  have hgB : ∀ z ∈ offOrbits ι P, ∃ B, ∀ᶠ w in 𝓝 z, w ∈ offOrbits ι P ∧ ∀ a,
      ‖c a • f a w‖ ≤ B := fun z hz => by
    obtain ⟨B, hB⟩ := hB z hz
    refine ⟨B * 1, (hopen hz).and (hB.mono fun w hw a => hw _ (hg a) (fun γ y hy => ?_) 1
      fun y hy => ?_)⟩
    · rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hfC a γ y hy) (norm_nonneg _)
    · rw [norm_smul, hcn, inv_mul_le_one₀ ((norm_nonneg _).lt_of_ne' (hx0 a))]
      exact hx a hy
  -- local limits
  have huniv : ∀ {y : ℂ} {ρ : ℝ}, TendstoUniformlyOn (fun (_ : α) => (id : ℂ → ℂ)) id
      (u : Filter α) (closedBall y ρ) := fun {y ρ} => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
    Eventually.of_forall fun a z _ => by simpa using hε
  have hloc : ∀ z ∈ offOrbits ι P, ∃ δ > 0, ball z δ ⊆ offOrbits ι P ∧ ∃ H : J → ℂ → ℂ,
      ∀ j, DifferentiableOn ℂ (H j) (ball z δ) ∧ ∀ ρ < δ, ∀ χ : α → ℂ → ℂ,
        TendstoUniformlyOn χ id (u : Filter α) (closedBall z ρ) →
          TendstoUniformlyOn (fun a w => (c a • f a (χ a w)) j) (H j) u (closedBall z ρ) :=
    fun z hz => by
      obtain ⟨B, hB⟩ := hgB z hz
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hB
      refine ⟨δ, hδ, fun w hw => (hball w hw).1, ?_⟩
      choose H hH using fun j => exists_limit_of_bounded u (G := fun a w => (c a • f a w) j)
        (c := z) (R := δ) (M := B) (Eventually.of_forall fun a => ⟨fun w hw =>
          ((hg a).differentiableAt w (hball w hw).1 j).differentiableWithinAt,
            fun w hw => (norm_le_pi_norm _ j).trans ((hball w hw).2 a)⟩)
      exact ⟨H, hH⟩
  have hlim : ∀ z, ∃ y : J → ℂ, z ∈ offOrbits ι P → Tendsto (fun a => c a • f a z) u (𝓝 y) :=
    fun z => by
      by_cases hz : z ∈ offOrbits ι P
      · obtain ⟨δ, hδ, -, H, hH⟩ := hloc z hz
        exact ⟨fun j => H j z, fun _ => tendsto_pi_nhds.2 fun j =>
          ((hH j).2 0 hδ (fun _ => id) huniv).tendsto_at (mem_closedBall_self le_rfl)⟩
      · exact ⟨0, fun hz' => absurd hz' hz⟩
  choose F hF using hlim
  have hFH : ∀ {z δ} {H : J → ℂ → ℂ} {j}, (∀ ρ < δ, ∀ χ : α → ℂ → ℂ,
      TendstoUniformlyOn χ id (u : Filter α) (closedBall z ρ) →
        TendstoUniformlyOn (fun a w => (c a • f a (χ a w)) j) (H j) u (closedBall z ρ)) →
      ∀ w ∈ ball z δ, w ∈ offOrbits ι P → F w j = H j w := fun hH w hw hwO =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 (hF w hwO) _)
      ((hH _ hw (fun _ => id) huniv).tendsto_at (mem_closedBall.2 le_rfl))
  refine ⟨c, F, ⟨fun z hz j => ?_, fun p hp j => ?_⟩, ?_, fun z hz => hF z hz, fun z hz =>
    (hgB z hz).imp fun B hB => hB.mono fun w hw => hw.2⟩
  · obtain ⟨δ, hδ, hball, H, hH⟩ := hloc z hz
    refine ((hH j).1.differentiableAt (ball_mem_nhds z hδ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z hδ] with w hw using hFH (hH j).2 w hw (hball hw)
  · obtain ⟨r, hr0, hr⟩ := exists_radius h hP hPU (hPU hp)
    have hsO : ∀ w ∈ sphere p r, w ∈ offOrbits ι P := fun w hw =>
      hr w (sphere_subset_closedBall hw) (ne_of_mem_sphere hw hr0.ne')
    obtain ⟨B, hB⟩ : ∃ B, ∀ a, ∀ w ∈ sphere p r, ‖c a • f a w‖ ≤ B := by
      refine (isCompact_sphere p r).induction_on (p := fun s => ∃ B, ∀ a, ∀ w ∈ s,
        ‖c a • f a w‖ ≤ B) ⟨0, by simp⟩ (fun s t hst ⟨B, hB⟩ => ⟨B, fun a w hw => hB a w (hst hw)⟩)
          (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun a w hw => ?_⟩) fun w hw => ?_
      · exact hw.elim (fun hw => (hB a w hw).trans (le_max_left _ _))
          fun hw => (hB' a w hw).trans (le_max_right _ _)
      · obtain ⟨B, hB⟩ := hgB w (hsO w hw)
        exact ⟨_, nhdsWithin_le_nhds hB, B, fun a v hv => hv.2 a⟩
    choose b hb hfb using fun a => (hg a).exists_extension hPU (Or.inl hp) hr j
    obtain ⟨H, hHd, hH⟩ := exists_limit_of_bounded u (G := b) (c := p) (R := r) (M := r ^ n p * B)
      (Eventually.of_forall fun a => ⟨fun w hw =>
        (hb a w (ball_subset_closedBall hw)).differentiableWithinAt, fun w hw =>
          norm_extension_le hr0 (hb a) (fun v hv => by
            rw [hfb a v (hsO v hv), norm_mul, norm_pow, mem_sphere_iff_norm.1 hv]
            exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans (hB a v hv))
              (by positivity)) (ball_subset_closedBall hw)⟩)
    refine ⟨H, hHd.analyticAt (ball_mem_nhds p hr0), ?_⟩
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p hr0), self_mem_nhdsWithin] with w hw hwp
    have hwO := hr w (ball_subset_closedBall hw) hwp
    refine tendsto_nhds_unique ((tendsto_pi_nhds.1 (hF w hwO) j).const_mul _)
      (((hH _ hw (fun _ => id) huniv).tendsto_at (mem_closedBall.2 le_rfl)).congr fun a => ?_)
    exact hfb a w hwO
  · obtain ⟨y, hyT, hy⟩ := isCompact_iff_ultrafilter_le_nhds.1 hT (u.map x)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hxT)))
    obtain ⟨δ, hδ, -, H, hH⟩ := hloc y (hTO hyT)
    have h1 : Tendsto (fun a => c a • f a (x a)) u (𝓝 (F y)) := tendsto_pi_nhds.2 fun j => by
      rw [hFH (hH j).2 y (mem_ball_self hδ) (hTO hyT)]
      refine ((hH j).2 0 hδ (fun a _ => x a) (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
        ).tendsto_at (mem_closedBall_self le_rfl)
      filter_upwards [(show Tendsto x u (𝓝 y) from hy).eventually (ball_mem_nhds y hε)]
        with a ha w hw
      rw [closedBall_zero, mem_singleton_iff] at hw
      rw [hw, id, dist_comm]
      exact ha
    refine ⟨y, hTO hyT, fun h0 => ?_⟩
    have h2 : ∀ a, ‖c a • f a (x a)‖ = 1 := fun a => by
      rw [norm_smul, hcn, inv_mul_cancel₀ (hx0 a)]
    have h3 := h1.norm
    simp only [h2, h0, norm_zero] at h3
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

end LaszloVacuum

end
