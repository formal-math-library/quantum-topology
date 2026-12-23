/-
Data that do not see the scale of the covectors, along structures and maps that converge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets

/-!
# Data of maps at all scales

Many data of a map of the half plane depend at each point on the value of the map and on its first
derivatives, and do not change when the covectors are scaled.  So if structures converge at all
scales, and maps converge at all points with their derivatives, the data converge uniformly on the
half plane.

## Main results

* `KnotContact.eventually_le_of_scaled`: the data converge uniformly.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily TendstoTarget relDist fibreScaling)
open ScaledHalfPlane (scale)

variable {𝒯 : Set Target} {L : Set Phase}

/-- The value of a map and its partial derivatives at the scale. -/
def phaseJet (X : Finset ℂ) (u : ℂ → Phase) (z : ℂ) : Phase × Phase × Phase :=
  (u z, scale X z • fderivWithin ℝ u upperHalf z 1,
    scale X z • fderivWithin ℝ u upperHalf z Complex.I)

/-- The jet of a map whose covectors are scaled. -/
theorem phaseJet_scaleFibre {X : Finset ℂ} {u : ℂ → Phase} {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ upperHalf) : phaseJet X (fun y => scaleFibre s (u y)) z =
      (scaleFibre s (phaseJet X u z).1, scaleFibre s (phaseJet X u z).2.1,
        scaleFibre s (phaseJet X u z).2.2) := by
  unfold phaseJet
  rw [Compactness.fderivWithin_scaleFibre hs (uniqueDiffOn_upperHalf z hz)]
  simp only [ContinuousLinearMap.comp_apply, ← map_smul]
  rfl

/-- If structures converge to `T'` at all scales, this target does not change when the covectors are
scaled. -/
theorem isSame_scale (h𝒯 : IsFamily 𝒯) {T : ℕ → Target} {T' : Target} (hT' : T' ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T') {c : ℝ}
    (hc : 0 < c) : (T'.scale c).IsSame T' := by
  have h1 := hlim (fun _ => 1) fun _ => one_pos
  have h2 := hlim (fun _ => c) fun _ => hc
  simp only [Target.scale_one] at h1
  have h0 {x : Phase} (hx : x ∈ Compactness.punctured) : scaleFibre c x ∈ Compactness.punctured :=
    smul_ne_zero hc.ne' hx
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h3 := (h1.tendsto_acs (h𝒯.contDiffOn_acs T' hT') (h0 hx)).comp
      (tendsto_id.prodMk tendsto_const_nhds)
    have h4 := (h2.tendsto_acs (h𝒯.contDiffOn_acs T' hT') hx).comp
      (tendsto_id.prodMk tendsto_const_nhds)
    have h5 : Continuous fun A : Phase →L[ℝ] Phase =>
      (fibreScaling c⁻¹).comp (A.comp (fibreScaling c)) := by fun_prop
    exact tendsto_nhds_unique ((h5.tendsto _).comp h3) h4
  · have h3 := (h1.tendsto_weight (h𝒯.contDiffOn_weight T' hT') (h0 hx)).1.comp
      (tendsto_id.prodMk tendsto_const_nhds)
    have h4 := (h2.tendsto_weight (h𝒯.contDiffOn_weight T' hT') hx).1.comp
      (tendsto_id.prodMk tendsto_const_nhds)
    exact tendsto_nhds_unique (h3.const_mul c) h4

/-- The jets of a bounded map, seen where the covector has norm one. -/
theorem IsBoundedMap.norm_phaseJet_le {X : Finset ℂ} {C : ℝ} {u : ℂ → Phase}
    (hu : IsBoundedMap L X C u) {z : ℂ} (hz : z ∈ upperHalf \ X) :
    ‖fibreScaling ‖(u z).2‖⁻¹ (phaseJet X u z).2.1‖ ≤ C ∧
      ‖fibreScaling ‖(u z).2‖⁻¹ (phaseJet X u z).2.2‖ ≤ C := by
  have hr : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h (e : ℂ) (he : ‖e‖ = 1) :
      ‖fibreScaling ‖(u z).2‖⁻¹ (scale X z • fderivWithin ℝ u upperHalf z e)‖ ≤ C := by
    rw [map_smul, norm_smul_of_nonneg hr]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) (hu.gradient_le z hz)
    refine (((fibreScaling ‖(u z).2‖⁻¹).comp (fderivWithin ℝ u upperHalf z)).le_opNorm e).trans ?_
    rw [he, mul_one]
    exact norm_fibreScaling_comp_le (by positivity) _
  exact ⟨h 1 norm_one, h _ Complex.norm_I⟩

/-- The difference of the jets of two maps, seen where the first covector has norm one. -/
theorem norm_phaseJet_sub_le {X : Finset ℂ} {u u' : ℂ → Phase} {z : ℂ} :
    ‖fibreScaling ‖(u z).2‖⁻¹ ((phaseJet X u' z).2.1 - (phaseJet X u z).2.1)‖ ≤
        Gluing.jetDist (scale X z) u u' z ∧
      ‖fibreScaling ‖(u z).2‖⁻¹ ((phaseJet X u' z).2.2 - (phaseJet X u z).2.2)‖ ≤
        Gluing.jetDist (scale X z) u u' z := by
  have hr : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h (e : ℂ) (he : ‖e‖ = 1) : ‖fibreScaling ‖(u z).2‖⁻¹ (scale X z •
      fderivWithin ℝ u' upperHalf z e - scale X z • fderivWithin ℝ u upperHalf z e)‖ ≤
        Gluing.jetDist (scale X z) u u' z := by
    rw [← smul_sub, map_smul, norm_smul_of_nonneg hr]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr)
      (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (by positivity)))
    refine (((fibreScaling ‖(u z).2‖⁻¹).comp (fderivWithin ℝ u' upperHalf z -
      fderivWithin ℝ u upperHalf z)).le_opNorm e).trans ?_
    rw [he, mul_one]
    exact norm_fibreScaling_comp_le (by positivity) _
  exact ⟨h 1 norm_one, h _ Complex.norm_I⟩

/-- If there are small values for large `n`, they are taken at parameters that do not depend on the
bound. -/
theorem exists_forall_eventually_le {α : Type*} {S : Set α} {f : ℕ → α → ℝ → ℝ}
    (h0 : ∀ n a s, 0 ≤ f n a s)
    (h : ∀ η > 0, ∀ᶠ n in atTop, ∀ a ∈ S, ∃ s : ℝ, 0 < s ∧ f n a s ≤ η) :
    ∃ s : ℕ → α → ℝ, (∀ n a, 0 < s n a) ∧
      ∀ η > 0, ∀ᶠ n in atTop, ∀ a ∈ S, f n a (s n a) ≤ η := by
  have h1 (n : ℕ) (a : α) :
      ∃ s : ℝ, 0 < s ∧ f n a s ≤ (⨅ t : Ioi (0 : ℝ), f n a t) + 1 / (n + 1) := by
    obtain ⟨⟨s, hs⟩, h2⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (⨅ t : Ioi (0 : ℝ), f n a t) (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨s, hs, h2.le⟩
  choose s hs h1 using h1
  refine ⟨s, hs, fun η hη => ?_⟩
  filter_upwards [h (η / 2) (half_pos hη),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos hη)] with n hn hn' a ha
  obtain ⟨t, ht, h2⟩ := hn a ha
  have h3 : (⨅ t : Ioi (0 : ℝ), f n a t) ≤ f n a t :=
    ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact h0 n a t⟩ (⟨t, ht⟩ : Ioi (0 : ℝ))
  linarith [h1 n a]

/-- **Data at all scales.**  Let the data `D` not change when the covectors are scaled, and let them
converge along structures and jets that converge.  If structures converge at all scales and maps, up
to the scalings of the covectors, at all points with their derivatives, the data of these maps
converge uniformly, in the sense of any continuous function `d` that vanishes on the diagonal. -/
theorem eventually_le_of_scaled {E : Type*} [TopologicalSpace E]
    {D : Target → Phase × Phase × Phase → E} {d : E × E → ℝ} (hd : Continuous d)
    (hd0 : ∀ a, d (a, a) = 0) (h𝒯 : IsFamily 𝒯)
    (hscale : ∀ T ∈ 𝒯, ∀ c : ℝ, 0 < c → ∀ x X Y : Phase, x.2 ≠ 0 →
      D T (scaleFibre c x, scaleFibre c X, scaleFibre c Y) = D (T.scale c) (x, X, Y))
    (hlimD : ∀ (T : ℕ → Target) (T' : Target), (∀ n, T n ∈ 𝒯) → T' ∈ 𝒯 → TendstoTarget T T' →
      ∀ (q : ℕ → Phase × Phase × Phase) (q' : Phase × Phase × Phase), ‖q'.1.2‖ = 1 →
        Tendsto q atTop (𝓝 q') → Tendsto (fun n => D (T n) (q n)) atTop (𝓝 (D T' q')))
    {T : ℕ → Target} {T' : Target} (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T')
    {X : Finset ℂ} {C : ℝ} {u : ℕ → ℂ → Phase} {u' : ℂ → Phase} (hu' : IsBoundedMap L X C u')
    (hu : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      Gluing.jetDist (scale X z) (fun y => scaleFibre s (u' y)) (u n) z ≤ η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X,
      d (D T' (phaseJet X u' z), D (T n) (phaseJet X (u n) z)) ≤ ε := by
  have hjet (w : ℂ) (v v' : ℂ → Phase) : relDist (v' w) (v w) ≤ Gluing.jetDist (scale X w) v v' w :=
    le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (by positivity))
  obtain ⟨s, hs, hu⟩ := exists_forall_eventually_le (fun n a t =>
    (add_nonneg (norm_nonneg _) (by positivity)).trans (hjet a _ _)) hu
  by_contra hcon
  simp only [not_eventually, not_forall, not_le, exists_prop] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  choose z hz hbad using hbad
  have hc (k) : 0 < ‖(u' (z k)).2‖ := norm_pos_iff.2 (hu'.fibre_ne_zero _ (hz k))
  have hc' (k) : 0 < s (φ k) (z k) * ‖(u' (z k)).2‖ := mul_pos (hs _ _) (hc k)
  set c : ℕ → ℝ := fun k => ‖(u' (z k)).2‖ with hcdef
  set c' : ℕ → ℝ := fun k => s (φ k) (z k) * ‖(u' (z k)).2‖ with hcdef'
  let S (c : ℝ) (p : Phase × Phase × Phase) : Phase × Phase × Phase :=
    (fibreScaling c p.1, fibreScaling c p.2.1, fibreScaling c p.2.2)
  have hS {c : ℝ} (hc : 0 < c) {A : Target} (hA : A ∈ 𝒯) {p : Phase × Phase × Phase}
      (hp : p.1.2 ≠ 0) : D A p = D (A.scale c) (S c⁻¹ p) := by
    rw [← hscale A hA c hc _ _ _ (smul_ne_zero (inv_ne_zero hc.ne') hp)]
    exact congrArg (D A) (Prod.ext (scaleFibre_scaleFibre_inv hc.ne' _).symm
      (Prod.ext (scaleFibre_scaleFibre_inv hc.ne' _).symm
        (scaleFibre_scaleFibre_inv hc.ne' _).symm))
  -- the jets converge
  have hK : IsCompact ((closedBall (0 : Space) C ×ˢ sphere (0 : Space) 1) ×ˢ
      closedBall (0 : Phase) C ×ˢ closedBall (0 : Phase) C) :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨p, hp, ψ, hψ, hlimp⟩ := hK.tendsto_subseq
    (x := fun k => S (c k)⁻¹ (phaseJet X u' (z k))) fun k => by
      obtain ⟨h1, h2⟩ := hu'.norm_phaseJet_le (hz k)
      refine ⟨⟨mem_closedBall_zero_iff.2 (hu'.norm_le _ (hz k)), mem_sphere_zero_iff_norm.2 ?_⟩,
        mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩
      refine (norm_smul_of_nonneg (inv_nonneg.2 (hc k).le) _).trans ?_
      exact inv_mul_cancel₀ (hc k).ne'
  have hlimp' : Tendsto (fun k => S (c' (ψ k))⁻¹ (phaseJet X (u (φ (ψ k))) (z (ψ k)))) atTop
      (𝓝 p) := by
    refine hlimp.congr_dist (tendsto_order.2 ⟨fun a ha => .of_forall fun k =>
      ha.trans_le dist_nonneg, fun a ha => ?_⟩)
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (hu (a / 2) (half_pos ha))] with k hk
    refine lt_of_le_of_lt ?_ (half_lt_self ha)
    set v : ℂ → Phase := fun y => scaleFibre (s (φ (ψ k)) (z (ψ k))) (u' y)
    have h0 : c' (ψ k) = ‖(v (z (ψ k))).2‖ := (norm_smul_of_nonneg (hs _ _).le _).symm
    have h1 (x : Phase) : fibreScaling (c (ψ k))⁻¹ x =
        fibreScaling (c' (ψ k))⁻¹ (scaleFibre (s (φ (ψ k)) (z (ψ k))) x) := by
      rw [Compactness.fibreScaling_apply, Compactness.fibreScaling_apply, scaleFibre_scaleFibre,
        hcdef', mul_inv_rev, inv_mul_cancel_right₀ (hs _ _).ne']
    have h2 : S (c (ψ k))⁻¹ (phaseJet X u' (z (ψ k))) =
        S (c' (ψ k))⁻¹ (phaseJet X v (z (ψ k))) := by
      rw [phaseJet_scaleFibre (hs _ _) (hz _).1]
      simp only [S, h1]
    obtain ⟨h3, h4⟩ := norm_phaseJet_sub_le (X := X) (u := v) (u' := u (φ (ψ k))) (z := z (ψ k))
    rw [map_sub, ← h0] at h3 h4
    have h5 := norm_scaleFibre_sub_le (v (z (ψ k))) (u (φ (ψ k)) (z (ψ k)))
    rw [← h0] at h5
    change dist (S (c (ψ k))⁻¹ (phaseJet X u' (z (ψ k)))) _ ≤ _
    rw [h2, dist_comm, dist_eq_norm]
    exact max_le (h5.trans ((hjet _ _ _).trans (hk _ (hz _))))
      (max_le (h3.trans (hk _ (hz _))) (h4.trans (hk _ (hz _))))
  -- the structures converge
  have hA : TendstoTarget (fun k => (T (φ (ψ k))).scale (c' (ψ k))) T' := by
    have h1 : Function.Injective (φ ∘ ψ) := (hφ.comp hψ).injective
    have h2 := hlim (Function.extend (φ ∘ ψ) (c' ∘ ψ) 1) fun n => by
      by_cases h : ∃ k, (φ ∘ ψ) k = n
      · obtain ⟨k, rfl⟩ := h
        rw [h1.extend_apply]
        exact hc' _
      · rw [Function.extend_apply' _ _ _ h]
        exact one_pos
    have h3 : (fun k => (T (φ (ψ k))).scale (c' (ψ k))) = fun k => (T ((φ ∘ ψ) k)).scale
        (Function.extend (φ ∘ ψ) (c' ∘ ψ) 1 ((φ ∘ ψ) k)) :=
      funext fun k => by rw [h1.extend_apply]; rfl
    rw [h3]
    exact ⟨h2.1.comp (hφ.comp hψ).tendsto_atTop, h2.2.comp (hφ.comp hψ).tendsto_atTop⟩
  have hB : TendstoTarget (fun k => T'.scale (c (ψ k))) T' :=
    Target.tendstoTarget_of_isSame fun k => isSame_scale h𝒯 hT' hlim (hc _)
  have hp1 : ‖p.1.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp.1.2
  have h1 := hlimD _ _ (fun k => h𝒯.scale_mem _ (hT _) _ (hc' _)) hT' hA _ _ hp1 hlimp'
  have h2 := hlimD _ _ (fun k => h𝒯.scale_mem _ hT' _ (hc _)) hT' hB _ _ hp1 hlimp
  have h3 := (hd.tendsto (_, _)).comp (h2.prodMk_nhds h1)
  rw [hd0] at h3
  have h4 : ∀ᶠ k in atTop, (u (φ (ψ k)) (z (ψ k))).2 ≠ 0 := by
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (hu (1 / 4) (by norm_num))] with k hk
    exact snd_ne_zero_of_relDist_le (smul_ne_zero (hs _ _).ne' (hu'.fibre_ne_zero _ (hz _)))
      ((hjet _ _ _).trans (hk _ (hz _)))
  obtain ⟨k, h5, h6⟩ := ((h3.eventually_lt_const hε).and h4).exists
  refine (hbad (ψ k)).not_gt ?_
  rw [hS (hc' (ψ k)) (hT _) h6, hS (hc (ψ k)) hT' (hu'.fibre_ne_zero _ (hz _))]
  exact h5

end KnotContact

end
