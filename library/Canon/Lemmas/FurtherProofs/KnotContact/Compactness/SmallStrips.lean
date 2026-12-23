/-
Curves of small energy on the half plane without the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Rescaling
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# Strips of small energy

If targets tend to that of a cylindrical structure at all scales, curves on the half plane without
the origin whose energies tend to zero have bounded gradients, and their limits at any scale have no
energy.  So these curves are near cylinders over chords on all half annuli; as different chords have
different ends, it is one cylinder.

## Main result

* `KnotContact.Compactness.IsFamily.eventually_isNearTranslate`
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ} {𝒯 : Set Target} {T : ℕ → Target}
  {T' : Target} {u : ℕ → ℂ → Phase} {φ : ℕ → ℕ} {σ : ℕ → ℝ}

/-- The targets `T n` tend at all scales to that of the cylindrical structure `J`. -/
private def TendstoCylindrical (J : Phase → Phase →L[ℝ] Phase) (T : ℕ → Target) : Prop :=
  ∀ s : ℕ → ℝ, (∀ n, 0 < s n) →
    TendstoTarget (fun n => (T n).scale (s n)) ⟨J, fun x => ‖x.2‖⁻¹⟩

/-- Limits along subsequences are cylindrical. -/
private theorem mem_cylindricalTargets (hlim : TendstoCylindrical J T) (hφ : StrictMono φ)
    (hσ : ∀ n, 0 < σ n) (h : TendstoTarget (fun n => (T (φ n)).scale (σ n)) T') :
    T' ∈ cylindricalTargets J := by
  have h1 := hlim (Function.extend φ σ 1) fun n => by
    by_cases hn : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [hφ.injective.extend_apply]
      exact hσ k
    · rw [Function.extend_apply' _ _ _ hn]
      exact one_pos
  have h2 := h1.1.comp hφ.tendsto_atTop
  have h3 := h1.2.comp hφ.tendsto_atTop
  simp only [hφ.injective.extend_apply] at h2 h3
  exact ⟨fun x hx => tendsto_nhds_unique (h.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (h2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩),
    fun x hx => tendsto_nhds_unique (h.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (h3.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)⟩

private theorem subset_closure_interior {S : Set ℂ} (hS : S = univ ∨ S = upperHalf) :
    S ⊆ closure (interior S) := by
  rcases hS with rfl | rfl
  · simp
  · exact upperHalf_subset_closure

/-- In rescaled coordinates the energies still tend to zero. -/
private theorem tendsto_energy_rescale (h𝒯 : IsFamily 𝒯) (hT : ∀ n, T n ∈ 𝒯)
    (hu : ∀ n, IsBoundedCurve (T n) L R upperHalf {0}ᶜ (u n))
    (hE : Tendsto (fun n => (T n).energy upperHalf {0}ᶜ (u n)) atTop (𝓝 0)) (hφ : StrictMono φ)
    {S : Set ℂ} (hS : S = univ ∨ S = upperHalf) {b : ℕ → ℂ} {ρ s : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n ∧ 0 < s n) {B : Set ℂ} (hB : IsOpen B)
    (hm : ∀ᶠ n in atTop, ∀ ζ ∈ B, b n + ρ n * ζ ∈ ({0}ᶜ : Set ℂ) ∧
      (b n + ρ n * ζ ∈ upperHalf ↔ ζ ∈ S)) :
    Tendsto (fun n => ((T (φ n)).scale (s n)⁻¹).energy S B
      fun ζ => scaleFibre (s n) (u (φ n) (b n + ρ n * ζ))) atTop (𝓝 0) := by
  obtain ⟨hcl, -, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hE.comp hφ.tendsto_atTop) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with n hn
  refine (Target.energy_rescale ((h𝒯.contDiffOn_weight _ (hT _)).differentiableOn (by simp)) hSu
    hcl.measurableSet (hu (φ n)).contDiffOn (hu (φ n)).mapsTo (hρ n).1 (hρ n).2 hB hn).trans_le ?_
  exact lintegral_mono_set (inter_subset_inter_left _ (image_subset_iff.2 fun y hy => (hn y hy).1))

/-- **The gradients are bounded**, if the energies tend to zero. -/
private theorem exists_gradientSize_le (h𝒯 : IsFamily 𝒯) (hJ : IsCylindrical J)
    (hL : IsLagrangianCone L) (hT : ∀ n, T n ∈ 𝒯) (hlim : TendstoCylindrical J T)
    (hu : ∀ n, IsBoundedCurve (T n) L R upperHalf {0}ᶜ (u n))
    (hE : Tendsto (fun n => (T n).energy upperHalf {0}ᶜ (u n)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 → ‖z‖ * gradientSize upperHalf (u n) z ≤ C := by
  by_contra! hcon
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently fun k : ℕ => by
    simpa only [not_eventually, not_forall, not_le] using hcon k
  choose z hz hz0 hzg using h
  have hr : ∀ k, 0 < ‖z k‖ := fun k => norm_pos_iff.2 (hz0 k)
  have hball : ∀ k, ball (z k) ‖z k‖ ⊆ {0}ᶜ := fun k y hy h => by
    rw [mem_singleton_iff.1 h, mem_ball, dist_eq_norm, zero_sub, norm_neg] at hy
    exact hy.false
  obtain ⟨S, T', w, ψ, b, ρ, s, hS, hT', hw, -, ⟨ζ, hζ, hζ1⟩, hψ, hρ, h1, h2, h3⟩ :=
    h𝒯.exists_rescaled hL (.inr rfl) (fun k => hT (φ k)) hz hr
      (fun k => (hu (φ k)).mono isOpen_ball (hball k))
      (tendsto_atTop_mono (fun k => (hzg k).le) tendsto_natCast_atTop_atTop)
  obtain ⟨hcl, -, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  have h4 := mem_cylindricalTargets hlim (hφ.comp hψ) (fun n => inv_pos.2 (hρ n).2) h2
  have h5 := h𝒯.density_eq_zero hT' h2 hw.toIsCurve hSu (subset_closure_interior hS)
    hcl.measurableSet h3 fun ζ _ => ⟨1, one_pos, tendsto_energy_rescale h𝒯 hT hu hE (hφ.comp hψ)
      hS hρ isOpen_ball ((h1 (‖ζ‖ + 1)).mono fun n hn y hy => by
        have := hn y (mem_ball_zero_iff.2 (by
          linarith [norm_le_norm_add_norm_sub' y ζ, mem_ball_iff_norm.1 hy]))
        exact ⟨hball _ this.1, this.2⟩)⟩
  obtain ⟨y, hy⟩ := exists_eq_of_density_eq_zero hJ hL h4 hS hw fun ζ hζ => h5 ζ ⟨mem_univ ζ, hζ⟩
  have h6 : fderivWithin ℝ w S ζ = 0 := by
    rw [fderivWithin_congr (f := fun _ => y) hy (hy ζ hζ), fderivWithin_const_apply]
  rw [gradientSize, h6] at hζ1
  simp at hζ1

/-- The half plane without the origin is connected. -/
private theorem isPreconnected_upperHalf : IsPreconnected (({0}ᶜ : Set ℂ) ∩ upperHalf) := by
  have hI : Complex.I ∈ ({0}ᶜ : Set ℂ) ∩ upperHalf := ⟨Complex.I_ne_zero, by simp [upperHalf]⟩
  refine (StarConvex.isPathConnected ((starConvex_iff_forall_pos hI).2 ?_) hI).isConnected.2
  intro z hz a b ha hb hab
  have h1 : 0 < (a • Complex.I + b • z).im := by
    have := mul_nonneg hb.le (show 0 ≤ z.im from hz.2)
    simpa using by linarith
  exact ⟨fun h => by rw [mem_singleton_iff.1 h] at h1; exact h1.false, h1.le⟩

/-- The actions of all half circles are at least those of small ones. -/
private theorem le_halfAction (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) {T : Target} (hT : T ∈ 𝒯)
    {u : ℂ → Phase} (hu : IsCurve T.acs L upperHalf {0}ᶜ u) {A : ℝ}
    (hA : Tendsto (T.halfAction u 0) (𝓝[>] 0) (𝓝 A)) {r : ℝ} (hr : 0 < r) :
    A ≤ T.halfAction u 0 r := by
  refine le_of_tendsto hA ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have h := (h𝒯.energy_eq hL hT hu (κ := Unit) (x := 0) (r := r) (p := fun _ => 0)
    (s := fun _ => s) hr (fun _ => hs.1) (by simpa using hs.2) (fun i j h => (h rfl).elim)
    fun z hz h => hz.1.2 (mem_iUnion.2 ⟨(), by simpa [mem_singleton_iff.1 h] using hs.1⟩)).1
  simpa using h

/-- The cylinders are multiplied by a constant when the half plane is dilated. -/
private theorem exists_map_mul (c : Chord L) {t : ℝ} (ht : 0 < t) : ∃ a : ℝ, 0 < a ∧
    ∀ z : ℂ, z ≠ 0 → (chordCylinders L).map (c, false) (t * z) =
      scaleFibre a ((chordCylinders L).map (c, false) z) := by
  refine ⟨Real.exp (c.length / Real.pi * Real.log t), Real.exp_pos _, fun z h0 => ?_⟩
  have h1 : halfLog (t * z) = Real.log t + halfLog z := by
    rw [halfLog, mul_left_comm, Complex.log_ofReal_mul ht (by simpa using h0), add_assoc]
    rfl
  simp [chordCylinders, flowCylinder, h1, scaleFibre, smul_smul, ← Real.exp_add, mul_add]

/-- A constant map has no action. -/
private theorem halfAction_const (hT : T' ∈ cylindricalTargets J) {w : ℂ → Phase} {y : Phase}
    (hy : y.2 ≠ 0) (hw : ∀ z ∈ upperHalf, z ≠ 0 → w z = y) : T'.halfAction w 0 1 = 0 := by
  have h : ‖y.2‖ ≠ 0 := norm_ne_zero_iff.2 hy
  refine halfAction_flowStrip hT (x := (y.1, ‖y.2‖⁻¹ • y.2)) (a := ‖y.2‖) ?_ (norm_pos_iff.2 hy)
    (fun z hz hz0 => ?_) one_pos
  · simp [norm_smul, h]
  · rw [hw z hz hz0]
    refine Prod.ext ?_ ?_ <;> simp [flowStrip, flowLine, smul_smul, h]

/-- On each half annulus the curves are near the cylinder over some chord. -/
private theorem eventually_exists_chord (h𝒯 : IsFamily 𝒯) (hJ : IsCylindrical J)
    (hL : IsLagrangianCone L) (hT : ∀ n, T n ∈ 𝒯) (hlim : TendstoCylindrical J T)
    (hu : ∀ n, IsBoundedCurve (T n) L R upperHalf {0}ᶜ (u n)) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ n, ∃ A ≥ δ, Tendsto ((T n).halfAction (u n) 0) (𝓝[>] 0) (𝓝 A))
    (hE : Tendsto (fun n => (T n).energy upperHalf {0}ᶜ (u n)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t > 0, ∃ c : Chord L,
      IsNearTranslate ((chordCylinders L).map (c, false)) η (u n) 0 t (2 * t) := by
  obtain ⟨C, hC⟩ := exists_gradientSize_le h𝒯 hJ hL hT hlim hu hE
  by_contra! hcon
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (by
    simpa only [not_eventually, not_forall, not_exists] using hcon)
  choose t ht hn using h
  have hne : ∀ k, (u (φ k) (t k)).2 ≠ 0 := fun k => (hu (φ k)).mapsTo
    ⟨by simpa using (ht k).ne', by simp [upperHalf]⟩
  have hs : ∀ k, 0 < ‖(u (φ k) (t k)).2‖⁻¹ := fun k => inv_pos.2 (norm_pos_iff.2 (hne k))
  have hm : ∀ k, ∀ y : ℂ, y ≠ 0 → (0 : ℂ) + t k * y ∈ ({0}ᶜ : Set ℂ) ∧
      (0 + t k * y ∈ upperHalf ↔ y ∈ upperHalf) := fun k y hy =>
    ⟨by simpa using ⟨(ht k).ne', hy⟩, by simp [upperHalf, ht k]⟩
  have h1 : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) ∩ upperHalf := ⟨one_ne_zero, by simp [upperHalf]⟩
  obtain ⟨T', hT', w, ψ, hψ, hw, h2, h3⟩ := h𝒯.exists_subseq_isBoundedCurve hL (.inr rfl)
    isOpen_compl_singleton isPreconnected_upperHalf (fun k => hT (φ k))
    (.of_forall fun k => hu (φ k)) (b := fun _ => 0) ht hs (fun ζ hζ => ⟨‖ζ‖ / 2,
      half_pos (norm_pos_iff.2 hζ.1), |C| / (‖ζ‖ / 2), by
        filter_upwards [hφ.tendsto_atTop.eventually hC] with k hk y hy
        have h4 : ‖ζ‖ / 2 ≤ ‖y‖ := by
          have := norm_le_norm_add_norm_sub y ζ
          have := mem_ball_iff_norm.1 hy
          linarith
        have h5 : 0 < ‖ζ‖ / 2 := half_pos (norm_pos_iff.2 hζ.1)
        have h6 : y ≠ 0 := norm_pos_iff.1 (h5.trans_le h4)
        refine ⟨(hm k y h6).1, (hm k y h6).2, fun hyS => ?_⟩
        have h7 := hk _ ((hm k y h6).2.2 hyS) (hm k y h6).1
        have h8 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (ht k).le
          (gradientSize_nonneg upperHalf (u (φ k)) (0 + t k * y)))
        have h9 : ‖0 + (t k : ℂ) * y‖ = t k * ‖y‖ := by simp [(ht k).le]
        rw [h9] at h7
        rw [le_div_iff₀ h5]
        linarith [le_abs_self C]⟩)
    h1 (a := |R|) (.of_forall fun k => by
      have h4 : ‖(scaleFibre ‖(u (φ k) (t k)).2‖⁻¹ (u (φ k) (0 + t k * 1))).2‖ = 1 := by
        simp [scaleFibre, norm_smul, hne k]
      refine ⟨((hu (φ k)).norm_le _ ⟨(hm k 1 one_ne_zero).1, (hm k 1 one_ne_zero).2.2 h1.2⟩).trans
        (le_abs_self R), ?_, ?_⟩ <;> rw [h4]
      · simp
      · simp)
  have h4 := mem_cylindricalTargets hlim (hφ.comp hψ) (fun n => inv_pos.2 (hs _)) h2
  have h5 := h𝒯.density_eq_zero hT' h2 hw.toIsCurve (isClosed_convex_uniqueDiffOn (.inr rfl)).2.2
    upperHalf_subset_closure (isClosed_convex_uniqueDiffOn (.inr rfl)).1.measurableSet h3
    fun ζ hζ => ⟨‖ζ‖, norm_pos_iff.2 hζ.1, tendsto_energy_rescale h𝒯 hT hu hE (hφ.comp hψ)
      (.inr rfl) (b := fun _ => 0) (fun n => ⟨ht _, hs _⟩) isOpen_ball
        (.of_forall fun n y hy => hm _ y ?_)⟩
  · have h6 : δ ≤ T'.halfAction w 0 1 := by
      refine ge_of_tendsto (h3.tendsto_halfAction hw.contDiffOn hw.mapsTo (.of_forall fun n => ?_)
        isOpen_compl_singleton h2 (h𝒯.contDiffOn_weight T' hT')
        (fun n => h𝒯.contDiffOn_weight _ (h𝒯.scale_mem _ (hT _) _ (inv_pos.2 (hs _))))
        tendsto_const_nhds tendsto_const_nhds one_pos fun z _ hz h => ?_) (.of_forall fun n => ?_)
      · have h7 := ((hu (φ (ψ n))).rescale hL (h𝒯.apply_apply _ (hT _)) uniqueDiffOn_upperHalf
          (ht (ψ n)) (hs (ψ n)) isOpen_compl_singleton (hm (ψ n))).1
        exact ⟨h7.contDiffOn, h7.mapsTo⟩
      · simp [mem_singleton_iff.1 h] at hz
      · obtain ⟨A, hA, hA'⟩ := hA (φ (ψ n))
        have h7 := Target.halfAction_comp_affine (T := T (φ (ψ n))) (u := u (φ (ψ n))) (ht (ψ n))
          one_pos 0 0
        rw [Complex.ofReal_zero, mul_zero, add_zero, mul_one] at h7
        rw [Target.halfAction_scale (hs (ψ n)) one_pos, h7]
        exact hA.trans (le_halfAction h𝒯 hL (hT _) (hu _).toIsCurve hA' (ht (ψ n)))
    rcases exists_eq_cylinder_of_density_eq_zero hJ hL h4 hw fun z hz hz0 => h5 z ⟨hz0, hz⟩ with
      ⟨y, hy⟩ | ⟨⟨c, b⟩, hc, s, hs', hcs⟩
    · rw [halfAction_const h4 (hy 1 h1.2 h1.1 ▸ hw.mapsTo h1) hy] at h6
      exact absurd h6 hδ.not_ge
    · have hb : b = false := by
        rw [hc] at h6
        rcases b with _ | _
        · rfl
        · exact absurd (hδ.trans_le h6) (by simp [chordCylinders, c.length_pos.le])
      subst hb
      have hK : IsCompact ((closedBall (0 : ℂ) 2 ∩ {z | 1 ≤ ‖z‖}) ∩ upperHalf) :=
        ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
          |>.inter_right (isClosed_convex_uniqueDiffOn (.inr rfl)).1
      obtain ⟨n, h7⟩ := (h3.eventually_relDist_le isOpen_compl_singleton uniqueDiffOn_upperHalf
        hw.contDiffOn hw.mapsTo hK (fun z hz => ⟨norm_pos_iff.1 (one_pos.trans_le hz.1.2), hz.2⟩)
        hη).exists
      have ht' := ht (ψ n)
      obtain ⟨a, ha, h8⟩ := exists_map_mul c (inv_pos.2 ht')
      refine hn (ψ n) c ⟨_, mul_pos (inv_pos.2 (hs (ψ n))) (mul_pos hs' ha), fun z hz hz1 hz2 => ?_⟩
      rw [Complex.ofReal_zero, sub_zero] at hz1 hz2 ⊢
      have hz0 : z ≠ 0 := norm_pos_iff.1 (ht'.trans_le hz1)
      have h9 : ‖((t (ψ n))⁻¹ : ℝ) * z‖ = (t (ψ n))⁻¹ * ‖z‖ := by simp [ht'.le]
      have h10 : ((t (ψ n))⁻¹ : ℝ) * z ∈ upperHalf := by
        simpa [upperHalf, ht'] using hz
      have h11 : ((t (ψ n))⁻¹ : ℝ) * z ≠ 0 := by simpa using ⟨ht'.ne', hz0⟩
      have h12 := h7 (((t (ψ n))⁻¹ : ℝ) * z) ⟨⟨?_, ?_⟩, h10⟩
      · rw [hcs _ h10 h11, h8 z hz0, scaleFibre_scaleFibre, zero_add, ← mul_assoc,
          ← Complex.ofReal_mul, mul_inv_cancel₀ ht'.ne', Complex.ofReal_one, one_mul] at h12
        rw [← relDist_scaleFibre (hs (ψ n)), scaleFibre_scaleFibre,
          mul_inv_cancel_left₀ (hs (ψ n)).ne']
        exact h12
      · rw [mem_closedBall_zero_iff, h9, inv_mul_le_iff₀ ht', mul_comm]
        exact hz2
      · rw [mem_ofPred_eq, h9, le_inv_mul_iff₀ ht', mul_one]
        exact hz1
  · rintro rfl
    simp at hy

/-- Different chords have different beginnings or ends. -/
private theorem exists_forall_eq (hfin : Finite (Chord L)) : ∃ η > 0, ∀ c c' : Chord L,
    ‖c.start.1 - c'.start.1‖ ≤ η →
      ‖(reebFlow c.length c.start).1 - (reebFlow c'.length c'.start).1‖ ≤ η → c = c' := by
  have h (c c' : Chord L) (hc : c ≠ c') : 0 < max ‖c.start.1 - c'.start.1‖
      ‖(reebFlow c.length c.start).1 - (reebFlow c'.length c'.start).1‖ := by
    by_contra! h
    obtain ⟨h1, h2⟩ := max_le_iff.1 h
    rw [norm_le_zero_iff, sub_eq_zero] at h1 h2
    have h3 : c.length • c.start.2 = c'.length • c'.start.2 := by
      simpa [reebFlow, h1] using h2
    have h4 : c.length = c'.length := by
      simpa [norm_smul, c.norm_start, c'.norm_start, abs_of_pos c.length_pos,
        abs_of_pos c'.length_pos] using congrArg norm h3
    refine hc (Chord.ext (Prod.ext h1 ?_) h4)
    rw [← h4] at h3
    exact smul_right_injective _ c.length_pos.ne' h3
  obtain ⟨η, h1, hη⟩ := (((eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun p : Chord L × Chord L =>
    (eventually_imp_distrib_left.2 fun hp =>
      mem_of_superset (Ioo_mem_nhdsGT (h p.1 p.2 hp)) fun _ h => h.2)).and
        self_mem_nhdsWithin).exists
  exact ⟨η, hη, fun c c' h2 h3 => by_contra fun hc =>
    (max_le h2 h3).not_gt (h1 (c, c') hc)⟩

/-- Curves near the cylinder over a chord have nearly its ends. -/
private theorem IsNearTranslate.norm_sub_le {c : Chord L} {η : ℝ} {u : ℂ → Phase} {t t' r : ℝ}
    (h : IsNearTranslate ((chordCylinders L).map (c, false)) η u 0 t t') (hr : 0 < r) (htr : t ≤ r)
    (hrt : r ≤ t') : ‖(u r).1 - c.start.1‖ ≤ η ∧
      ‖(u (-r : ℝ)).1 - (reebFlow c.length c.start).1‖ ≤ η := by
  obtain ⟨s, -, h⟩ := h
  have key (z : ℝ) (hz : |z| = r) :
      ‖(u z).1 - ((chordCylinders L).map (c, false) z).1‖ ≤ η := by
    have := h z (by simp [upperHalf]) (by simpa [hz] using htr) (by simpa [hz] using hrt)
    rw [Complex.ofReal_zero, sub_zero] at this
    exact (le_add_of_nonneg_right (by positivity)).trans this
  have h1 := key r (abs_of_pos hr)
  have h2 := key (-r) (by rw [abs_neg, abs_of_pos hr])
  rw [chordCylinders_map] at h1 h2
  rw [flowStrip_fst_right hr] at h1
  rw [flowStrip_fst_left (by linarith)] at h2
  exact ⟨by simpa [cylinderStart, reebFlow] using h1,
    by simpa [cylinderStart, reebFlow, chordCylinders] using h2⟩

/-- **Strips of small energy.**  Let the targets `T n` tend at all scales to that of a cylindrical
structure.  Strips with positive actions whose energies tend to zero are near the cylinder over one
chord at all scales. -/
theorem IsFamily.eventually_isNearTranslate (h𝒯 : IsFamily 𝒯) (hJ : IsCylindrical J)
    (hL : IsLagrangianCone L) (hfin : Finite (Chord L)) (hT : ∀ n, T n ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) →
      TendstoTarget (fun n => (T n).scale (s n)) ⟨J, fun x => ‖x.2‖⁻¹⟩)
    (hu : ∀ n, IsBoundedCurve (T n) L R upperHalf {0}ᶜ (u n)) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ n, ∃ A ≥ δ, Tendsto ((T n).halfAction (u n) 0) (𝓝[>] 0) (𝓝 A))
    (hE : Tendsto (fun n => (T n).energy upperHalf {0}ᶜ (u n)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ c : Chord L, ∀ t > 0,
      IsNearTranslate ((chordCylinders L).map (c, false)) η (u n) 0 t (2 * t) := by
  obtain ⟨η', hη', hc⟩ := exists_forall_eq hfin
  filter_upwards [eventually_exists_chord h𝒯 hJ hL hT hlim hu hδ hA hE
    (lt_min hη (half_pos hη'))] with n hn
  choose c hc' using hn
  have h1 (t t' : ℝ) (ht : 0 < t) (h : t ≤ t') (h' : t' ≤ 2 * t) :
      c t ht = c t' (ht.trans_le h) := by
    obtain ⟨h2, h3⟩ := (hc' t ht).norm_sub_le (ht.trans_le h) h h'
    obtain ⟨h4, h5⟩ := (hc' t' (ht.trans_le h)).norm_sub_le (ht.trans_le h) le_rfl (by linarith)
    have h6 := min_le_right η (η' / 2)
    refine hc _ _ ?_ ?_
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (u n t').1 _).trans ?_
      rw [norm_sub_rev]
      linarith
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (u n (-t' : ℝ)).1 _).trans ?_
      rw [norm_sub_rev]
      linarith
  have h2 (t : ℝ) (ht : 0 < t) (k : ℕ) : c t ht = c (2 ^ k * t) (by positivity) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih]
      exact h1 _ _ (by positivity) (by gcongr <;> simp) (by ring_nf; rfl)
  have h3 (t t' : ℝ) (ht : 0 < t) (h : t ≤ t') : c t ht = c t' (ht.trans_le h) := by
    obtain ⟨k, h4, h5⟩ := exists_nat_pow_near ((one_le_div ht).2 h) one_lt_two
    rw [le_div_iff₀ ht] at h4
    rw [div_lt_iff₀ ht, pow_succ', mul_assoc] at h5
    rw [h2 t ht k]
    exact h1 _ _ (by positivity) h4 h5.le
  refine ⟨c 1 one_pos, fun t ht => ?_⟩
  have h4 : c 1 one_pos = c t ht := by
    rcases le_total 1 t with h | h
    · exact h3 1 t one_pos h
    · exact (h3 t 1 ht h).symm
  rw [h4]
  obtain ⟨s, hs, h⟩ := hc' t ht
  exact ⟨s, hs, fun z hz hz1 hz2 => (h z hz hz1 hz2).trans (min_le_left _ _)⟩

end KnotContact.Compactness
