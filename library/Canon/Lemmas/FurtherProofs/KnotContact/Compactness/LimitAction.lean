/-
The actions of the half circles of a disc near its ends, for targets with the same weight there.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits

/-!
# Actions at the ends of a disc

Near an end a disc is near translates of a cylinder.  On half annuli, in affine coordinates and with
its covectors scaled, it converges to the cylinder uniformly, hence with all derivatives.  So the
actions of its half circles tend to the action of the cylinder, for the target of the disc as for
every target that has the same weight on the covectors near the end.

## Main results

* `KnotContact.Compactness.IsFamily.tendsto_halfAction_ring`: the actions of half circles.
* `KnotContact.Compactness.HasCylinderEnds.halfAction_top`,
  `KnotContact.Compactness.HasCylinderEnds.halfAction_end`: the actions of the cylinders.
-/

open Set Filter Topology Metric Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {S T : Target} {w V : ℂ → Phase}

/-- The half annulus about a real point between half and twice a radius. -/
def halfRing (x r : ℝ) : Set ℂ :=
  {z | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r}

theorem isOpen_halfRing (x r : ℝ) : IsOpen (halfRing x r) := by
  have h : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

theorem add_mul_mem_halfRing {x r : ℝ} (hr : 0 < r) {z : ℂ} :
    x + r * z ∈ halfRing x r ↔ z ∈ halfRing 0 1 := by
  have h : ‖x + r * z - x‖ = r * ‖z‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
  simp only [halfRing, mem_ofPred_eq, h, Complex.ofReal_zero, sub_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- Targets whose weights agree along a half circle see the same action. -/
theorem Target.halfAction_congr {S T : Target} {u : ℂ → Phase} {x r : ℝ}
    (h : ∀ t ∈ Icc 0 Real.pi, S.weight (u (x + r * Complex.exp (t * Complex.I))) =
      T.weight (u (x + r * Complex.exp (t * Complex.I)))) :
    S.halfAction u x r = T.halfAction u x r :=
  intervalIntegral.integral_congr fun t ht => by
    rw [uIcc_of_le Real.pi_pos.le] at ht
    simp only [Target.form, h t ht]

/-- Maps that come near to a bounded continuous map in the sense of `relDist` converge uniformly. -/
theorem tendstoUniformlyOn_of_relDist {u : ℕ → ℂ → Phase} {A : Set ℂ} {B : ℝ}
    (hV0 : MapsTo V A punctured) (hB : ∀ z ∈ A, ‖(V z).2‖ ≤ B)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ A, relDist (u n z) (V z) ≤ ε) :
    TendstoUniformlyOn u V atTop A := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [h (ε / (|B| + 2)) (by positivity)] with n hn z hz
  have h1 := hn z hz
  have h2 : (0 : ℝ) < |B| + 2 := by positivity
  have h3 : ‖(V z).2‖ ≤ |B| := (hB z hz).trans (le_abs_self B)
  have h4 := norm_snd_sub_le (hV0 hz) (u n z)
  have h5 : ‖(u n z).1 - (V z).1‖ ≤ relDist (u n z) (V z) :=
    le_add_of_nonneg_right (by positivity)
  have h6 := relDist_nonneg (u n z) (V z)
  rw [le_div_iff₀ h2] at h1
  rw [dist_comm, dist_eq_norm]
  refine max_lt ?_ ?_
  · refine h5.trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))
    nlinarith [abs_nonneg B]
  · refine h4.trans_lt ?_
    by_cases h0 : relDist (u n z) (V z) = 0
    · rwa [h0, zero_mul]
    · have : 0 < relDist (u n z) (V z) := lt_of_le_of_ne h6 (Ne.symm h0)
      nlinarith

/-- What holds near infinity holds on large half annuli. -/
theorem eventually_halfRing_top {p : ℂ → Prop} (hp : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, p z) :
    ∀ᶠ r in atTop, ∀ z ∈ halfRing 0 r ∩ upperHalf, p z := by
  rw [eventually_inf_principal, ← comap_norm_atTop, eventually_comap] at hp
  obtain ⟨t, ht⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop (2 * t)] with r hr z hz
  refine ht ‖z‖ ?_ z rfl hz.2
  have h1 := hz.1.1
  rw [Complex.ofReal_zero, sub_zero] at h1
  linarith

/-- What holds near a real point holds on small half annuli about it. -/
theorem eventually_halfRing {a : ℝ} {p : ℂ → Prop}
    (hp : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] a, p z) :
    ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ halfRing a r ∩ upperHalf, p z := by
  obtain ⟨ε, hε, hp'⟩ := Metric.mem_nhdsWithin_iff.1 hp
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr z hz
  refine hp' ⟨mem_ball_iff_norm.2 (hz.1.2.trans (by linarith [hr.2])), hz.2, fun h => ?_⟩
  have h1 := hz.1.1
  rw [mem_singleton_iff.1 h, sub_self, norm_zero] at h1
  linarith [hr.1]

/-- A half annulus is in a compact part of the half plane without the origin. -/
theorem exists_isCompact_halfRing :
    ∃ K, IsCompact K ∧ halfRing 0 1 ∩ upperHalf ⊆ K ∧ K ⊆ {0}ᶜ ∩ upperHalf := by
  refine ⟨closedBall (0 : ℂ) 2 \ ball 0 (1 / 2) ∩ upperHalf,
    ((isCompact_closedBall 0 2).diff isOpen_ball).inter_right isClosed_upperHalf,
    fun z hz => ⟨⟨?_, fun h => ?_⟩, hz.2⟩, fun z hz => ⟨fun h => hz.1.2 ?_, hz.2⟩⟩
  · have h1 := hz.1.2
    rw [Complex.ofReal_zero, mul_one] at h1
    exact mem_closedBall_iff_norm.2 h1.le
  · have h1 := hz.1.1
    rw [Complex.ofReal_zero] at h1
    exact (mem_ball_iff_norm.1 h).not_gt h1
  · rw [mem_singleton_iff.1 h]
    simp

/-- A curve that tends to translates of `V` on half annuli converges to `V` with all derivatives, in
affine coordinates and with its covectors scaled. -/
theorem IsFamily.tendstoSmoothlyOn_ring (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T ∈ 𝒯)
    {x s κ : ℝ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : 0 < s)
    (hV : ContDiffOn ℝ ∞ V ({0}ᶜ ∩ upperHalf)) (hV0 : MapsTo V ({0}ᶜ ∩ upperHalf) punctured)
    (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 → V (a * z) = scaleFibre (a ^ κ) (V z))
    (hw : ∀ᶠ n in atTop, IsBoundedCurve T L R upperHalf (halfRing x (r n)) w)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ halfRing x (r n) ∩ upperHalf,
      relDist (w z) (scaleFibre s (V (z - x))) ≤ ε) :
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ halfRing 0 1 ∩ upperHalf,
      relDist (scaleFibre (s * r n ^ κ)⁻¹ (w (x + r n * z))) (V z) ≤ ε) ∧
    (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun z => scaleFibre (s * r n ^ κ)⁻¹ (w (x + r n * z)))
      (halfRing 0 1 ∩ upperHalf) ∧ MapsTo (fun z => scaleFibre (s * r n ^ κ)⁻¹ (w (x + r n * z)))
        (halfRing 0 1 ∩ upperHalf) punctured) ∧
    TendstoSmoothlyOn upperHalf (halfRing 0 1)
      (fun n z => scaleFibre (s * r n ^ κ)⁻¹ (w (x + r n * z))) V := by
  have hc : ∀ n, 0 < (s * r n ^ κ)⁻¹ :=
    fun n => inv_pos.2 (mul_pos hs (Real.rpow_pos_of_pos (hr n) κ))
  obtain ⟨K, hK, hring, hKs⟩ := exists_isCompact_halfRing
  have h0 := hring.trans hKs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hV.continuousOn.mono hKs).snd
  have hcurve : ∀ᶠ n in atTop, IsBoundedCurve (T.scale (s * r n ^ κ)⁻¹⁻¹) L R upperHalf
      (halfRing 0 1) fun z => scaleFibre (s * r n ^ κ)⁻¹ (w (x + r n * z)) := by
    filter_upwards [hw] with n hn
    have h1 := hn.comp_affine h𝒯 hL hT (hr n) x (hc n)
    rwa [show (fun z : ℂ => x + r n * z) ⁻¹' halfRing x (r n) = halfRing 0 1 from
      ext fun z => add_mul_mem_halfRing (hr n)] at h1
  have hdist : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ halfRing 0 1 ∩ upperHalf,
      relDist (scaleFibre (s * r n ^ κ)⁻¹ (w (x + r n * z))) (V z) ≤ ε := fun ε hε => by
    filter_upwards [hlim ε hε] with n hn z hz
    have h1 := hn (x + r n * z) ⟨(add_mul_mem_halfRing (hr n)).2 hz.1,
      (mul_nonneg (hr n).le hz.2).trans_eq (im_affine x (r n) z).symm⟩
    rwa [add_sub_cancel_left, hκ _ (hr n) z hz.2 (h0 hz).1, ← relDist_scaleFibre (hc n),
      scaleFibre_scaleFibre s, scaleFibre_inv_scaleFibre (inv_pos.1 (hc n)).ne'] at h1
  refine ⟨hdist, hcurve.mono fun n hn => ⟨hn.contDiffOn, hn.mapsTo⟩,
    h𝒯.tendstoSmoothlyOn hL (.inr rfl) (isOpen_halfRing 0 1)
      (T := fun n => T.scale (s * r n ^ κ)⁻¹⁻¹)
      (fun n => h𝒯.scale_mem T hT _ (inv_pos.2 (hc n))) (fun z hz => ?_) (hV.continuousOn.mono h0)
      (hV0.mono_left h0) (tendstoUniformlyOn_of_relDist (hV0.mono_left h0)
        (fun z hz => hB z (hring hz)) hdist).tendstoLocallyUniformlyOn⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 (isOpen_halfRing 0 1) z hz.1
  exact ⟨ρ, hρ, hcurve.mono fun n hn => hn.toIsCurve.mono isOpen_ball hρ'⟩

/-- **The action of a limit.**  Let a curve tend to translates of `V` on half annuli, and let the
weight of its target be the one of `S` on covectors of the size that occurs there, which is
invariant under the scalings.  Then the actions of its half circles tend to the action of `V` for
`S`. -/
theorem IsFamily.tendsto_halfAction_ring (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T ∈ 𝒯)
    (hS : ContDiffOn ℝ ∞ S.weight punctured)
    (hSc : ∀ c > 0, ∀ y ∈ punctured, c * S.weight (scaleFibre c y) = S.weight y) {x s κ : ℝ}
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : 0 < s) (hV : ContDiffOn ℝ ∞ V ({0}ᶜ ∩ upperHalf))
    (hV0 : MapsTo V ({0}ᶜ ∩ upperHalf) punctured)
    (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 → V (a * z) = scaleFibre (a ^ κ) (V z))
    (hw : ∀ᶠ n in atTop, IsBoundedCurve T L R upperHalf (halfRing x (r n)) w)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ halfRing x (r n) ∩ upperHalf,
      relDist (w z) (scaleFibre s (V (z - x))) ≤ ε)
    (hTS : ∀ m > 0, ∀ B, ∀ᶠ n in atTop, ∀ y ∈ punctured, m * r n ^ κ ≤ ‖y.2‖ →
      ‖y.2‖ ≤ B * r n ^ κ → T.weight y = S.weight y) :
    Tendsto (fun n => T.halfAction w x (r n)) atTop (𝓝 (S.halfAction V 0 1)) := by
  obtain ⟨hdist, hcurve, hsmooth⟩ := h𝒯.tendstoSmoothlyOn_ring hL hT hr hs hV hV0 hκ hw hlim
  set c : ℕ → ℝ := fun n => (s * r n ^ κ)⁻¹
  have hc : ∀ n, 0 < c n := fun n => inv_pos.2 (mul_pos hs (Real.rpow_pos_of_pos (hr n) κ))
  set u : ℕ → ℂ → Phase := fun n z => scaleFibre (c n) (w (x + r n * z)) with hu
  have hmem : ∀ n, ∀ z ∈ halfRing 0 1 ∩ upperHalf, x + r n * z ∈ halfRing x (r n) ∩ upperHalf :=
    fun n z hz => ⟨(add_mul_mem_halfRing (hr n)).2 hz.1,
      (mul_nonneg (hr n).le hz.2).trans_eq (im_affine x (r n) z).symm⟩
  obtain ⟨K, hK, hring, hKs⟩ := exists_isCompact_halfRing
  have h0 := hring.trans hKs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hV.continuousOn.mono hKs).snd
  obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' (hV.continuousOn.mono hKs).snd.norm fun z hz =>
    norm_pos_iff.2 (hV0 (hKs hz))
  have hact := hsmooth.tendsto_halfAction (T := fun _ => S) (T' := S) (hV.mono h0)
    (hV0.mono_left h0) hcurve (isOpen_halfRing 0 1)
    ⟨tendstoSmoothlyOn_const _ _ _, tendstoSmoothlyOn_const _ _ _⟩ hS (fun _ => hS)
    (x := fun _ => 0) (r := fun _ => 1) tendsto_const_nhds tendsto_const_nhds one_pos
    (fun z _ hz => by
      rw [halfRing, mem_ofPred_eq, hz]
      norm_num)
  refine hact.congr' ?_
  filter_upwards [hTS (s * (m / 2)) (by positivity) (s * (2 * B)), hw, hdist (1 / 2) one_half_pos]
    with n hn hn' hn''
  have h1 := Target.halfAction_scale (T := T) (u := fun z => w (x + r n * z)) (hc n) one_pos 0
  rw [Target.halfAction_comp_affine (hr n) one_pos, mul_zero, add_zero, mul_one] at h1
  rw [← h1]
  refine Target.halfAction_congr fun t ht => ?_
  have h2 : (0 : ℝ) + (1 : ℝ) * Complex.exp (t * Complex.I) ∈ halfRing 0 1 ∩ upperHalf := by
    refine ⟨?_, halfCircle_mem zero_le_one ht 0⟩
    simp [halfRing, Complex.norm_exp]
    norm_num
  generalize (0 : ℝ) + (1 : ℝ) * Complex.exp (t * Complex.I) = z at h2 ⊢
  have h3 : w (x + r n * z) ∈ punctured := hn'.mapsTo (hmem n _ h2)
  have h4 : ‖(w (x + r n * z)).2‖ = s * r n ^ κ * ‖(u n z).2‖ := by
    have h5 : s * r n ^ κ * c n = 1 := mul_inv_cancel₀ (inv_pos.1 (hc n)).ne'
    change _ = s * r n ^ κ * ‖c n • (w (x + r n * z)).2‖
    rw [norm_smul, Real.norm_of_nonneg (hc n).le, ← mul_assoc, h5, one_mul]
  have h5 := hm' z (hring h2)
  have h6 := hB z (hring h2)
  have h7 := norm_snd_sub_le (hV0 (h0 h2)) (u n z)
  have h8 := hn'' z h2
  have h9 : 0 < s * r n ^ κ := inv_pos.1 (hc n)
  have h10 : ‖(u n z).2 - (V z).2‖ ≤ 1 / 2 * ‖(V z).2‖ :=
    h7.trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg _))
  have h11 : T.weight (w (x + r n * z)) = S.weight (w (x + r n * z)) := by
    refine hn _ h3 ?_ ?_ <;> rw [h4]
    · rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_left ?_ h9.le
      linarith [norm_sub_norm_le (V z).2 (u n z).2, norm_sub_rev (V z).2 (u n z).2]
    · rw [mul_right_comm s (2 * B)]
      refine mul_le_mul_of_nonneg_left ?_ h9.le
      linarith [norm_sub_norm_le (u n z).2 (V z).2, norm_nonneg (V z).2]
  simp only [hu, Target.scale, scaleFibre_inv_scaleFibre (hc n).ne']
  rw [h11, ← hSc (c n) (hc n) _ h3, inv_mul_cancel_left₀ (hc n).ne']

section Ends

variable {ι : Type*} {V : Cylinders ι} {Z : Finset ℝ} {c : ι} {e : ℝ → ι} {κ ρ : ℝ}

/-- At infinity a disc has the action of its cylinder for every target whose weight is the same on
long covectors. -/
theorem HasCylinderEnds.halfAction_top (hw : HasCylinderEnds T L R V Z c e w)
    (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (hS : ContDiffOn ℝ ∞ S.weight punctured)
    (hSc : ∀ c > 0, ∀ y ∈ punctured, c * S.weight (scaleFibre c y) = S.weight y) (hκ : 0 < κ)
    (hV : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map c (a * z) = scaleFibre (a ^ κ) (V.map c z))
    (hTS : ∀ y ∈ punctured, ρ ≤ ‖y.2‖ → T.weight y = S.weight y) :
    S.halfAction (V.map c) 0 1 = V.action c := by
  obtain ⟨s, hs, hlim⟩ := hw.top
  obtain ⟨T', -, hc, -⟩ := h.isBoundedCurve c
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hfar {p : ℂ → Prop} (hp : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, p z) :=
    hr.eventually (eventually_halfRing_top hp)
  refine tendsto_nhds_unique (h.isFamily.tendsto_halfAction_ring h.isLagrangianCone hT hS hSc
    (R := R) (x := 0) (fun n => by positivity) hs hc.contDiffOn hc.mapsTo hV ?_ (fun ε hε => ?_)
    fun m hm B => ?_) (hw.top_action.comp hr)
  · filter_upwards [hfar (mem_inf_of_left ((eventually_all_finset Z).2 fun a _ =>
      isBounded_def.1 (isBounded_singleton (x := (a : ℂ)))))] with n hn
    refine hw.toIsBoundedCurve.mono (isOpen_halfRing _ _) fun z hz a ha hza => ?_
    exact hn z ⟨hz, by rw [hza]; exact (Complex.ofReal_im a).ge⟩ a ha hza
  · refine hfar ?_
    simpa using hlim.eventually_le_const hε
  · filter_upwards [(((tendsto_rpow_atTop hκ).comp hr).const_mul_atTop hm).eventually_ge_atTop ρ]
      with n hn y hy h1 _ using hTS y hy (hn.trans h1)

/-- At a puncture a disc has the action of its cylinder for every target whose weight is the same on
short covectors. -/
theorem HasCylinderEnds.halfAction_end (hw : HasCylinderEnds T L R V Z c e w)
    (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (hS : ContDiffOn ℝ ∞ S.weight punctured)
    (hSc : ∀ c > 0, ∀ y ∈ punctured, c * S.weight (scaleFibre c y) = S.weight y) (hκ : 0 < κ)
    {a : ℝ} (ha : a ∈ Z)
    (hV : ∀ b : ℝ, 0 < b → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e a) (b * z) = scaleFibre (b ^ κ) (V.map (e a) z)) (hρ : 0 < ρ)
    (hTS : ∀ y ∈ punctured, ‖y.2‖ ≤ ρ → T.weight y = S.weight y) :
    S.halfAction (V.map (e a)) 0 1 = V.action (e a) := by
  obtain ⟨s, hs, hlim⟩ := hw.ends a ha
  obtain ⟨T', -, hc, -⟩ := h.isBoundedCurve (e a)
  have hr0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hr := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr' := tendsto_nhdsWithin_iff.2 ⟨hr, .of_forall hr0⟩
  have hnear {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] a, p z) :=
    hr'.eventually (eventually_halfRing hp)
  refine tendsto_nhds_unique (h.isFamily.tendsto_halfAction_ring h.isLagrangianCone hT hS hSc
    (R := R) (x := a) hr0 hs hc.contDiffOn hc.mapsTo hV ?_ (fun ε hε => ?_)
    fun m hm B => ?_) ((hw.ends_action a ha).comp hr')
  · have h1 : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] a, ∀ b ∈ Z, z ≠ (b : ℂ) := by
      refine (eventually_all_finset Z).2 fun b _ => ?_
      by_cases hb : b = a
      · subst hb
        exact eventually_mem_nhdsWithin.mono fun z hz => hz.2
      · exact mem_nhdsWithin_of_mem_nhds
          (isOpen_ne.mem_nhds fun h => hb (Complex.ofReal_injective h).symm)
    filter_upwards [hnear h1] with n hn
    refine hw.toIsBoundedCurve.mono (isOpen_halfRing _ _) fun z hz b hb hzb => ?_
    exact hn z ⟨hz, by rw [hzb]; exact (Complex.ofReal_im b).ge⟩ b hb hzb
  · exact hnear (hlim.eventually_le_const hε)
  · have h1 := (hr.rpow_const (.inr hκ.le)).const_mul B
    rw [Real.zero_rpow hκ.ne', mul_zero] at h1
    filter_upwards [h1.eventually_le_const hρ] with n hn y hy _ h2 using hTS y hy (h2.trans hn)

end Ends

end KnotContact.Compactness
