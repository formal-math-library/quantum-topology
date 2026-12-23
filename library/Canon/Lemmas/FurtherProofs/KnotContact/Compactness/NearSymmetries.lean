/-
Symmetries between near discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Turn
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapSpace

/-!
# Symmetries between near discs

A symmetry that carries a disc near a given one to another disc near it is near the identity:
places from which convergent discs are seen converge, and the symmetries that keep the limit are
trivial.  A symmetry between discs with the same ends fixes infinity, since it carries the cylinder
there to no other one.

## Main results

* `KnotContact.Compactness.IsSetting.exists_tendsto_one`: symmetries between near discs.
* `KnotContact.Compactness.IsSetting.apply_eq_zero_of_move`: they fix infinity.
-/

open Set Filter Topology Bornology Metric UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {c : ι} {w : ℂ → Phase}

/-- Cylinders have no limits at their ends, however these are approached. -/
theorem IsSetting.not_tendsto_relDist (h : IsSetting 𝒯 L R V) (i : ι) {l : Ultrafilter ℕ}
    {z : ℕ → ℂ} (hz : ∀ᶠ n in l, 0 < (z n).im)
    (ha : Tendsto z l (𝓝 0) ∨ Tendsto z l (cobounded ℂ)) {τ : ℝ} (hτ : 0 < τ) {x : ℕ → Phase}
    {x₀ : Phase} (hx : Tendsto x l (𝓝 x₀)) (hx₀ : x₀.2 ≠ 0) :
    ¬ Tendsto (fun n => relDist (x n) (scaleFibre τ (V.map i (z n)))) l (𝓝 0) := by
  obtain ⟨k, hk, hV⟩ := h.exists_exponent i
  intro h₁
  have h0 : ∀ᶠ n in l, 0 < ‖z n‖ := hz.mono fun n hn => norm_pos_iff.2 fun h0 => by simp [h0] at hn
  -- the directions converge
  have hK : ∀ᶠ n in l, (z n / ‖z n‖ : ℂ) ∈ sphere (0 : ℂ) 1 ∩ upperHalf := by
    filter_upwards [hz, h0] with n hn hn0
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self hn0.ne']
    · rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
      exact div_nonneg hn.le hn0.le
  obtain ⟨ζ, hζ, hlζ⟩ := ((isCompact_sphere (0 : ℂ) 1).inter_right
    isClosed_upperHalf).ultrafilter_le_nhds (l.map fun n => z n / ‖z n‖) (tendsto_principal.2 hK)
  have hK0 : ∀ ζ ∈ sphere (0 : ℂ) 1 ∩ upperHalf, ζ ≠ 0 := fun ζ hζ =>
    ne_zero_of_mem_unit_sphere ⟨ζ, hζ.1⟩
  have hV1 : Tendsto (fun n => V.map i (z n / ‖z n‖)) l (𝓝 (V.map i ζ)) :=
    (h.continuousOn_map i ζ ⟨hK0 ζ hζ, hζ.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlζ, hK.mono fun n hn => ⟨hK0 _ hn, hn.2⟩⟩)
  obtain ⟨h₂, -⟩ := exists_tendsto_factor (τ := fun n => τ * ‖z n‖ ^ k)
    (v := fun n => V.map i (z n / ‖z n‖))
    (h0.mono fun n hn => mul_pos hτ (Real.rpow_pos_of_pos hn _)) hx hx₀ hV1
    (h.map_snd_ne_zero i hζ.2 (hK0 ζ hζ)) (h₁.congr' (hK.mp (h0.mono fun n hn hn' => by
      dsimp only
      rw [← scaleFibre_scaleFibre, ← hV _ hn _ hn'.2 (hK0 _ hn'),
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')])))
  have h₃ := (((Real.continuousAt_log (div_pos (norm_pos_iff.2 hx₀)
    (norm_pos_iff.2 (h.map_snd_ne_zero i hζ.2 (hK0 ζ hζ)))).ne').tendsto.comp h₂).sub_const
      (Real.log τ)).div_const k
  replace h₃ := h₃.congr' (h0.mono fun n hn => by
    rw [Function.comp_apply, Real.log_mul hτ.ne' (Real.rpow_pos_of_pos hn _).ne', Real.log_rpow hn,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hk])
  obtain ha | ha := ha
  · refine not_tendsto_nhds_of_tendsto_atBot (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, h0⟩)) _ h₃
    simpa using ha.norm
  · exact not_tendsto_nhds_of_tendsto_atTop (Real.tendsto_log_atTop.comp
      (tendsto_norm_cobounded_atTop.comp ha)) _ h₃

/-- Places from which discs that converge are seen without scalings of the covectors converge, too,
if the limit seen from there is not constant. -/
theorem IsSetting.exists_tendsto_place (h : IsSetting 𝒯 L R V) [Finite κ] {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {b : κ → ℝ} {e : κ → ι} (hw : IsEndDisc T L R V b c e w)
    {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} (hu : TendstoDisc D a u b w) {y σ : ℕ → ℝ}
    (hσ : ∀ n, 0 < σ n) {W : ℂ → Phase} (hW : ∀ z : ℂ, 0 < z.im → (W z).2 ≠ 0 ∧
      Tendsto (fun n => u n (y n + σ n * z)) l (𝓝 (W z)))
    (hW' : ¬ ∃ y₀, ∀ z : ℂ, 0 < z.im → W z = y₀)
    (hD : ∀ z : ℂ, 0 < z.im → ∀ᶠ n in l, (y n + σ n * z : ℂ) ∈ D n) :
    ∃ y₀ σ₀ : ℝ, 0 < σ₀ ∧ Tendsto y l (𝓝 y₀) ∧ Tendsto σ l (𝓝 σ₀) ∧
      ∀ z : ℂ, 0 < z.im → W z = w (y₀ + σ₀ * z) := by
  have hp (n : ℕ) {z : ℂ} (hz : 0 < z.im) : 0 < (y n + σ n * z : ℂ).im := by
    simpa using mul_pos (hσ n) hz
  have hI : 0 < Complex.I.im := by simp
  obtain ⟨ζ, hζ⟩ | hζ := exists_tendsto_or_cobounded l fun n => (y n + σ n * Complex.I : ℂ)
  · have hy : Tendsto y l (𝓝 ζ.re) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto ζ).comp hζ
    have hσ' : Tendsto σ l (𝓝 ζ.im) := by
      simpa [Function.comp_def] using (Complex.continuous_im.tendsto ζ).comp hζ
    have hσ₀ : 0 ≤ ζ.im := ge_of_tendsto' hσ' fun n => (hσ n).le
    have hz (z : ℂ) : Tendsto (fun n => (y n + σ n * z : ℂ)) l (𝓝 (ζ.re + ζ.im * z)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hy).add
        (((Complex.continuous_ofReal.tendsto _).comp hσ').mul_const z)
    by_cases hb : ζ.im = 0 ∧ ∃ i, ζ.re = b i
    · obtain ⟨h₀, i, hi⟩ := hb
      obtain ⟨s, hs, h₁⟩ := hu.exists_end h hw i
      have h₂ := hz Complex.I
      rw [h₀, hi, Complex.ofReal_zero, zero_mul, add_zero] at h₂
      refine absurd (h₁ hl h₂ ((hD _ hI).mono fun n hn => ⟨hn, hp n hI⟩))
        (h.not_tendsto_relDist (e i) (.of_forall fun n => ?_) (.inl ?_) hs (hW _ hI).2 (hW _ hI).1)
      · simpa using hσ n
      · simpa using h₂.sub ((Complex.continuous_ofReal.tendsto _).comp
          ((hu.tendsto_point i).mono_left hl))
    · have hb' {z : ℂ} (hz : 0 < z.im) : (ζ.re + ζ.im * z : ℂ) ∈ upperHalf ∧
          ∀ i, (ζ.re + ζ.im * z : ℂ) ≠ b i := by
        obtain h₀ | h₀ := hσ₀.eq_or_lt
        · rw [← h₀]
          refine ⟨by simp [upperHalf], fun i hi => hb ⟨h₀.symm, i, ?_⟩⟩
          simpa using congrArg Complex.re hi
        · have h₁ : 0 < (ζ.re + ζ.im * z : ℂ).im := by simpa using mul_pos h₀ hz
          exact ⟨h₁.le, fun i => ne_ofReal_of_im_pos h₁ _⟩
      have h₁ (z : ℂ) (hz' : 0 < z.im) : W z = w (ζ.re + ζ.im * z) := by
        obtain ⟨h₁, h₂⟩ := exists_tendsto_factor (τ := fun _ => 1)
          (v := fun n => w (y n + σ n * z)) (.of_forall fun _ => one_pos) (hW z hz').2 (hW z hz').1
          ((hw.continuousOn.1 _ (hb' hz')).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz z,
            .of_forall fun n => ⟨(hp n hz').le, fun i => ne_ofReal_of_im_pos (hp n hz') _⟩⟩))
          (hw.continuousOn.2 _ (hb' hz').1 (hb' hz').2) (by
            simp only [one_smul, scaleFibre]
            refine hu.tendsto_relDist hl (fun i => ?_) (hD z hz')
            have h₂ := norm_pos_iff.2 (sub_ne_zero.2 ((hb' hz').2 i))
            exact ⟨_, half_pos h₂, ((hz z).sub_const _).norm.eventually_const_le (half_lt_self h₂)⟩)
        rw [h₂, ← tendsto_nhds_unique tendsto_const_nhds h₁]
        simp [scaleFibre]
      obtain h₀ | h₀ := hσ₀.eq_or_lt
      · exact absurd ⟨w ζ.re, fun z hz' => by simpa [← h₀] using h₁ z hz'⟩ hW'
      · exact ⟨_, _, h₀, hy, hσ', h₁⟩
  · obtain ⟨s, hs, h₁⟩ := hu.exists_top h hw
    exact absurd (h₁ hl hζ ((hD _ hI).mono fun n hn => ⟨hn, hp n hI⟩))
      (h.not_tendsto_relDist c (.of_forall fun n => hp n hI) (.inr hζ) hs (hW _ hI).2 (hW _ hI).1)

/-- **Symmetries between near discs are near the identity.** -/
theorem IsSetting.exists_tendsto_one (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {k : ℕ} {b : Fin k → ℝ}
    {e : Fin k → ι} (hw : IsEndDisc T L R V b c e w) {D : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ}
    {u : ℕ → ℂ → Phase} (hu : TendstoDisc D a u b w) {y σ s : ℕ → ℝ} (hpos : ∀ n, 0 < σ n ∧ 0 < s n)
    (hne : (∀ n, s n = 1) ∨ (∀ s : ℝ, 0 < s → (T.scale s).IsSame T) ∧
      (k = 1 → ∑ i, V.action (e i) < V.action c))
    (hlim : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => scaleFibre (s n) (u n (y n + σ n * z))) atTop (𝓝 (w z)))
    (hD : ∀ z : ℂ, 0 < z.im → ∀ᶠ n in atTop, (y n + σ n * z : ℂ) ∈ D n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (y (φ n), σ (φ n), s (φ n))) atTop
      (𝓝 (0, 1, 1)) := by
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hw0 : ∀ z : ℂ, 0 < z.im → (w z).2 ≠ 0 := fun z hz =>
    hw.continuousOn.2 z hz.le fun i => ne_ofReal_of_im_pos hz _
  obtain ⟨y₀, σ₀, s₀, hσ₀, hs₀, hy, hσ, hs, hws⟩ : ∃ y₀ σ₀ s₀ : ℝ, 0 < σ₀ ∧ 0 < s₀ ∧
      Tendsto y l (𝓝 y₀) ∧ Tendsto σ l (𝓝 σ₀) ∧ Tendsto s l (𝓝 s₀) ∧
        ∀ z : ℂ, 0 < z.im → w z = scaleFibre s₀ (w (y₀ + σ₀ * z)) := by
    obtain ⟨y₀, σ₀, s₀, hσ₀, hs₀, hy, hσ, hs, hws⟩ | h1 | h1 := h.exists_seen_level hl hw hu
      (fun n => hpos n) (W := w) (fun z hz => ⟨hw0 z hz, (hlim z hz).mono_left hl⟩)
      fun z hz => hl (hD z hz)
    · exact ⟨y₀, σ₀, s₀, hσ₀, hs₀, hy, hσ, hs, hws⟩
    · obtain hs | ⟨hs, hlt⟩ := hne
      · obtain ⟨y₀, σ₀, hσ₀, hy, hσ, hws⟩ := h.exists_tendsto_place hl hw hu (fun n => (hpos n).1)
          (W := w) (fun z hz => ⟨hw0 z hz, by
            simpa [scaleFibre, hs] using (hlim z hz).mono_left hl⟩) (hw.eq_one h).2
          fun z hz => hl (hD z hz)
        exact ⟨y₀, σ₀, 1, hσ₀, one_pos, hy, hσ, tendsto_const_nhds.congr fun n => (hs n).symm,
          fun z hz => by rw [← hws z hz]; simp [scaleFibre]⟩
      · exact absurd (hw.action_le h hT hs h1) (hlt ((hw.eq_one h).1 h1)).not_ge
    · exact absurd h1 (hw.eq_one h).2
  have h1 : (∀ n, s n = 1) → s₀⁻¹ = 1 := fun h1 => by
    rw [tendsto_nhds_unique hs (tendsto_const_nhds.congr fun n => (h1 n).symm), inv_one]
  obtain ⟨rfl, rfl, h2⟩ := hw.eq_one_of_comp h hT hσ₀ (inv_pos.2 hs₀) (hne.imp_left h1)
    fun z hz => by rw [hws z hz, scaleFibre_inv_scaleFibre hs₀.ne']
  rw [inv_eq_one.1 h2] at hs
  exact exists_strictMono_tendsto hl (hy.prodMk_nhds (hσ.prodMk_nhds hs))

/-- Two cylinders that are near translates of each other, one of them seen turned about, are such
translates. -/
theorem IsSetting.exists_eq_of_tendsto (h : IsSetting 𝒯 L R V) (i j : ι) {s S : ℝ} (hs : 0 < s)
    (hS : 0 < S) (H : Tendsto (fun z : ℂ => relDist (scaleFibre s (V.map i z))
      (scaleFibre S (V.map j (-z⁻¹)))) (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im}) (𝓝 0)) :
    ∃ q : ℝ, 0 < q ∧ ∀ z ∈ upperHalf, z ≠ 0 → V.map i z = scaleFibre q (V.map j (-z⁻¹)) := by
  obtain ⟨κ, hκ⟩ := h.map_mul i
  obtain ⟨κ', hκ'⟩ := h.map_mul j
  have hneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (-z⁻¹).im := fun z hz => by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonneg hz (Complex.normSq_nonneg z)
  have h0 : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z hz h0 => by simp [h0] at hz
  have key : ∀ z : ℂ, 0 < z.im → Tendsto (fun t : ℝ => S * t⁻¹ ^ κ' / (s * t ^ κ)) atTop
      (𝓝 (‖(V.map i z).2‖ / ‖(V.map j (-z⁻¹)).2‖)) ∧ V.map i z =
        scaleFibre (‖(V.map i z).2‖ / ‖(V.map j (-z⁻¹)).2‖) (V.map j (-z⁻¹)) := fun z hz => by
    refine exists_tendsto_factor (x := fun _ => V.map i z) (v := fun _ => V.map j (-z⁻¹)) ?_
      tendsto_const_nhds (h.map_snd_ne_zero i hz.le (h0 z hz)) tendsto_const_nhds
      (h.map_snd_ne_zero j (hneg z hz.le) (neg_ne_zero.2 (inv_ne_zero (h0 z hz)))) ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      positivity
    · have h1 : Tendsto (fun t : ℝ => t * z) atTop (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im}) := by
        refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
        · refine (tendsto_id.atTop_mul_const (norm_pos_iff.2 (h0 z hz))).congr' ?_
          filter_upwards [eventually_ge_atTop 0] with t ht
          rw [norm_mul, Complex.norm_of_nonneg ht, id]
        · filter_upwards [eventually_gt_atTop 0] with t ht
          simpa using mul_pos ht hz
      refine (H.comp h1).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have h2 : -(t * z : ℂ)⁻¹ = (t⁻¹ : ℝ) * (-z⁻¹) := by
        rw [mul_inv, Complex.ofReal_inv]
        ring
      have h3 : 0 < s * t ^ κ := by positivity
      rw [Function.comp_apply, h2, hκ t ht z hz.le (h0 z hz), hκ' t⁻¹ (inv_pos.2 ht) _
        (hneg z hz.le) (neg_ne_zero.2 (inv_ne_zero (h0 z hz))), scaleFibre_scaleFibre,
        scaleFibre_scaleFibre, ← relDist_scaleFibre h3 (V.map i z), scaleFibre_scaleFibre,
        mul_div_cancel₀ _ h3.ne']
  have hI : 0 < Complex.I.im := by simp
  refine ⟨_, div_pos (norm_pos_iff.2 (h.map_snd_ne_zero i hI.le (h0 _ hI)))
    (norm_pos_iff.2 (h.map_snd_ne_zero j (hneg _ hI.le) (neg_ne_zero.2 (inv_ne_zero (h0 _ hI))))),
    ?_⟩
  have h1 : EqOn (V.map i) (fun z => scaleFibre (‖(V.map i Complex.I).2‖ /
      ‖(V.map j (-Complex.I⁻¹)).2‖) (V.map j (-z⁻¹))) {z | 0 < z.im} := fun z hz => by
    rw [tendsto_nhds_unique (key _ hI).1 (key z hz).1]
    exact (key z hz).2
  have h2 : ContinuousOn (fun z : ℂ => V.map j (-z⁻¹)) ({0}ᶜ ∩ upperHalf) :=
    (h.continuousOn_map j).comp (continuousOn_inv₀.neg.mono inter_subset_left) fun z hz =>
      ⟨neg_ne_zero.2 (inv_ne_zero hz.1), hneg z hz.2⟩
  have h3 := h1.of_subset_closure (t := {0}ᶜ ∩ upperHalf) (h.continuousOn_map i)
    ((fibreScaling _).continuous.comp_continuousOn h2)
    (fun z hz => ⟨h0 z hz, le_of_lt (α := ℝ) hz⟩) ?_
  · exact fun z hz hz0 => h3 ⟨hz0, hz⟩
  · rw [Complex.closure_setOfPred_lt_im]
    exact inter_subset_right

/-- **Symmetries between discs with the same ends fix infinity**, if the cylinder there is not one
of those at the finite punctures turned about. -/
theorem IsSetting.apply_eq_zero_of_move (h : IsSetting 𝒯 L R V) {b b' : κ → ℝ} {e : κ → ι}
    {w' : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) (hw' : IsEndDisc T L R V b' c e w')
    (hturn : ∀ i, ∀ s : ℝ, 0 < s → ∃ z ∈ upperHalf, z ≠ 0 ∧
      V.map c z ≠ scaleFibre s (V.map (e i) (-z⁻¹))) {s : ℝ} (hs : 0 < s) {g : SL(2, ℝ)}
    (hg : ∀ z : ℍ, w' z = scaleFibre s (w ↑(g • z))) : g 1 0 = 0 := by
  by_contra hg0
  -- the transformation near infinity
  obtain ⟨x, d, f, hd, hgz⟩ : ∃ x d f : ℝ, d ≠ 0 ∧ ∀ z : ℂ, 0 < z.im →
      0 < (-(d * (d * z + f))⁻¹ : ℂ).im ∧ w' z = scaleFibre s (w (x + -(d * (d * z + f))⁻¹)) := by
    refine ⟨g 0 0 / g 1 0, g 1 0, g 1 1, hg0, fun z hz => ?_⟩
    have h1 : ((g • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) =
        (g 0 0 / g 1 0 : ℝ) + -(g 1 0 * (g 1 0 * z + g 1 1))⁻¹ := by
      have h2 : (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) = 1 := by
        have := g.det_coe
        rw [Matrix.det_fin_two] at this
        exact_mod_cast this
      have h3 : (g 1 0 * z + g 1 1 : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        simp [hg0, hz.ne'] at this
      have h4 : (g 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg0
      rw [coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_div]
      change (g 0 0 * z + g 0 1 : ℂ) / (g 1 0 * z + g 1 1) = _
      generalize hA : (g 1 0 * z + g 1 1 : ℂ) = A at *
      field_simp
      linear_combination (g 0 0 : ℂ) * hA - h2
    refine ⟨?_, h1 ▸ hg ⟨z, hz⟩⟩
    have := (g • (⟨z, hz⟩ : ℍ)).im_pos
    rw [← coe_im, h1, Complex.add_im, Complex.ofReal_im, zero_add] at this
    exact this
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  let p : ℂ → ℂ := fun z => -(d * (d * z + f))⁻¹
  change ∀ z : ℂ, 0 < z.im → 0 < (p z).im ∧ w' z = scaleFibre s (w (x + p z)) at hgz
  have hp : Tendsto p (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im}) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => (d * (d * z + f) : ℂ)) (cobounded ℂ) (cobounded ℂ) :=
      (tendsto_mul_left_cobounded hd').comp
        ((tendsto_add_const_cobounded _).comp (tendsto_mul_left_cobounded hd'))
    exact neg_zero (G := ℂ) ▸ ((tendsto_inv₀_cobounded.comp h1).neg.mono_left inf_le_left)
  have him : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}, 0 < z.im :=
    mem_inf_of_right (mem_principal_self _)
  have hx : ∀ z : ℂ, 0 < z.im → 0 < (x + p z).im := fun z hz => by
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact (hgz z hz).1
  have hxp : Tendsto (fun z => x + p z) (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im}) (𝓝 x) := by
    simpa using hp.const_add (x : ℂ)
  obtain ⟨s₂, hs₂, H₂⟩ := hw'.exists_top
  replace H₂ := H₂.mono_left (inf_le_inf_left (cobounded ℂ) (principal_mono.2
    (show {z : ℂ | 0 < z.im} ⊆ upperHalf from fun z hz => le_of_lt (α := ℝ) hz)))
  by_cases hb : ∃ i, x = b i
  · obtain ⟨i, rfl⟩ := hb
    obtain ⟨s₁, hs₁, H₁⟩ := hw.exists_end i
    obtain ⟨κ', hκ'⟩ := h.map_mul (e i)
    have ha : 0 < (d ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_ne_zero hd)
    have h0 : ∀ z : ℂ, 0 < z.im → -z⁻¹ ∈ upperHalf ∧ -z⁻¹ ≠ 0 := fun z hz => by
      refine ⟨?_, neg_ne_zero.2 (inv_ne_zero fun h0 => by simp [h0] at hz)⟩
      rw [upperHalf, mem_ofPred_eq, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_nonneg hz.le (Complex.normSq_nonneg z)
    have h1 := H₁.comp (tendsto_nhdsWithin_iff.2 ⟨hxp, him.mono fun z hz =>
      ⟨(hx z hz).le, ne_ofReal_of_im_pos (hx z hz) _⟩⟩)
    have h2 : Tendsto (fun z => p z / (((d ^ 2)⁻¹ : ℝ) * -z⁻¹)) (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im})
        (𝓝 1) := by
      have h2 : Tendsto (fun z : ℂ => (1 + f / d * z⁻¹ : ℂ)⁻¹) (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im})
          (𝓝 1) := by
        have := ((tendsto_inv₀_cobounded (α := ℂ)).const_mul (f / d : ℂ)).const_add 1
        rw [mul_zero, add_zero] at this
        simpa using (this.inv₀ one_ne_zero).mono_left inf_le_left
      refine h2.congr' (him.mono fun z hz => ?_)
      have h3 : z ≠ 0 := fun h0 => by simp [h0] at hz
      have h4 : (d * z + f : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        simp [hd, hz.ne'] at this
      have h5 : (1 + f / d * z⁻¹ : ℂ) = (d * z + f) / (d * z) := by
        field_simp
      rw [h5]
      simp only [p]
      push_cast
      field_simp
    have h3 := h.tendsto_relDist_of_div (f := p) (g := fun z => ((d ^ 2)⁻¹ : ℝ) * -z⁻¹) hs₁
      (h1.congr fun z => by rw [Function.comp_apply, add_sub_cancel_left])
      (him.mono fun z hz => ⟨(hgz z hz).1.le, fun h0 => by
        have := (hgz z hz).1
        rw [h0] at this
        exact lt_irrefl _ this⟩)
      (him.mono fun z hz => ⟨(mul_nonneg ha.le (h0 z hz).1).trans_eq
        (Complex.im_ofReal_mul _ _).symm, mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
          (h0 z hz).2⟩) h2
    have h4 : Tendsto (fun z => relDist (w' z) (scaleFibre (s * (s₁ * (d ^ 2)⁻¹ ^ κ'))
        (V.map (e i) (-z⁻¹)))) (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im}) (𝓝 0) := by
      refine h3.congr' (him.mono fun z hz => ?_)
      dsimp only
      rw [(hgz z hz).2, hκ' _ ha _ (h0 z hz).1 (h0 z hz).2, scaleFibre_scaleFibre,
        ← scaleFibre_scaleFibre s, relDist_scaleFibre hs]
    have h5 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}, (scaleFibre s₂ (V.map c z)).2 ≠ 0 :=
      him.mono fun z hz => smul_ne_zero hs₂.ne' (h.map_snd_ne_zero c hz.le
        fun h0 => by simp [h0] at hz)
    obtain ⟨q, hq, hV⟩ := h.exists_eq_of_tendsto c (e i) hs₂ (by positivity)
      (tendsto_relDist_trans (him.mono fun z hz => hw'.continuousOn.2 z hz.le
        fun i => ne_ofReal_of_im_pos hz _) (him.mono fun z hz => smul_ne_zero (by positivity)
          (h.map_snd_ne_zero _ (h0 z hz).1 (h0 z hz).2)) (tendsto_relDist_symm h5 H₂) h4)
    obtain ⟨z, hz, hz0, h6⟩ := hturn i q hq
    exact h6 (hV z hz hz0)
  · have h1 : (x : ℂ) ∈ upperHalf ∧ ∀ i, (x : ℂ) ≠ b i :=
      ⟨by simp [upperHalf], fun i hi => hb ⟨i, Complex.ofReal_injective hi⟩⟩
    have h2 : Tendsto (fun t : ℝ => (t * Complex.I : ℂ)) atTop
        (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im}) := by
      refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
      · simpa using tendsto_abs_atTop_atTop
      · filter_upwards [eventually_gt_atTop 0] with t ht
        simpa using ht
    have h3 : Tendsto (fun z => w (x + p z)) (cobounded ℂ ⊓ 𝓟 {z | 0 < z.im}) (𝓝 (w x)) :=
      (hw.continuousOn.1 _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxp, him.mono fun z hz =>
        ⟨(hx z hz).le, fun i => ne_ofReal_of_im_pos (hx z hz) _⟩⟩)
    refine h.not_tendsto_relDist_map c (.inr tendsto_id) hs₂ (x₀ := scaleFibre s (w x))
      (((fibreScaling s).continuous.tendsto _).comp (h3.comp h2))
      (smul_ne_zero hs.ne' (hw.continuousOn.2 _ h1.1 h1.2)) ((H₂.comp h2).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Function.comp_apply, (hgz _ (by simpa using ht)).2]
    rfl

end KnotContact.Compactness
