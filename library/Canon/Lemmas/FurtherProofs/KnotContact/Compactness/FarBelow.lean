/-
The factors of the covectors of lower discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StarPoints

/-!
# Lower discs are far below

When discs converge to a building, the covectors of a lower disc are multiplied by factors.  If the
covectors of the cylinder between the levels tend to zero at the puncture of the upper disc, then
these factors tend to infinity; if they tend to infinity there, the factors tend to zero.

## Main results

* `KnotContact.Compactness.TendstoStar.exists_tendsto_factor_mul`: the factors are nearly a power of
  the size of the disc.
* `KnotContact.Compactness.TendstoStar.tendsto_factor`,
  `KnotContact.Compactness.TendstoStar.tendsto_factor_zero`: their limits.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ₁ : Type*} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T' : Target}
  {T'' : κ₁ → Target} {f : κ → κ₁} {A : Set κ₁} {e : κ → ι} {e₁ : κ₁ → ι} {a : ℕ → κ → ℝ}
  {u : ℕ → ℂ → Phase} {b : κ₁ → ℝ} {w : ℂ → Phase} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase}
  {q t s r : ℕ → κ₁ → ℝ} {c : ι}

/-- Covectors of near points have nearly the same length. -/
theorem tendsto_norm_div_norm {α : Type*} {l : Filter α} {x y : α → Phase}
    (hy : ∀ᶠ n in l, (y n).2 ≠ 0) (h : Tendsto (fun n => relDist (x n) (y n)) l (𝓝 0)) :
    Tendsto (fun n => ‖(x n).2‖ / ‖(y n).2‖) l (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hy.mono fun n hn => ?_) h)
  have h0 : 0 < ‖(y n).2‖ := norm_pos_iff.2 hn
  rw [div_sub_one h0.ne', norm_div, norm_norm, div_le_iff₀ h0]
  exact (abs_norm_sub_norm_le _ _).trans (norm_snd_sub_le hn _)

/-- **Factors and sizes.**  The factors of the covectors of a lower disc are nearly a power of its
size, with the opposite of the exponent of the cylinder between the levels. -/
theorem TendstoStar.exists_tendsto_factor_mul (h : TendstoStar f A a u b w b' w' q t s r)
    (hw : IsEndDisc T' L R V b c e₁ w) {i : κ₁} (hi : i ∈ A)
    (hw' : IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    {α : ℝ} (hV : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e₁ i) (a * z) = scaleFibre (a ^ α) (V.map (e₁ i) z))
    (hI : (V.map (e₁ i) Complex.I).2 ≠ 0) :
    ∃ C > 0, Tendsto (fun n => s n i * t n i ^ α) atTop (𝓝 C) := by
  obtain ⟨hb, Z, e', hZ, he', hc⟩ := hw
  obtain ⟨hb', Z', e'', hZ', he'', hc'⟩ := hw'
  have := (hZ ▸ Z.finite_toSet : (range b).Finite).to_subtype
  have : Finite κ₁ := Finite.of_injective_finite_range hb
  have hlim {F : ℕ → Phase} {G : ℕ → Phase} (h : ∀ ε > 0, ∀ᶠ n in atTop, relDist (F n) (G n) ≤ ε) :
      Tendsto (fun n => relDist (F n) (G n)) atTop (𝓝 0) :=
    tendsto_order.2 ⟨fun y hy => .of_forall fun n => hy.trans_le (relDist_nonneg _ _),
      fun y hy => (h (y / 2) (half_pos hy)).mono fun n hn => hn.trans_lt (half_lt_self hy)⟩
  have hpos (n : ℕ) := h.pos n i hi
  obtain ⟨hr0, hrt⟩ := h.tendsto_radius i hi
  set z : ℕ → ℂ := fun n => q n i + r n i * Complex.I
  have hrI : Tendsto (fun n => (r n i * Complex.I : ℂ)) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp hr0).mul_const Complex.I
  have hD : ∀ᶠ n in atTop,
      z n ∈ {z : ℂ | z ∈ upperHalf ∧ ∀ j, z ≠ q n j ∧ r n j ≤ ‖z - q n j‖} := by
    have : ∀ᶠ n in atTop, ∀ j, r n j ≤ ‖z n - q n j‖ := eventually_all.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact .of_forall fun n => by simp [z, le_abs_self]
      · have h1 : Tendsto (fun n => ‖z n - q n j‖) atTop (𝓝 ‖(b i + 0 - b j : ℂ)‖) := by
          have h2 (j : κ₁) := (Complex.continuous_ofReal.tendsto _).comp (h.top.tendsto_point j)
          exact (((h2 i).add hrI).sub (h2 j)).norm
        refine ((h.tendsto_radius_zero j).eventually_lt h1 ?_).mono fun n hn => hn.le
        simpa [sub_eq_zero] using fun h => hj (hb h).symm
    filter_upwards [this] with n hn
    refine ⟨by simpa [z, upperHalf] using (hpos n).2.2.le, fun j => ⟨fun h0 => ?_, hn j⟩⟩
    simpa [z, (hpos n).2.2.ne'] using congrArg Complex.im h0
  -- the covectors of `u n` at `z n`, seen from the upper and from the lower disc
  have h1 : Tendsto (fun n => relDist (u n (z n)) (w (b i + r n i * Complex.I))) atTop (𝓝 0) := by
    obtain ⟨t₀, ht₀, hnear⟩ := h.top.near_point
    refine hlim fun ε hε => ?_
    filter_upwards [hnear ε hε, hD, hr0.eventually_le_const ht₀] with n hn hz hr
    have := hn i (z n) hz (by simpa [z, abs_of_pos (hpos n).2.2] using hr)
    rwa [add_sub_cancel_left, add_comm] at this
  have hbZ : b i ∈ Z := by simp [← Finset.mem_coe, ← hZ]
  obtain ⟨s₀, hs₀, h2⟩ := hc.ends (b i) hbZ
  rw [he'] at h2
  have h2 := h2.comp (f := fun n => (b i + r n i * Complex.I : ℂ)) (x := atTop) <| by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hrI.const_add (b i : ℂ), .of_forall fun n => ?_⟩
    exact ⟨by simpa [upperHalf] using (hpos n).2.2.le, by simp [(hpos n).2.2.ne']⟩
  have h3 : Tendsto (fun n => relDist (scaleFibre (s n i) (u n (z n)))
      (w' i ((r n i / t n i : ℝ) * Complex.I))) atTop (𝓝 0) := by
    refine hlim fun ε hε => ?_
    filter_upwards [(h.lower i hi).near 1 one_pos ε hε, hrt.eventually_ge_atTop 1] with n hn h1
    obtain ⟨ht, -, hr⟩ := hpos n
    have e1 : (q n i + t n i * ((r n i / t n i : ℝ) * Complex.I) : ℂ) = z n := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ ht.ne']
    rw [← e1]
    refine hn _ ⟨by simpa [upperHalf] using (div_pos hr ht).le, ?_, fun j _ hj => ?_⟩ fun j => ?_
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (div_pos hr ht).le,
        mul_div_cancel₀ _ ht.ne']
    · rw [e1] at hj
      simpa [z, hr.ne'] using congrArg Complex.im hj
    · refine (h1.trans (le_abs_self _)).trans (le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _))
      simp
  obtain ⟨s₁, hs₁, h4⟩ := hc'.top
  have h4 := h4.comp (f := fun n => ((r n i / t n i : ℝ) * Complex.I : ℂ)) (x := atTop) <| by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
    · refine hrt.congr fun n => ?_
      rw [norm_mul, Complex.norm_I, mul_one,
        Complex.norm_of_nonneg (div_pos (hpos n).2.2 (hpos n).1).le]
    · exact .of_forall fun n => by simpa [upperHalf] using (div_pos (hpos n).2.2 (hpos n).1).le
  -- the lengths of the covectors
  have hIu : Complex.I ∈ upperHalf := by simp [upperHalf]
  have hVn (y : ℝ) (hy : 0 < y) (σ : ℝ) (hσ : 0 < σ) :
      ‖(scaleFibre σ (V.map (e₁ i) (y * Complex.I))).2‖ =
        σ * (y ^ α * ‖(V.map (e₁ i) Complex.I).2‖) := by
    rw [hV y hy _ hIu Complex.I_ne_zero]
    simp [scaleFibre, norm_smul, abs_of_pos hσ, abs_of_pos (Real.rpow_pos_of_pos hy α)]
  have hv : 0 < ‖(V.map (e₁ i) Complex.I).2‖ := norm_pos_iff.2 hI
  have hV0 (y : ℝ) (hy : 0 < y) (σ : ℝ) (hσ : 0 < σ) :
      (scaleFibre σ (V.map (e₁ i) (y * Complex.I))).2 ≠ 0 := by
    rw [← norm_pos_iff, hVn y hy σ hσ]
    positivity
  have hw0 (n : ℕ) : (w (b i + r n i * Complex.I)).2 ≠ 0 := by
    refine hc.mapsTo ⟨fun a _ h0 => ?_, by simpa [upperHalf] using (hpos n).2.2.le⟩
    simpa [(hpos n).2.2.ne'] using congrArg Complex.im h0
  have hw0' (n : ℕ) : (w' i ((r n i / t n i : ℝ) * Complex.I)).2 ≠ 0 := by
    have := div_pos (hpos n).2.2 (hpos n).1
    refine hc'.mapsTo ⟨fun a _ h0 => ?_, by simpa [upperHalf] using this.le⟩
    simpa [(hpos n).2.2.ne', (hpos n).1.ne'] using congrArg Complex.im h0
  have n1 := tendsto_norm_div_norm (.of_forall hw0) h1
  have n2 := tendsto_norm_div_norm (.of_forall fun n => by
    simpa using hV0 _ (hpos n).2.2 s₀ hs₀) h2
  have n3 := tendsto_norm_div_norm (.of_forall hw0') h3
  have n4 := tendsto_norm_div_norm (.of_forall fun n =>
    hV0 _ (div_pos (hpos n).2.2 (hpos n).1) s₁ hs₁) h4
  have n5 := (n3.mul n4).div (n1.mul n2) (by norm_num)
  refine ⟨s₁ / s₀, div_pos hs₁ hs₀, ?_⟩
  rw [← mul_one (s₁ / s₀), ← show (1 * 1 / (1 * 1) : ℝ) = 1 by norm_num]
  refine (n5.const_mul (s₁ / s₀)).congr' ?_
  filter_upwards [n1.eventually_ne one_ne_zero] with n hn
  obtain ⟨ht, hs, hr⟩ := hpos n
  have e1 := hVn _ hr s₀ hs₀
  have e2 := hVn _ (div_pos hr ht) s₁ hs₁
  have e3 : ‖(scaleFibre (s n i) (u n (z n))).2‖ = s n i * ‖(u n (z n)).2‖ := by
    simp [scaleFibre, norm_smul, abs_of_pos hs]
  have e4 := (div_ne_zero_iff.1 hn).1
  have e5 := norm_ne_zero_iff.2 (hw0 n)
  have e6 := norm_ne_zero_iff.2 (hw0' n)
  have e7 := Real.rpow_pos_of_pos hr α
  have e8 := Real.rpow_pos_of_pos ht α
  simp only [Pi.div_apply, add_sub_cancel_left, e1, e2, e3, Real.div_rpow hr.le ht.le]
  generalize ‖(w (b i + r n i * Complex.I)).2‖ = W at e5 ⊢
  generalize ‖(w' i ((r n i / t n i : ℝ) * Complex.I)).2‖ = W' at e6 ⊢
  field_simp

/-- **Lower discs are far below.**  If the covectors of the cylinder between the upper disc and a
lower one tend to zero at the puncture, the factors of the covectors tend to infinity. -/
theorem TendstoStar.tendsto_factor (h : TendstoStar f A a u b w b' w' q t s r)
    (hw : IsEndDisc T' L R V b c e₁ w) {i : κ₁} (hi : i ∈ A)
    (hw' : IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    {α : ℝ} (hα : 0 < α) (hV : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e₁ i) (a * z) = scaleFibre (a ^ α) (V.map (e₁ i) z))
    (hI : (V.map (e₁ i) Complex.I).2 ≠ 0) :
    Tendsto (fun n => s n i) atTop atTop := by
  obtain ⟨C, hC, h1⟩ := h.exists_tendsto_factor_mul hw hi hw' hV hI
  have h2 := (h.tendsto_size hi).rpow_const (.inr hα.le)
  rw [Real.zero_rpow hα.ne'] at h2
  have h3 : Tendsto (fun n => (t n i ^ α)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun n => Real.rpow_pos_of_pos (h.pos n i hi).1 α⟩)
  exact (h1.pos_mul_atTop hC h3).congr fun n =>
    mul_inv_cancel_right₀ (Real.rpow_pos_of_pos (h.pos n i hi).1 α).ne' _

/-- **Discs on top.**  If the covectors of the cylinder tend to infinity at the puncture, the
factors of the covectors tend to zero. -/
theorem TendstoStar.tendsto_factor_zero (h : TendstoStar f A a u b w b' w' q t s r)
    (hw : IsEndDisc T' L R V b c e₁ w) {i : κ₁} (hi : i ∈ A)
    (hw' : IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    {α : ℝ} (hα : α < 0) (hV : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e₁ i) (a * z) = scaleFibre (a ^ α) (V.map (e₁ i) z))
    (hI : (V.map (e₁ i) Complex.I).2 ≠ 0) :
    Tendsto (fun n => s n i) atTop (𝓝 0) := by
  obtain ⟨C, -, h1⟩ := h.exists_tendsto_factor_mul hw hi hw' hV hI
  have h2 := h1.mul ((h.tendsto_size hi).rpow_const (p := -α) (.inr (neg_pos.2 hα).le))
  rw [Real.zero_rpow (neg_pos.2 hα).ne', mul_zero] at h2
  refine h2.congr fun n => ?_
  rw [mul_assoc, ← Real.rpow_add (h.pos n i hi).1, add_neg_cancel, Real.rpow_zero, mul_one]

end KnotContact.Compactness
