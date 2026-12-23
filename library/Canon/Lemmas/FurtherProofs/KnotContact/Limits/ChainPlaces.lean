/-
What is seen of discs that converge to a chain of discs, from places of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainDiscs

/-!
# What a place sees of a chain

Discs that converge to a chain may be seen from places of the half plane.  A place that stays near
that of a disc of the chain sees this disc.  All other places see a cylinder or one point: in the
necks between the discs the curves are near translates of one cylinder.

## Main definition

* `KnotContact.Compactness.ChainLimit.levelPlace`: the places of the discs of a chain.

## Main results

* `KnotContact.Compactness.ChainLimit.seen_ultrafilter`: what a place sees.
* `KnotContact.Compactness.ChainLimit.tendsto_move`: the discs of the chain, seen from their places.
* `KnotContact.Compactness.ChainLimit.eq_one_of_tendsto_cocompact`: other places see cylinders.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness.ChainLimit

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k m : ℕ}
  {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}
  (s : ChainLimit 𝒯 L R V m T a u c e)

/-- Where points far above a disc of a chain lie. -/
private theorem tendsto_radius_norm (i : Fin m) {l : Filter ℕ} (hl : l ≤ atTop) {z : ℕ → ℂ}
    (hz : Tendsto (fun n => ‖z n‖ / s.unit n i.succ) l atTop) (i' : Fin m)
    (hi : i'.castSucc = i.succ) :
    ∀ᶠ n in l, s.radius n i' ≤ ‖(s.place n i.succ + z n - s.place n i'.succ : ℂ)‖ := by
  have h1 := ((s.tendsto_place i' i'.castSucc_lt_succ).1.abs.mono_left hl)
  have h2 := (s.tendstoChain.tendsto_radius i').1.mono_left hl
  rw [hi] at h1 h2
  filter_upwards [h1.eventually_le_const (lt_add_one _), h2.eventually_le_const one_pos,
    hz.eventually_ge_atTop (|s.joint i'| + 2)] with n h3 h4 h5
  have h6 := (s.tendstoChain.pos.1 n i.succ).1
  rw [abs_div, abs_of_pos h6, div_le_iff₀ h6] at h3
  rw [div_le_iff₀ h6] at h4
  rw [le_div_iff₀ h6] at h5
  have h7 : ‖(s.place n i'.succ - s.place n i.succ : ℂ)‖ =
      |s.place n i'.succ - s.place n i.succ| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h8 := norm_sub_norm_le (z n) (s.place n i'.succ - s.place n i.succ : ℂ)
  have h9 : (s.place n i.succ + z n - s.place n i'.succ : ℂ) =
      z n - (s.place n i'.succ - s.place n i.succ) := by ring
  rw [h9]
  linarith

/-- **In the neck between two discs of a chain** the curves are near translates of one cylinder. -/
theorem exists_neck (h : IsSetting 𝒯 L R V) (i : Fin m) : ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧
    ∀ {l : Filter ℕ} {z : ℕ → ℂ}, l ≤ atTop → (∀ n, 0 < (z n).im) →
      Tendsto (fun n => ‖z n‖ / s.unit n i.castSucc) l (𝓝 0) →
        Tendsto (fun n => ‖z n‖ / s.unit n i.succ) l atTop →
          Tendsto (fun n => relDist (u (s.index n) (s.place n i.succ + z n))
            (scaleFibre (τ n) (V.map (s.chord i) (z n)))) l (𝓝 0) := by
  have hpos n l := s.tendstoChain.pos.1 n l
  obtain ⟨s₀, hs₀, h₁⟩ := (s.tendstoChain.tendsto i.castSucc).exists_end h
    (s.isEndDisc i.castSucc) (.inr ⟨i, rfl⟩)
  obtain ⟨s₁, hs₁, h₂⟩ := (s.tendstoChain.tendsto i.succ).exists_top h (s.isEndDisc i.succ)
  obtain ⟨κ, hκ⟩ := h.map_mul (s.chord i)
  have hV {z : ℂ} (hz : 0 < z.im) : (V.map (s.chord i) z).2 ≠ 0 :=
    h.map_snd_ne_zero _ hz.le (by simpa using ne_ofReal_of_im_pos hz 0)
  set τ : ℝ → ℕ → Fin (m + 1) → ℝ := fun r n l =>
    (s.factor n l)⁻¹ * (r * (s.unit n l)⁻¹ ^ κ) with hτ
  have hτ₀ {r : ℝ} (hr : 0 < r) n l : 0 < τ r n l := mul_pos (inv_pos.2 (hpos n l).2)
    (mul_pos hr (Real.rpow_pos_of_pos (inv_pos.2 (hpos n l).1) _))
  -- the cylinder in the coordinates of a disc
  have hcoord (r : ℝ) (n) (l : Fin (m + 1)) {z : ℂ} (hz : 0 < z.im) (x : Phase) :
      relDist (scaleFibre (s.factor n l) x) (scaleFibre r (V.map (s.chord i) (z / s.unit n l))) =
        relDist x (scaleFibre (τ r n l) (V.map (s.chord i) z)) := by
    have h3 : z / s.unit n l = ((s.unit n l)⁻¹ : ℝ) * z := by
      push_cast
      ring
    rw [h3, hκ _ (inv_pos.2 (hpos n l).1) _ hz.le (by simpa using ne_ofReal_of_im_pos hz 0),
      scaleFibre_scaleFibre, ← relDist_scaleFibre (inv_pos.2 (hpos n l).2), scaleFibre_scaleFibre,
      scaleFibre_scaleFibre, inv_mul_cancel₀ (hpos n l).2.ne']
    simp [scaleFibre, hτ]
  -- outside the half circle between the discs
  have key₁ {l : Filter ℕ} {z : ℕ → ℂ} (hl : l ≤ atTop) (hz : ∀ n, 0 < (z n).im)
      (hz₀ : Tendsto (fun n => ‖z n‖ / s.unit n i.castSucc) l (𝓝 0))
      (hr : ∀ᶠ n in l, s.radius n i ≤ ‖z n‖) :
      Tendsto (fun n => relDist (u (s.index n) (s.place n i.succ + z n))
        (scaleFibre (τ s₀ n i.castSucc) (V.map (s.chord i) (z n)))) l (𝓝 0) := by
    set w : ℕ → ℂ := fun n => ((s.place n i.succ - s.place n i.castSucc) /
      s.unit n i.castSucc : ℝ) + z n / s.unit n i.castSucc with hw
    have hw' n : (s.place n i.castSucc + s.unit n i.castSucc * w n : ℂ) =
        s.place n i.succ + z n := by
      have h3 := Complex.ofReal_ne_zero.2 (hpos n i.castSucc).1.ne'
      simp only [hw]
      push_cast
      field_simp
      ring
    have him n : 0 < (w n).im := by
      simpa [hw, Complex.div_ofReal_im] using div_pos (hz n) (hpos n i.castSucc).1
    have hlim : Tendsto w l (𝓝 (s.joint i : ℂ)) := by
      have h3 : Tendsto (fun n => z n / s.unit n i.castSucc) l (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 (hz₀.congr fun n => ?_)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos n i.castSucc).1.le]
      simpa [hw] using (((s.tendsto_place i i.castSucc_lt_succ).1.mono_left hl).ofReal).add h3
    refine (h₁ hl hlim ?_).congr fun n => ?_
    · have h3 : ∀ᶠ n in l, ∀ i' : Fin m, i'.succ = i.castSucc →
          s.unit n i.castSucc * ‖w n‖ ≤ s.radius n i' := eventually_all.2 fun i' =>
        eventually_imp_distrib_left.2 fun hi => by
          have h4 := (s.tendstoChain.tendsto_radius i').2.mono_left hl
          rw [hi] at h4
          filter_upwards [h4.eventually_ge_atTop (‖(s.joint i : ℂ)‖ + 1),
            hlim.norm.eventually_le_const (lt_add_one _)] with n h5 h6
          rw [le_div_iff₀' (hpos n i.castSucc).1] at h5
          exact (mul_le_mul_of_nonneg_left h6 (hpos n i.castSucc).1.le).trans h5
      filter_upwards [h3, hr] with n h3 h4
      refine ⟨⟨(him n).le, fun j => ?_, h3, fun i' hi => ?_⟩, him n⟩
      · rw [hw']
        exact ne_ofReal_of_im_pos (by simpa using hz n) _
      · obtain rfl := Fin.castSucc_injective _ hi
        rwa [hw', add_sub_cancel_left]
    · rw [hw', ← hcoord s₀ n i.castSucc (hz n)]
      simp [hw]
  -- inside
  have key₂ {l : Filter ℕ} {z : ℕ → ℂ} (hl : l ≤ atTop) (hz : ∀ n, 0 < (z n).im)
      (hz₀ : Tendsto (fun n => ‖z n‖ / s.unit n i.succ) l atTop)
      (hr : ∀ᶠ n in l, ‖z n‖ ≤ s.radius n i) :
      Tendsto (fun n => relDist (u (s.index n) (s.place n i.succ + z n))
        (scaleFibre (τ s₁ n i.succ) (V.map (s.chord i) (z n)))) l (𝓝 0) := by
    have hw' n : (s.place n i.succ + s.unit n i.succ * (z n / s.unit n i.succ) : ℂ) =
        s.place n i.succ + z n := by
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hpos n i.succ).1.ne')]
    have hnorm n : ‖(z n / s.unit n i.succ : ℂ)‖ = ‖z n‖ / s.unit n i.succ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos n i.succ).1.le]
    have him n : 0 < (z n / s.unit n i.succ : ℂ).im := by
      simpa [Complex.div_ofReal_im] using div_pos (hz n) (hpos n i.succ).1
    refine (h₂ (z := fun n => z n / s.unit n i.succ) hl
      (tendsto_norm_atTop_iff_cobounded.1 (by simpa only [hnorm] using hz₀)) ?_).congr fun n => ?_
    · filter_upwards [hr, eventually_all.2 fun i' : Fin m => eventually_imp_distrib_left.2
        fun hi => s.tendsto_radius_norm i hl hz₀ i' hi] with n h3 h4
      refine ⟨⟨(him n).le, fun j => ?_, fun i' hi => ?_, fun i' hi => ?_⟩, him n⟩
      · rw [hw']
        exact ne_ofReal_of_im_pos (by simpa using hz n) _
      · obtain rfl := Fin.succ_injective _ hi
        rwa [hnorm, mul_div_cancel₀ _ (hpos n i'.succ).1.ne']
      · rw [hw']
        exact h4 i' hi
    · rw [hw', ← hcoord s₁ n i.succ (hz n)]
      simp
  -- the two factors
  have key₃ : Tendsto (fun n => |τ s₁ n i.succ / τ s₀ n i.castSucc - 1|) atTop (𝓝 0) := by
    have hI (n : ℕ) : 0 < (s.radius n i * Complex.I : ℂ).im := by
      simpa using s.tendstoChain.pos.2 n i
    have hn (n : ℕ) : ‖(s.radius n i * Complex.I : ℂ)‖ = s.radius n i := by
      simp [abs_of_pos (s.tendstoChain.pos.2 n i)]
    have h₃ := key₁ le_rfl hI (by simpa only [hn] using (s.tendstoChain.tendsto_radius i).1)
      (.of_forall fun n => (hn n).ge)
    have h₄ := key₂ le_rfl hI (by simpa only [hn] using (s.tendstoChain.tendsto_radius i).2)
      (.of_forall fun n => (hn n).le)
    have h₅ : ∀ᶠ n in atTop, (scaleFibre (τ s₀ n i.castSucc)
        (V.map (s.chord i) (s.radius n i * Complex.I))).2 ≠ 0 :=
      .of_forall fun n => smul_ne_zero (hτ₀ hs₀ n _).ne' (hV (hI n))
    exact (tendsto_relDist_trans (eventually_ne_zero_of_relDist h₅ h₃) h₅ (tendsto_relDist_symm
      (.of_forall fun n => smul_ne_zero (hτ₀ hs₁ n _).ne' (hV (hI n))) h₄) h₃).congr fun n =>
        relDist_scaleFibre_self (hV (hI n)) _ (hτ₀ hs₀ n _)
  refine ⟨fun n => τ s₀ n i.castSucc, fun n => hτ₀ hs₀ n _, fun {l z} hl hz hz₀ hz₁ =>
    (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_⟩
  obtain h₃ | h₃ := Ultrafilter.eventually_or.1
    (Eventually.of_forall (f := (g : Filter ℕ)) fun n => le_total (s.radius n i) ‖z n‖)
  · exact key₁ (hg.trans hl) hz (hz₀.mono_left hg) h₃
  · exact tendsto_relDist_trans
      (.of_forall fun n => smul_ne_zero (hτ₀ hs₁ n i.succ).ne' (hV (hz n)))
      (.of_forall fun n => smul_ne_zero (hτ₀ hs₀ n i.castSucc).ne' (hV (hz n)))
      (key₂ (hg.trans hl) hz (hz₁.mono_left hg) h₃) ((key₃.mono_left (hg.trans hl)).congr fun n =>
        (relDist_scaleFibre_self (hV (hz n)) _ (hτ₀ hs₀ n _)).symm)

/-- **What a place sees of a chain**: one of its discs, if the place converges there, and a cylinder
or one point otherwise. -/
theorem seen_ultrafilter (h : IsSetting 𝒯 L R V) {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    {y σ ρ : ℕ → ℝ} (hpos : ∀ n, 0 < σ n ∧ 0 < ρ n) {W : ℂ → Phase}
    (hW : ∀ z : ℂ, 0 < z.im → (W z).2 ≠ 0 ∧
      Tendsto (fun n => scaleFibre (ρ n) (u (s.index n) (y n + σ n * z))) l (𝓝 (W z))) :
    (∃ j, ∃ y₀ σ₀ : ℝ, 0 < σ₀ ∧ Tendsto (fun n => (y n - s.place n j) / s.unit n j) l (𝓝 y₀) ∧
      Tendsto (fun n => σ n / s.unit n j) l (𝓝 σ₀)) ∨
    (∃ i, ∃ x₀ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (V.map i (z - x₀))) ∨
      ∃ y₀, ∀ z : ℂ, 0 < z.im → W z = y₀ := by
  have hp (n : ℕ) {z : ℂ} (hz : 0 < z.im) : 0 < (y n + σ n * z : ℂ).im := by
    simpa using mul_pos (hpos n).1 hz
  -- one disc of the chain
  have key (j : Fin (m + 1)) (h₁ : ∀ i : Fin m, i.succ = j → ∀ z : ℂ, 0 < z.im →
        ∀ᶠ n in l, ‖(y n + σ n * z - s.place n j : ℂ)‖ ≤ s.radius n i)
      (h₂ : ∀ i : Fin m, i.castSucc = j → ∀ z : ℂ, 0 < z.im →
        ∀ᶠ n in l, s.radius n i ≤ ‖(y n + σ n * z - s.place n i.succ : ℂ)‖) := by
    have hpos' n := s.tendstoChain.pos.1 n j
    have h₃ (n : ℕ) (z : ℂ) : (s.place n j + s.unit n j *
        (((y n - s.place n j) / s.unit n j : ℝ) + (σ n / s.unit n j : ℝ) * z) : ℂ) =
          y n + σ n * z := by
      have := Complex.ofReal_ne_zero.2 (hpos' n).1.ne'
      push_cast
      field_simp
      ring
    exact h.exists_seen_level hl (s.isEndDisc j) (s.tendstoChain.tendsto j)
      (y := fun n => (y n - s.place n j) / s.unit n j) (σ := fun n => σ n / s.unit n j)
      (ρ := fun n => ρ n / s.factor n j)
      (fun n => ⟨div_pos (hpos n).1 (hpos' n).1, div_pos (hpos n).2 (hpos' n).2⟩)
      (fun z hz => ⟨(hW z hz).1, (hW z hz).2.congr fun n => by
        rw [scaleFibre_scaleFibre, div_mul_cancel₀ _ (hpos' n).2.ne', h₃]⟩) fun z hz => by
      filter_upwards [eventually_all.2 fun i =>
          eventually_imp_distrib_left.2 fun hi => h₁ i hi z hz,
        eventually_all.2 fun i =>
          eventually_imp_distrib_left.2 fun hi => h₂ i hi z hz] with n h₁ h₂
      refine ⟨?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · simpa [upperHalf] using mul_nonneg (div_pos (hpos n).1 (hpos' n).1).le hz.le
      · rw [h₃]
        exact ne_ofReal_of_im_pos (hp n hz) _
      · have h₄ := h₁ i hi
        rwa [← h₃, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hpos' n).1.le] at h₄
      · rw [h₃]
        exact h₂ i hi
  -- a place is at one disc of the chain or in a neck
  suffices H : ∀ j : Fin (m + 1), (∀ i : Fin m, i.succ = j → ∀ z : ℂ, 0 < z.im →
      ∀ᶠ n in l, ‖(y n + σ n * z - s.place n j : ℂ)‖ ≤ s.radius n i) → _ from
    H 0 fun i hi => absurd hi i.succ_ne_zero
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    intro h₁
    obtain ⟨y₀, σ₀, ρ₀, hσ, -, h₂, h₃, -⟩ | h₂ :=
      key (Fin.last m) h₁ fun i hi => absurd hi i.castSucc_lt_last.ne
    exacts [.inl ⟨_, y₀, σ₀, hσ, h₂, h₃⟩, .inr h₂]
  | cast i ih =>
    intro h₁
    by_cases h₂ : ∀ z : ℂ, 0 < z.im →
        ∀ᶠ n in l, s.radius n i ≤ ‖(y n + σ n * z - s.place n i.succ : ℂ)‖
    · obtain ⟨y₀, σ₀, ρ₀, hσ, -, h₂, h₃, -⟩ | h₂ :=
        key i.castSucc h₁ fun i' hi => Fin.castSucc_injective _ hi ▸ h₂
      exacts [.inl ⟨_, y₀, σ₀, hσ, h₂, h₃⟩, .inr h₂]
    by_cases h₃ : ∀ z : ℂ, 0 < z.im →
        ∀ᶠ n in l, ‖(y n + σ n * z - s.place n i.succ : ℂ)‖ ≤ s.radius n i
    · exact ih fun i' hi => Fin.succ_injective _ hi ▸ h₃
    push Not at h₂ h₃
    obtain ⟨z₀, hz₀, h₂⟩ := h₂
    obtain ⟨z₁, hz₁, h₃⟩ := h₃
    refine .inr ?_
    obtain ⟨τ, hτ, h₄⟩ := s.exists_neck h i
    refine h.exists_cylinder_or_const (i := s.chord i) (y := fun n => y n - s.place n i.succ)
      (fun n => (hpos n).1) (fun n => mul_pos (hpos n).2 (hτ n)) hW fun z hz => ?_
    have h₅ (n : ℕ) (z : ℂ) :
        ((y n - s.place n i.succ : ℝ) + σ n * z : ℂ) = y n + σ n * z - s.place n i.succ := by
      push_cast
      ring
    have h₆ (n : ℕ) : 0 < ((y n - s.place n i.succ : ℝ) + σ n * z : ℂ).im := by
      simpa [h₅] using hp n hz
    have h₇ := fun n => (s.tendstoChain.pos.1 n i.castSucc).1
    have h₈ := fun n => (s.tendstoChain.pos.1 n i.succ).1
    refine (h₄ hl h₆ ?_ ?_).congr fun n => ?_
    · have h₉ := ((s.tendstoChain.tendsto_radius i).1.mono_left hl).const_mul (1 + ‖z - z₀‖ / z₀.im)
      rw [mul_zero] at h₉
      refine squeeze_zero' (.of_forall fun n => div_nonneg (norm_nonneg _) (h₇ n).le) ?_ h₉
      filter_upwards [h₂] with n hn
      rw [← h₅] at hn
      have h₁₀ := (norm_affine_le (hpos n).1 hz₀ z).trans
        (mul_le_mul_of_nonneg_left hn.le (by positivity))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h₁₀ (h₇ n).le
    · have h₉ : 0 < 1 + ‖z₁ - z‖ / z.im := by positivity
      refine tendsto_atTop_mono' _ ?_
        (((s.tendstoChain.tendsto_radius i).2.mono_left hl).atTop_div_const h₉)
      filter_upwards [h₃] with n hn
      rw [← h₅] at hn
      rw [div_right_comm]
      refine div_le_div_of_nonneg_right ?_ (h₈ n).le
      rw [div_le_iff₀' h₉]
      exact hn.le.trans (norm_affine_le (hpos n).1 hz z₁)
    · rw [← relDist_scaleFibre (hpos n).2, scaleFibre_scaleFibre, h₅, add_sub_cancel]

/-- The place from which a disc of a chain is seen. -/
def levelPlace (n : ℕ) (j : Fin (m + 1)) : SL(2, ℝ) :=
  toSL2R ⟨s.place n j + s.unit n j * Complex.I, by simpa using (s.tendstoChain.pos.1 n j).1⟩

theorem coe_levelPlace_smul (n : ℕ) (j : Fin (m + 1)) (z : ℍ) :
    ((s.levelPlace n j • z : ℍ) : ℂ) = s.place n j + s.unit n j * z := by
  rw [levelPlace, coe_toSL2R_smul, add_comm]
  congr 1
  · simp [UpperHalfPlane.re]
  · simp [UpperHalfPlane.im]

theorem coe_levelPlace_inv_smul (n : ℕ) (j : Fin (m + 1)) (z : ℍ) :
    (((s.levelPlace n j)⁻¹ • z : ℍ) : ℂ) = (z - s.place n j) / s.unit n j := by
  have h1 := s.coe_levelPlace_smul n j ((s.levelPlace n j)⁻¹ • z)
  rw [smul_inv_smul] at h1
  rw [h1, add_sub_cancel_left, mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.2 (s.tendstoChain.pos.1 n j).1.ne')]

/-- Seen from their places, the discs converge to those of the chain as maps of the open half
plane. -/
theorem tendsto_move {U : ℕ → HalfMap} (hU : ∀ n (z : ℍ), U n z = u n z) {j : Fin (m + 1)}
    {W : HalfMap} (hW : ∀ z : ℍ, W z = s.map j z) :
    Tendsto (fun n => (U (s.index n)).move (s.levelPlace n j) (s.factor n j)) atTop (𝓝 W) := by
  refine (s.tendstoChain.tendsto j).tendsto_halfMap (fun n z => ?_) hW
    (fun z => hW z ▸ (s.isEndDisc j).snd_ne_zero z) fun ε hε => ?_
  · rw [← s.coe_levelPlace_smul, ← hU]
    rfl
  have hpos n := (s.tendstoChain.pos.1 n j).1
  filter_upwards [eventually_all.2 fun i : Fin m => eventually_imp_distrib_left.2
      fun hi : i.succ = j => by
        have h1 := (s.tendstoChain.tendsto_radius i).2
        rw [hi] at h1
        exact h1.eventually_ge_atTop ε⁻¹,
    eventually_all.2 fun i : Fin m => eventually_imp_distrib_left.2
      fun hi : i.castSucc = j => by
        have h1 := (s.tendstoChain.tendsto_radius i).1
        rw [hi] at h1
        exact h1.eventually_le_const hε] with n h1 h2 z hz hz'
  have h3 : 0 < (s.place n j + s.unit n j * z : ℂ).im := by simpa using mul_pos (hpos n) z.im_pos
  refine ⟨z.im_pos.le, fun i => ne_ofReal_of_im_pos h3 _, fun i hi => ?_, fun i hi => ?_⟩
  · have h4 := h1 i hi
    rw [le_div_iff₀' (hpos n)] at h4
    exact (mul_le_mul_of_nonneg_left hz (hpos n).le).trans h4
  · have h4 := h2 i hi
    rw [div_le_iff₀' (hpos n)] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_left hz' (hpos n).le).trans ?_)
    simpa using Complex.im_le_norm (s.place n j + s.unit n j * z - s.place n i.succ : ℂ)

/-- The places of the discs of a chain move apart. -/
theorem tendsto_levelPlace {j j' : Fin (m + 1)} (hj : j ≠ j') :
    Tendsto (fun n => (s.levelPlace n j)⁻¹ * s.levelPlace n j') atTop (cocompact SL(2, ℝ)) := by
  wlog h : j < j' generalizing j j'
  · exact tendsto_cocompact_symm (this hj.symm (hj.symm.lt_of_le (not_lt.1 h)))
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_le (Fin.le_last _)).ne
  obtain ⟨h1, h2⟩ := s.tendsto_place i h
  refine tendsto_cocompact_iff_smul.2 (tendsto_cocompact_of_coe (.inl ⟨s.joint i, ?_⟩))
  have h3 := h1.ofReal.add (h2.ofReal.mul_const Complex.I)
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h3
  refine h3.congr fun n => ?_
  rw [mul_smul, coe_levelPlace_inv_smul, coe_levelPlace_smul]
  push_cast
  ring

/-- A disc seen from a place that moves apart from all discs of a chain has one puncture. -/
theorem eq_one_of_tendsto_cocompact (h : IsSetting 𝒯 L R V) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {T₀ : Target} {m₀ : ℕ} {b₀ : Fin m₀ → ℝ} {c₀ : ι}
    {e₀ : Fin m₀ → ι} {w₀ : ℂ → Phase} (hw₀ : IsEndDisc T₀ L R V b₀ c₀ e₀ w₀) {W : HalfMap}
    (hW : ∀ z : ℍ, W z = w₀ z) {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hlim : Tendsto (fun n => (U (s.index n)).move (g n) (p n)) atTop (𝓝 W))
    (hg : ∀ j, Tendsto (fun n => (s.levelPlace n j)⁻¹ * g n) atTop (cocompact SL(2, ℝ))) :
    m₀ = 1 := by
  have hl := Nat.hyperfilter_le_atTop
  set l := hyperfilter ℕ
  -- the place without its rotation
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → ℍ, ∀ n, ζ n = g n • I := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, Tendsto (fun n => (g n)⁻¹ * toSL2R (ζ n)) l (𝓝 k) := by
    obtain ⟨k, -, hk⟩ := (isProperMap_smul_I.isCompact_preimage
      (isCompact_singleton (x := I))).ultrafilter_le_nhds (l.map fun n => (g n)⁻¹ * toSL2R (ζ n))
        (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall fun n => by
          simp [mul_smul, hζ])))
    exact ⟨k, hk⟩
  have h₁ (z : ℂ) (hz : 0 < z.im) : (W (k • ofComplex z)).2 ≠ 0 ∧
      Tendsto (fun n => scaleFibre (p n) (u (s.index n) ((ζ n).re + (ζ n).im * z))) l
        (𝓝 (W (k • ofComplex z))) := by
    refine ⟨hW _ ▸ hw₀.snd_ne_zero _, ((continuous_eval.tendsto (W, k • ofComplex z)).comp
      ((hlim.mono_left hl).prodMk_nhds (hk.smul_const (ofComplex z)))).congr fun n => ?_⟩
    have h₂ := coe_toSL2R_smul (ζ n) (ofComplex z)
    rw [ofComplex_apply_of_im_pos hz] at h₂ ⊢
    simp only [Function.comp_apply, HalfMap.move, ContinuousMap.coe_mk, mul_smul, smul_inv_smul, hU,
      h₂, add_comm]
    rfl
  obtain ⟨j, y₀, σ₀, hσ₀, h₂, h₃⟩ | ⟨i, x₀, ρ₀, hρ, h₂⟩ | ⟨y₀, h₂⟩ :=
    s.seen_ultrafilter h hl (fun n => ⟨(ζ n).im_pos, hp n⟩) h₁
  · refine absurd ((tendsto_cocompact_iff_smul.1 (hg j)).mono_left hl)
      (not_tendsto_cocompact_of_coe (z := y₀ + σ₀ * Complex.I) (by simpa) ?_)
    refine (h₂.ofReal.add (h₃.ofReal.mul_const _)).congr fun n => ?_
    rw [mul_smul, ← hζ, coe_levelPlace_inv_smul, ← Complex.re_add_im (ζ n), coe_re, coe_im]
    push_cast
    ring
  · obtain ⟨k', -, hk'⟩ := exists_smul_eq_add_mul (-x₀) one_pos
    refine hw₀.eq_one_of_smul h hρ (g := k' * k⁻¹) (i := i) fun z => ?_
    have h₃ := h₂ (k⁻¹ • z : ℍ) (k⁻¹ • z).im_pos
    rw [ofComplex_apply, smul_inv_smul, hW] at h₃
    rw [h₃, mul_smul, hk']
    congr 2
    push_cast
    ring
  · refine absurd ⟨y₀, fun z hz => ?_⟩ (hw₀.eq_one h).2
    have h₃ := h₂ (k⁻¹ • (⟨z, hz⟩ : ℍ) : ℍ) (k⁻¹ • (⟨z, hz⟩ : ℍ)).im_pos
    rwa [ofComplex_apply, smul_inv_smul, hW] at h₃

end KnotContact.Compactness.ChainLimit

end
