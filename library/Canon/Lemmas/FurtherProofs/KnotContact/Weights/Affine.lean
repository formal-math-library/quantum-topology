/-
Words of discs in other affine coordinates.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Words of discs in other affine coordinates

A disc may be read in another affine coordinate of the half plane, with its covectors scaled.  Its
framed chords, its classes and the words of its half discs stay the same.

## Main results

* `KnotContact.LinkCoordinates.isFramedDisc_affine`: framed discs.
* `KnotContact.LinkCoordinates.hasClasses_affine`: their classes.
* `KnotContact.LinkCoordinates.carries_affine`: the words of half discs.
-/

open Set Filter Topology Metric
open scoped Quaternion

noncomputable section

namespace KnotContact.LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {u : ℂ → Phase} {s t r : ℝ}

/-- The argument is continuous on the half plane without the origin. -/
private theorem continuousOn_arg : ContinuousOn Complex.arg (upperHalf \ {0}) := by
  rintro z ⟨hz, h₀⟩
  by_cases h : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 fun h₁ =>
      h₀ (Complex.ext h₁ h.2)) h.2).mono sdiff_subset

/-- Far away a chord is nearly the same in the new coordinate. -/
theorem FramedChord.tendsto_dist_curve (c : S.FramedChord) (ht : 0 < t) :
    Tendsto (fun z : ℂ => dist (c.curve (s + t * z).arg) (c.curve z.arg))
      (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  have hc : UniformContinuousOn (c.curve ∘ Complex.arg)
      ((upperHalf ∩ closedBall 0 2) \ ball 0 (1 / 2)) := by
    refine IsCompact.uniformContinuousOn_of_continuous
      (((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const
        Complex.continuous_im)).diff isOpen_ball) (c.continuousOn.comp (continuousOn_arg.mono
          fun z hz => ⟨hz.1.1, fun h => hz.2 (by simp [mem_singleton_iff.1 h])⟩) fun z hz =>
            ⟨Complex.arg_nonneg_iff.2 hz.1.1, Complex.arg_le_pi z⟩)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hc ε hε
  have hs : Tendsto (fun z : ℂ => |s| * (t * ‖z‖)⁻¹) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
    simpa using (((tendsto_norm_cocompact_atTop.mono_left inf_le_left).const_mul_atTop
      ht).inv_tendsto_atTop.const_mul |s|)
  filter_upwards [hs.eventually_lt_const (lt_min hδ one_half_pos),
    (tendsto_norm_cocompact_atTop.mono_left inf_le_left).eventually_gt_atTop 0,
    mem_inf_of_right (mem_principal_self _)] with z h₁ h₂ h₃
  have ha : 0 < (t * ‖z‖)⁻¹ := by positivity
  have e : ‖(((t * ‖z‖)⁻¹ : ℝ) * (t * z) : ℂ)‖ = 1 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ (by positivity)
  have h₄ : dist (((t * ‖z‖)⁻¹ : ℝ) * (s + t * z) : ℂ) (((t * ‖z‖)⁻¹ : ℝ) * (t * z)) =
      |s| * (t * ‖z‖)⁻¹ := by
    rw [dist_eq_norm, ← mul_sub, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_eq_abs, mul_comm]
  have key (w : ℂ) (hw : w ∈ upperHalf) (hd : dist (((t * ‖z‖)⁻¹ : ℝ) * w : ℂ)
      (((t * ‖z‖)⁻¹ : ℝ) * (t * z)) < 1 / 2) : (((t * ‖z‖)⁻¹ : ℝ) * w : ℂ) ∈
        (upperHalf ∩ closedBall 0 2) \ ball 0 (1 / 2) := by
    have h₅ := abs_lt.1 ((abs_norm_sub_norm_le _ _).trans_lt ((dist_eq_norm _ _).symm.trans_lt hd))
    rw [e] at h₅
    exact ⟨⟨(mul_nonneg ha.le hw).trans_eq (Complex.im_ofReal_mul _ _).symm,
      mem_closedBall_zero_iff.2 (by linarith)⟩, fun h => by linarith [mem_ball_zero_iff.1 h]⟩
  have hw : (t * z : ℂ) ∈ upperHalf :=
    (mul_nonneg ht.le h₃).trans_eq (Complex.im_ofReal_mul _ _).symm
  have h₅ := h _ (key (s + t * z) (by simpa [upperHalf] using hw)
    (h₄.trans_lt (h₁.trans_le (min_le_right _ _)))) _ (key _ hw (by simp))
    (h₄.trans_lt (h₁.trans_le (min_le_left _ _)))
  simp only [Function.comp_apply, Complex.arg_real_mul _ ha, Complex.arg_real_mul _ ht] at h₅
  simpa using h₅

/-- Coordinates do not change when covectors are scaled. -/
private theorem hasCoordinates_scaleFibre (hr : 0 < r) {x : Phase} {g : sphere (0 : ℍ[ℝ]) 1}
    {v : Fin 3 → ℝ} : S.HasCoordinates (scaleFibre r x) g v ↔ S.HasCoordinates x g v := by
  rw [HasCoordinates, HasCoordinates, unitCovector_scaleFibre hr]
  rfl

/-- The link is a cone. -/
private theorem scaleFibre_mem (hr : 0 < r) {x : Phase} (hx : x ∈ conormalCone K ∪ fibreCone p) :
    scaleFibre r x ∈ conormalCone K ∪ fibreCone p := by
  obtain ⟨h₀, σ, hσ, ho⟩ | ⟨hx, h₀⟩ := hx
  · exact Or.inl ⟨smul_ne_zero hr.ne' h₀, σ, hσ, by simp [scaleFibre, real_inner_smul_left, ho]⟩
  · exact Or.inr ⟨hx, smul_ne_zero hr.ne' h₀⟩

/-- The new coordinate keeps the half plane. -/
private theorem affine_mem (ht : 0 < t) {z : ℂ} (hz : z ∈ upperHalf) : s + t * z ∈ upperHalf :=
  (mul_nonneg ht.le hz).trans_eq (by simp)

/-- Punctures in the new coordinate. -/
private theorem affine_sub (ht : 0 < t) (z : ℂ) (y : ℝ) :
    s + t * z - y = t * (z - ((y - s) / t : ℝ)) := by
  have := Complex.ofReal_ne_zero.2 ht.ne'
  push_cast
  field_simp
  ring

/-- Other points are no punctures. -/
private theorem affine_ne (ht : 0 < t) {z : ℂ} {y : ℝ} (hz : z ≠ ((y - s) / t : ℝ)) :
    s + t * z ≠ y := fun h => by
  have := (affine_sub ht z y).symm.trans (sub_eq_zero.2 h)
  exact hz (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 ht.ne')))

/-- Far away points are so in the new coordinate. -/
private theorem tendsto_affine_cocompact (ht : 0 < t) :
    Tendsto (fun z : ℂ => s + t * z) (cocompact ℂ) (cocompact ℂ) :=
  ((Homeomorph.mulLeft₀ (t : ℂ) (Complex.ofReal_ne_zero.2 ht.ne')).trans
    (Homeomorph.addLeft (s : ℂ))).isClosedEmbedding.tendsto_cocompact

section

variable {ι : Type*} {x : ι → ℝ} {e : ι → S.FramedChord} {c : S.FramedChord}

private theorem IsFramedDisc.affine (ht : 0 < t) (hr : 0 < r) (h : S.IsFramedDisc u x e c) :
    S.IsFramedDisc (fun z => scaleFibre r (u (s + t * z))) (fun i => (x i - s) / t) e c where
  continuousOn := by
    have hc : Continuous (scaleFibre r) := by unfold scaleFibre; fun_prop
    exact hc.comp_continuousOn (h.continuousOn.comp (f := fun z : ℂ => s + t * z) (by fun_prop)
      fun z hz => ⟨affine_mem ht hz.1, fun i => affine_ne ht (hz.2 i)⟩)
  fibre_ne_zero z hz hx := smul_ne_zero hr.ne' (h.fibre_ne_zero _ (affine_mem ht hz)
    fun i => affine_ne ht (hx i))
  boundary τ hτ := by
    have := h.boundary (s + t * τ) fun i hi => hτ i (by rw [← hi]; field_simp; ring)
    exact scaleFibre_mem hr (by simpa using this)
  tendsto_top := by
    have h₁ : Tendsto (fun z : ℂ => s + t * z) (cocompact ℂ ⊓ 𝓟 upperHalf)
        (cocompact ℂ ⊓ 𝓟 upperHalf) := (tendsto_affine_cocompact ht).inf
          (tendsto_principal_principal.2 fun z => affine_mem ht)
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_)
      (by simpa using (h.tendsto_top.comp h₁).add (c.tendsto_dist_curve (s := s) ht))
    rw [unitCovector_scaleFibre hr]
    exact dist_triangle _ _ _
  tendsto i := by
    have h₁ : Tendsto (fun z : ℂ => s + t * z) (𝓝[upperHalf \ {(((x i - s) / t : ℝ) : ℂ)}]
        (((x i - s) / t : ℝ) : ℂ)) (𝓝[upperHalf \ {(x i : ℂ)}] (x i : ℂ)) := by
      have h₂ : ContinuousWithinAt (fun z : ℂ => s + t * z)
        (upperHalf \ {(((x i - s) / t : ℝ) : ℂ)}) (((x i - s) / t : ℝ) : ℂ) := by fun_prop
      have h₃ := h₂.tendsto_nhdsWithin (t := upperHalf \ {(x i : ℂ)})
        fun z hz => ⟨affine_mem ht hz.1, affine_ne ht hz.2⟩
      rwa [show (s + t * ((x i - s) / t : ℝ) : ℂ) = x i from sub_eq_zero.1 (by
        rw [affine_sub ht, sub_self, mul_zero])] at h₃
    refine ((h.tendsto i).comp h₁).congr fun z => ?_
    rw [unitCovector_scaleFibre hr, Function.comp_apply, affine_sub ht, Complex.arg_real_mul _ ht]

/-- The points to the left of a puncture. -/
private theorem affine_lt (ht : 0 < t) {τ y : ℝ} : s + t * τ < y ↔ τ < (y - s) / t := by
  rw [lt_div_iff₀' ht, lt_sub_iff_add_lt']

/-- The points to its right. -/
private theorem lt_affine (ht : 0 < t) {τ y : ℝ} : y < s + t * τ ↔ (y - s) / t < τ := by
  rw [div_lt_iff₀' ht, sub_lt_iff_lt_add']

/-- The puncture. -/
private theorem affine_eq (ht : 0 < t) {τ y : ℝ} : s + t * τ = y ↔ τ = (y - s) / t := by
  rw [eq_div_iff ht.ne', eq_sub_iff_add_eq', mul_comm]

private theorem tendsto_affine (ht : 0 < t) {A B : Set ℝ} (y : ℝ)
    (h : ∀ τ ∈ A, s + t * τ ∈ B) : Tendsto (fun τ => s + t * τ) (𝓝[A] ((y - s) / t)) (𝓝[B] y) := by
  have := (show ContinuousWithinAt (fun τ => s + t * τ) A ((y - s) / t) by fun_prop)
    |>.tendsto_nhdsWithin h
  rwa [(affine_eq ht).2 rfl] at this

/-- Near a puncture points are so in the new coordinate. -/
private theorem tendsto_affine_puncture (ht : 0 < t) (y : ℝ) :
    Tendsto (fun z : ℂ => s + t * z) (𝓝 ((y - s) / t : ℝ)) (𝓝 y) := by
  have := (show Continuous fun z : ℂ => s + t * z by fun_prop).tendsto ((y - s) / t : ℝ)
  rwa [← Complex.ofReal_mul, ← Complex.ofReal_add, (affine_eq ht).2 rfl] at this

/-- Directions do not change when covectors are scaled. -/
private theorem direction_scaleFibre (hr : 0 < r) (x : Phase) :
    direction (scaleFibre r x) = direction x :=
  congrArg Prod.snd (unitCovector_scaleFibre hr x)

private theorem HasClasses.affine (ht : 0 < t) (hr : 0 < r) {k : ℕ} {x : Fin k → ℝ}
    {e : Fin k → S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ} (h : S.HasClasses u x e c A) :
    S.HasClasses (fun z => scaleFibre r (u (s + t * z))) (fun i => (x i - s) / t) e c A := by
  obtain ⟨G, L, hG, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨fun z => G (s + t * z), fun τ => L (s + t * τ), by fun_prop, fun z hz hx => ?_,
    (tendsto_affine_cocompact ht).eventually h₂, fun i =>
      (tendsto_affine_puncture ht _).eventually (h₃ i), fun τ hτ => ?_,
    h₅.comp (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot ht)),
    h₆.comp (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop ht)),
    fun i => ⟨(h₇ i).1.comp (tendsto_affine ht _ fun τ hτ => (affine_lt ht).2 hτ),
      (h₇ i).2.comp (tendsto_affine ht _ fun τ hτ => (lt_affine ht).2 hτ)⟩⟩
  · rw [direction_scaleFibre hr]
    exact h₁ _ (affine_mem ht hz) fun i => affine_ne ht (hx i)
  · obtain ⟨h₈, h₉⟩ := h₄ (s + t * τ) fun i hi => hτ i ((affine_eq ht).1 hi)
    refine ⟨h₈.comp (f := fun τ => s + t * τ) (by fun_prop), (hasCoordinates_scaleFibre hr).2 ?_⟩
    simpa using h₉

variable {W : Type*} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W} {letter : ι → W} {m ρ : ℝ}
  {w : W}

private theorem _root_.KnotContact.IsReading.affine (ht : 0 < t) {C : ℝ → (Fin 3 → ℝ) → Prop}
    {left right : ι → Fin 3 → ℝ} {a b : ℝ} {F : ℝ → (Fin 3 → ℝ) → W}
    (h : IsReading κ C x left right letter a b F) :
    IsReading κ (fun τ => C (s + t * τ)) (fun i => (x i - s) / t) left right letter ((a - s) / t)
      ((b - s) / t) fun τ => F (s + t * τ) := by
  have hI {τ : ℝ} : s + t * τ ∈ Icc a b ↔ τ ∈ Icc ((a - s) / t) ((b - s) / t) := by
    rw [mem_Icc, mem_Icc, ← not_lt, ← not_lt, affine_lt ht, lt_affine ht, not_lt, not_lt]
  have hx {τ : ℝ} (hτ : ∀ i, τ ≠ (x i - s) / t) (i : ι) : s + t * τ ≠ x i :=
    fun hi => hτ i ((affine_eq ht).1 hi)
  refine ⟨fun τ hτ hi => h.exists_mem _ (hI.2 hτ) (hx hi),
    fun τ hτ hi => h.turn _ (hI.2 hτ) (hx hi), fun τ hτ hi v hv => ?_, fun i hi => ?_⟩
  · have h₁ := tendsto_affine (s := s) (A := Icc ((a - s) / t) ((b - s) / t)) (B := Icc a b) ht
      (s + t * τ) fun τ hτ => hI.2 hτ
    rw [← (affine_eq ht).1 (rfl : s + t * τ = _)] at h₁
    exact h₁.eventually (h.arc _ (hI.2 hτ) (hx hi) v hv)
  · obtain ⟨w, h₁, h₂⟩ := h.puncture i (by
      simpa only [(affine_eq ht).2 rfl] using hI.2 hi)
    exact ⟨w, (tendsto_affine (B := Iio _) ht _ fun τ hτ => (affine_lt ht).2 hτ).eventually h₁,
      (tendsto_affine (B := Ioi _) ht _ fun τ hτ => (lt_affine ht).2 hτ).eventually h₂⟩

private theorem Carries.affine (ht : 0 < t) (hr : 0 < r) (h : S.Carries κ u x e letter m ρ c w) :
    S.Carries κ (fun z => scaleFibre r (u (s + t * z))) (fun i => (x i - s) / t) e letter
      ((m - s) / t) (ρ / t) c w := by
  obtain ⟨G, F, hG, h₁, h₂, h₃, h₄, ⟨v, h₅, h₆⟩, v', h₇, h₈⟩ := h
  have hm (z : ℂ) : ‖s + t * z - m‖ = t * ‖z - ((m - s) / t : ℝ)‖ := by
    rw [affine_sub ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hx (i : ι) : |(x i - s) / t - (m - s) / t| = |x i - m| / t := by
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht]
  have e₁ : (m - s) / t - ρ / t = (m - ρ - s) / t := by ring
  have e₂ : (m - s) / t + ρ / t = (m + ρ - s) / t := by ring
  have e (y : ℝ) : (s + t * ((y - s) / t : ℝ) : ℂ) = y :=
    sub_eq_zero.1 (by rw [affine_sub ht, sub_self, mul_zero])
  refine ⟨fun z => G (s + t * z), fun τ => F (s + t * τ), by fun_prop, fun z hz hzm hx => ?_,
    fun z hz => h₂ _ ?_, fun i hi => ?_, ?_, ⟨v, (hasCoordinates_scaleFibre hr).2 ?_, h₆.1, ?_⟩,
    v', (hasCoordinates_scaleFibre hr).2 ?_, h₈.1, ?_⟩
  · rw [direction_scaleFibre hr]
    exact h₁ _ (affine_mem ht hz) (by rwa [hm, ← le_div_iff₀' ht]) fun i => affine_ne ht (hx i)
  · rwa [hm, ← div_le_iff₀' ht]
  · rw [hx, div_le_div_iff_of_pos_right ht] at hi
    rw [hx, div_lt_div_iff_of_pos_right ht]
    exact ⟨(h₃ i hi).1, (tendsto_affine_puncture ht _).eventually (h₃ i hi).2⟩
  · have e₃ : (fun τ : ℝ => S.HasCoordinates (scaleFibre r (u (s + t * τ))) (G (s + t * τ))) =
        fun τ : ℝ => S.HasCoordinates (u (s + t * τ : ℝ)) (G (s + t * τ : ℝ)) := by
      ext τ v
      rw [hasCoordinates_scaleFibre hr]
      push_cast
      rfl
    rw [e₁, e₂]
    exact e₃ ▸ h₄.affine ht
  · rwa [e₁, e]
  · rw [e₁]
    exact (congrArg (F · v) ((affine_eq ht).2 rfl)).trans h₆.2
  · rwa [e₂, e]
  · rw [e₂]
    exact (congrArg (F · v') ((affine_eq ht).2 rfl)).trans h₈.2

/-- The old coordinate in terms of the new one. -/
private theorem affine_affine (ht : 0 < t) (hr : 0 < r) (u : ℂ → Phase) :
    (fun z : ℂ => scaleFibre r⁻¹ (scaleFibre r (u (s + t * ((-s / t : ℝ) + (t⁻¹ : ℝ) * z))))) =
      u := by
  have := Complex.ofReal_ne_zero.2 ht.ne'
  funext z
  have e : (s + t * ((-s / t : ℝ) + (t⁻¹ : ℝ) * z) : ℂ) = z := by
    push_cast
    field_simp
    ring
  rw [e, scaleFibre_scaleFibre, inv_mul_cancel₀ hr.ne', scaleFibre, one_smul]

/-- The places of the punctures in it. -/
private theorem affine_affine_puncture (ht : 0 < t) (y : ℝ) :
    ((y - s) / t - -s / t) / t⁻¹ = y := by
  field_simp
  ring

/-- A disc stays one in another coordinate, and with scaled covectors. -/
theorem isFramedDisc_affine (ht : 0 < t) (hr : 0 < r) {ι : Type*} {x : ι → ℝ}
    {e : ι → S.FramedChord} {c : S.FramedChord} :
    S.IsFramedDisc (fun z => scaleFibre r (u (s + t * z))) (fun i => (x i - s) / t) e c ↔
      S.IsFramedDisc u x e c := by
  refine ⟨fun h => ?_, fun h => h.affine ht hr⟩
  have := h.affine (s := -s / t) (inv_pos.2 ht) (inv_pos.2 hr)
  rwa [affine_affine ht hr, funext fun i => affine_affine_puncture ht (x i)] at this

/-- Its classes do not change. -/
theorem hasClasses_affine (ht : 0 < t) (hr : 0 < r) {k : ℕ} {x : Fin k → ℝ}
    {e : Fin k → S.FramedChord} {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ} :
    S.HasClasses (fun z => scaleFibre r (u (s + t * z))) (fun i => (x i - s) / t) e c A ↔
      S.HasClasses u x e c A := by
  refine ⟨fun h => ?_, fun h => h.affine ht hr⟩
  have := h.affine (s := -s / t) (inv_pos.2 ht) (inv_pos.2 hr)
  rwa [affine_affine ht hr, funext fun i => affine_affine_puncture ht (x i)] at this

/-- The words of half discs do not change. -/
theorem carries_affine (ht : 0 < t) (hr : 0 < r) {ι : Type*} {x : ι → ℝ} {e : ι → S.FramedChord}
    {W : Type*} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W} {letter : ι → W} {m ρ : ℝ}
    {c : S.FramedChord} {w : W} :
    S.Carries κ (fun z => scaleFibre r (u (s + t * z))) (fun i => (x i - s) / t) e letter
        ((m - s) / t) (ρ / t) c w ↔ S.Carries κ u x e letter m ρ c w := by
  refine ⟨fun h => ?_, fun h => h.affine ht hr⟩
  have := h.affine (s := -s / t) (inv_pos.2 ht) (inv_pos.2 hr)
  rwa [affine_affine ht hr, funext fun i => affine_affine_puncture ht (x i),
    affine_affine_puncture ht, div_inv_eq_mul, div_mul_cancel₀ _ ht.ne'] at this

end

end KnotContact.LinkCoordinates
