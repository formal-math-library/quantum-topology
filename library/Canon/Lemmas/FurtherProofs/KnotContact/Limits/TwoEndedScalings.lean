/-
The scalings that nearly keep a target with two ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Realised

/-!
# Scalings of a target with two ends

Along a ray of covectors the weight of a target, times the length of the covector, has one value at
the lower end and another one at the upper end.  A scaling that nearly keeps the target nearly keeps
the places where these values are left, so it is near the identity.

## Main results

* `KnotContact.Compactness.Target.IsTwoEnded.hasScalings`
* `KnotContact.Compactness.Target.IsTwoEnded.tendsto_zero`, `….tendsto_atTop`: scalings that carry
  the target near one of its ends.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

/-- Factors `c n` for which `g (c n * s)` tends to `g s` tend to one, if `g` has one value near zero
and another one near infinity. -/
theorem tendsto_one_of_tendsto {g : ℝ → ℝ} {a b r r' : ℝ} (hab : a ≠ b) (hr : 0 < r)
    (ha : ∀ s, 0 < s → s ≤ r → g s = a) (hb : ∀ s, r' ≤ s → g s = b) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (h : ∀ s > 0, Tendsto (fun n => g (c n * s)) atTop (𝓝 (g s))) : Tendsto c atTop (𝓝 1) := by
  set r₁ := max r r' with hr₁
  have hr₁0 : 0 < r₁ := lt_max_of_lt_left hr
  -- the places where the value at zero is left
  have hP : {s | 0 < s ∧ g s ≠ a}.Nonempty :=
    ⟨r₁, hr₁0, (hb r₁ (le_max_right _ _)).trans_ne hab.symm⟩
  have hP' : r ∈ lowerBounds {s | 0 < s ∧ g s ≠ a} := fun s hs => by
    by_contra! h1
    exact hs.2 (ha s hs.1 h1.le)
  have hP0 : 0 < sInf {s | 0 < s ∧ g s ≠ a} := hr.trans_le (le_csInf hP hP')
  -- the places where the value at infinity is left
  have hQ : {s | 0 < s ∧ g s ≠ b}.Nonempty := ⟨r, hr, (ha r hr le_rfl).trans_ne hab⟩
  have hQ' : r₁ ∈ upperBounds {s | 0 < s ∧ g s ≠ b} := fun s hs => by
    by_contra! h1
    exact hs.2 (hb s ((le_max_right _ _).trans h1.le))
  have hQ0 : 0 < sSup {s | 0 < s ∧ g s ≠ b} :=
    hr.trans_le (le_csSup ⟨r₁, hQ'⟩ ⟨hr, (ha r hr le_rfl).trans_ne hab⟩)
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain hx0 | hx0 := le_or_gt x 0
    · exact .of_forall fun n => hx0.trans_lt (hc n)
    obtain ⟨s, hs, hsx⟩ :=
      exists_lt_of_csInf_lt hP ((lt_div_iff₀ hx0).2 (mul_lt_of_lt_one_right hP0 hx))
    filter_upwards [(h s hs.1).eventually_ne hs.2] with n hn
    by_contra! h1
    refine hn ?_
    by_contra h2
    have h3 := csInf_le ⟨r, hP'⟩ (⟨mul_pos (hc n) hs.1, h2⟩ : c n * s ∈ {s | 0 < s ∧ g s ≠ a})
    rw [lt_div_iff₀ hx0] at hsx
    nlinarith [hs.1]
  · have hx0 := one_pos.trans hx
    obtain ⟨s, hs, hsx⟩ :=
      exists_lt_of_lt_csSup hQ ((div_lt_iff₀ hx0).2 (lt_mul_of_one_lt_right hQ0 hx))
    filter_upwards [(h s hs.1).eventually_ne hs.2] with n hn
    by_contra! h1
    refine hn ?_
    by_contra h2
    have h3 := le_csSup ⟨r₁, hQ'⟩ (⟨mul_pos (hc n) hs.1, h2⟩ : c n * s ∈ {s | 0 < s ∧ g s ≠ b})
    rw [div_lt_iff₀ hx0] at hsx
    nlinarith [hs.1]

namespace Target.IsTwoEnded

variable {T T₀ T₁ : Target} {A₀ A₁ : Set Phase}

/-- Along a ray of covectors the weight, times the length, has one value at the lower end and one at
the upper end. -/
private theorem exists_weight_eq (hT : T.IsTwoEnded T₀ T₁ A₀ A₁)
    (h₀ : ∀ c : ℝ, 0 < c → (T₀.scale c).IsSame T₀) (h₁ : ∀ c : ℝ, 0 < c → (T₁.scale c).IsSame T₁)
    {x : Phase} (hx : x ∈ punctured) : ∃ r r' : ℝ, 0 < r ∧ 0 < r' ∧
      (∀ s, 0 < s → s ≤ r → s * T.weight (scaleFibre s x) = T₀.weight x) ∧
        ∀ s, r' ≤ s → s * T.weight (scaleFibre s x) = T₁.weight x := by
  obtain ⟨r, r', hr, hrr⟩ := hT.exists_size
  have hxn : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hmem {s : ℝ} (hs : 0 < s) : scaleFibre s x ∈ punctured := smul_ne_zero hs.ne' hx
  have hnorm {s : ℝ} (hs : 0 < s) : ‖(scaleFibre s x).2‖ = s * ‖x.2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le]
  refine ⟨r / ‖x.2‖, max 1 (r' / ‖x.2‖), div_pos hr hxn, lt_max_of_lt_left one_pos,
    fun s hs hsr => ?_, fun s hsr => ?_⟩
  · have h1 := (hrr _ (hmem hs)).1 ((hnorm hs).trans_le ((le_div_iff₀ hxn).1 hsr))
    rw [hT.lower.2 h1]
    exact (h₀ s hs).2 hx
  · have hs : 0 < s := one_pos.trans_le ((le_max_left _ _).trans hsr)
    have h1 := (hrr _ (hmem hs)).2
      (((div_le_iff₀ hxn).1 ((le_max_right _ _).trans hsr)).trans_eq (hnorm hs).symm)
    rw [hT.upper.2 h1]
    exact (h₁ s hs).2 hx

/-- The weights along a ray when scalings of a target converge. -/
private theorem tendsto_weight {T' : Target} {c : ℕ → ℝ}
    (h : TendstoTarget (fun n => T.scale (c n)) T') {x : Phase} (hx : x ∈ punctured) {s : ℝ}
    (hs : 0 < s) : Tendsto (fun n => c n * s * T.weight (scaleFibre (c n * s) x)) atTop
      (𝓝 (s * T'.weight (scaleFibre s x))) := by
  have h1 := (h.2.tendstoLocallyUniformlyOn.tendsto_at (a := scaleFibre s x)
    ⟨smul_ne_zero hs.ne' hx, mem_univ _⟩).const_mul s
  refine h1.congr fun n => ?_
  change s * (c n * T.weight (scaleFibre (c n) (scaleFibre s x))) = _
  rw [scaleFibre_scaleFibre]
  ring

variable (hT : T.IsTwoEnded T₀ T₁ A₀ A₁) (h₀ : ∀ c : ℝ, 0 < c → (T₀.scale c).IsSame T₀)
  (h₁ : ∀ c : ℝ, 0 < c → (T₁.scale c).IsSame T₁) {x : Phase} (hx : x ∈ punctured)
  (hne : T₀.weight x ≠ T₁.weight x)

include hT h₀ h₁ hx hne

/-- Only scalings near the identity nearly keep a target with two different ends. -/
theorem hasScalings : T.HasScalings ⊥ := by
  refine .inr ⟨rfl, fun c T' hc hT' hsame => ?_⟩
  obtain ⟨r, r', hr, -, ha, hb⟩ := hT.exists_weight_eq h₀ h₁ hx
  refine tendsto_one_of_tendsto (g := fun s => s * T.weight (scaleFibre s x)) hne hr ha hb hc
    fun s hs => ?_
  have h1 := tendsto_weight hT' hx hs
  rwa [hsame.2 (smul_ne_zero hs.ne' hx : scaleFibre s x ∈ punctured)] at h1

/-- Only small scalings carry the target near its lower end. -/
theorem tendsto_zero {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {T' : Target}
    (hT' : TendstoTarget (fun n => T.scale (c n)) T') (hsame : T'.IsSame T₀) :
    Tendsto c atTop (𝓝 0) := by
  obtain ⟨-, r', -, hr', -, hb⟩ := hT.exists_weight_eq h₀ h₁ hx
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun n => hε.trans (hc n), fun ε hε => ?_⟩
  have hs : 0 < r' / ε := div_pos hr' hε
  have h1 := tendsto_weight hT' hx hs
  rw [hsame.2 (smul_ne_zero hs.ne' hx : scaleFibre _ x ∈ punctured)] at h1
  filter_upwards [h1.eventually_ne (((h₀ _ hs).2 hx).trans_ne hne)] with n hn
  by_contra! h2
  exact hn (hb _ ((div_mul_cancel₀ r' hε.ne').symm.trans_le
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right h2 hs.le))))

/-- Only large scalings carry the target near its upper end. -/
theorem tendsto_atTop {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {T' : Target}
    (hT' : TendstoTarget (fun n => T.scale (c n)) T') (hsame : T'.IsSame T₁) :
    Tendsto c atTop atTop := by
  obtain ⟨r, -, hr, -, ha, -⟩ := hT.exists_weight_eq h₀ h₁ hx
  refine Filter.tendsto_atTop.2 fun M => ?_
  have hM : 0 < |M| + 1 := by positivity
  have hs : 0 < r / (|M| + 1) := div_pos hr hM
  have h1 := tendsto_weight hT' hx hs
  rw [hsame.2 (smul_ne_zero hs.ne' hx : scaleFibre _ x ∈ punctured)] at h1
  filter_upwards [h1.eventually_ne (((h₁ _ hs).2 hx).trans_ne hne.symm)] with n hn
  by_contra! h2
  refine hn (ha _ (mul_pos (hc n) hs) ?_)
  rw [mul_div_assoc', div_le_iff₀ hM, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (h2.le.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) hr.le

end Target.IsTwoEnded

end KnotContact.Compactness

end
