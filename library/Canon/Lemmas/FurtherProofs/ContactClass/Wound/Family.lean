/-
Lemmas only: the longitude of a winding frame shifted along the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingRadius
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles

/-!
# The wound family of a winding frame

In the band of the meridian of a winding frame the longitude is a radius.  A shift of the band
carries it to a curve that runs there at the angle `s₀ + f t` at the height `t`.  With the
translates of the other cores it is a family of circles, transverse to the lower circles wherever
it passes their angles steeply, and to the cores.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.wound`: the family.
* `FloerAnalysis.Surgery.WindingFrame.IsWoundProfile`: the shift is steep at the lower circles.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isCurveFamily_wound`: it is a family of disjoint circles.
* `FloerAnalysis.Surgery.WindingFrame.IsWoundProfile.crosses_lower`, `crosses_wound_core`:
  transversality.
* `FloerAnalysis.Surgery.WindingFrame.isPreconnected_wound`: it does not disconnect the surface.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

open Isotopy (bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
  {δ : ℝ} {f : ℝ → ℝ}

/-- The translates of the cores with the longitude, shifted by `f` in the band of the meridian,
in place of that of the meridian. -/
def wound (f : ℝ → ℝ) : Fin d → Circle → S :=
  update (fun j => graphCircle (F.band j) translateHeight) F.μ
    (bandShift (F.band F.μ) f ∘ F.long)

/-- The shift `f` of the band of the meridian makes the longitude pass the angles of the lower
circles steeply, and the core off them. -/
structure IsWoundProfile (δ : ℝ) (f : ℝ → ℝ) : Prop where
  /-- It is a shift. -/
  isShift : IsShift δ f
  /-- It is steep at the lower circles. -/
  steep : ∀ i t, |t| < 1 → F.s₀ + f t ∈ F.level F.μ i → deriv f t ≠ 0
  /-- The core is passed off the lower circles. -/
  zero_notMem : ∀ i, F.s₀ + f 0 ∉ F.level F.μ i

/-- The member at the meridian. -/
theorem wound_self (f : ℝ → ℝ) : F.wound f F.μ = bandShift (F.band F.μ) f ∘ F.long :=
  update_self ..

/-- The other members are the translates. -/
theorem wound_exp (f : ℝ → ℝ) {j : Fin d} (hj : j ≠ F.μ) (s : ℝ) :
    F.wound f j (Circle.exp s) = F.band j (s, translateHeight s) := by
  rw [wound, update_of_ne hj]
  exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1) s

/-- The shifted longitude in the band. -/
theorem wound_self_exp (f : ℝ → ℝ) {θ : ℝ} (hθ : |θ| < 1) :
    F.wound f F.μ (Circle.exp θ) = F.band F.μ (F.s₀ + f θ, θ) := by
  rw [wound_self, comp_apply, F.isRadius.apply_exp θ hθ,
    (F.isBand F.μ).bandShift_apply f (p := (F.s₀, θ)) hθ]

/-- Outside the middle of the band it is the longitude. -/
theorem wound_self_eq_long (hf : IsShift δ f) {u : Circle}
    (hu : ∀ θ : ℝ, |θ| < δ → u ≠ Circle.exp θ) : F.wound f F.μ u = F.long u := by
  rw [wound_self, comp_apply]
  refine (F.isBand F.μ).bandShift_eq_self hf fun p hp hpu => ?_
  obtain ⟨θ, hθ, rfl⟩ := F.isRadius.eq_exp u p (hp.trans hf.lt_one) hpu.symm
  have := ((F.isBand F.μ).injective p (F.s₀, θ) (hp.trans hf.lt_one) hθ
    (hpu.trans (F.isRadius.apply_exp θ hθ))).1
  exact hu θ (by rw [show p.2 = θ from this] at hp; exact hp) rfl

/-- **The points of the family**: on a translate, in the band of the meridian on the shifted
radius, or on the longitude outside that band. -/
theorem wound_cases (hf : IsShift δ f) (j : Fin d) (u : Circle) :
    (j ≠ F.μ ∧ ∃ s, u = Circle.exp s ∧ F.wound f j u = F.band j (s, translateHeight s)) ∨
      (j = F.μ ∧ ∃ θ : ℝ, |θ| < 1 ∧ u = Circle.exp θ ∧
        F.wound f j u = F.band F.μ (F.s₀ + f θ, θ)) ∨
      j = F.μ ∧ (∀ θ : ℝ, |θ| < 1 → u ≠ Circle.exp θ) ∧ F.wound f j u = F.long u := by
  rcases eq_or_ne j F.μ with rfl | hj
  · by_cases hu : ∀ θ : ℝ, |θ| < 1 → u ≠ Circle.exp θ
    · exact Or.inr (Or.inr ⟨rfl, hu,
        F.wound_self_eq_long hf fun θ hθ => hu θ (hθ.trans hf.lt_one)⟩)
    · push Not at hu
      obtain ⟨θ, hθ, rfl⟩ := hu
      exact Or.inr (Or.inl ⟨rfl, θ, hθ, rfl, F.wound_self_exp f hθ⟩)
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact Or.inl ⟨hj, s, rfl, F.wound_exp f hj s⟩

/-- The points of the strip of the meridian on the family are those of the shifted radius. -/
theorem band_mem_wound_iff (hf : IsShift δ f) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.band F.μ p ∈ circleSet (F.wound f) ↔ ∃ k : ℤ, p.1 = F.s₀ + f p.2 + k * (2 * π) := by
  constructor
  · intro h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rcases F.wound_cases hf j u with ⟨hj, s, -, hs⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, hne, hs⟩ <;>
      rw [hs] at hu
    · exact absurd (F.band_disjoint j F.μ _ p
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hp hu) hj
    · obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective _ p hθ hp hu
      exact ⟨-k, by push_cast; simp only at hk h2; rw [← h2]; linarith⟩
    · exact absurd (F.eq_of_long_eq hp hu).1 (hne _ hp)
  · rintro ⟨k, hk⟩
    refine mem_iUnion.2 ⟨F.μ, Circle.exp p.2, ?_⟩
    rw [F.wound_self_exp f hp, ← (F.isBand F.μ).periodic_int k, ← hk]

section Families

variable [RiemannSurface S]

/-- The shifted longitude is smoothly embedded. -/
theorem isSmoothEmbedding_wound (hf : IsShift δ f) (j : Fin d) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.wound f j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨h1, h2, h3⟩ :=
      (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 F.isRadius.isSmoothEmbedding
    set e := (F.isBand F.μ).shiftDiffeomorph hf
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ?_
    rw [wound_self]
    refine ⟨e.contMDiff.comp h1, e.injective.comp h2, fun x => ?_⟩
    rw [show bandShift (F.band F.μ) f ∘ F.long = e ∘ F.long from rfl,
      mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
    refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F.long x)) ?_ (h3 x)
    rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) (F.long x)).injective
  · rw [wound, update_of_ne hj]
    exact (F.isBand j).isSmoothEmbedding_graph translateHeight_spec.1 translateHeight_spec.2.1
      fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num)

/-- **The wound family is a curve family.** -/
theorem isCurveFamily_wound (hf : IsShift δ f) : CurveFamily.IsCurveFamily (F.wound f) := by
  have hsm := fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  have hmix : ∀ j, j ≠ F.μ → Disjoint (range (F.wound f j)) (range (F.wound f F.μ)) := by
    intro j hj
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [F.wound_exp f hj] at hv
    rcases F.wound_cases hf F.μ v with ⟨h, -⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, -, hs⟩
    · exact h rfl
    · rw [hs] at hv
      exact hj (F.band_disjoint F.μ j _ _ hθ (hsm s) hv).symm
    · exact F.long_notMem_band j _ v hj (hsm s) (hs.symm.trans hv)
  refine TorusChart.isCurveFamily (F.isSmoothEmbedding_wound hf) fun i j hij => ?_
  rcases eq_or_ne i F.μ with rfl | hi
  · exact (hmix j (Ne.symm hij)).symm
  rcases eq_or_ne j F.μ with rfl | hj
  · exact hmix i hij
  refine disjoint_left.2 fun x hx hy => ?_
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  rw [F.wound_exp f hi, F.wound_exp f hj] at hv
  exact hij (F.band_disjoint j i _ _ (hsm r) (hsm s) hv).symm

/-- In the band the shifted longitude has the velocity of the shifted radius. -/
theorem velocity_wound (hf : IsShift δ f) {θ : ℝ} (hθ : |θ| < 1) :
    velocity (F.wound f F.μ) (Circle.exp θ) =
      bandDeriv (F.band F.μ) (F.s₀ + f θ, θ) (deriv f θ, 1) := by
  refine (F.isBand F.μ).velocity_eq (q := fun φ => (F.s₀ + f φ, φ)) ?_ ?_ ?_
  · exact ((F.isSmoothEmbedding_wound hf F.μ).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  · exact ((((hf.contDiff.differentiable (by simp)) θ).hasDerivAt.const_add _).prodMk
      (hasDerivAt_id θ))
  · filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hθ)] with φ hφ
    exact F.wound_self_exp f hφ

/-- Outside the middle of the band it has the velocity of the longitude. -/
theorem velocity_wound_eq_long (hf : IsShift δ f) {u : Circle}
    (hu : ∀ θ : ℝ, |θ| < 1 → u ≠ Circle.exp θ) :
    velocity (F.wound f F.μ) u = velocity F.long u := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hev : ∀ᶠ r in 𝓝 θ, F.wound f F.μ (Circle.exp r) = F.long (Circle.exp r) := by
    have hc : IsClosed (Circle.exp '' Icc (-δ) δ) :=
      (isCompact_Icc.image Circle.exp.continuous).isClosed
    have hθ : Circle.exp θ ∈ (Circle.exp '' Icc (-δ) δ)ᶜ := fun ⟨r, hr, e⟩ =>
      hu r ((abs_le.2 hr).trans_lt hf.lt_one) e.symm
    filter_upwards [(hc.isOpen_compl.preimage Circle.exp.continuous).mem_nhds hθ] with r hr
    exact F.wound_self_eq_long hf fun φ hφ e => hr ⟨φ, abs_le.1 hφ.le, e.symm⟩
  have hsm := fun (c : Circle → S) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) =>
    (TorusChart.circle_facts (c := c) hc).2.1.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have h1 := CurveFamily.hasDerivAt_velocity (hsm _ (F.isSmoothEmbedding_wound hf F.μ)) θ
  have h2 := CurveFamily.hasDerivAt_velocity (hsm _ F.isRadius.isSmoothEmbedding) θ
  rw [hev.self_of_nhds] at h1
  exact h1.unique (h2.congr_of_eventuallyEq (hev.mono fun r hr => congrArg _ hr))

variable {F}

/-- **The lower circles are transverse to the wound family.** -/
theorem IsWoundProfile.crosses_lower (hf : F.IsWoundProfile δ f) :
    CurveFamily.Crosses F.lower (F.wound f) := by
  intro i j s t he
  rcases eq_or_ne j F.μ with rfl | hj
  · rcases F.wound_cases hf.isShift F.μ t with ⟨h, -⟩ | ⟨-, θ, hθ, rfl, hs⟩ | ⟨-, hne, hs⟩
    · exact absurd rfl h
    · rw [hs] at he
      obtain ⟨v, hv0, hv⟩ := (F.isRadial F.μ).exists_velocity_eq (F.isBand F.μ)
        F.isCurveFamily_lower.velocity_ne_zero (p := (F.s₀ + f θ, θ)) hθ he
      rw [hv, F.velocity_wound hf.isShift hθ]
      refine (F.isBand F.μ).im_conj_mul_ne_zero hθ ?_
      have := hf.steep i θ hθ (((F.isRadial F.μ).mem_iff i _ hθ).1 ⟨s, he⟩)
      simpa using mul_ne_zero hv0 this
    · rw [F.velocity_wound_eq_long hf.isShift hne]
      exact F.long_transverse i s t (he.trans hs)
  · rw [wound, update_of_ne hj] at he ⊢
    exact F.im_lower_graph_ne_zero j translateHeight_spec.1 translateHeight_spec.2.1
      (fun r => (translateHeight_spec.2.2 r).trans_lt (by norm_num)) he

omit [RiemannSurface S] in
/-- A common point of the wound family and the cores: a zero of a translate, or the middle of the
band of the meridian. -/
theorem wound_core_cases (hf : IsShift δ f) {i j : Fin d} {u v : Circle}
    (he : F.wound f i u = F.core j v) :
    i = j ∧ ∃ s r : ℝ, u = Circle.exp s ∧ v = Circle.exp r ∧
      ((i ≠ F.μ ∧ translateHeight s = 0 ∧ ∃ k : ℤ, s - r = k * (2 * π)) ∨
        i = F.μ ∧ s = 0 ∧ ∃ k : ℤ, F.s₀ + f 0 - r = k * (2 * π)) := by
  obtain ⟨r, hr, hc⟩ := F.exists_core_eq j v
  rw [hc] at he
  rcases F.wound_cases hf i u with ⟨hi, s, hs, hw⟩ | ⟨hi, θ, hθ, hs, hw⟩ | ⟨hi, hne, hw⟩ <;>
    rw [hw] at he
  · have hsm := (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    obtain rfl := F.band_disjoint i j _ _ hsm (by simp) he
    obtain ⟨h2, k, hk⟩ := (F.isBand i).injective (_, translateHeight s) (r, 0) hsm (by simp) he
    exact ⟨rfl, s, r, hs, hr, Or.inl ⟨hi, h2, k, hk⟩⟩
  · obtain rfl := F.band_disjoint F.μ j _ _ hθ (by simp) he
    subst hi
    obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, θ) (r, 0) hθ (by simp) he
    obtain rfl : θ = 0 := h2
    exact ⟨rfl, 0, r, hs, hr, Or.inr ⟨rfl, rfl, k, hk⟩⟩
  · exfalso
    rcases eq_or_ne j F.μ with rfl | hj
    · exact hne 0 (by norm_num) (F.eq_of_long_eq (p := (r, 0)) (by simp) he).1
    · exact F.long_notMem_band j (r, 0) u hj (by simp) he

/-- **The wound family is transverse to the cores.** -/
theorem crosses_wound_core (hf : IsShift δ f) : CurveFamily.Crosses (F.wound f) F.core := by
  intro i j u v he
  obtain ⟨rfl, s, r, rfl, rfl, h⟩ := wound_core_cases hf he
  have hcore : velocity (F.core i) (Circle.exp r) = bandDeriv (F.band i) (r, 0) (1, 0) := by
    have := F.velocity_graph i (h := 0) contDiff_const (fun _ => rfl)
      (fun _ => abs_zero.trans_lt one_pos) r
    simpa [core] using this
  rcases h with ⟨hi, hs, k, hk⟩ | ⟨rfl, rfl, k, hk⟩
  · have hd : deriv translateHeight s ≠ 0 := by
      have hsin : Real.sin s = 0 := by
        rw [translateHeight, div_eq_zero_iff] at hs
        exact hs.resolve_right (by norm_num)
      have hcos : Real.cos s ≠ 0 := fun hc => by
        have := Real.sin_sq_add_cos_sq s
        rw [hsin, hc] at this
        norm_num at this
      rw [show deriv translateHeight s = Real.cos s / 4 from
        ((Real.hasDerivAt_sin s).div_const 4).deriv]
      exact div_ne_zero hcos (by norm_num)
    have hv : velocity (F.wound f i) (Circle.exp s) =
        bandDeriv (F.band i) (r, 0) (1, deriv translateHeight s) := by
      rw [wound, update_of_ne hi,
        F.velocity_graph i translateHeight_spec.1 translateHeight_spec.2.1
          (fun q => (translateHeight_spec.2.2 q).trans_lt (by norm_num)), hs,
        show s = r + k * (2 * π) from le_antisymm (sub_le_iff_le_add'.1 hk.le)
            (le_sub_iff_add_le'.1 hk.ge)]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L _) ((F.isBand i).bandDeriv_periodic_int k r 0)
    rw [hv, hcore]
    exact (F.isBand i).im_conj_mul_ne_zero (by simp) (by simpa using hd)
  · have hv : velocity (F.wound f F.μ) (Circle.exp 0) =
        bandDeriv (F.band F.μ) (r, 0) (deriv f 0, 1) := by
      rw [F.velocity_wound hf (by simp), show F.s₀ + f 0 = r + k * (2 * π) from le_antisymm
          (sub_le_iff_le_add'.1 hk.le) (le_sub_iff_add_le'.1 hk.ge)]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L _) ((F.isBand _).bandDeriv_periodic_int k r 0)
    rw [hv, hcore]
    exact (F.isBand _).im_conj_mul_ne_zero (by simp) (by simp)

omit [RiemannSurface S] in
/-- No point lies on all three families. -/
theorem IsWoundProfile.lower_ne (hf : F.IsWoundProfile δ f) {i j l : Fin d} {u v t : Circle}
    (he : F.wound f i u = F.core j v) : F.lower l t ≠ F.core j v := by
  intro hl
  obtain ⟨rfl, s, r, rfl, rfl, h⟩ := wound_core_cases hf.isShift he
  rw [F.core_exp] at hl
  have hr : r ∈ F.level i l :=
    ((F.isRadial i).mem_iff l (r, 0) (by simp)).1 (hl ▸ mem_range_self t)
  rcases h with ⟨hi, hs, k, hk⟩ | ⟨rfl, rfl, k, hk⟩
  · rw [translateHeight, div_eq_zero_iff, Real.sin_eq_zero_iff] at hs
    obtain ⟨n, hn⟩ := hs.resolve_right (by norm_num)
    refine F.zero_notMem i l (n - 2 * k) hi ?_
    convert hr using 1
    push_cast
    linarith
  · refine hf.zero_notMem l (((F.isRadial F.μ).mem_iff l (F.s₀ + f 0, 0) (by simp)).1 ?_)
    rw [show F.s₀ + f 0 = r + k * (2 * π) from le_antisymm (sub_le_iff_le_add'.1 hk.le)
        (le_sub_iff_add_le'.1 hk.ge), (F.isBand F.μ).periodic_int, ← hl]
    exact mem_range_self t

/-- **The wound family does not disconnect the surface.** -/
theorem isPreconnected_wound (hf : IsShift δ f) : IsPreconnected (circleSet (F.wound f))ᶜ := by
  set e := (F.isBand F.μ).shiftDiffeomorph hf with he
  have hcoe : ⇑e = bandShift (F.band F.μ) f := rfl
  have hw : ∀ j, F.wound f j = e ∘ F.longFamily j := by
    intro j
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [wound_self, longFamily, update_self, hcoe]
    · refine funext fun u => ?_
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      have hl : F.longFamily j (Circle.exp s) = F.band j (s, translateHeight s) := by
        rw [longFamily, update_of_ne hj]
        exact Manifold.circleDescent_exp
          ((F.isBand j).periodic_graph translateHeight_spec.2.1) s
      rw [comp_apply, hcoe, F.wound_exp f hj, hl, bandShift_of_notMem]
      exact fun p hp h => hj (F.band_disjoint j F.μ _ p
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hp h.symm)
  have himg : circleSet (F.wound f) = e '' circleSet F.longFamily := by
    simp only [circleSet, image_iUnion, hw, range_comp]
  rw [himg, ← image_compl_eq (f := ⇑e) e.bijective]
  exact F.long_isPreconnected.image _ e.continuous.continuousOn

end Families

end FloerAnalysis.Surgery.WindingFrame

end
