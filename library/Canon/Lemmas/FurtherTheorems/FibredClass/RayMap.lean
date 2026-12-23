/-
Stretched maps carry the rays at a puncture to rays.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Separation.Connected

/-!
# Stretched maps along rays

A map which stretches a transverse pair of measured foliations is affine in the natural
coordinates.  In the coordinate `H` of a puncture with `p` prongs, `H ^ p` is the square of every
natural coordinate up to a constant, so the map carries each ray of `H` at the puncture to a ray
at the image of the puncture.

## Main result

* `FurtherTheorems.FibredClass.exists_ray_map`: rays go to rays, and the map of directions is
  continuous.
-/

open Complex Filter Jordan Metric Set
open scoped Topology

namespace FurtherTheorems.FibredClass
open Surface

/-- Two square roots of one function which agree at a point where they do not vanish agree near
it. -/
theorem eventuallyEq_of_sq_eq {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝 x, f y ^ 2 = g y ^ 2)
    (hx : f x = g x) (h0 : g x ≠ 0) : f =ᶠ[𝓝 x] g := by
  have h1 : ∀ᶠ y in 𝓝 x, f y + g y ≠ 0 :=
    (hf.add hg).eventually_ne (show f x + g x ≠ 0 by
      rw [hx, ← two_mul]; exact mul_ne_zero two_ne_zero h0)
  filter_upwards [h, h1] with y hy hy'
  have : (f y - g y) * (f y + g y) = 0 := by ring_nf; rw [hy]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hy')

/-- A function on an interval which is a polynomial near each point is a polynomial. -/
theorem eq_eval_of_locally {Y : ℝ → ℂ} {a b : ℝ}
    (h : ∀ x ∈ Ioo a b, ∃ P : Polynomial ℂ, ∀ᶠ y in 𝓝 x, Y y = P.eval (y : ℂ)) {x : ℝ}
    (hx : x ∈ Ioo a b) {P : Polynomial ℂ} (hP : ∀ᶠ y in 𝓝 x, Y y = P.eval (y : ℂ)) {y : ℝ}
    (hy : y ∈ Ioo a b) : Y y = P.eval (y : ℂ) := by
  have huniq : ∀ z : ℝ, ∀ P Q : Polynomial ℂ, (∀ᶠ y in 𝓝 z, Y y = P.eval (y : ℂ)) →
      (∀ᶠ y in 𝓝 z, Y y = Q.eval (y : ℂ)) → P = Q := by
    intro z P Q hP hQ
    refine Polynomial.eq_of_infinite_eval_eq P Q ?_
    have h1 : {y : ℝ | P.eval (y : ℂ) = Q.eval (y : ℂ)} ∈ 𝓝 z := by
      filter_upwards [hP, hQ] with y h1 h2
      exact h1.symm.trans h2
    refine ((infinite_of_mem_nhds z h1).image ofReal_injective.injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have key := isPreconnected_Ioo.induction₂ (s := Ioo a b)
    (fun u v => ∀ Q : Polynomial ℂ, (∀ᶠ y in 𝓝 u, Y y = Q.eval (y : ℂ)) ↔
      ∀ᶠ y in 𝓝 v, Y y = Q.eval (y : ℂ))
    (fun u hu => by
      obtain ⟨R, hR⟩ := h u hu
      filter_upwards [nhdsWithin_le_nhds hR.eventually_nhds] with v hv Q
      exact ⟨fun hQ => huniq _ _ _ hQ hR ▸ hv, fun hQ => huniq _ _ _ hQ hv ▸ hR⟩)
    (fun u v w _ _ _ h1 h2 Q => (h1 Q).trans (h2 Q)) (fun u v _ _ h1 Q => (h1 Q).symm) hx hy
  exact ((key P).1 hP).self_of_nhds

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {F : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {c : ℝ}

/-- **A stretched map along a ray.**  On a ray from a special point with coordinate `H` the square
of the natural coordinate at the image is a multiple of the square of the natural coordinate. -/
theorem exists_pow_eq_on_ray (hF : F.IsStretchedBy φ c) (hc : c ≠ 0) {p p' : ℕ} (hp' : p' ≠ 0)
    {H H' : OpenPartialHomeomorph Sbar ℂ}
    (hH : ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ H.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = H (ι w) ^ p)
    (hH' : ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ H'.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = H' (ι w) ^ p')
    {ρ : ℝ → S} {b : ℝ} (hb : 0 < b) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hρ : ContinuousOn ρ (Ioo 0 b))
    (hs : ∀ x ∈ Ioo 0 b, ι (ρ x) ∈ H.source ∧ ι (φ (ρ x)) ∈ H'.source ∧ ρ x ∉ F.singular)
    (hsq : ∀ x ∈ Ioo 0 b, H (ι (ρ x)) ^ p = (x * w₀) ^ 2)
    (h0 : Tendsto (fun x => H' (ι (φ (ρ x)))) (𝓝[>] 0) (𝓝 0)) :
    ∃ B : ℂ, B ≠ 0 ∧ ∀ x ∈ Ioo 0 b, H' (ι (φ (ρ x))) ^ p' = x ^ 2 * B := by
  set Y : ℝ → ℂ := fun x => H' (ι (φ (ρ x))) ^ p' with hY
  have key : ∀ x ∈ Ioo 0 b, ∃ α d : ℂ, α ≠ 0 ∧ ∀ᶠ y : ℝ in 𝓝 x, Y y = (y * α + d) ^ 2 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    have h3' : φ (ρ x) ∉ F.singular := fun h => h3 (by
      rwa [← hF.1, φ.injective.mem_set_image] at h)
    obtain ⟨e, he, hxe⟩ := F.exists_chart _ h3
    obtain ⟨e', he', hxe'⟩ := F.exists_chart _ h3'
    obtain ⟨a, ha⟩ := hH e he _ hxe h1
    obtain ⟨a', ha'⟩ := hH' e' he' _ hxe' h2
    obtain ⟨σ, τ, α, β, hst⟩ := hF.2 e he e' he' _ hxe hxe'
    have hρx : ContinuousAt ρ x := hρ.continuousAt (isOpen_Ioo.mem_nhds hx)
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.1.ne'
    -- the natural coordinate along the ray
    obtain ⟨ε, hε, hεx⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ e (ρ x) - a = x * (ε * w₀) := by
      have := ha.self_of_nhds
      rw [hsq x hx] at this
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
      · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [h]; ring⟩
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
    have hE : ∀ᶠ y : ℝ in 𝓝 x, e (ρ y) - a = y * (ε * w₀) := by
      refine eventuallyEq_of_sq_eq
        (((e.continuousAt hxe).comp hρx).sub continuousAt_const) (by fun_prop) ?_ hεx
        (mul_ne_zero hx0 (mul_ne_zero hε0 hw₀))
      filter_upwards [hρx.eventually ha, isOpen_Ioo.mem_nhds hx] with y hy hyb
      rw [hy, hsq y hyb, mul_left_comm, mul_pow ε, hε, one_mul]
    refine ⟨⟨(σ : ℤ) * c * (ε * w₀).re, (τ : ℤ) * c⁻¹ * (ε * w₀).im⟩,
      ⟨(σ : ℤ) * c * a.re + α, (τ : ℤ) * c⁻¹ * a.im + β⟩ - a', fun h => ?_, ?_⟩
    · have hσ : ((σ : ℤ) : ℝ) * c ≠ 0 := mul_ne_zero (by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp) hc
      have hτ : ((τ : ℤ) : ℝ) * c⁻¹ ≠ 0 := mul_ne_zero (by
        rcases Int.units_eq_one_or τ with rfl | rfl <;> simp) (inv_ne_zero hc)
      refine mul_ne_zero hε0 hw₀ (Complex.ext ?_ ?_)
      · exact (mul_eq_zero.1 (congrArg re h)).resolve_left hσ
      · exact (mul_eq_zero.1 (congrArg im h)).resolve_left hτ
    · filter_upwards [hE, hρx.eventually hst, (φ.continuous.continuousAt.comp hρx).eventually ha']
        with y h1 ⟨h2, h3⟩ h4
      have h5 : e (ρ y) = y * (ε * w₀) + a := by rw [← h1]; ring
      have h4' : (e' (φ (ρ y)) - a') ^ 2 = Y y := h4
      rw [← h4']
      congr 1
      rw [h5] at h2 h3
      apply Complex.ext
      · simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h2 ⊢
        rw [h2]; ring
      · simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h3 ⊢
        rw [h3]; ring
  obtain ⟨α, d, hα, hαd⟩ := key (b / 2) ⟨by linarith, by linarith⟩
  have hpoly : ∀ α d : ℂ, ∀ y : ℝ, (y * α + d) ^ 2 =
      ((Polynomial.X * Polynomial.C α + Polynomial.C d) ^ 2).eval (y : ℂ) := fun α d y => by
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
  have hall : ∀ x ∈ Ioo 0 b, Y x = (x * α + d) ^ 2 := fun x hx => by
    rw [hpoly]
    refine eq_eval_of_locally (fun x hx => ?_) (x := b / 2) ⟨by linarith, by linarith⟩ ?_ hx
    · obtain ⟨α, d, -, h⟩ := key x hx
      exact ⟨_, h.mono fun y hy => hy.trans (hpoly _ _ _)⟩
    · exact hαd.mono fun y hy => hy.trans (hpoly _ _ _)
  have hd : d = 0 := by
    have h1 : Tendsto Y (𝓝[>] 0) (𝓝 0) := by simpa [hp'] using h0.pow p'
    have h2 : Tendsto (fun x : ℝ => ((x : ℂ) * α + d) ^ 2) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
      have : Continuous fun x : ℝ => ((x : ℂ) * α + d) ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Y =ᶠ[𝓝[>] 0] fun x : ℝ => ((x : ℂ) * α + d) ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT hb] with x hx using hall x hx
    exact pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (h2.congr' h3.symm) h1)
  refine ⟨α ^ 2, pow_ne_zero 2 hα, fun x hx => ?_⟩
  have := hall x hx
  rw [hd, add_zero, mul_pow] at this
  exact this

/-- A continuous function on a preconnected set with a constant power is constant. -/
theorem eqOn_of_pow_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℂ} (hf : ContinuousOn f s) {n : ℕ} (hn : n ≠ 0) {C : ℂ} (h : ∀ x ∈ s, f x ^ n = C)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  by_contra hne
  refine (hs.image f hf).infinite_of_nontrivial ⟨f x, mem_image_of_mem f hx, f y,
    mem_image_of_mem f hy, hne⟩ ?_
  have hfin : {w : ℂ | w ^ n = C}.Finite := by
    have := (Polynomial.X ^ n - Polynomial.C C).roots.toFinset.finite_toSet
    refine this.subset fun w hw => ?_
    have hP : (Polynomial.X ^ n - Polynomial.C C) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero
      (Nat.pos_of_ne_zero hn) C
    simpa [hP, sub_eq_zero] using hw
  exact hfin.subset (image_subset_iff.2 h)

/-- **A stretched map carries rays to rays.**  Near a puncture it carries each ray of the
coordinate `H` to a ray of the coordinate `H'` of the image. -/
theorem exists_ray_map (hF : F.IsStretchedBy φ c) (hc : c ≠ 0) {p p' : ℕ} (hp : p ≠ 0)
    (hp' : p' ≠ 0) {H H' : OpenPartialHomeomorph Sbar ℂ}
    (hH : ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ H.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = H (ι w) ^ p)
    (hH' : ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ H'.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = H' (ι w) ^ p')
    {φb : Sbar → Sbar} (hφ : ∀ x, φb (ι x) = ι (φ x)) {q : Sbar} (hq : ContinuousAt φb q)
    (hqH : q ∈ H.source) (hq0 : H q = 0) (hqH' : φb q ∈ H'.source) (hq0' : H' (φb q) = 0)
    (hqι : φb q ∉ range ι) :
    ∃ ε > 0, ∃ g : Circle → Circle, Continuous g ∧
      ∀ r ∈ Ioo 0 ε, ∀ u : Circle, φb (H.symm ((r : ℝ) * u)) ∈ H'.source ∧
        ∃ r' : ℝ, 0 < r' ∧ H' (φb (H.symm ((r : ℝ) * u))) = r' * g u := by
  have hι := F.isOpenEmbedding
  have := F.t2Space
  -- a disc without singular points and punctures whose image lies in the second chart
  obtain ⟨ε, hε, hεH⟩ : ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, z ∈ H.target ∧
      φb (H.symm z) ∈ H'.source ∧ (z ≠ 0 → ∃ x, x ∉ F.singular ∧ ι x = H.symm z) := by
    have h0 : H.symm 0 = q := by rw [← hq0, H.left_inv hqH]
    have hcont : ContinuousAt H.symm 0 := H.continuousAt_symm (hq0 ▸ H.map_source hqH)
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ H.target := H.open_target.mem_nhds (hq0 ▸ H.map_source hqH)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), φb (H.symm z) ∈ H'.source := by
      refine (ContinuousAt.comp (f := H.symm) (by rwa [h0]) hcont).eventually
        (H'.open_source.mem_nhds ?_)
      simpa [h0] using hqH'
    set Z := ((range ι)ᶜ ∪ ι '' F.singular) \ {q}
    have hZ : Z.Finite := (F.finite_punctures.union (F.finite_singular.image ι)).sdiff
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), H.symm z ∉ Z :=
      hcont.eventually (hZ.isClosed.isOpen_compl.mem_nhds (by simp [h0, Z]))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and h3)
    refine ⟨ε, hε, fun z hz => ⟨(h z hz).1.1, (h z hz).1.2, fun hz0 => ?_⟩⟩
    have hne : H.symm z ≠ q := fun he => hz0 (by
      rw [← H.right_inv (h z hz).1.1, he, hq0])
    have hnZ : H.symm z ∉ (range ι)ᶜ ∪ ι '' F.singular := fun hm => (h z hz).2 ⟨hm, hne⟩
    obtain ⟨x, hx⟩ : H.symm z ∈ range ι := by
      by_contra hr
      exact hnZ (Or.inl hr)
    exact ⟨x, fun hs => hnZ (Or.inr ⟨x, hs, hx⟩), hx⟩
  have hmem : ∀ {r : ℝ} (u : Circle), r ∈ Ioo 0 ε → (r : ℂ) * u ∈ ball (0 : ℂ) ε ∧
      (r : ℂ) * u ≠ 0 := fun {r} u hr =>
    ⟨by simpa [abs_of_pos hr.1, Circle.norm_coe] using hr.2,
      mul_ne_zero (ofReal_ne_zero.2 hr.1.ne') u.coe_ne_zero⟩
  have hε2 : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  have : Nonempty S := by
    obtain ⟨x, -⟩ := (hεH _ (hmem 1 hε2).1).2.2 (hmem 1 hε2).2
    exact ⟨x⟩
  choose! s hs using fun z (hz : z ∈ ball (0 : ℂ) ε) => (hεH z hz).2.2
  set y : ℂ → ℂ := fun z => H' (φb (H.symm z)) with hy
  have hys : ∀ z ∈ ball (0 : ℂ) ε, z ≠ 0 → φb (H.symm z) = ι (φ (s z)) := fun z hz hz0 => by
    rw [← hφ, (hs z hz hz0).2]
  have hsc : ∀ z ∈ ball (0 : ℂ) ε, z ≠ 0 → ContinuousAt s z := fun z hz hz0 => by
    refine hι.isInducing.continuousAt_iff.2 ?_
    refine (H.continuousAt_symm (hεH z hz).1).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hz0] with w hw hw0
    exact (hs w hw hw0).2.symm
  have hyc : ∀ z ∈ ball (0 : ℂ) ε, z ≠ 0 → ContinuousAt y z := fun z hz hz0 => by
    have h1 : ContinuousAt (fun w => H' (ι (φ (s w)))) z := by
      refine ContinuousAt.comp (g := H') ?_ (hι.continuous.continuousAt.comp
        (φ.continuous.continuousAt.comp (hsc z hz hz0)))
      exact H'.continuousAt (hys z hz hz0 ▸ (hεH z hz).2.1)
    refine h1.congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hz0] with w hw hw0
    rw [hy]
    dsimp only
    rw [hys w hw hw0]
  have hy0 : ∀ z ∈ ball (0 : ℂ) ε, z ≠ 0 → y z ≠ 0 := fun z hz hz0 h => by
    have : φb (H.symm z) = φb q := H'.injOn (hεH z hz).2.1 hqH' (h.trans hq0'.symm)
    exact hqι ⟨φ (s z), by rw [← hys z hz hz0, this]⟩
  have hy1 : ContinuousAt y 0 := by
    have h0 : H.symm 0 = q := by rw [← hq0, H.left_inv hqH]
    have hcont : ContinuousAt H.symm 0 := H.continuousAt_symm (hq0 ▸ H.map_source hqH)
    refine ContinuousAt.comp (g := H') ?_ (ContinuousAt.comp (g := φb) (by rwa [h0]) hcont)
    simpa [h0] using H'.continuousAt hqH'
  have hy10 : y 0 = 0 := by
    have h0 : H.symm 0 = q := by rw [← hq0, H.left_inv hqH]
    simp only [hy, h0, hq0']
  -- the direction of the image is constant along every ray
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
  set k : ℝ := 2 / p with hk
  have hk0 : 0 < k := by positivity
  have hkp : k * p = 2 := by rw [hk]; field_simp
  have hray : ∀ u : Circle, ∃ B : ℂ, ∀ r ∈ Ioo 0 ε,
      (y (r * u) / ‖y (r * u)‖) ^ p' = B := by
    intro u
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq ((u : ℂ) ^ p) two_pos
    have hw₀' : w₀ ≠ 0 := fun h => pow_ne_zero p u.coe_ne_zero (by rw [← hw₀, h]; simp)
    have hb : 0 < ε ^ (p / 2 : ℝ) := Real.rpow_pos_of_pos hε _
    have hxk : ∀ x ∈ Ioo 0 (ε ^ (p / 2 : ℝ)), x ^ k ∈ Ioo 0 ε := fun x hx => by
      refine ⟨Real.rpow_pos_of_pos hx.1 _, (Real.rpow_lt_rpow hx.1.le hx.2 hk0).trans_eq ?_⟩
      rw [← Real.rpow_mul hε.le, hk, div_mul_div_comm, mul_comm (p : ℝ), div_self (by positivity),
        Real.rpow_one]
    have hzx := fun x hx => hmem u (hxk x hx)
    have hsy : ∀ x ∈ Ioo 0 (ε ^ (p / 2 : ℝ)), H' (ι (φ (s ((x ^ k : ℝ) * u)))) =
        y ((x ^ k : ℝ) * u) := fun x hx => by
      rw [← hys _ (hzx x hx).1 (hzx x hx).2]
    have h1 : ContinuousOn (fun x : ℝ => s ((x ^ k : ℝ) * u)) (Ioo 0 (ε ^ (p / 2 : ℝ))) := by
      intro x hx
      refine (ContinuousAt.comp (f := fun x : ℝ => ((x ^ k : ℝ) : ℂ) * u)
        (hsc _ (hzx x hx).1 (hzx x hx).2) ?_).continuousWithinAt
      exact (continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const x k (Or.inl hx.1.ne'))).mul continuousAt_const
    have h2 : ∀ x ∈ Ioo 0 (ε ^ (p / 2 : ℝ)), ι (s ((x ^ k : ℝ) * u)) ∈ H.source ∧
        ι (φ (s ((x ^ k : ℝ) * u))) ∈ H'.source ∧ s ((x ^ k : ℝ) * u) ∉ F.singular := by
      intro x hx
      obtain ⟨h1, h2⟩ := hs _ (hzx x hx).1 (hzx x hx).2
      refine ⟨h2 ▸ H.map_target (hεH _ (hzx x hx).1).1, ?_, h1⟩
      rw [← hys _ (hzx x hx).1 (hzx x hx).2]
      exact (hεH _ (hzx x hx).1).2.1
    have h3 : ∀ x ∈ Ioo 0 (ε ^ (p / 2 : ℝ)), H (ι (s ((x ^ k : ℝ) * u))) ^ p = (x * w₀) ^ 2 := by
      intro x hx
      rw [(hs _ (hzx x hx).1 (hzx x hx).2).2, H.right_inv (hεH _ (hzx x hx).1).1, mul_pow, mul_pow,
        hw₀, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le, hkp, Real.rpow_two,
        ofReal_pow]
    have h4 : Tendsto (fun x : ℝ => H' (ι (φ (s ((x ^ k : ℝ) * u))))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => ((x ^ k : ℝ) : ℂ) * u) (𝓝[>] 0) (𝓝 0) := by
        have h2 := (Real.continuousAt_rpow_const 0 k (Or.inr hk0.le)).tendsto
        rw [Real.zero_rpow hk0.ne'] at h2
        have h3 := ((continuous_ofReal.tendsto 0).comp h2).mul_const (u : ℂ)
        rw [ofReal_zero, zero_mul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have h2 := hy1.tendsto.comp h1
      rw [hy10] at h2
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb] with x hx using (hsy x hx).symm
    obtain ⟨B, hB, hBx⟩ := exists_pow_eq_on_ray hF hc hp' hH hH' hb hw₀' h1 h2 h3 h4
    refine ⟨B / ‖B‖, fun r hr => ?_⟩
    have hx : r ^ (p / 2 : ℝ) ∈ Ioo 0 (ε ^ (p / 2 : ℝ)) :=
      ⟨Real.rpow_pos_of_pos hr.1 _, Real.rpow_lt_rpow hr.1.le hr.2 (by positivity)⟩
    have hxr : (r ^ (p / 2 : ℝ)) ^ k = r := by
      rw [← Real.rpow_mul hr.1.le, hk, div_mul_div_comm, mul_comm (p : ℝ),
        div_self (by positivity), Real.rpow_one]
    have h5 := hBx _ hx
    rw [hsy _ hx, hxr] at h5
    have hx0 : ((r ^ (p / 2 : ℝ) : ℝ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ofReal_ne_zero.2 hx.1.ne')
    rw [div_pow, ← ofReal_pow, ← norm_pow, h5, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg hx.1.le, ofReal_mul, ofReal_pow, mul_div_mul_left _ _ hx0]
  have hdir : ∀ u : Circle, ∀ r ∈ Ioo 0 ε, y (r * u) / ‖y (r * u)‖ =
      y ((ε / 2 : ℝ) * u) / ‖y ((ε / 2 : ℝ) * u)‖ := fun u r hr => by
    obtain ⟨B, hB⟩ := hray u
    refine eqOn_of_pow_eq (f := fun r : ℝ => y (r * u) / ‖y (r * u)‖) isPreconnected_Ioo ?_ hp' hB
      hr hε2
    intro r hr
    have h1 : ContinuousAt (fun r : ℝ => y (r * u)) r :=
      ContinuousAt.comp (f := fun r : ℝ => (r : ℂ) * u) (hyc _ (hmem u hr).1 (hmem u hr).2)
        (by fun_prop)
    have h2 := norm_ne_zero_iff.2 (hy0 _ (hmem u hr).1 (hmem u hr).2)
    exact (h1.div (continuous_ofReal.continuousAt.comp h1.norm)
      (ofReal_ne_zero.2 h2)).continuousWithinAt
  have hdir' : ∀ u : Circle, ∀ r ∈ Ioo 0 ε, dir (y (r * u)) = dir (y ((ε / 2 : ℝ) * u)) :=
    fun u r hr => Circle.ext <| by
      rw [coe_dir (hy0 _ (hmem u hr).1 (hmem u hr).2),
        coe_dir (hy0 _ (hmem u hε2).1 (hmem u hε2).2), hdir u r hr]
  refine ⟨ε, hε, fun u => dir (y ((ε / 2 : ℝ) * u)), continuous_iff_continuousAt.2 fun u => ?_,
    fun r hr u => ⟨(hεH _ (hmem u hr).1).2.1, ‖y (r * u)‖,
      norm_pos_iff.2 (hy0 _ (hmem u hr).1 (hmem u hr).2), ?_⟩⟩
  · have h1 : ContinuousAt (fun u : Circle => y ((ε / 2 : ℝ) * u)) u :=
      ContinuousAt.comp (f := fun u : Circle => (((ε / 2 : ℝ) : ℂ) * u))
        (hyc _ (hmem u hε2).1 (hmem u hε2).2) (by fun_prop)
    exact ContinuousAt.comp (g := dir) (continuousOn_dir.continuousAt
      (isOpen_ne.mem_nhds (hy0 _ (hmem u hε2).1 (hmem u hε2).2))) h1
  · exact (norm_mul_dir (hy0 _ (hmem u hr).1 (hmem u hr).2)).symm.trans
      (congrArg (fun v : Circle => (‖y (r * u)‖ : ℂ) * v) (hdir' u r hr))

end FurtherTheorems.FibredClass
