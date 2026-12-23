/-
The exterior of a surgered knot as the exterior of an offset tube of the core.
-/
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeUnique
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Offset tubes of the core of a surgery

Let the punctured tube of a knot `C` be glued to that of `K` by a rule that preserves the radius
and let `δ = 1 / √(1 + R)`.  The exterior of the tube of radius `δ` of `K` is homeomorphic to the
exterior of the tube of radius `δ` about a parallel of `C`, by a homeomorphism that is the rule
followed by the translation on the boundary tori.

## Main results

* `FloerLinks.Greene.exists_homeomorph_exterior_of_gluing`
-/

open scoped Manifold ContDiff Topology NNReal
open Metric Set Function

noncomputable section

namespace FloerLinks.Greene

open _root_.Knot

/-- A bijection of the plane that is the translation by `c` on the disc of radius `δ` and the
identity outside that of radius `1 + δ`. -/
theorem exists_bijective_translate {c : ℂ} (hc : ‖c‖ < 1) {δ : ℝ} :
    ∃ φ : ℂ → ℂ, Continuous φ ∧ Bijective φ ∧ (∀ w, 1 + δ ≤ ‖w‖ → φ w = w) ∧
      (∀ w, ‖w‖ ≤ δ → φ w = c + w) ∧ φ '' ball 0 δ = ball c δ := by
  set ρ : ℂ → ℝ := fun w => max 0 (min 1 (1 + δ - ‖w‖)) with hρ
  have hρlip : ∀ w w' : ℂ, |ρ w - ρ w'| ≤ ‖w - w'‖ := by
    intro w w'
    calc |ρ w - ρ w'| ≤ |min 1 (1 + δ - ‖w‖) - min 1 (1 + δ - ‖w'‖)| :=
          (abs_max_sub_max_le_max 0 _ 0 _).trans (by simp)
      _ ≤ |(1 + δ - ‖w‖) - (1 + δ - ‖w'‖)| :=
          (abs_min_sub_min_le_max 1 _ 1 _).trans (by simp)
      _ ≤ ‖w - w'‖ := by
          rw [show 1 + δ - ‖w‖ - (1 + δ - ‖w'‖) = ‖w'‖ - ‖w‖ by ring, abs_sub_comm]
          exact abs_norm_sub_norm_le w w'
  set g : ℂ → ℂ := fun w => (ρ w : ℂ) * c with hg
  have hglip : ∀ w w', ‖g w - g w'‖ ≤ ‖c‖ * ‖w - w'‖ := by
    intro w w'
    rw [hg, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (hρlip w w') (norm_nonneg c)
  have hgc : Continuous g := by simp only [hg, hρ]; fun_prop
  have hbij : Bijective fun w => w + g w := by
    constructor
    · intro w w' h
      have h1 : w - w' = g w' - g w := by linear_combination (h : w + g w = w' + g w')
      have h2 := hglip w' w
      rw [← h1, norm_sub_rev w' w] at h2
      by_contra hne
      have h3 : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      nlinarith
    · intro v
      have hC : ContractingWith ‖c‖₊ fun w => v - g w :=
        ⟨by exact_mod_cast hc, LipschitzWith.of_dist_le_mul fun w w' => by
          rw [dist_eq_norm, dist_eq_norm, show v - g w - (v - g w') = g w' - g w by ring,
            norm_sub_rev]
          exact hglip w w'⟩
      have hfix : v - g (ContractingWith.fixedPoint _ hC) = ContractingWith.fixedPoint _ hC :=
        hC.fixedPoint_isFixedPt
      set w₀ := ContractingWith.fixedPoint _ hC with hw₀
      exact ⟨w₀, show w₀ + g w₀ = v by linear_combination -hfix⟩
  have hin : ∀ w, ‖w‖ ≤ δ → w + g w = c + w := fun w hw => by
    have : ρ w = 1 := by rw [hρ]; simp [min_eq_left (show 1 ≤ 1 + δ - ‖w‖ by linarith)]
    simp [hg, this, add_comm]
  refine ⟨fun w => w + g w, continuous_id.add hgc, hbij, fun w hw => ?_, hin, ?_⟩
  · have : ρ w = 0 := by
      rw [hρ]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [hg, this]
  · refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw
      show w + g w ∈ ball c δ
      rw [mem_ball, dist_eq_norm, hin w hw.le, add_sub_cancel_left]
      exact hw
    · rw [mem_ball, dist_eq_norm] at hv
      exact ⟨v - c, mem_ball_zero_iff.2 hv, (hin _ hv.le).trans (add_sub_cancel c v)⟩

variable {M₀ M : Type*} [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
  [T2Space M₀] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {K : Link (𝓡 3) M₀ 1} {C C' : Link (𝓡 3) M 1}

omit [T2Space M] in
/-- A homeomorphism of the complements that follows a radius-preserving rule carries the punctured
open solid torus of radius `δ` onto that of the same radius. -/
theorem mem_openTube_scale_iff_of_gluing (T : Tube K) (U : Tube C) {n r s : ℤ}
    (hnrs : s * n - r = 1) {Φ : K.complement ≃ₜ (C.carrierᶜ : Set M)}
    (hΦ : ∀ (y : K.complement) (t u θ : ℝ),
      (y : M₀) = T 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      (Φ y : M) = U 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {δ : ℝ} (hδ : δ ≠ 0) (y : K.complement) :
    (y : M₀) ∈ (T.scale δ hδ).openTube ↔ (Φ y : M) ∈ (U.scale δ hδ).openTube := by
  have hR : (s : ℝ) * n - r = 1 := by exact_mod_cast hnrs
  constructor
  · intro hy
    obtain ⟨i, ⟨φ, w⟩, ⟨-, hw⟩, hp⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0, Tube.scale_apply] at hp
    set v := (δ : ℂ) * w
    have hv : v ≠ 0 := by
      intro h0
      rw [h0, T.core] at hp
      exact (K.mem_complement _).1 y.2 0 φ hp
    -- the coordinates of the rule
    set t := (n : ℝ) * φ - Complex.arg v
    have key := hΦ y t (Real.log ‖v‖) (φ - s * t) (by
      rw [← hp]
      refine congrArg (T 0) (Prod.ext (by ring) ?_)
      have harg : (n : ℝ) * (φ - s * t) + r * t = Complex.arg v := by
        linear_combination (norm := (simp only [t]; ring)) -t * hR
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hv)]
      exact (Complex.norm_mul_exp_arg_mul_I v).symm)
    refine mem_iUnion.2 ⟨0, (t, Complex.exp (((φ - s * t : ℝ) : ℂ) * Complex.I) * (‖w‖ : ℂ) *
      ((|δ| / δ : ℝ) : ℂ)), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      simpa [Complex.norm_exp, abs_div, div_self (abs_ne_zero.2 hδ)] using hw
    · rw [key, Tube.scale_apply]
      refine congrArg (U 0) (Prod.ext rfl ?_)
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hv), norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      push_cast
      have : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ
      field_simp
  · intro hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hp⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0, Tube.scale_apply] at hp
    set v := (δ : ℂ) * w
    have hv : v ≠ 0 := by
      intro h0
      rw [h0, U.core] at hp
      exact (Φ y).2 (mem_iUnion.2 ⟨0, mem_range.2 ⟨t, hp⟩⟩)
    set θ := Complex.arg v
    have hne : ∀ p : ℝ × ℂ, p.2 ≠ 0 → T 0 p ∈ K.complement := fun p hp' =>
      (K.mem_complement _).2 fun j t' ht' => by
        rw [← T.core] at ht'
        exact hp' (T.injective ht').2.1.symm
    let z : K.complement := ⟨T 0 (θ + (s : ℝ) * t,
      Complex.exp ((Real.log ‖v‖ : ℂ) + (((n : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)),
      hne _ (Complex.exp_ne_zero _)⟩
    have hz : z = y := by
      refine Φ.injective (Subtype.ext ?_)
      rw [hΦ z t (Real.log ‖v‖) θ rfl, ← hp, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.2 hv), Complex.norm_mul_exp_arg_mul_I]
    refine mem_iUnion.2 ⟨0, (θ + (s : ℝ) * t, Complex.exp ((((n : ℝ) * θ + r * t : ℝ) : ℂ) *
      Complex.I) * (‖w‖ : ℂ) * ((|δ| / δ : ℝ) : ℂ)), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      simpa [Complex.norm_exp, abs_div, div_self (abs_ne_zero.2 hδ)] using hw
    · rw [← hz, Tube.scale_apply]
      refine congrArg (T 0) (Prod.ext rfl ?_)
      show _ = Complex.exp _
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hv), norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      push_cast
      have : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ
      field_simp

/-- The shrinking by `R` carries the unit disc onto the disc of radius `1 / √(1 + R)`. -/
theorem image_radialShrink_ball {R : ℝ} (hR : 0 ≤ R) :
    Knot.radialShrink R '' ball 0 1 = ball 0 (√(1 + R))⁻¹ := by
  have h1 : 0 < 1 + R := by linarith
  have hmem : ∀ w : ℂ, w ∈ ball (0 : ℂ) (√(1 + R))⁻¹ ↔ Complex.normSq w * (1 + R) < 1 := by
    intro w
    rw [mem_ball_zero_iff, ← Real.sqrt_inv, Complex.norm_def,
      Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg w), ← one_div, lt_div_iff₀ h1]
  ext v
  rw [hmem]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_def, ← Real.sqrt_one,
      Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg w)] at hw
    have h2 : 0 < 1 + R * Complex.normSq w := by
      have := mul_nonneg hR (Complex.normSq_nonneg w); linarith
    rw [Knot.normSq_radialShrink hR, div_mul_eq_mul_div, div_lt_one h2]
    nlinarith
  · intro hv
    have h2 : 0 < 1 - R * Complex.normSq v := by nlinarith [Complex.normSq_nonneg v]
    have hn : Complex.normSq (Knot.radialGrow R v) =
        Complex.normSq v / (1 - R * Complex.normSq v) := by
      rw [Knot.radialGrow, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
        inv_pow, Real.sq_sqrt h2.le]
      ring
    refine ⟨Knot.radialGrow R v, ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_def, ← Real.sqrt_one,
        Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg _), hn, div_lt_one h2]
      nlinarith
    · have e : 1 + R * Complex.normSq (Knot.radialGrow R v) = (1 - R * Complex.normSq v)⁻¹ := by
        rw [hn]
        field_simp
        ring
      rw [Knot.radialShrink, e, Knot.radialGrow, smul_smul, Real.sqrt_inv, inv_inv,
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 h2), one_smul]

/-- **The offset.**  The exterior of the tube of radius `δ = 1 / √(1 + R)` of a knot is the
exterior of the tube `(t, w) ↦ U (t, c + w / √(1 + R ‖w‖²))` about a parallel of the core, and on
the boundary torus the homeomorphism is the rule of the surgery. -/
theorem exists_homeomorph_exterior_of_gluing (T : Tube K) (U : Tube C) {n r s : ℤ}
    (hnrs : s * n - r = 1) {Φ : K.complement ≃ₜ (C.carrierᶜ : Set M)}
    (hΦ : ∀ (y : K.complement) (t u θ : ℝ),
      (y : M₀) = T 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      (Φ y : M) = U 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {c : ℂ} (hc : ‖c‖ < 1) {R : ℝ} (hR : 0 ≤ R) (U' : Tube C')
    (hU' : ∀ t w, U' 0 (t, w) = U 0 (t, c + Knot.radialShrink R w))
    {δ : ℝ} (hδ : δ ≠ 0) (hδR : δ = (√(1 + R))⁻¹) :
    ∃ f : ↥(T.scale δ hδ).exterior ≃ₜ ↥U'.exterior,
      ∀ (y : ↥(T.scale δ hδ).exterior) (t θ : ℝ),
        (y : M₀) = (T.scale δ hδ) 0 (θ + (s : ℝ) * t,
          Complex.exp ((((n : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        (f y : M) = U' 0 (t, Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hδ0 : 0 < δ := hδR ▸ inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  obtain ⟨φ, hφc, hφb, hφR, hφin, hφim⟩ := exists_bijective_translate hc (δ := δ)
  have hper : ∀ (i : Fin 1) (t : ℝ) (w : ℂ),
      (fun (_ : Fin 1) (_ : ℝ) => φ) i (t + 2 * Real.pi) w =
        (fun (_ : Fin 1) (_ : ℝ) => φ) i t w := fun _ _ _ => rfl
  obtain ⟨h, hh⟩ := U.exists_homeomorph_fibrePush hper (fun _ => hφc.comp continuous_snd)
    (fun _ _ => hφb) (R := fun _ => 1 + δ) fun _ _ w hw => hφR w hw
  have hhU : ∀ t w, h (U 0 (t, w)) = U 0 (t, φ w) := fun t w => by
    rw [hh, U.fibrePush_apply hper]
  -- the two solid tori
  have hballδ : ∀ w : ℂ, (δ : ℂ) * w ∈ ball (0 : ℂ) δ ↔ w ∈ ball (0 : ℂ) 1 := fun w => by
    simp [abs_of_pos hδ0, mul_lt_iff_lt_one_right hδ0]
  have hU'open : ∀ x, h x ∈ U'.openTube ↔ x ∈ (U.scale δ hδ).openTube := by
    intro x
    constructor
    · intro hxU
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hx⟩ := mem_iUnion.1 hxU
      rw [Subsingleton.elim i 0] at hx
      have h1 : c + Knot.radialShrink R w ∈ φ '' ball 0 δ := by
        rw [hφim, mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff, hδR,
          ← image_radialShrink_ball hR]
        exact mem_image_of_mem _ hw
      obtain ⟨v, hv, hv'⟩ := h1
      rw [hU', ← hv', ← hhU] at hx
      refine mem_iUnion.2 ⟨0, (t, v / δ), ⟨mem_univ _, (hballδ _).1 ?_⟩, ?_⟩
      · rwa [mul_div_cancel₀ v (Complex.ofReal_ne_zero.2 hδ)]
      · rw [Tube.scale_apply, mul_div_cancel₀ v (Complex.ofReal_ne_zero.2 hδ)]
        exact h.injective hx
    · intro hxU
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxU
      rw [Subsingleton.elim i 0]
      have hv := (hballδ w).2 hw
      obtain ⟨z, hz, hz'⟩ : (δ : ℂ) * w ∈ Knot.radialShrink R '' ball 0 1 := by
        rwa [image_radialShrink_ball hR, ← hδR]
      refine mem_iUnion.2 ⟨0, (t, z), ⟨mem_univ _, hz⟩, ?_⟩
      rw [hU', hz', Tube.scale_apply, hhU, hφin _ (mem_ball_zero_iff.1 hv).le]
  -- the exteriors lie in the complements of the cores
  have hsub : ∀ y ∈ (T.scale δ hδ).exterior, y ∈ K.complement := by
    intro y hy
    refine (K.mem_complement _).2 fun i t ht => ?_
    refine hy (mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, ?_⟩)
    rw [Tube.core, ht]
  have hsub' : ∀ y ∈ U'.exterior, h.symm y ∈ (C.carrierᶜ : Set M) := by
    intro y hy hC
    refine hy ?_
    rw [← h.apply_symm_apply y, hU'open]
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hC
    exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, by rw [Tube.core, ht]⟩
  let f : ↥(T.scale δ hδ).exterior ≃ₜ ↥U'.exterior :=
    { toFun := fun y => ⟨h (Φ ⟨y, hsub y y.2⟩ : M), fun hy => y.2
        ((mem_openTube_scale_iff_of_gluing T U hnrs hΦ hδ ⟨y, hsub y y.2⟩).2 ((hU'open _).1 hy))⟩
      invFun := fun y => ⟨(Φ.symm ⟨h.symm y, hsub' y y.2⟩ : M₀), fun hy => y.2 (by
        have := (mem_openTube_scale_iff_of_gluing T U hnrs hΦ hδ _).1 hy
        rw [Φ.apply_symm_apply] at this
        rw [← h.apply_symm_apply (y : M), hU'open]
        exact this)⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨f, fun y t θ hy => ?_⟩
  show h (Φ ⟨y, hsub y y.2⟩ : M) = _
  rw [Tube.scale_apply] at hy
  have key := hΦ ⟨y, hsub y y.2⟩ t (Real.log δ) θ (by
    rw [hy, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hδ0])
  have hz : Knot.radialShrink R (Complex.exp ((θ : ℂ) * Complex.I)) =
      (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Knot.radialShrink, Complex.real_smul, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, hδR]
    simp
  rw [key, hhU, hU', hz, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hδ0, hφin]
  simp [abs_of_pos hδ0]

end FloerLinks.Greene

end
