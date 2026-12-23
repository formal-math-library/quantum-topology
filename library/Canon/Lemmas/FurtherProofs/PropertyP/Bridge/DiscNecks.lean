/-
Necks in the product of a surface and a disc with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoledDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RayPlane

/-!
# Necks around holes

The covering of the product of a surface and a disc with holes contains the neck of the surface
around every hole and, if the number of the holes is odd, near the circle.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_innerNeck`: the necks around the holes.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_outerNeck`: the neck near the circle.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- Products of functions near real numbers have continuous square roots. -/
private theorem exists_continuousOn_sq_eq_prod {X ι : Type*} [TopologicalSpace X] {U : Set X}
    {f : ι → X → ℂ} {x : ι → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, ContinuousOn (f i) U)
    (h : ∀ i ∈ s, ∀ w ∈ U, ‖f i w - x i‖ < |x i|) :
    ∃ b : X → ℂ, ContinuousOn b U ∧ ∀ w ∈ U, b w ^ 2 = ∏ i ∈ s, f i w := by
  have h1 : ∀ i ∈ s, ∃ b : X → ℂ, ContinuousOn b U ∧ ∀ w ∈ U, b w ^ 2 = f i w := fun i hi => by
    have h2 : ∀ w ∈ U, |(f i w).re - x i| < |x i| := fun w hw => by
      simpa using (Complex.abs_re_le_norm (f i w - x i)).trans_lt (h i hi w hw)
    rcases lt_or_ge 0 (x i) with hx | hx
    · refine ⟨fun w => f i w ^ ((2 : ℕ) : ℂ)⁻¹, (hf i hi).cpow_const fun w hw => .inl ?_,
        fun w _ => Complex.cpow_nat_inv_pow _ two_ne_zero⟩
      have h3 := h2 w hw
      rw [abs_of_pos hx] at h3
      linarith [(abs_lt.1 h3).1]
    · refine ⟨fun w => Complex.I * (-f i w) ^ ((2 : ℕ) : ℂ)⁻¹,
        continuousOn_const.mul ((hf i hi).neg.cpow_const fun w hw => .inl ?_), fun w _ => ?_⟩
      · have h3 := h2 w hw
        rw [abs_of_nonpos hx] at h3
        show 0 < (-f i w).re
        rw [Complex.neg_re]
        linarith [(abs_lt.1 h3).2]
      · rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, Complex.I_sq, neg_one_mul, neg_neg]
  choose! b hb hb' using h1
  exact ⟨fun w => ∏ i ∈ s, b i w, continuousOn_finsetProd s hb, fun w hw => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i hi => hb' i hi w hw⟩

namespace SurfaceNeck

variable (K : SurfaceNeck) {m : ℕ} {c : Fin m → ℝ}

/-- Maps of the annulus to the disc with holes lift to the coverings. -/
private theorem exists_neck {γ a : ℂ → ℂ} {r : ℂ → ℝ}
    (h : ∀ z, Real.exp (-1) < ‖z‖ → ‖z‖ < Real.exp 1 → ContDiffAt ℝ ∞ γ z ∧
      (0 < (planeDeriv γ z).det ∧ 0 ≤ (planeDeriv γ z).trace) ∧ (‖γ z‖ < 1 ∧ ∀ i, γ z ≠ c i) ∧
        0 < r z ∧ ∏ i, (γ z - c i) = r z * a z ^ 2 * z)
    (hγ : InjOn γ {0}ᶜ) (ha : ContinuousOn a {z | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1}) :
    ∃ κ : K.piece → K.disc c, Piece.IsPart κ ∧
      Piece.CarriesField κ (fun y => normalField K.normal (K.base y).2)
        (fun x => normalField K.normal (K.discBase c x).2) ∧
      ∀ y, K.discBase c (κ y) = (γ (K.plane y), (K.base y).2) := by
  have h0 : ∀ p ∈ K.region, p.1 ≠ 0 := fun p hp => ne_zero_of_mem hp
  have hA : ∀ i, ∀ p ∈ K.region, 0 < (K.discLabel c i (γ p.1, p.2) *
      conj ((![fun p => a p.1, fun _ => 1] : Fin 2 → ℂ × K → ℂ) i p ^ 2 * K.label i p)).re := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p _ => ?_⟩
    · obtain ⟨-, -, ⟨-, hc⟩, hr, hp'⟩ := h p.1 hp.1 hp.2
      have h1 : K.discLabel c 0 (γ p.1, p.2) * conj (a p.1 ^ 2 * K.label 0 p) =
          (r p.1 * ‖a p.1 ^ 2 * K.label 0 p‖ ^ 2 : ℝ) := by
        push_cast
        rw [← Complex.mul_conj']
        simp only [discLabel, label, Matrix.cons_val_zero, hp']
        ring
      have h2 : a p.1 ^ 2 * K.label 0 p ≠ 0 := by
        have h3 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => sub_ne_zero.2 (hc i)
        rw [hp'] at h3
        exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h3))
          (K.isLabelling.ne_zero 0 p hp)
      refine lt_of_lt_of_eq ?_ (congrArg Complex.re h1).symm
      rw [Complex.ofReal_re]
      have := norm_pos_iff.2 h2
      positivity
    · have h1 := Complex.mul_conj' (K.right p.2)
      rw [K.norm_right] at h1
      simp [discLabel, label, h1]
  obtain ⟨κ, h1, h2, h3⟩ := IsLabelling.exists_map_of_plane (hA := K.isLabelling)
    (hE := finrank_neck) (he := K.isLocalFrameOn) (hA' := K.isLabelling_disc c)
    (hE' := finrank_neck) (he' := K.isLocalFrameOn) (g := fun p : ℂ × K => (γ p.1, p.2))
    (fun p hp => (h p.1 hp.1 hp.2).2.2.1) (B := fun p => planeDeriv γ p.1)
    (s := fun p => normalField K.normal p.2) (s' := fun p => normalField K.normal p.2)
    (c := fun _ => 1) (K.isStableFrame.contMDiff_normalField.comp contMDiff_snd).contMDiffOn
    (fun p _ => K.isStableFrame.normal_mul_self p.2)
    (fun p hp => K.isStableFrame.isPlaneAt (h p.1 hp.1 hp.2).1 p.2)
    (fun p hp q hq hpq =>
      Prod.ext (hγ (h0 p hp) (h0 q hq) (Prod.ext_iff.1 hpq).1) (Prod.ext_iff.1 hpq).2)
    (fun p hp => (h p.1 hp.1 hp.2).2.1.1) contMDiffOn_const (fun _ _ => one_ne_zero)
    (fun p hp => by simpa [complexMatrix_one] using (h p.1 hp.1 hp.2).2.1.2) (fun _ _ => rfl)
    (Fin.forall_fin_two.2 ⟨ha.comp continuousOn_fst fun p hp => hp, continuousOn_const⟩) hA
  exact ⟨κ, h2, h3, h1⟩

/-- **The necks around the holes.** -/
theorem exists_innerNeck {ε : ℝ} (hε : 0 < ε) (hc : ∀ i, |c i| + 4 * ε < 1)
    (hc' : ∀ i j, i ≠ j → 4 * ε < |c i - c j|) (i : Fin m) :
    ∃ κ : K.piece → K.disc c, Piece.IsPart κ ∧
      Piece.CarriesField κ (fun y => normalField K.normal (K.base y).2)
        (fun x => normalField K.normal (K.discBase c x).2) ∧
      ∀ y, K.discBase c (κ y) = (c i + Real.exp (-1) * ε * K.plane y, (K.base y).2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-1) * ε := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ mul_pos (Real.exp_pos _) hε
  have hz : ∀ z : ℂ, ‖z‖ < Real.exp 1 → ‖r * z‖ < ε := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    refine (mul_lt_mul_of_pos_left hz hr0).trans_eq ?_
    rw [hr, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  obtain ⟨a, ha, ha'⟩ := exists_continuousOn_sq_eq_prod (Finset.univ.erase i)
    (U := {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1}) (f := fun j z => c i + r * z - c j)
    (x := fun j => c i - c j) (fun j _ => by fun_prop) fun j hj z hz' => by
      have h1 : (c i : ℂ) + r * z - c j - (c i - c j : ℝ) = r * z := by
        push_cast
        ring
      rw [h1]
      linarith [hz z hz'.2, hc' i j (Finset.ne_of_mem_erase hj).symm]
  obtain ⟨κ, h1, h2, h3⟩ := K.exists_neck (c := c) (γ := fun z => c i + r * z) (a := a)
    (r := fun _ => r) (fun z hz1 hz2 => by
      have h1 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz1)
      have h2 : HasDerivAt (fun z : ℂ => c i + r * z) r z := by
        simpa using ((hasDerivAt_id z).const_mul (r : ℂ)).const_add (c i : ℂ)
      have h3 := hz z hz2
      refine ⟨by fun_prop, ?_, ⟨?_, fun j h => ?_⟩, hr0, ?_⟩
      · rw [planeDeriv_eq_complexMatrix h2]
        refine ⟨?_, ?_⟩
        · rw [det_complexMatrix]
          have := norm_pos_iff.2 (Complex.ofReal_ne_zero.2 hr0.ne')
          positivity
        · simp [complexMatrix, Matrix.trace_fin_two_of, hr0.le]
      · refine (norm_add_le _ _).trans_lt ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [hc i]
      · have h4 : (r * z : ℂ) = (c j - c i : ℝ) := by
          push_cast
          linear_combination h
        by_cases hij : j = i
        · rw [hij, sub_self, Complex.ofReal_zero] at h4
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') h1 h4
        · rw [h4, Complex.norm_real, Real.norm_eq_abs] at h3
          linarith [hc' j i hij]
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← ha' z ⟨hz1, hz2⟩]
        ring)
    (fun z _ w _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') (add_left_cancel h)) ha
  exact ⟨κ, h1, h2, fun y => by rw [h3, hr, Complex.ofReal_mul]⟩

/-- **The neck near the circle.** -/
theorem exists_outerNeck {ε : ℝ} (hε : 0 < ε) (hc : ∀ i, |c i| + 4 * ε < 1) (hm : Odd m) :
    ∃ κ : K.piece → K.disc c, Piece.IsPart κ ∧
      Piece.CarriesField κ (fun y => normalField K.normal (K.base y).2)
        (fun x => normalField K.normal (K.discBase c x).2) ∧
      ∀ y, ∃ r : ℝ, 0 < r ∧ K.discBase c (κ y) = (r * K.plane y, (K.base y).2) ∧
        Real.log ‖r * K.plane y‖ = (Real.log ‖K.plane y‖ - 1) * (ε / 2) := by
  obtain ⟨k, rfl⟩ := hm
  set U : Set ℂ := {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1}
  set γ := rayPlane (ε / 2) (-(ε / 2)) with hγ
  have h0 : ∀ z ∈ U, z ≠ 0 := fun z hz => norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
  have h1 : ∀ z ∈ U, ‖γ z‖ < 1 ∧ ∀ i, |c i| < ‖γ z‖ := fun z hz => by
    have h1 := log_norm_rayPlane (a := ε / 2) (b := -(ε / 2)) (h0 z hz)
    have h2 := norm_pos_iff.2 (rayPlane_ne_zero (a := ε / 2) (b := -(ε / 2)) (h0 z hz))
    have h3 := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 (h0 z hz))).2 hz.1
    have h4 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (h0 z hz))).2 hz.2
    refine ⟨?_, fun i => ?_⟩
    · rw [← Real.log_neg_iff h2, h1]
      nlinarith
    · have h5 : -ε < Real.log ‖γ z‖ := by
        rw [h1]
        nlinarith
      have h6 := (Real.lt_log_iff_exp_lt h2).1 h5
      linarith [Real.add_one_le_exp (-ε), hc i]
  have h2 : ContinuousOn γ U := fun z hz =>
    (contDiffAt_rayPlane (h0 z hz)).continuousAt.continuousWithinAt
  have h3 : ∀ z ∈ U, γ z ≠ 0 := fun z hz => rayPlane_ne_zero (h0 z hz)
  obtain ⟨b, hb, hb'⟩ := exists_continuousOn_sq_eq_prod Finset.univ (U := U)
    (f := fun i z => 1 - c i / γ z) (x := fun _ => 1)
    (fun i _ => continuousOn_const.sub (continuousOn_const.div h2 h3)) fun i _ z hz => by
      rw [Complex.ofReal_one, sub_sub_cancel_left, norm_neg, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_one, div_lt_one (norm_pos_iff.2 (h3 z hz))]
      exact (h1 z hz).2 i
  obtain ⟨κ, h4, h5, h6⟩ := K.exists_neck (c := c) (γ := γ) (a := fun z => γ z ^ k * b z)
    (r := fun z => Real.exp ((ε / 2 - 1) / 2 * Real.log (z.re ^ 2 + z.im ^ 2) + -(ε / 2)))
    (fun z hz1 hz2 => by
      have hz : z ∈ U := ⟨hz1, hz2⟩
      refine ⟨contDiffAt_rayPlane (h0 z hz), planeDeriv_rayPlane (by positivity) (h0 z hz),
        ⟨(h1 z hz).1, fun i h => ?_⟩, Real.exp_pos _, ?_⟩
      · have h4 := (h1 z hz).2 i
        rw [h, Complex.norm_real, Real.norm_eq_abs] at h4
        exact h4.false
      · have h4 : ∏ i, (γ z - c i) = γ z ^ (2 * k + 1) * b z ^ 2 := by
          rw [hb' z hz, ← Fin.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ (h3 z hz)]
        rw [h4, mul_right_comm, ← rayPlane]
        ring) (injOn_rayPlane (by positivity)) ((h2.pow k).mul hb)
  refine ⟨κ, h4, h5, fun y => ⟨_, Real.exp_pos _, h6 y, ?_⟩⟩
  refine (log_norm_rayPlane (plane_ne_zero y)).trans ?_
  ring

end SurfaceNeck

end FurtherProofs.PropertyP
