/-
Links that round a position with straight strands.
-/
import Canon.Lemmas.Kirby.DualHandles.SlideBlend
import Canon.Lemmas.Knot.Reparam
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Links that round a position with straight strands

## Main definitions and results

* `Kirby.DualHandles.arcTimes`
* `Kirby.DualHandles.strandLevel_sub`
* `Kirby.DualHandles.mem_Icc_of_abs_strandLevel_le`
* `Kirby.DualHandles.sq_le_one_of_alpha`
* `Kirby.DualHandles.exists_inverse_angle`
* `Kirby.DualHandles.exists_reparam_circle`
* `Kirby.DualHandles.StrandGaps.arcTimes_props`
* `Kirby.DualHandles.StrandGaps.exists_rounded`
-/

open Real PolyLink Knot Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ} {u u' : Fin (n + 1) → List IntPoint} {strands : List (Strand n)}
  {a b : Strand n → ℝ} {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}

/-- The smooth inverse of an angle that winds once. -/
theorem exists_inverse_angle {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hd : ∀ t, 0 < deriv θ t)
    (h2π : ∀ t, θ (t + 2 * π) = θ t + 2 * π) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * π) = ψ t + 2 * π) ∧ ∀ t, θ (ψ t) = t := by
  have hmono : StrictMono θ := strictMono_of_deriv_pos hd
  have hsurj : Function.Surjective θ := fun y => by
    have hP : Function.Periodic (fun t => θ t - t) (2 * π) := fun t => by
      simp only [h2π]
      ring
    set k : ℤ := ⌊(y - θ 0) / (2 * π)⌋
    have h1 := Int.floor_le ((y - θ 0) / (2 * π))
    have h2 := Int.lt_floor_add_one ((y - θ 0) / (2 * π))
    rw [le_div_iff₀ Real.two_pi_pos] at h1
    rw [div_lt_iff₀ Real.two_pi_pos] at h2
    have e1 := hP.int_mul k 0
    have e2 := hP.int_mul (k + 1) 0
    simp only [zero_add] at e1 e2
    push_cast at e2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (show (k : ℝ) * (2 * π) ≤ ((k : ℝ) + 1) * (2 * π) by nlinarith [Real.two_pi_pos])
      hθ.continuous.continuousOn (show y ∈ Icc (θ ((k : ℝ) * (2 * π))) (θ (((k : ℝ) + 1) * (2 * π)))
        from ⟨by linarith, by linarith⟩)
    exact ⟨t, ht⟩
  set e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective θ hsurj).toHomeomorph
  have he : ∀ t, θ (e.symm t) = t := fun t => e.apply_symm_apply t
  have hs : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (f' := deriv θ) (fun t => (hd t).ne')
    (fun t => (hθ.differentiable (by simp) t).hasDerivAt) hθ
  refine ⟨e.symm, hs, fun t => ?_, fun t => hmono.injective ?_, he⟩
  · have h := ((hθ.differentiable (by simp) _).hasDerivAt).comp t
      ((hs.differentiable (by simp) t).hasDerivAt)
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun x => (he x).symm)
    exact pos_of_mul_pos_right ((h'.unique (hasDerivAt_id t)).symm ▸ one_pos) (hd _).le
  · rw [he, h2π, he]

/-- The first component of a link that is the circle at an angle becomes the circle. -/
theorem exists_reparam_circle {L : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hd : ∀ t, 0 < deriv θ t) (h2π : ∀ t, θ (t + 2 * π) = θ t + 2 * π)
    (h0 : ∀ t, L 0 t = circlePt (θ t)) :
    ∃ L' : Knot.Link 𝓘(ℝ, R3) R3 (n + 1), L.IsotopicB L' ∧ (∀ t, L' 0 t = circlePt t) ∧
      ∀ i t, L' (Fin.succ i) t = L i.succ t := by
  obtain ⟨ψ, hψ, hψd, hψ2π, hψθ⟩ := exists_inverse_angle hθ hd h2π
  set φ : Fin (n + 1) → ℝ → ℝ := Fin.cases ψ fun _ t => t with hφ
  have h1 : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => by
    induction i using Fin.cases with
    | zero => exact hψ
    | succ i => exact contDiff_id
  have h2 : ∀ i t, 0 < deriv (φ i) t := fun i t => by
    induction i using Fin.cases with
    | zero => exact hψd t
    | succ i =>
      simp only [hφ, Fin.cases_succ]
      rw [deriv_id'']
      exact one_pos
  have h3 : ∀ i t, φ i (t + 2 * π) = φ i t + 2 * π := fun i t => by
    induction i using Fin.cases with
    | zero => exact hψ2π t
    | succ i => rfl
  exact ⟨L.reparam φ h1 h2 h3, Knot.Link.isotopic_reparam L φ h1 h2 h3,
    fun t => by simp [hφ, h0, hψθ], fun i t => rfl⟩

/-- The parameters of the first component and those on the strands of level below `7/8`. -/
def arcTimes (strands : List (Strand n)) (a b : Strand n → ℝ) : Fin (n + 1) → Set ℝ :=
  Fin.cases univ fun i => {t | ∃ s ∈ strands, s.comp = i ∧
    ∃ m : ℤ, |strandLevel s.up (a s) (b s) (t - m * (2 * π))| < 7 / 8}

/-- Levels of modulus at most one are on the gap. -/
theorem mem_Icc_of_abs_strandLevel_le {up : Bool} {a b t : ℝ} (hab : a < b)
    (h : |strandLevel up a b t| ≤ 1) : t ∈ Icc a b := by
  have hv : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
    have h' := abs_le.1 h
    unfold strandLevel at h'
    split_ifs at h' <;> constructor <;> linarith [h'.1, h'.2]
  have h0 := (div_nonneg_iff.1 hv.1).resolve_right (by
    rintro ⟨-, h2⟩
    linarith)
  have h1 := (div_le_one (sub_pos.2 hab)).1 hv.2
  exact ⟨by linarith [h0.1], by linarith⟩

/-- The level is affine. -/
theorem strandLevel_sub (up : Bool) (a b x y : ℝ) :
    strandLevel up a b y - strandLevel up a b x =
      (if up then 2 else -2) * ((y - x) / (b - a)) := by
  cases up <;> simp [strandLevel] <;> ring

/-- The square is in the closed disc. -/
theorem sq_le_one_of_alpha (h : IsNormal u strands) (hq : Realises (realLink u) B γ q) (t : ℝ) :
    ‖horiz (q 0 t)‖ ≤ 1 := by
  have hv : ∀ v ∈ u 0, ‖horiz (intPoint v)‖ ≤ 1 := fun v hv => by
    rw [h.alpha] at hv
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_sq_horiz]
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · exact absurd hv List.not_mem_nil
  obtain ⟨c, d, hcd, h1, h2⟩ := (hq.breaks 0).exists_gap t
  have hc := hq.apply_mem hcd.1
  have hd := hq.apply_mem hcd.2.1
  rw [realLink, List.mem_map] at hc hd
  obtain ⟨vc, hvc, ec⟩ := hc
  obtain ⟨vd, hvd, ed⟩ := hd
  rw [hq.apply_of_gap hcd h1 h2.le, ← ec, ← ed]
  set v := (t - c) / (d - c)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (sub_pos.2 hcd.2.2.1).le
  have hv1 : v ≤ 1 := (div_le_one (sub_pos.2 hcd.2.2.1)).2 (by linarith)
  have e : intPoint vc + v • (intPoint vd - intPoint vc) =
      (1 - v) • intPoint vc + v • intPoint vd := by module
  rw [e, horiz_add, horiz_smul, horiz_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hv1), Real.norm_of_nonneg hv0]
  nlinarith [mul_le_mul_of_nonneg_left (hv vc hvc) (sub_nonneg.2 hv1),
    mul_le_mul_of_nonneg_left (hv vd hvd) hv0]

namespace StrandGaps

/-- The chosen parameters are open and invariant under whole periods. -/
theorem arcTimes_props (strands : List (Strand n)) (a b : Strand n → ℝ) (i : Fin (n + 1)) :
    IsOpen (arcTimes strands a b i) ∧
      ∀ (x : ℝ) (k : ℤ), x + k * (2 * π) ∈ arcTimes strands a b i ↔
        x ∈ arcTimes strands a b i := by
  induction i using Fin.cases with
  | zero => exact ⟨isOpen_univ, fun x k => by simp [arcTimes]⟩
  | succ i =>
    simp only [arcTimes, Fin.cases_succ]
    refine ⟨?_, fun x k => ?_⟩
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨s, hs, hc, m, hm⟩ := hx
      filter_upwards [((continuous_strandLevel s.up (a s) (b s)).comp
        (continuous_sub_right ((m : ℝ) * (2 * π)))).abs.continuousAt.eventually_lt
          continuousAt_const hm] with y hy using ⟨s, hs, hc, m, hy⟩
    · simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨s, hs, hc, m, hm⟩
      · refine ⟨s, hs, hc, m - k, ?_⟩
        push_cast
        rwa [show x - ((m : ℝ) - k) * (2 * π) = x + k * (2 * π) - m * (2 * π) by ring]
      · refine ⟨s, hs, hc, m + k, ?_⟩
        push_cast
        rwa [show x + k * (2 * π) - ((m : ℝ) + k) * (2 * π) = x - m * (2 * π) by ring]

/-- **A rounded link.**  Near a path with smooth arcs and a smooth first component there is a link
of the class that keeps the middles of the arcs and the first component. -/
theorem exists_rounded (hu : IsNormal u strands) (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) (hP : (realLink u).Embedded) {F : Strand n → ℝ → R3}
    (hF : StrandArcs strands F) (hFs : ∀ s ∈ strands, ContDiff ℝ ∞ (F s)) {A : ℝ → R3}
    (hAs : ContDiff ℝ ∞ A) (hper : Function.Periodic A (2 * π)) {δ : ℝ} (hδ : 0 < δ)
    (hloc : LocDir A δ)
    (hA : ∀ t, A t 2 = 0 ∧ 9 / 20 ≤ A t 0 ^ 2 + A t 1 ^ 2 ∧ A t 0 ^ 2 + A t 1 ^ 2 < 121 / 25)
    (hAinj : ∀ s t, A s = A t → ∃ k : ℤ, s - t = k * (2 * π))
    {L : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} (hL : NearIso (substitute q strands a b F A) L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ η →
      ∃ L₀ : Knot.Link 𝓘(ℝ, R3) R3 (n + 1), L.IsotopicB L₀ ∧
        (∀ i t, ‖L₀ i t - substitute q strands a b F A i t‖ ≤ ε) ∧
        (∀ i, ∀ t ∈ arcTimes strands a b i, L₀ i t = substitute q strands a b F A i t) ∧
        ∀ i, ∀ t ∉ arcTimes strands a b i,
          L₀ i t = mollify φ (substitute q strands a b F A i) t := by
  have hγ := hq.pos 0
  set p := substitute q strands a b F A with hp
  obtain ⟨ρ₀, hρ₀, ε₀, hε₀, H⟩ := hL
  have hsm : ∀ i, ContDiffOn ℝ ∞ (p i) (arcTimes strands a b i) := fun i => by
    induction i using Fin.cases with
    | zero => exact hAs.contDiffOn
    | succ i =>
      intro x hx
      simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at hx
      obtain ⟨s, hs, rfl, m, hm⟩ := hx
      have hl : ContDiff ℝ ∞ fun y => strandLevel s.up (a s) (b s) (y - m * (2 * π)) := by
        unfold strandLevel
        cases s.up <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
      refine ((((hFs s hs).comp hl).contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hl.continuous.abs.continuousAt.eventually_lt continuousAt_const
        (lt_trans hm (by norm_num : (7 / 8 : ℝ) < 1))] with y hy
      exact hg.substitute_of_mem hq hF hs m
        (mem_Icc_of_abs_strandLevel_le (hg.isGap s hs).2.2.1 hy.le)
  have haff : ∀ i, ∀ x ∈ frontier (arcTimes strands a b i),
      ∃ d, ∀ y, |y - x| < γ / 64 → p i y = p i x + (y - x) • d := fun i x hx => by
    induction i using Fin.cases with
    | zero => simp [arcTimes] at hx
    | succ i =>
      have hcl := frontier_subset_closure hx
      have hx' : x ∉ arcTimes strands a b i.succ := fun h =>
        hx.2 ((arcTimes_props strands a b i.succ).1.interior_eq.symm ▸ h)
      obtain ⟨y₀, hy₀, hy₀d⟩ := Metric.mem_closure_iff.1 hcl (γ / 64) (by linarith)
      rw [Real.dist_eq] at hy₀d
      simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at hy₀ hx'
      obtain ⟨s, hs, rfl, m, hm⟩ := hy₀
      push Not at hx'
      have hlow := hx' s hs rfl m
      have hgap := (hg.isGap s hs).gap_le (hq.breaks _)
      have hd : 0 < b s - a s := sub_pos.2 (hg.isGap s hs).2.2.1
      set ℓ := fun y => strandLevel s.up (a s) (b s) (y - m * (2 * π)) with hℓ
      have hlip : ∀ y z, |y - z| < γ / 64 → |ℓ y - ℓ z| ≤ 1 / 32 := fun y z hyz => by
        simp only [hℓ, strandLevel_sub, sub_sub_sub_cancel_right]
        rw [abs_mul, abs_div, abs_of_pos hd]
        have h1 : |y - z| / (b s - a s) ≤ 1 / 64 := by
          rw [div_le_iff₀ hd]
          linarith
        have h2 : |if s.up then (2 : ℝ) else -2| = 2 := by cases s.up <;> simp
        rw [h2]
        linarith
      have hxl : |ℓ x| ≤ 7 / 8 + 1 / 32 := by
        linarith [abs_sub_abs_le_abs_sub (ℓ x) (ℓ y₀), hlip x y₀ hy₀d,
          show |ℓ y₀| < 7 / 8 from hm]
      have hnear : ∀ y, |y - x| < γ / 64 →
          p s.comp.succ y = vertPoint s.x (ℓ y) := fun y hy => by
        have h1 := hlip y x hy
        have h2 := abs_sub_abs_le_abs_sub (ℓ y) (ℓ x)
        have h3 := abs_sub_abs_le_abs_sub (ℓ x) (ℓ y)
        rw [abs_sub_comm (ℓ x) (ℓ y)] at h3
        have hlow' : 7 / 8 ≤ |ℓ x| := hlow
        rw [hp, hg.substitute_of_mem hq hF hs m
          (mem_Icc_of_abs_strandLevel_le (hg.isGap s hs).2.2.1
            (show |ℓ y| ≤ 1 by linarith))]
        exact hF.eq_vert s hs _ (show 3 / 4 ≤ |ℓ y| by linarith) (show |ℓ y| ≤ 1 by linarith)
      refine ⟨EuclideanSpace.single 2
        (4 / 5 * ((if s.up then 2 else -2) * (b s - a s)⁻¹)), fun y hy => ?_⟩
      rw [hnear y hy, hnear x (by simpa using (by linarith : (0 : ℝ) < γ / 64))]
      have e := strandLevel_sub s.up (a s) (b s) (x - m * (2 * π)) (y - m * (2 * π))
      rw [sub_sub_sub_cancel_right, div_eq_mul_inv] at e
      rcases Bool.eq_false_or_eq_true s.up with hup | hup <;>
        simp only [hup, if_true, if_false, Bool.false_eq_true] at e ⊢ <;>
        refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [vertPoint, hℓ, hup] <;>
        linear_combination (4 / 5 : ℝ) * e
  obtain ⟨η, hη, Hη⟩ := Knot.Link.exists_isNear_eqOn
    (hg.continuous_substitute hq hF hAs.continuous) (periodic_substitute hq hper)
    (lt_min hδ (by linarith : (0 : ℝ) < γ / 8)) (hg.injective_substitute hu hq hP hF hA hAinj)
    (hg.locDir_substitute hq hP hF hloc) (fun i => (arcTimes_props strands a b i).1)
    (fun i x => by simpa using (arcTimes_props strands a b i).2 x 1) hsm
    (by linarith : (0 : ℝ) < γ / 64) haff hρ₀ (lt_min hε₀ hε)
  refine ⟨η, hη, fun φ hφ => ?_⟩
  obtain ⟨L₀, hn, h1, h2⟩ := Hη φ hφ
  exact ⟨L₀, (H L₀ (hn.mono le_rfl (min_le_left _ _))).symm,
    fun i t => (hn.1 i t).trans (min_le_right _ _), h1, h2⟩

end StrandGaps

end Kirby.DualHandles

end
