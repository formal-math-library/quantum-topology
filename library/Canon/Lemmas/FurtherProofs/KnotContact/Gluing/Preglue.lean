/-
Pieces that fit are glued to one map.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DefectSize
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.GluedNorm

/-!
# Pregluing

Pieces that fit are joined on the necks to one map, which is as near to being holomorphic as they
are.

## Main definitions

* `KnotContact.Gluing.IsJoined`: a map that is joined from others, and near them on the necks.

## Main results

* `KnotContact.Gluing.IsJoined.isGluedMap`: joined maps of pieces are glued.
* `KnotContact.Gluing.exists_isGluedMap`: the glued map.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone fibreScaling relDist)
open ScaledHalfPlane (area mapsTo_affine mul_sub_div_add scale scale_le)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- The map `u` is `D` away from the points `x i` and the map `E i` at the scale `lam i` near them,
with its covectors multiplied by `c i`.  In between it is near both, up to `τ i`. -/
structure IsJoined {ι : Type*} (L : Set Phase) (D : ℂ → Phase) (E : ι → ℂ → Phase)
    (x lam c τ : ι → ℝ) (R r Λ : ℝ) (u : ℂ → Phase) : Prop where
  eq_outer : ∀ z : ℂ, (∀ i, Real.exp 1 * √(lam i) ≤ ‖z - x i‖) → u z = D z
  eq_inner : ∀ i, ∀ z : ℂ, Real.exp 1 * ‖z - x i‖ ≤ √(lam i) →
    u z = scaleFibre (c i) (E i ((z - x i) / lam i))
  contDiffWithinAt : ∀ i, ∀ z ∈ upperHalf, R * lam i < ‖z - x i‖ → ‖z - x i‖ < r →
    ContDiffWithinAt ℝ ∞ u upperHalf z
  boundary : ∀ i, ∀ s : ℝ, R * lam i < |s - x i| → |s - x i| < r → u s ∈ L
  outer : ∀ i, ∀ z ∈ upperHalf, Real.exp (-Λ) * √(lam i) < ‖z - x i‖ → ‖z - x i‖ < r →
    jetDist ‖z - x i‖ D u z ≤ τ i
  inner : ∀ i, ∀ z ∈ upperHalf, ‖z - x i‖ < Real.exp Λ * √(lam i) →
    jetDist ‖z - x i‖ (fun z => scaleFibre (c i) (E i ((z - x i) / lam i))) u z ≤ τ i

theorem jetDist_two_mul_le {y u : ℂ → Phase} {r : ℝ} {z : ℂ} :
    jetDist (2 * r) y u z ≤ 2 * jetDist r y u z := by
  have := Compactness.relDist_nonneg (u z) (y z)
  unfold jetDist
  linarith

/-- Maps on discs about the points `x i` are put into one map. -/
theorem exists_eq_on_discs {ι : Type*} {x : ι → ℝ} {r : ℝ}
    (hx : ∀ i j, i ≠ j → 2 * r ≤ ‖(x i - x j : ℂ)‖) (D : ℂ → Phase) (v : ι → ℂ → Phase) :
    ∃ u : ℂ → Phase, (∀ i, ∀ z : ℂ, ‖z - x i‖ < r → u z = v i z) ∧
      ∀ z : ℂ, (∀ i, r ≤ ‖z - x i‖) → u z = D z := by
  classical
  refine ⟨fun z => if h : ∃ i, ‖z - x i‖ < r then v h.choose z else D z, fun i z hz => ?_,
    fun z hz => dif_neg fun ⟨i, hi⟩ => hi.not_ge (hz i)⟩
  have h : ∃ i, ‖z - x i‖ < r := ⟨i, hz⟩
  dsimp only
  rw [dif_pos h]
  by_cases hi : h.choose = i
  · rw [hi]
  have h1 := norm_sub_le (z - x i) (z - x h.choose)
  rw [sub_sub_sub_cancel_left] at h1
  linarith [hx _ _ hi, h.choose_spec]

section
variable {ι U Q : Type*} [Fintype ι] {U' Q' : ι → Type*} {V : ι → ℂ → Phase} {κ : ι → ℝ}

/-- The maps of pieces that fit are joined. -/
theorem exists_isJoined (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    (hV : ∀ i, IsConicMap L (V i) (κ i)) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (C Λ : ℝ)
    (hΛ : 1 ≤ Λ) :
    ∃ lam₀ K : ι → ℝ, (∀ i, 0 < lam₀ i) ∧ (∀ i, 0 ≤ K i) ∧
      ∀ (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i)) (x a a' lam c : ι → ℝ),
      IsBoundedMap L P₀.marks C P₀.map → (∀ i, IsBoundedMap L (P i).marks C (P i).map) →
      IsNest P₀ P x r C → HasNecks P₀ P x V a a' r C ε →
      (∀ i, 0 < lam i ∧ lam i < lam₀ i ∧ c i = a i / a' i * lam i ^ κ i) →
      (∀ i, Real.exp Λ * √(lam i) < r) →
      ∃ u : ℂ → Phase, IsJoined L P₀.map (fun i => (P i).map) x lam c (fun i => K i * √(lam i) ^ ε)
        |C| r Λ u := by
  choose lam₀ hlam₀ K hK hneck using fun i =>
    exists_neck_near hL hN (hV i) hr hε C Λ (abs_nonneg C)
  refine ⟨lam₀, K, hlam₀, hK, fun P₀ P x a a' lam c hb hb' hnest hn hlam hsmall => ?_⟩
  have hX (i : ι) {z : ℂ} (h1 : z ≠ x i) (h2 : ‖z - x i‖ < r) : z ∉ P₀.marks := fun h => by
    linarith [hnest.apart i z h h1]
  have hY (i : ι) {z : ℂ} (h : |C| < ‖z‖) : z ∉ (P i).marks := fun h1 =>
    h.not_ge ((hnest.norm_le_marks i z h1).trans (le_abs_self C))
  have hs (s : ℝ) (i : ι) : ‖(s - x i : ℂ)‖ = |s - x i| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  choose v h1 h2 h3 h4 h5 h6 using fun i => hneck i P₀.map (P i).map (x i) (a i) (a' i) (lam i)
    (hn.pos i).1 (hn.pos i).2 (hb.contDiffOn.mono fun z hz => ⟨hz.1, hX i hz.2.1 hz.2.2⟩)
    (fun s h1 h2 => hb.boundary s (hX i (Complex.ofReal_injective.ne h1) (by rwa [hs])))
    (hn.outer i) ((hb' i).contDiffOn.mono fun z hz => ⟨hz.1, hY i hz.2⟩)
    (fun s h => (hb' i).boundary s (hY i (by rwa [Complex.norm_real, Real.norm_eq_abs])))
    (fun z hz h => hn.inner i z hz ((le_abs_self C).trans_lt h)) (hlam i).1 (hlam i).2.1
  obtain ⟨u, hu, hu'⟩ := exists_eq_on_discs (x := x) (r := r) (fun i j hij => by
    have := hnest.apart j (x i) (hnest.mem i) fun h =>
      hij (hnest.injective (Complex.ofReal_injective h))
    linarith) P₀.map v
  have hu2 (i : ι) {z : ℂ} (hz : ‖z - x i‖ < r) : u =ᶠ[𝓝[upperHalf] z] v i := by
    have h : ∀ᶠ w : ℂ in 𝓝 z, ‖w - x i‖ < r :=
      (by fun_prop : Continuous fun w : ℂ => ‖w - x i‖).continuousAt.eventually_lt_const hz
    exact nhdsWithin_le_nhds (h.mono fun w hw => hu i w hw)
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases h : ∀ i, r ≤ ‖z - x i‖
    · exact hu' z h
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [hu i z hi, h1 i z (hz i)]
  · intro i z hz
    have h7 : ‖z - x i‖ < r := by
      refine lt_of_le_of_lt ?_ (hsmall i)
      have h8 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h9 : 1 ≤ Real.exp Λ := Real.one_le_exp (zero_le_one.trans hΛ)
      nlinarith [norm_nonneg (z - x i), Real.sqrt_nonneg (lam i)]
    rw [hu i z h7, h2 i z hz, (hlam i).2.2]
  · intro i z hz h7 h8
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ (hu2 i h8) (hu i z h8)
    refine (h3 i z ⟨hz, h7, h8⟩).mono_of_mem_nhdsWithin ?_
    have h : ∀ᶠ w : ℂ in 𝓝 z, |C| * lam i < ‖w - x i‖ ∧ ‖w - x i‖ < r :=
      ((by fun_prop : Continuous fun w : ℂ => ‖w - x i‖).continuousAt.eventually_const_lt h7).and
        ((by fun_prop : Continuous fun w : ℂ => ‖w - x i‖).continuousAt.eventually_lt_const h8)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with w h1 h2 using ⟨h1, h2⟩
  · intro i s h7 h8
    rw [hu i s (by rwa [hs])]
    exact h4 i s h7 h8
  · intro i z hz h7 h8
    rw [jetDist_congr hz (hu2 i h8) .rfl]
    exact h5 i z hz h7 h8
  · intro i z hz h7
    rw [jetDist_congr hz (hu2 i (h7.trans (hsmall i))) .rfl, (hlam i).2.2]
    exact h6 i z hz h7

namespace IsJoined
variable {D : ℂ → Phase} {E : ι → ℂ → Phase} {x lam c τ : ι → ℝ} {n : ℕ} {C r Λ : ℝ} {u : ℂ → Phase}
  {X : Finset ℂ} {Y : ι → Finset ℂ} (h : IsJoined L D E x lam c τ |C| r Λ u)

include h

theorem eventuallyEq_outer {z : ℂ} (hz : ∀ i, Real.exp 1 * √(lam i) < ‖z - x i‖) : u =ᶠ[𝓝 z] D := by
  have h1 : ∀ᶠ w : ℂ in 𝓝 z, ∀ i, Real.exp 1 * √(lam i) < ‖w - x i‖ := eventually_all.2 fun i =>
    (by fun_prop : Continuous fun w : ℂ => ‖w - x i‖).continuousAt.eventually_const_lt (hz i)
  exact h1.mono fun w hw => h.eq_outer w fun i => (hw i).le

omit [Fintype ι] in
theorem eventuallyEq_inner {i : ι} {z : ℂ} (hz : Real.exp 1 * ‖z - x i‖ < √(lam i)) :
    u =ᶠ[𝓝 z] fun z => scaleFibre (c i) (E i ((z - x i) / lam i)) := by
  have h1 : ∀ᶠ w : ℂ in 𝓝 z, Real.exp 1 * ‖w - x i‖ < √(lam i) :=
    (by fun_prop : Continuous fun w : ℂ =>
      Real.exp 1 * ‖w - x i‖).continuousAt.eventually_lt_const hz
  exact h1.mono fun w hw => h.eq_inner i w hw.le

omit h in
/-- The parts of the plane. -/
theorem cases (hn : IsMarkNest X Y x lam n C r) (z : ℂ) :
    (∀ i, Real.exp 1 * √(lam i) < ‖z - x i‖) ∨ ∃ i, Real.exp 1 * ‖z - x i‖ < √(lam i) ∨
      |C| * lam i < ‖z - x i‖ ∧ ‖z - x i‖ < r := by
  by_cases h1 : ∀ i, Real.exp 1 * √(lam i) < ‖z - x i‖
  · exact .inl h1
  push Not at h1
  obtain ⟨i, hi⟩ := h1
  refine .inr ⟨i, (lt_or_ge _ _).imp_right fun h2 => ⟨?_, hi.trans_lt (hn.sqrt_lt_radius i)⟩⟩
  have h3 := Real.sqrt_pos.2 (hn.pos i)
  have h4 := hn.mul_le_sqrt i
  rw [abs_of_nonneg ((abs_nonneg _).trans (hn.abs_le i))]
  refine lt_of_mul_lt_mul_left (a := 2 * Real.exp 1) ?_ (by positivity)
  linarith

theorem contDiffOn (hn : IsMarkNest X Y x lam n C r) (hD : ContDiffOn ℝ ∞ D (upperHalf \ X))
    (hE : ∀ i, ContDiffOn ℝ ∞ (E i) (upperHalf \ Y i)) :
    ContDiffOn ℝ ∞ u (upperHalf \ gluedMarks X Y x lam) := by
  intro z hz
  refine ContDiffWithinAt.mono ?_ sdiff_subset
  obtain h1 | ⟨i, h1 | h1⟩ := cases hn z
  · refine ContDiffWithinAt.congr_of_eventuallyEq ?_
      (nhdsWithin_le_nhds (h.eventuallyEq_outer h1)) (h.eventuallyEq_outer h1).self_of_nhds
    have hzX : z ∉ X := fun h2 => hz.2 (mem_gluedMarks.2 (.inl ⟨h2, fun i h3 => by
      have h4 := h1 i
      rw [h3, sub_self, norm_zero] at h4
      exact h4.not_ge (by positivity)⟩))
    exact (hD z ⟨hz.1, hzX⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
      (X.finite_toSet.isClosed.isOpen_compl.mem_nhds hzX))
  · refine ContDiffWithinAt.congr_of_eventuallyEq ?_
      (nhdsWithin_le_nhds (h.eventuallyEq_inner h1)) (h.eventuallyEq_inner h1).self_of_nhds
    have hl := hn.pos i
    have hzY : (z - x i) / lam i ∉ Y i := fun h2 => hz.2 (mem_gluedMarks.2 (.inr ⟨i, _, h2,
      (mul_sub_div_add hl _ _).symm⟩))
    have h2 : ContDiffWithinAt ℝ ∞ (E i) upperHalf ((z - x i) / lam i) :=
      (hE i _ ⟨mapsTo_affine hl (x i) hz.1, hzY⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
        ((Y i).finite_toSet.isClosed.isOpen_compl.mem_nhds hzY))
    have h3 : ContDiffWithinAt ℝ ∞ (fun w : ℂ => (w - x i) / lam i) upperHalf z := by fun_prop
    exact (fibreScaling _).contDiff.contDiffAt.comp_contDiffWithinAt z
      (h2.comp z h3 (mapsTo_affine hl (x i)))
  · exact h.contDiffWithinAt i z hz.1 h1.1 h1.2

theorem mem (hL : IsLagrangianCone L) (hn : IsMarkNest X Y x lam n C r) (hc : ∀ i, 0 < c i)
    (hD : ∀ s : ℝ, (s : ℂ) ∉ X → D s ∈ L) (hE : ∀ i, ∀ s : ℝ, (s : ℂ) ∉ Y i → E i s ∈ L) {s : ℝ}
    (hs : (s : ℂ) ∉ gluedMarks X Y x lam) : u s ∈ L := by
  obtain h1 | ⟨i, h1 | h1⟩ := cases hn s
  · rw [(h.eventuallyEq_outer h1).self_of_nhds]
    refine hD s fun h2 => hs (mem_gluedMarks.2 (.inl ⟨h2, fun i h3 => ?_⟩))
    have h4 := h1 i
    rw [h3, sub_self, norm_zero] at h4
    exact h4.not_ge (by positivity)
  · rw [(h.eventuallyEq_inner h1).self_of_nhds]
    refine hL.scale_mem _ ?_ _ (hc i)
    have hl := hn.pos i
    have h2 := hE i ((s - x i) / lam i) fun h2 => hs (mem_gluedMarks.2 (.inr ⟨i, _, h2, by
      push_cast
      exact (mul_sub_div_add hl _ _).symm⟩))
    push_cast at h2
    exact h2
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h.boundary i s h1.1 h1.2

theorem jetDist_outer_le (hn : IsMarkNest X Y x lam n C r) {z : ℂ} (hz : z ∈ upperHalf)
    (hzX : z ∉ X) (hΛ : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) :
    jetDist (scale X z) D u z = 0 ∨
      ∃ i, ‖z - x i‖ ≤ Real.exp 1 * √(lam i) ∧ jetDist (scale X z) D u z ≤ τ i := by
  by_cases h1 : ∀ i, Real.exp 1 * √(lam i) < ‖z - x i‖
  · rw [jetDist_congr hz (nhdsWithin_le_nhds (h.eventuallyEq_outer h1)) .rfl, jetDist_self]
    exact .inl rfl
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have h2 : z ≠ x i := fun h2 => hzX (h2 ▸ hn.mem i)
    exact .inr ⟨i, hi, (jetDist_mono (scale_le (hn.mem i) h2)).trans
      (h.outer i z hz (hΛ i) (hi.trans_lt (hn.sqrt_lt_radius i)))⟩

omit [Fintype ι] in
theorem jetDist_inner_le (hn : IsMarkNest X Y x lam n C r) (hc : ∀ i, 0 < c i) (hτ : ∀ i, 0 ≤ τ i)
    (hE : ∀ i, ContDiffOn ℝ ∞ (E i) (upperHalf \ Y i)) (hr : ∀ i, Real.exp Λ * √(lam i) < r) (i : ι)
    {ζ : ℂ} (hζ : ζ ∈ upperHalf) (hζY : ζ ∉ Y i) (hΛ : √(lam i) * ‖ζ‖ < Real.exp Λ) :
    jetDist (scale (Y i) ζ) (E i) (fun z => scaleFibre (c i)⁻¹ (u (x i + lam i * z))) ζ ≤
      2 * τ i := by
  have hl := hn.pos i
  have hs := Real.sqrt_pos.2 hl
  set z : ℂ := x i + lam i * ζ with hz
  have hz1 : z - x i = lam i * ζ := add_sub_cancel_left _ _
  have hz2 : (z - x i) / lam i = ζ := by
    rw [hz1, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')]
  have hz3 : ‖z - x i‖ = lam i * ‖ζ‖ := by
    rw [hz1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hm : MapsTo (fun w : ℂ => x i + lam i * w) upperHalf upperHalf := fun w hw => by
    have : 0 ≤ lam i * w.im := mul_nonneg hl.le hw
    simpa [upperHalf] using this
  have hzU : z ∈ upperHalf := hm hζ
  have hsc (w : Phase) : scaleFibre (c i)⁻¹ (scaleFibre (c i) w) = w := by
    rw [scaleFibre_scaleFibre, inv_mul_cancel₀ (hc i).ne']
    simp [scaleFibre]
  by_cases h1 : Real.exp 1 * ‖z - x i‖ < √(lam i)
  · have h2 : (fun z : ℂ => scaleFibre (c i)⁻¹ (u (x i + lam i * z))) =ᶠ[𝓝[upperHalf] ζ] E i := by
      have h3 : ContinuousAt (fun z : ℂ => x i + lam i * z) ζ := by fun_prop
      refine nhdsWithin_le_nhds ((h3.eventually (h.eventuallyEq_inner h1)).mono fun w hw => ?_)
      change scaleFibre _ (u _) = _
      rw [hw, hsc, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')]
    rw [jetDist_congr hζ h2 .rfl, jetDist_self]
    linarith [hτ i]
  rw [not_lt, hz3] at h1
  have h2 : ‖z - x i‖ < Real.exp Λ * √(lam i) := by
    rw [hz3]
    nth_rw 1 [← Real.mul_self_sqrt hl.le]
    nlinarith
  have h3 : 0 < ‖ζ‖ := by
    refine norm_pos_iff.2 fun h4 => ?_
    rw [h4, norm_zero, mul_zero, mul_zero] at h1
    exact h1.not_gt hs
  have hC : C < ‖ζ‖ := by
    have h4 := hn.mul_le_sqrt i
    have h5 : 2 * C ≤ ‖ζ‖ := by
      refine le_of_mul_le_mul_left (a := Real.exp 1 * lam i) ?_ (by positivity)
      linarith
    linarith [(abs_nonneg _).trans (hn.abs_le i)]
  have hC0 : |C| = C := abs_of_nonneg ((abs_nonneg _).trans (hn.abs_le i))
  have hu : DifferentiableWithinAt ℝ u upperHalf z := by
    refine (h.contDiffWithinAt i z hzU ?_ (h2.trans (hr i))).differentiableWithinAt (by simp)
    rw [hz3, hC0, mul_comm]
    exact mul_lt_mul_of_pos_left hC hl
  have hu' : DifferentiableWithinAt ℝ (fun w : ℂ => scaleFibre (c i)⁻¹ (u (x i + lam i * w)))
      upperHalf ζ :=
    (fibreScaling (c i)⁻¹).differentiableAt.comp_differentiableWithinAt ζ
      (hu.comp ζ (by fun_prop) hm)
  have hE' : DifferentiableWithinAt ℝ (E i) upperHalf ζ :=
    ((hE i ζ ⟨hζ, hζY⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((Y i).finite_toSet.isClosed.isOpen_compl.mem_nhds hζY))
  have h4 := jetDist_comp_affine (r := ‖z - x i‖) (y := E i)
    (u := fun w => scaleFibre (c i)⁻¹ (u (x i + lam i * w))) (hc i) hl (x i) hzU
    (by rwa [hz2]) (by rwa [hz2])
  have h5 : (fun w : ℂ => scaleFibre (c i) (scaleFibre (c i)⁻¹
      (u (x i + lam i * ((w - x i) / lam i))))) = u := by
    ext1 w
    rw [scaleFibre_scaleFibre, mul_inv_cancel₀ (hc i).ne', add_comm, mul_sub_div_add hl]
    simp [scaleFibre]
  rw [h5, hz2] at h4
  have h6 : ‖z - x i‖ / lam i = ‖ζ‖ := by rw [hz3, mul_div_cancel_left₀ _ hl.ne']
  rw [h6] at h4
  obtain ⟨b, hb⟩ := hn.nonempty_inner i
  have h7 : scale (Y i) ζ ≤ 2 * ‖ζ‖ := by
    have h8 := scale_le hb fun h8 : ζ = b => hζY (h8 ▸ hb)
    linarith [norm_sub_le ζ b, hn.norm_le i b hb]
  refine (jetDist_mono h7).trans ((jetDist_two_mul_le).trans ?_)
  rw [← h4]
  linarith [h.inner i z hzU h2]

end IsJoined

/-- Maps of pieces that are joined are glued. -/
theorem IsJoined.isGluedMap {P₀ : Piece U Q} {P : ∀ i, Piece (U' i) (Q' i)} {x lam c τ : ι → ℝ}
    {n : ℕ} {C r Λ η δ : ℝ} {T : Target} {u : ℂ → Phase}
    (h : IsJoined L P₀.map (fun i => (P i).map) x lam c τ |C| r Λ u) (hL : IsLagrangianCone L)
    (hn : IsMarkNest P₀.marks (fun i => (P i).marks) x lam n C r) (hc : ∀ i, 0 < c i)
    (hr : ∀ i, Real.exp Λ * √(lam i) < r) (hb : IsBoundedMap L P₀.marks C P₀.map)
    (hb' : ∀ i, IsBoundedMap L (P i).marks C (P i).map) (hη : 0 ≤ η)
    (hτ : ∀ i, 0 ≤ τ i ∧ 2 * τ i ≤ η)
    (hag : AgreeAlong P₀.target T P₀.map
      {z ∈ upperHalf \ P₀.marks | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖})
    (hag' : ∀ i, AgreeAlong (P i).target (T.scale (c i)) (P i).map
      {z ∈ upperHalf \ (P i).marks | √(lam i) * ‖z‖ < Real.exp Λ}) :
    IsGluedMap L P₀ P x lam c r C Λ η δ T u := by
  refine ⟨h.contDiffOn hn hb.contDiffOn fun i => (hb' i).contDiffOn,
    fun t ht => h.mem hL hn hc hb.boundary (fun i => (hb' i).boundary) ht,
    fun z hz => h.eq_outer z fun i => (hn.sqrt_lt_radius i).le.trans (hz i), fun i z hz => ?_,
    fun z hz hz' => ?_, hag, fun i z hz hz' => (h.jetDist_inner_le hn hc (fun i => (hτ i).1)
      (fun i => (hb' i).contDiffOn) hr i hz.1 hz.2 hz').trans (hτ i).2, hag'⟩
  · have hl := hn.pos i
    have h1 : (x i + lam i * z - x i : ℂ) = lam i * z := add_sub_cancel_left _ _
    have h2 := h.eq_inner i (x i + lam i * z) (by
      have h2 := hn.mul_le_sqrt i
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
      have h3 : Real.exp 1 * (lam i * ‖z‖) ≤ Real.exp 1 * (lam i * C) := by gcongr
      have h4 : 0 ≤ Real.exp 1 * (lam i * ‖z‖) := by positivity
      linarith)
    rwa [h1, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')] at h2
  · obtain h1 | ⟨i, -, h1⟩ := h.jetDist_outer_le hn hz.1 hz.2 hz'
    · exact h1.le.trans hη
    · linarith [hτ i]

/-- The scales at which pieces are glued. -/
private theorem exists_small {K : ι → ℝ} {lam₁ : ι → ℝ} (hlam₁ : ∀ i, 0 < lam₁ i) (C K' : ℝ)
    {r δ ε Λ η s : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hε : δ < ε) (hη : 0 < η) (hs : 0 < s) :
    ∃ lam₀ > 0, ∀ i l, 0 < l → l < lam₀ → l < lam₁ i ∧ 2 * Real.exp 1 * C * √l < 1 ∧ C * l < r ∧
      Real.exp Λ * √l < r ∧ K i * √l ^ ε < η ∧ K' * (K i * √l ^ (ε - δ)) < s := by
  have h0 {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f) (hf0 : f 0 = 0) (hb : 0 < b) :
      ∀ᶠ l in 𝓝[>] (0 : ℝ), f l < b :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt_const (by rwa [hf0]))
  have hp {p : ℝ} (hp : 0 < p) : Continuous fun l : ℝ => √l ^ p :=
    Real.continuous_sqrt.rpow_const fun _ => .inr hp.le
  have hp0 {p : ℝ} (hp : 0 < p) : √0 ^ p = 0 := by
    rw [Real.sqrt_zero, Real.zero_rpow hp.ne']
  have hd : 0 < ε - δ := sub_pos.2 hε
  have h (i : ι) : ∀ᶠ l in 𝓝[>] (0 : ℝ), l < lam₁ i ∧ 2 * Real.exp 1 * C * √l < 1 ∧ C * l < r ∧
      Real.exp Λ * √l < r ∧ K i * √l ^ ε < η ∧ K' * (K i * √l ^ (ε - δ)) < s := by
    filter_upwards [h0 continuous_id rfl (hlam₁ i),
      h0 (Real.continuous_sqrt.const_mul (2 * Real.exp 1 * C)) (by simp) one_pos,
      h0 (continuous_const_mul C) (mul_zero C) hr,
      h0 (Real.continuous_sqrt.const_mul (Real.exp Λ)) (by simp) hr,
      h0 ((hp (hδ.trans hε)).const_mul (K i)) (by rw [hp0 (hδ.trans hε), mul_zero]) hη,
      h0 (((hp hd).const_mul (K i)).const_mul K') (by rw [hp0 hd, mul_zero, mul_zero]) hs]
      with l h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨lam₀, h1, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 h)
  exact ⟨lam₀, h1, fun i l h3 h4 => h2 ⟨h3, h4⟩ i⟩

end

/-- **Pieces that fit are glued to one map** at all small scales.  It is as near to being
holomorphic as the pieces, up to an error that tends to zero with the scales. -/
theorem exists_isGluedMap (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    {ι U Q : Type} [Fintype ι] [DecidableEq ι] [DecidableEq U] {U' Q' : ι → Type}
    [∀ i, DecidableEq (U' i)] {V : ι → ℂ → Phase} {κ : ι → ℝ} (hV : ∀ i, IsConicMap L (V i) (κ i))
    (n : ℕ) (C : ℝ) {r δ ε Λ η s : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hε : δ < ε) (hΛ : 1 < Λ)
    (hη : 0 < η) (hs : 0 < s) :
    ∃ lam₀ > 0, ∃ C' : ℝ, ∀ (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i)) (x a a' lam c : ι → ℝ)
        (T : Target) (s₀ : ℝ) (s' : ι → ℝ),
      P₀.target ∈ 𝒯 → (∀ i, (P i).target ∈ 𝒯) → T ∈ 𝒯 →
      ScaledHalfPlane.IsMarking P₀.marks → (∀ i, ScaledHalfPlane.IsMarking (P i).marks) →
      P₀.marks.card ≤ n → (∀ i, (P i).marks.card ≤ n) →
      IsBoundedMap L P₀.marks C P₀.map → (∀ i, IsBoundedMap L (P i).marks C (P i).map) →
      IsNest P₀ P x r C → HasNecks P₀ P x V a a' r C ε →
      (∀ i, 0 < lam i ∧ lam i < lam₀ ∧ c i = a i / a' i * lam i ^ κ i) →
      0 ≤ s₀ → (∀ i, 0 ≤ s' i) →
      AgreeAlong P₀.target T P₀.map
        {z ∈ upperHalf \ P₀.marks | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} →
      (∀ i, AgreeAlong (P i).target (T.scale (c i)) (P i).map
        {z ∈ upperHalf \ (P i).marks | √(lam i) * ‖z‖ < Real.exp Λ}) →
      eLpNorm (defect N P₀.target.acs P₀.marks P₀.map) 4 (area P₀.marks (endWeight P₀.marks δ δ)) ≤
        ENNReal.ofReal s₀ →
      (∀ i, eLpNorm (defect N (P i).target.acs (P i).marks (P i).map) 4
        (area (P i).marks (endWeight (P i).marks δ 0)) ≤ ENNReal.ofReal (lam i ^ δ * s' i)) →
      ∃ u : ℂ → Phase, IsGluedMap L P₀ P x lam c r C Λ η δ T u ∧
        eLpNorm (defect N T.acs (P₀.glue P x lam δ T u).marks u) 4
          (area (P₀.glue P x lam δ T u).marks (endWeight (P₀.glue P x lam δ T u).marks δ δ)) ≤
          ENNReal.ofReal (C' * (s₀ + ∑ i, s' i) + s) := by
  obtain ⟨lam₁, K, hlam₁, hK, hjoin⟩ := exists_isJoined (U := U) (Q := Q) (U' := U') (Q' := Q')
    hL hN hV hr (hδ.trans hε) C Λ hΛ.le
  obtain ⟨A₁, hA₁, hA₁'⟩ := exists_norm_defect_le h𝒯 hN C (k := 2 * √n) (by positivity)
  obtain ⟨A₂, hA₂, hA₂'⟩ := exists_norm_defect_affine_le h𝒯 hN C (k := √n) (by positivity)
  obtain ⟨K', hK', hnorm⟩ := exists_eLpNorm_glued_le (ι := ι) n C hr hδ.le (A₁ + A₂) (by positivity)
  obtain ⟨lam₀, hlam₀, hsmall⟩ := exists_small (K := K) hlam₁ C K' (η := min (η / 2) (1 / 2))
    (s := s / (Fintype.card ι + 1)) (Λ := Λ) hr hδ hε (by positivity) (by positivity)
  refine ⟨lam₀, hlam₀, K', fun P₀ P x a a' lam c T s₀ s' hT₀ hT' hT hX hY hXn hYn hb hb' hnest hneck
    hlam hs₀ hs' hag hag' hd hd' => ?_⟩
  have hsm (i : ι) := hsmall i (lam i) (hlam i).1 (hlam i).2.1
  obtain ⟨u, hu⟩ := hjoin P₀ P x a a' lam c hb hb' hnest hneck
    (fun i => ⟨(hlam i).1, (hsm i).1, (hlam i).2.2⟩) fun i => (hsm i).2.2.2.1
  have hexp : Real.exp 1 < Real.exp Λ := Real.exp_lt_exp.2 hΛ
  have hn : IsMarkNest P₀.marks (fun i => (P i).marks) x lam n C r :=
    { nonempty := hX.1
      nonempty_inner := fun i => (hY i).1
      card_le := hXn
      card_inner_le := hYn
      norm_le := hnest.norm_le_marks
      injective := hnest.injective
      mem := hnest.mem
      abs_le := hnest.abs_le
      apart := hnest.apart
      pos := fun i => (hlam i).1
      small := fun i => (hsm i).2.1.le
      le_radius := fun i => (hsm i).2.2.1.le
      sqrt_lt_radius := fun i => lt_of_le_of_lt (by gcongr) (hsm i).2.2.2.1 }
  have hc (i : ι) : 0 < c i := by
    rw [(hlam i).2.2]
    exact mul_pos (div_pos (hneck.pos i).1 (hneck.pos i).2) (Real.rpow_pos_of_pos (hlam i).1 _)
  have hτ (i : ι) : 0 ≤ K i * √(lam i) ^ ε := mul_nonneg (hK i) (by positivity)
  refine ⟨u, hu.isGluedMap hL hn hc (fun i => (hsm i).2.2.2.1) hb hb' hη.le (fun i => ⟨hτ i, by
    linarith [(hsm i).2.2.2.2.1.trans_le (min_le_left _ _)]⟩) hag hag', ?_⟩
  refine (hnorm P₀.marks (fun i => (P i).marks) x lam (fun i => K i * √(lam i) ^ ε) _
    (defect N P₀.target.acs P₀.marks P₀.map)
    (fun i => defect N (P i).target.acs (P i).marks (P i).map) hn hτ ?_ ?_).trans ?_
  · intro z hz hzX hzg hS
    have hΛ' (i : ι) : Real.exp (-Λ) * √(lam i) < ‖z - x i‖ := by
      have h1 : Real.exp (-Λ) * Real.exp 1 < 1 := by
        rw [← Real.exp_add]
        exact Real.exp_lt_one_iff.2 (by linarith)
      have h2 := hS i
      have h3 := Real.exp_pos (-Λ)
      have h4 := Real.sqrt_pos.2 (hlam i).1
      have h5 : 0 < ‖z - x i‖ := by
        by_contra h5
        nlinarith [Real.exp_pos 1]
      nlinarith
    have key (τ : ℝ) (h1 : jetDist (scale P₀.marks z) P₀.map u z ≤ τ) (h2 : τ ≤ 1 / 2) :=
      hA₁' _ hT₀ T hT P₀.marks (gluedMarks P₀.marks (fun i => (P i).marks) x lam) P₀.map u z τ
        (hb.fibre_ne_zero z ⟨hz, hzX⟩) (hb.norm_le z ⟨hz, hzX⟩) (hb.gradient_le z ⟨hz, hzX⟩)
        (hag z ⟨⟨hz, hzX⟩, hΛ'⟩ _ (by simp [relDist])) (hn.scale_outer hzX hzg hS).1 h1 h2
    have h0 (i : ι) : 0 ≤ (neckAnnulus x lam i).indicator (fun _ => K i * √(lam i) ^ ε) z :=
      indicator_nonneg (fun _ _ => hτ i) z
    have h1 := norm_nonneg (defect N P₀.target.acs P₀.marks P₀.map z)
    obtain h2 | ⟨i, hi, h2⟩ := hu.jetDist_outer_le hn hz hzX hΛ'
    · refine (key 0 h2.le (by norm_num)).trans ?_
      have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h0 i
      rw [add_zero]
      exact mul_le_mul (le_add_of_nonneg_right hA₂) (le_add_of_nonneg_right h3) h1 (by positivity)
    · refine (key _ h2 ((hsm i).2.2.2.2.1.le.trans (min_le_right _ _))).trans ?_
      have h3 := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
      rw [indicator_of_mem (show z ∈ neckAnnulus x lam i from ⟨hS i, hi⟩)] at h3
      exact mul_le_mul (le_add_of_nonneg_right hA₂) (add_le_add le_rfl h3)
        (add_nonneg h1 (hτ i)) (by positivity)
  · intro i z hz hzg hz'
    have hl := (hlam i).1
    set ζ : ℂ := (z - x i) / lam i with hζ
    have hζY : ζ ∉ (P i).marks := fun h2 => hzg (mem_gluedMarks.2 (.inr ⟨i, _, h2,
      (mul_sub_div_add hl _ _).symm⟩))
    have hζU : ζ ∈ upperHalf \ (P i).marks := ⟨mapsTo_affine hl (x i) hz, hζY⟩
    have hs1 := Real.sqrt_pos.2 hl
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    have hz1 : ‖z - x i‖ < √(lam i) := by nlinarith [norm_nonneg (z - x i)]
    have hJ : (P i).target.acs ((P i).map ζ) = (T.scale (c i)).acs ((P i).map ζ) := by
      refine hag' i ζ ⟨hζU, ?_⟩ ((P i).map ζ) (by simp [relDist])
      rw [hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, mul_div_assoc',
        div_lt_iff₀ hl]
      nth_rw 2 [← Real.mul_self_sqrt hl.le]
      refine (mul_lt_mul_of_pos_left hz1 hs1).trans_le (le_mul_of_one_le_left (by positivity) ?_)
      exact (he.trans hexp).le
    have hd : DifferentiableWithinAt ℝ (P i).map upperHalf ζ :=
      (((hb' i).contDiffOn ζ hζU).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ ((P i).marks.finite_toSet.isClosed.isOpen_compl.mem_nhds hζY))
    have hzr : ‖z - x i‖ ≤ r :=
      (hz1.le.trans (le_mul_of_one_le_left hs1.le he.le)).trans (hn.sqrt_lt_radius i).le
    exact (hA₂' _ (hT' i) T hT (P i).marks _ (P i).map u z (c i) (lam i) (x i) hz (hc i) hl
      ((hb' i).fibre_ne_zero ζ hζU) ((hb' i).norm_le ζ hζU) hd hJ (hn.scale_inner hzg hzr).1
      (nhdsWithin_le_nhds (hu.eventuallyEq_inner hz'))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) (norm_nonneg _))
  have h1 (i : ι) : ENNReal.ofReal (K i * √(lam i) ^ ε * √(lam i) ^ (-δ)) +
      ENNReal.ofReal (lam i ^ (-δ)) * eLpNorm (defect N (P i).target.acs (P i).marks (P i).map) 4
        (area (P i).marks (endWeight (P i).marks δ 0)) ≤
      ENNReal.ofReal (K i * √(lam i) ^ (ε - δ) + s' i) := by
    have hl := (hlam i).1
    rw [mul_assoc, ← Real.rpow_add (Real.sqrt_pos.2 hl), ← sub_eq_add_neg,
      ENNReal.ofReal_add (mul_nonneg (hK i) (by positivity)) (hs' i)]
    refine add_le_add le_rfl ((mul_le_mul' le_rfl (hd' i)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add hl, neg_add_cancel,
      Real.rpow_zero, one_mul]
  refine (mul_le_mul' le_rfl (add_le_add hd (Finset.sum_le_sum fun i _ => h1 i))).trans ?_
  have h2 (i : ι) : 0 ≤ K i * √(lam i) ^ (ε - δ) := mul_nonneg (hK i) (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (h2 i) (hs' i),
    ← ENNReal.ofReal_add hs₀ (Finset.sum_nonneg fun i _ => add_nonneg (h2 i) (hs' i)),
    ← ENNReal.ofReal_mul hK']
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : K' * ∑ i, K i * √(lam i) ^ (ε - δ) ≤ s := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hsm i).2.2.2.2.2.le).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  rw [Finset.sum_add_distrib]
  linarith

end KnotContact.Gluing
