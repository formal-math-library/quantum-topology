/-
The kernel of `∂̄` is holomorphic in both points.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Kernel

/-!
# The kernel as a function of both points

The kernel of `∂̄` for a factor of automorphy is holomorphic in both points, with the simple pole on
the diagonal, and automorphic in both.

## Main definitions

* `FurtherTheory.Faithful.IsAcyclicFactor`, `FurtherTheory.Faithful.IsDbarKernel`

## Main results

* `FurtherTheory.Faithful.IsAcyclicFactor.exists_isDbarKernel`: existence;
* `FurtherTheory.Faithful.IsDbarKernel.differentiableAt` and
  `FurtherTheory.Faithful.IsDbarKernel.exists_differentiableAt`: the kernel is holomorphic in both
  points, with the pole on the diagonal;
* `FurtherTheory.Faithful.IsDbarKernel.moebius_right`: it is automorphic in the second point.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {u : ℂ → A} {z w : ℂ} {S : ℂ → ℂ → A}

/-- The residues of an automorphic function at the points of an orbit. -/
theorem IsAutomorphic.hasResidue_of_moebius (hu : IsAutomorphic ι j u)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) {γ : Γ}
    {c : A} (h : HasResidue u (moebius (ι γ) w) c) :
    HasResidue u w ((deriv (moebius (ι γ)) w)⁻¹ • (j γ w * c)) := by
  obtain ⟨B, hB, huB⟩ := h
  have hn := isOpen_upperHalfPlaneSet.mem_nhds hw
  set f : ℂ → ℂ := fun y => (ι γ 1 0 : ℂ) * y + (ι γ 1 1 : ℂ) with hf
  have hf0 : ∀ y ∈ upperHalfPlaneSet, f y ≠ 0 := fun y hy => denom_moebius_ne_zero _ hy
  have h1 : ∀ᶠ y in 𝓝 w, DifferentiableAt ℂ (fun y => (f y * f w) • (j γ y * c)) y := by
    filter_upwards [isOpen_upperHalfPlaneSet.eventually_mem hw] with y hy
    have hjy := (hj γ).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hy)
    have hfy : DifferentiableAt ℂ f y := by fun_prop
    exact (hfy.mul_const _).smul (hjy.mul_const c)
  obtain ⟨C, hC, huC⟩ := hasResidue_inv_smul h1
  have e1 : (deriv (moebius (ι γ)) w)⁻¹ = f w * f w := by
    rw [(hasDerivAt_moebius _ hw).deriv, inv_inv, sq]
  refine ⟨fun y => C y + j γ y * B (moebius (ι γ) y), hC.add (((hj γ).analyticAt hn).mul
    (hB.comp ((differentiableOn_halfPlane_moebius _).analyticAt hn))), ?_⟩
  filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hw).eventually huB, huC,
    mem_nhdsWithin_of_mem_nhds hn] with y h2 h3 hy
  rw [← hu γ y hy, h2, mul_add, ← add_assoc, e1, ← h3, moebius_sub_moebius _ hy hw, inv_div,
    div_eq_inv_mul, mul_smul, mul_smul_comm, mul_smul_comm]

/-- A holomorphic factor of automorphy for a free action with compact quotient such that there are
no holomorphic forms but zero, neither of the factor nor of its dual. -/
structure IsAcyclicFactor (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) : Prop where
  isFactor : IsFactor ι j
  differentiableOn : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet
  isProperCocompact : IsProperCocompact ι
  eq_one_of_fixed : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1
  hasNoForm : HasNoForm ι j
  hasNoDualForm : HasNoDualForm ι j

/-- **The kernel of `∂̄`**: for every point `w` the automorphic function with a simple pole of
residue one at the orbit of `w`; on the orbit it is zero. -/
structure IsDbarKernel (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (S : ℂ → ℂ → A) : Prop where
  isPoleForm : ∀ w ∈ upperHalfPlaneSet, IsPoleForm ι j w 1 fun z => S z w
  orbit : ∀ γ, ∀ w ∈ upperHalfPlaneSet, S (moebius (ι γ) w) w = 0

namespace IsAcyclicFactor

/-- A factor as a constant family. -/
theorem isFactorFamily (h : IsAcyclicFactor ι j) :
    IsFactorFamily (univ : Set ℝ) 0 (fun _ => ι) (fun γ _ => moebius (ι γ)) fun γ _ => j γ :=
  h.isFactor.isFactorFamily h.differentiableOn h.isProperCocompact

/-- **The kernel exists.** -/
theorem exists_isDbarKernel [ProperSpace A] (h : IsAcyclicFactor ι j) :
    ∃ S, IsDbarKernel ι j S := by
  classical
  have h1 : ∀ w ∈ upperHalfPlaneSet, ∃ u, IsPoleForm ι j w 1 u := fun w hw => by
    obtain ⟨K, hK⟩ := h.isFactorFamily.exists_isLocalKernel h.eq_one_of_fixed
      h.hasNoDualForm hw
    exact ⟨K (0, w), hK.eventually.self_of_nhdsWithin (by simp)⟩
  choose! u hu using h1
  refine ⟨fun z w => if ∀ γ, moebius (ι γ) w ≠ z then u w z else 0,
    fun w hw => ⟨fun γ z hz => ?_, fun z hz hne => ?_, ?_⟩, fun γ w _ => if_neg fun h => h γ rfl⟩
  · have h2 : (∀ δ, moebius (ι δ) w ≠ moebius (ι γ) z) ↔ ∀ δ, moebius (ι δ) w ≠ z := by
      refine ⟨fun h δ e => h (γ * δ) ?_, fun h δ e => h (γ⁻¹ * δ) ?_⟩
      · rw [map_mul, moebius_mul _ _ hw, e]
      · rw [map_mul, moebius_mul _ _ hw, e, map_inv, moebius_inv_moebius _ hz]
    by_cases h3 : ∀ δ, moebius (ι δ) w ≠ z
    · rw [if_pos (h2.2 h3), if_pos h3, (hu w hw).isAutomorphic γ z hz]
    · rw [if_neg (mt h2.1 h3), if_neg h3, mul_zero]
  · refine ((hu w hw).differentiableAt z hz hne).congr_of_eventuallyEq ?_
    filter_upwards [eventually_forall_moebius_ne_nhds h.isProperCocompact hw hz hne] with y hy
    exact if_pos hy.2
  · refine (hu w hw).hasResidue.congr ?_
    filter_upwards [eventually_moebius_ne h.isProperCocompact hw hw] with y hy
    exact (if_pos fun γ e => hy.2 γ⁻¹ (by rw [← e, map_inv, moebius_inv_moebius _ hw])).symm

/-- Near a pair of points that are not translates of each other but by the unit element, different
points are not translates of each other. -/
theorem eventually_moebius_ne_of_ne (h : IsAcyclicFactor ι j) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hne : ∀ γ ≠ 1, moebius (ι γ) w ≠ z) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.1 ≠ p.2 → ∀ γ, moebius (ι γ) p.2 ≠ p.1 := by
  have h1 := h.isFactorFamily.eventually_moebius_ne hw hz hne
  have hc : ContinuousAt (fun p : ℂ × ℂ => (((0 : ℝ), p.2), p.1)) (z, w) := by fun_prop
  rw [univ_prod_univ, univ_prod_univ, nhdsWithin_univ] at h1
  have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.2 ∈ upperHalfPlaneSet :=
    continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.eventually_mem hw)
  filter_upwards [hc.eventually h1, h3] with p hp hpU hp' γ
  by_cases hγ : γ = 1
  · rw [hγ, map_one, moebius_one hpU]
    exact hp'.symm
  · exact hp γ hγ

/-- The pairs of points that are not translates of each other form an open set. -/
theorem eventually_moebius_ne (h : IsAcyclicFactor ι j) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) w ≠ z) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), ∀ γ, moebius (ι γ) p.2 ≠ p.1 := by
  have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.1 ≠ p.2 :=
    (continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).1
      (by simpa [moebius_one hw, eq_comm] using hne 1)
  filter_upwards [h.eventually_moebius_ne_of_ne hz hw fun γ _ => hne γ, h2] with p hp hp'
    using hp hp'

end IsAcyclicFactor

namespace IsDbarKernel

/-- **The kernel is smooth in both points**, off the orbits. -/
theorem contDiffAt [ProperSpace A] (hS : IsDbarKernel ι j S) (h : IsAcyclicFactor ι j)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) w ≠ z) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => S p.1 p.2) (z, w) := by
  have h1 := (h.isFactorFamily.isSmoothWithin_kernel h.eq_one_of_fixed h.hasNoDualForm
    (S := fun _ => S) (Eventually.of_forall fun _ => hS.isPoleForm)
    (Eventually.of_forall fun _ => h.hasNoForm) hw hz hne).contDiffAt (by simp)
  have hc : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (((0 : ℝ), p.2), p.1)) (z, w) := by fun_prop
  exact h1.comp (z, w) hc

/-- Up to the pole the kernel is smooth in both points near the diagonal. -/
theorem exists_contDiffAt [ProperSpace A] (hS : IsDbarKernel ι j S) (h : IsAcyclicFactor ι j)
    (hw : w ∈ upperHalfPlaneSet) : ∃ B : ℂ × ℂ → A, ContDiffAt ℝ ∞ B (w, w) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (w, w), p.1 ≠ p.2 → S p.1 p.2 = (p.1 - p.2)⁻¹ • 1 + B p := by
  obtain ⟨B, hB, hSB⟩ := h.isFactorFamily.exists_isSmoothWithin_kernel h.eq_one_of_fixed
    h.hasNoDualForm (S := fun _ => S) (Eventually.of_forall fun _ => hS.isPoleForm)
    (Eventually.of_forall fun _ => h.hasNoForm) hw
  have hc : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (((0 : ℝ), p.2), p.1)) (w, w) := by fun_prop
  rw [univ_prod_univ, univ_prod_univ, nhdsWithin_univ] at hSB
  exact ⟨fun p => B ((0, p.2), p.1), hB.comp (w, w) hc,
    (hc.continuousAt.eventually hSB).mono fun p hp hne => hp hne.symm⟩

/-- **The kernel is holomorphic in the second point.** -/
theorem dzbar_snd [ProperSpace A] (hS : IsDbarKernel ι j S) (h : IsAcyclicFactor ι j)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) w ≠ z) :
    dzbar (fun v => S z v) w = 0 := by
  classical
  set T : ℂ → A := fun y => if ∀ γ, moebius (ι γ) w ≠ y then dzbar (fun v => S y v) w else 0
  have hT : ∀ {y}, (∀ γ, moebius (ι γ) w ≠ y) → T y = dzbar (fun v => S y v) w := fun hy =>
    if_pos hy
  have hn := isOpen_upperHalfPlaneSet.mem_nhds hw
  have hd : ∀ y ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ y) →
      DifferentiableAt ℝ (fun v => S y v) w := fun y hy hne =>
    ((hS.contDiffAt h hy hw hne).differentiableAt (by simp)).comp w (f := fun v : ℂ => (y, v))
      (by fun_prop)
  have h1 : IsAutomorphic ι j T := fun γ y hy => by
    have h2 : (∀ δ, moebius (ι δ) w ≠ moebius (ι γ) y) ↔ ∀ δ, moebius (ι δ) w ≠ y := by
      refine ⟨fun h δ e => h (γ * δ) ?_, fun h δ e => h (γ⁻¹ * δ) ?_⟩
      · rw [map_mul, moebius_mul _ _ hw, e]
      · rw [map_mul, moebius_mul _ _ hw, e, map_inv, moebius_inv_moebius _ hy]
    by_cases h3 : ∀ δ, moebius (ι δ) w ≠ y
    · rw [hT h3, hT (h2.2 h3), ← dzbar_mul (differentiableAt_const (j γ y))
        (hd _ (moebius_mem _ hy) (h2.2 h3))]
      refine (dz_congr ?_).2
      filter_upwards [hn] with v hv using (hS.isPoleForm v hv).isAutomorphic γ y hy
    · exact (congrArg (j γ y * ·) (if_neg (mt h2.1 h3))).trans ((mul_zero _).trans (if_neg h3).symm)
  have h2 : ∀ y ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ y) → DifferentiableAt ℂ T y :=
    fun y hy hne => by
    refine (differentiableAt_dzbar_snd (hS.contDiffAt h hy hw hne) ?_).congr_of_eventuallyEq ?_
    · have hU : ∀ᶠ p : ℂ × ℂ in 𝓝 (y, w), p.1 ∈ upperHalfPlaneSet ∧ p.2 ∈ upperHalfPlaneSet :=
        (continuousAt_fst.eventually (isOpen_upperHalfPlaneSet.eventually_mem hy)).and
          (continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.eventually_mem hw))
      filter_upwards [h.eventually_moebius_ne hy hw hne, hU] with p hp hpU
      exact dzbar_eq_zero_of_differentiableAt
        ((hS.isPoleForm p.2 hpU.2).differentiableAt p.1 hpU.1 hp)
    · filter_upwards [eventually_forall_moebius_ne_nhds h.isProperCocompact hw hy hne] with x hx
      exact hT hx.2
  have h3 : HasResidue T w 0 := by
    obtain ⟨B, hB, hSB⟩ := hS.exists_contDiffAt h hw
    have t : Tendsto (fun y : ℂ => (y, w)) (𝓝 w) (𝓝 (w, w)) := Continuous.tendsto (by fun_prop) w
    have h4 : ∀ᶠ y in 𝓝[≠] w, y ∈ upperHalfPlaneSet ∧ ∀ γ, moebius (ι γ) w ≠ y :=
      (Faithful.eventually_moebius_ne h.isProperCocompact hw hw).mono fun y hy =>
        ⟨hy.1, fun γ e => hy.2 γ⁻¹ (by rw [← e, map_inv, moebius_inv_moebius _ hw])⟩
    have h5 : ∀ᶠ y in 𝓝[≠] w, dzbar (fun v => B (y, v)) w = T y := by
      filter_upwards [(t.eventually (eventually_eventually_nhds.2 hSB)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin, h4] with y hy hyw hy4
      have hc : Tendsto (fun v : ℂ => (y, v)) (𝓝 w) (𝓝 (y, w)) := Continuous.tendsto (by fun_prop) w
      have h6 : DifferentiableAt ℂ (fun v => (y - v)⁻¹ • (1 : A)) w :=
        (((differentiableAt_id).const_sub y).inv (sub_ne_zero.2 hyw)).smul_const _
      have h7 : (fun v => B (y, v)) =ᶠ[𝓝 w] fun v => S y v - (y - v)⁻¹ • (1 : A) := by
        filter_upwards [hc.eventually hy, isOpen_ne.eventually_mem (Ne.symm hyw)] with v hv hvy
        rw [hv (Ne.symm hvy), add_sub_cancel_left]
      rw [(dz_congr h7).2, dzbar_sub (hd y hy4.1 hy4.2) (h6.restrictScalars ℝ),
        dzbar_eq_zero_of_differentiableAt h6, sub_zero, hT hy4.2]
    refine (hasResidue_of_continuousAt (f := fun y => dzbar (fun v => B (y, v)) w) ?_ ?_).congr h5
    · simp only [smul_zero, sub_zero]
      exact ContinuousAt.comp (f := fun y : ℂ => (y, w)) (x := w)
        (continuousAt_dzbar_prod (hB.of_le (by simp))).2 t
    · filter_upwards [eventually_eventually_nhdsWithin.2 h5, h4, self_mem_nhdsWithin]
        with y hy hy4 hyw
      refine (h2 y hy4.1 hy4.2).congr_of_eventuallyEq ?_
      rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hyw)] at hy
  rw [← hT hne]
  exact h1.eq_zero_of_hasResidue h.differentiableOn h.hasNoForm (fun y hy => h1.hasResidue_zero
    h.differentiableOn h.isProperCocompact hw h2 h3 hy) hz (h2 z hz hne).continuousAt

/-- **The kernel is holomorphic in both points**, off the orbits. -/
theorem differentiableAt [ProperSpace A] (hS : IsDbarKernel ι j S) (h : IsAcyclicFactor ι j)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) w ≠ z) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => S p.1 p.2) (z, w) :=
  differentiableAt_prod_of_dzbar_eq_zero ((hS.contDiffAt h hz hw hne).differentiableAt (by simp))
    (dzbar_eq_zero_of_differentiableAt ((hS.isPoleForm w hw).differentiableAt z hz hne))
    (hS.dzbar_snd h hz hw hne)

/-- **The pole of the kernel on the diagonal.** -/
theorem exists_differentiableAt [ProperSpace A] (hS : IsDbarKernel ι j S)
    (h : IsAcyclicFactor ι j) (hw : w ∈ upperHalfPlaneSet) : ∃ B : ℂ × ℂ → A,
      (∀ᶠ p in 𝓝 (w, w), DifferentiableAt ℂ B p) ∧
        ∀ᶠ p : ℂ × ℂ in 𝓝 (w, w), p.1 ≠ p.2 → S p.1 p.2 = (p.1 - p.2)⁻¹ • 1 + B p := by
  obtain ⟨B, hB, hSB⟩ := hS.exists_contDiffAt h hw
  refine ⟨B, eventually_differentiableAt_of_ne (hB.of_le (by simp)) ?_, hSB⟩
  have hU : ∀ᶠ p : ℂ × ℂ in 𝓝 (w, w), p.1 ∈ upperHalfPlaneSet ∧ p.2 ∈ upperHalfPlaneSet :=
    (continuousAt_fst.eventually (isOpen_upperHalfPlaneSet.eventually_mem hw)).and
      (continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.eventually_mem hw))
  filter_upwards [hU, eventually_eventually_nhds.2 hSB, h.eventually_moebius_ne_of_ne hw hw
    fun γ hγ e => hγ (h.eq_one_of_fixed γ w hw e)]
    with p hpU hp hpo hne
  have h0 : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1 - p.2) p := by fun_prop
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹ • (1 : A)) p :=
    (h0.inv (sub_ne_zero.2 hne)).smul_const _
  refine ((hS.differentiableAt h hpU.1 hpU.2 (hpo hne)).sub h1).congr_of_eventuallyEq ?_
  filter_upwards [hp, (continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).1 hne] with q hq hq'
  exact (sub_eq_of_eq_add' (hq hq')).symm

/-- **The kernel is automorphic in the second point.** -/
theorem moebius_right (hS : IsDbarKernel ι j S) (h : IsAcyclicFactor ι j) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    S z (moebius (ι γ) w) = (deriv (moebius (ι γ)) w)⁻¹ • (S z w * j γ w) := by
  have e1 : ∀ {y}, (∀ δ, moebius (ι δ) w ≠ y) → ∀ δ, moebius (ι δ) (moebius (ι γ) w) ≠ y :=
    fun hy δ => by rw [← moebius_mul _ _ hw, ← map_mul]; exact hy _
  by_cases hne : ∀ δ, moebius (ι δ) w ≠ z
  · have hγw := moebius_mem (ι γ) hw
    set L : A →L[ℂ] A := (deriv (moebius (ι γ)) w)⁻¹ • (ContinuousLinearMap.mul ℂ A).flip (j γ w)
    have hL : ∀ a, L a = (deriv (moebius (ι γ)) w)⁻¹ • (a * j γ w) := fun a => rfl
    have h1 : IsAutomorphic ι j fun y => S y (moebius (ι γ) w) - L (S y w) := fun δ y hy => by
      have e3 := (hS.isPoleForm _ hγw).isAutomorphic δ y hy
      have e4 := (hS.isPoleForm w hw).isAutomorphic δ y hy
      beta_reduce at e3 e4 ⊢
      rw [mul_sub, e3, hL, hL, mul_smul_comm, ← mul_assoc, e4]
    have h2 : ∀ y ∈ upperHalfPlaneSet, (∀ δ, moebius (ι δ) w ≠ y) →
        DifferentiableAt ℂ (fun y => S y (moebius (ι γ) w) - L (S y w)) y := fun y hy hne =>
      ((hS.isPoleForm _ hγw).differentiableAt y hy (e1 hne)).sub
        (L.differentiableAt.comp y ((hS.isPoleForm w hw).differentiableAt y hy hne))
    have h3 : HasResidue (fun y => S y (moebius (ι γ) w) - L (S y w)) w 0 := by
      have := ((hS.isPoleForm _ hγw).isAutomorphic.hasResidue_of_moebius h.differentiableOn hw
        (hS.isPoleForm _ hγw).hasResidue).sub ((hS.isPoleForm w hw).hasResidue.clm L)
      rwa [hL, mul_one, one_mul, sub_self] at this
    exact sub_eq_zero.1 (h1.eq_zero_of_hasResidue h.differentiableOn h.hasNoForm
      (fun y hy => h1.hasResidue_zero h.differentiableOn h.isProperCocompact hw h2 h3 hy) hz
        (h2 z hz hne).continuousAt)
  · push Not at hne
    obtain ⟨δ, rfl⟩ := hne
    have e2 : moebius (ι δ) w = moebius (ι (δ * γ⁻¹)) (moebius (ι γ) w) := by
      rw [← moebius_mul _ _ hw, ← map_mul, inv_mul_cancel_right]
    rw [hS.orbit δ w hw, e2, hS.orbit _ _ (moebius_mem _ hw), zero_mul, smul_zero]

end IsDbarKernel

end FurtherTheory.Faithful

end
