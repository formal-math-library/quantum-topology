/-
Lemmas only: plane vectors on the surface of a cut ball with zeros at points of the curves.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseJumps
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CutBallAngle
import Mathlib.Topology.Order.ExtendFrom

/-!
# Angles of plane vectors with zeros

A continuous field of plane vectors on the surface of a body that is cut into a ball by discs may
vanish at one point of each of the curves of the discs. If it turns around this point and along the
curve in a controlled way, it has an angle that is continuous off the zeros, up to integers which
belong to the curves.

## Main results

* `FurtherProofs.KuperbergFramed.exists_angle_of_zeros`: the angle.
-/

open Set Filter Metric BorderedFloer.Gluing Kuperberg
open scoped Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A map of the circle to itself has a logarithm if it has one off the base point, with the same
limit on both sides. -/
theorem exists_log_circle {v : Circle → Circle} (hv : Continuous v) {u : ℝ → ℝ} {A : ℝ}
    (hu : ContinuousOn u (Ioo 0 (2 * π))) (h0 : Tendsto u (𝓝[>] 0) (𝓝 A))
    (h1 : Tendsto u (𝓝[<] (2 * π)) (𝓝 A))
    (huv : ∀ τ ∈ Ioo 0 (2 * π), v (Circle.exp τ) = Circle.exp (u τ)) :
    ∃ θ : Circle → ℝ, Continuous θ ∧ ∀ z, v z = Circle.exp (θ z) := by
  have hπ := Real.two_pi_pos
  have : Fact (0 < 2 * π) := ⟨hπ⟩
  have hθc := (AddCircle.liftIco_zero_continuous (by
    rw [eq_lim_at_left_extendFrom_Ioo hπ h0, eq_lim_at_right_extendFrom_Ioo hπ h1])
      (continuousOn_Icc_extendFrom_Ioo hu h0 h1)).comp AddCircle.homeomorphCircle'.symm.continuous
  refine ⟨_, hθc, fun z => ?_⟩
  set θ := AddCircle.liftIco (2 * π) 0 (extendFrom (Ioo 0 (2 * π)) u) ∘
    AddCircle.homeomorphCircle'.symm
  have key : ∀ τ ∈ Ioo 0 (2 * π), v (Circle.exp τ) = Circle.exp (θ (Circle.exp τ)) := fun τ hτ => by
    have h2 : θ (Circle.exp τ) = u τ := by
      show AddCircle.liftIco (2 * π) 0 _ (AddCircle.homeomorphCircle'.symm (Circle.exp τ)) = u τ
      rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply,
        AddCircle.liftIco_zero_coe_apply ⟨hτ.1.le, hτ.2⟩]
      exact extendFrom_extends hu τ hτ
    rw [huv τ hτ, h2]
  have hz : Circle.exp (toIcoMod hπ 0 (z : ℂ).arg) = z := by
    rw [← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  obtain ⟨h2, h3⟩ := toIcoMod_mem_Ico' hπ (z : ℂ).arg
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4] at hz
    have hc : ∀ {f : Circle → Circle}, Continuous f →
        Tendsto (fun τ => f (Circle.exp τ)) (𝓝[>] 0) (𝓝 (f z)) := fun {f} hf => by
      rw [← hz]
      exact ((hf.comp Circle.exp.continuous).tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hc hv) ((hc (Circle.exp.continuous.comp hθc)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hπ] with τ hτ using (key τ hτ).symm
  · rw [← hz]
    exact key _ ⟨h4, h3⟩

/-- The direction of a plane vector depends continuously on the vector, off zero. -/
theorem continuousAt_exp_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun z : ℂ => Circle.exp z.arg) z := by
  refine Circle.isEmbedding_coe.isInducing.continuousAt_iff.2 ?_
  have h1 : ContinuousAt (fun z : ℂ => z / ‖z‖) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt (by simpa)
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have h2 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  show w / ‖w‖ = (Circle.exp w.arg : ℂ)
  rw [Circle.coe_exp, div_eq_iff h2, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- All angles of a plane vector give its direction. -/
theorem exp_arg_eq {z : ℂ} {a : ℝ} (h : IsAngle z.re z.im a) :
    Circle.exp z.arg = Circle.exp (2 * π * a) := by
  obtain ⟨n, hn⟩ := exists_int_of_isAngle (isAngle_arg_div (ne_zero_of_isAngle h)) h
  rw [Circle.exp_eq_exp]
  refine ⟨-n, ?_⟩
  rw [hn]
  push_cast
  field_simp
  ring

/-- A continuous function which is one near a point and vanishes near the points off a given
neighbourhood. -/
theorem exists_bump_of_isOpen {X : Type*} [TopologicalSpace X] [T1Space X] [NormalSpace X]
    {O : Set X} (hO : IsOpen O) {b : X} (hb : b ∈ O) :
    ∃ ρ : C(X, ℝ), (∀ᶠ p in 𝓝 b, ρ p = 1) ∧ ∀ p ∉ O, ∀ᶠ q in 𝓝 p, ρ q = 0 := by
  obtain ⟨φ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    (isClosed_singleton (x := b)) (disjoint_singleton_right.2 (not_not.2 hb))
  refine ⟨⟨fun p => max 0 (min 1 (3 * φ p - 1)), by fun_prop⟩, ?_, fun p hp => ?_⟩
  · have h2 : φ b = 1 := h1 rfl
    filter_upwards [φ.continuous.continuousAt.eventually_const_lt
      (show 2 / 3 < φ b by norm_num [h2])] with p hp
    show max 0 (min 1 (3 * φ p - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have h2 : φ p = 0 := h0 hp
    filter_upwards [φ.continuous.continuousAt.eventually_lt_const
      (show φ p < 1 / 3 by norm_num [h2])] with q hq
    show max 0 (min 1 (3 * φ q - 1)) = 0
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- **The angle of a field of plane vectors with zeros at one point of each curve.** Near the zero
on the curve `γ i` the field is turned by the angle `D i` to the field `W'`, which has no zero
there. On the set `K` the field is a non-negative number. -/
theorem exists_angle_of_zeros {X ι : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [Fintype ι] {U S K : Set X} {γ : ι → Circle → X} {G : EuclideanSpace ℝ (Fin 3) → X}
    {d : ι × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hcut : IsBallCut U S (fun i => range (γ i)) G d) (hγ : ∀ i, Continuous (γ i))
    (hγi : ∀ i, Function.Injective (γ i)) {W W' : X → ℂ} (hW : ContinuousOn W S)
    (hW' : ContinuousOn W' S) (hb : ∀ i, W (γ i 1) = 0 ∧ W' (γ i 1) ≠ 0) {D : ι → X → ℝ}
    (hD : ∀ i, ∃ V ∈ 𝓝 (γ i 1), ContinuousOn (D i) ((S ∩ V) \ {γ i 1}) ∧
      ∀ p ∈ (S ∩ V) \ {γ i 1}, ∃ r : ℝ, 0 < r ∧
        W p * Complex.exp ((2 * π * D i p : ℝ) * Complex.I) = r * W' p)
    (hK : IsClosed K) (hKS : IsPreconnected (K ∩ S)) (hKγ : ∀ i, γ i 1 ∉ K)
    (hKW : ∀ p ∈ K ∩ S, W p = ‖W p‖)
    (hzero : ∀ p ∈ S, W p = 0 → p ∈ range (fun i => γ i 1) ∨ K ∈ 𝓝[S] p)
    (hlog : ∀ i, ∃ (η : ℝ → ℝ) (A : ℝ), ContinuousOn η (Ioo 0 (2 * π)) ∧
      (∀ τ ∈ Ioo 0 (2 * π),
        IsAngle (W (γ i (Circle.exp τ))).re (W (γ i (Circle.exp τ))).im (η τ)) ∧
      Tendsto (fun τ => η τ + D i (γ i (Circle.exp τ))) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun τ => η τ + D i (γ i (Circle.exp τ))) (𝓝[<] (2 * π)) (𝓝 A))
    {t : ι → X → ℝ} (ht : ∀ i, IsJump S (γ i) (t i)) (htK : ∀ i, ∀ p ∈ K, t i p = 0) :
    ∃ (s : ι → ℤ) (θ : X → ℝ), ContinuousOn θ {p | p ∈ S ∧ W p ≠ 0} ∧
      (∀ p ∈ S, W p ≠ 0 → IsAngle (W p).re (W p).im (θ p + ∑ i, s i * t i p)) ∧
      (∀ p ∈ K ∩ S, θ p = 0) ∧
      ∀ i, ∃ L, Tendsto (fun p => θ p + D i p) (𝓝[S \ {γ i 1}] (γ i 1)) (𝓝 L) := by
  classical
  have hdis {i j : ι} (hij : i ≠ j) : Disjoint (range (γ i)) (range (γ j)) :=
    FarFloer.LensSpace.disjoint_curves_of_isBallCut hcut hij
  have hγS (i) (z) : γ i z ∈ S := hcut.curve_subset i (mem_range_self z)
  choose V hV hDc hDW using hD
  -- bumps at the zeros
  let O : ι → Set X := fun i => interior (V i) ∩ Kᶜ ∩ ⋂ j ∈ {j | j ≠ i}, (range (γ j))ᶜ
  have hO (i) : IsOpen (O i) := (isOpen_interior.inter hK.isOpen_compl).inter
    ((toFinite _).isOpen_biInter fun j _ => (isCompact_range (hγ j)).isClosed.isOpen_compl)
  have hbO (i) : γ i 1 ∈ O i := ⟨⟨mem_interior_iff_mem_nhds.2 (hV i), hKγ i⟩, mem_iInter₂.2
    fun j hj => disjoint_right.1 (hdis hj) (mem_range_self 1)⟩
  choose ρ hρ1 hρ0 using fun i => exists_bump_of_isOpen (hO i) (hbO i)
  let E : X → ℝ := fun p => ∑ i, ρ i p * D i p
  have hEc : ∀ p ∈ S, (∀ i, p ≠ γ i 1) → ContinuousWithinAt E S p := fun p hp hpb => by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hpO : p ∈ O i
    · refine (ρ i).continuous.continuousWithinAt.mul ((hDc i p ⟨⟨hp, interior_subset hpO.1.1⟩,
        hpb i⟩).mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hpO.1.1),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (hpb i))] with q h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
    · have h1 : ∀ᶠ q in 𝓝[S] p, ρ i q * D i q = 0 := by
        filter_upwards [nhdsWithin_le_nhds (hρ0 i p hpO)] with q hq
        rw [hq, zero_mul]
      have h2 : ρ i p * D i p = 0 := by rw [(hρ0 i p hpO).self_of_nhds, zero_mul]
      rw [h2]
      exact tendsto_const_nhds.congr' (h1.mono fun q hq => hq.symm)
  have hE (i) : ∀ᶠ p in 𝓝 (γ i 1), E p = D i p := by
    have h1 : ∀ᶠ p in 𝓝 (γ i 1), ∀ j, j ≠ i → ρ j p = 0 := eventually_all.2 fun j => by
      by_cases hji : j = i
      · exact Eventually.of_forall fun p h => (h hji).elim
      · have h2 : γ i 1 ∉ O j := fun h2 =>
          mem_iInter₂.1 h2.2 i (Ne.symm hji) (mem_range_self 1)
        exact (hρ0 j _ h2).mono fun p hp _ => hp
    filter_upwards [h1, hρ1 i] with p h2 h3
    show ∑ j, ρ j p * D j p = D i p
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [h2 j hj, zero_mul]) (by simp), h3, one_mul]
  have hEK : ∀ p ∈ K, E p = 0 := fun p hp => Finset.sum_eq_zero fun i _ => by
    rw [(hρ0 i p fun h => h.1.2 hp).self_of_nhds, zero_mul]
  -- the direction of the turned field
  let w : X → Circle := fun p => if W p ≠ 0 then Circle.exp ((W p).arg + 2 * π * E p) else
    if p ∈ range (fun i => γ i 1) then Circle.exp (W' p).arg else 1
  have hw1 {p} (hp : W p ≠ 0) : w p = Circle.exp ((W p).arg + 2 * π * E p) := if_pos hp
  have hwK : ∀ p ∈ K ∩ S, w p = 1 := fun p hp => by
    by_cases h1 : W p ≠ 0
    · rw [hw1 h1, hEK p hp.1, mul_zero, add_zero, hKW p hp, Complex.arg_ofReal_of_nonneg
        (norm_nonneg _), Circle.exp_zero]
    · refine (if_neg h1).trans (if_neg ?_)
      rintro ⟨i, rfl⟩
      exact hKγ i hp.1
  have hnear (i) : ∀ᶠ p in 𝓝[S \ {γ i 1}] (γ i 1), W p ≠ 0 ∧ w p = Circle.exp (W' p).arg := by
    have h1 : ∀ᶠ p in 𝓝[S \ {γ i 1}] (γ i 1), W' p ≠ 0 :=
      ((hW' _ (hγS i 1)).mono sdiff_subset).eventually_ne (hb i).2
    filter_upwards [h1, self_mem_nhdsWithin, nhdsWithin_le_nhds (hV i), nhdsWithin_le_nhds (hE i)]
      with p h1 h2 h3 h4
    obtain ⟨r, hr, h5⟩ := hDW i p ⟨⟨h2.1, h3⟩, h2.2⟩
    have h6 : W p ≠ 0 := fun h6 => by
      rw [h6, zero_mul] at h5
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h1 h5.symm
    have h7 : IsAngle (W' p).re (W' p).im ((W p).arg / (2 * π) + D i p) := by
      have h8 := isAngle_complex_mul (isAngle_arg_div h6) (isAngle_iff.2 ⟨1, one_pos, by simp⟩ :
        IsAngle (Complex.exp ((2 * π * D i p : ℝ) * Complex.I)).re
          (Complex.exp ((2 * π * D i p : ℝ) * Complex.I)).im (D i p))
      rw [h5, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h8
      have h9 := isAngle_pos_mul h8 (inv_pos.2 hr)
      rwa [inv_mul_cancel_left₀ hr.ne', inv_mul_cancel_left₀ hr.ne'] at h9
    refine ⟨h6, ?_⟩
    rw [hw1 h6, exp_arg_eq h7, h4]
    congr 1
    field_simp
  have hwc : ContinuousOn w S := fun p hp => by
    by_cases h1 : W p = 0
    · rcases hzero p hp h1 with ⟨i, rfl⟩ | h2
      · refine continuousWithinAt_sdiff_self.1 (((continuousAt_exp_arg (hb i).2)
          |>.comp_continuousWithinAt ((hW' _ hp).mono sdiff_subset)).congr_of_eventuallyEq
            ((hnear i).mono fun q hq => hq.2) ?_)
        exact (if_neg (not_not.2 h1)).trans (if_pos ⟨i, rfl⟩)
      · refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_
          (hwK p ⟨mem_of_mem_nhdsWithin hp h2, hp⟩)
        filter_upwards [h2, self_mem_nhdsWithin] with q h3 h4 using hwK q ⟨h3, h4⟩
    · have h2 : ContinuousWithinAt (fun q => Circle.exp (W q).arg * Circle.exp (2 * π * E q)) S p :=
        ((continuousAt_exp_arg h1).comp_continuousWithinAt (hW p hp)).mul
          (Circle.exp.continuous.continuousAt.comp_continuousWithinAt
            ((hEc p hp fun i hi => h1 (by rw [hi, (hb i).1])).const_mul _))
      refine h2.congr_of_eventuallyEq ?_ (by rw [hw1 h1, Circle.exp_add])
      filter_upwards [(hW p hp).eventually_ne h1] with q hq
      rw [hw1 hq, Circle.exp_add]
  -- its logarithms along the curves
  have hwlog (i) : ∃ θ : Circle → ℝ, Continuous θ ∧ ∀ z, w (γ i z) = Circle.exp (θ z) := by
    obtain ⟨η, A, hηc, hη, h0, h1⟩ := hlog i
    have hπ := Real.two_pi_pos
    have hγc : Continuous fun τ => γ i (Circle.exp τ) := (hγ i).comp Circle.exp.continuous
    have hlim : ∀ {l : Filter ℝ} {a : ℝ}, l ≤ 𝓝 a → Circle.exp a = 1 →
        Tendsto (fun τ => η τ + D i (γ i (Circle.exp τ))) l (𝓝 A) →
        Tendsto (fun τ => 2 * π * (η τ + E (γ i (Circle.exp τ)))) l (𝓝 (2 * π * A)) :=
      fun {l a} hl ha h2 => by
        refine (h2.const_mul _).congr' ?_
        have h3 := hγc.tendsto a
        rw [ha] at h3
        filter_upwards [(h3.mono_left hl).eventually (hE i)] with τ hτ
        rw [hτ]
    refine exists_log_circle (hwc.comp_continuous (hγ i) (hγS i))
      (u := fun τ => 2 * π * (η τ + E (γ i (Circle.exp τ)))) (A := 2 * π * A)
      ((hηc.add fun τ hτ => ?_).const_mul _) (hlim nhdsWithin_le_nhds Circle.exp_zero h0)
      (hlim nhdsWithin_le_nhds Circle.exp_two_pi h1) fun τ hτ => ?_
    · refine ContinuousWithinAt.comp (f := fun τ => γ i (Circle.exp τ)) (t := S)
        (hEc _ (hγS i _) fun j hj => ?_) hγc.continuousWithinAt fun τ _ => hγS i _
      refine ne_zero_of_isAngle (hη τ hτ) ?_
      rw [hj, (hb j).1]
    · rw [hw1 (ne_zero_of_isAngle (hη τ hτ)), Circle.exp_add, exp_arg_eq (hη τ hτ), mul_add,
        Circle.exp_add]
  obtain ⟨s, Θ, hΘc, hΘ⟩ := exists_angle_of_isBallCut hcut hγ hγi hwc hwlog
    (fun i => (ht i).continuousOn) (fun i => (ht i).near) fun i => (ht i).jump
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ p ∈ K ∩ S, Θ p / (2 * π) = m := by
    refine exists_int_of_isPreconnected hKS ((hΘc.mono inter_subset_right).div_const _)
      fun p hp => ?_
    have h1 := hΘ p hp.2
    rw [hwK p hp, Finset.sum_eq_zero fun i _ => by rw [htK i p hp.1, mul_zero], mul_zero,
      add_zero] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1.symm
    exact ⟨m, by rw [hm]; field_simp⟩
  refine ⟨s, fun p => Θ p / (2 * π) - m - E p, fun p hp => ?_, fun p hp h1 => ?_, fun p hp => ?_,
    fun i => ⟨Θ (γ i 1) / (2 * π) - m, ?_⟩⟩
  · have h1 : ContinuousWithinAt (fun p => Θ p / (2 * π) - m - E p) S p :=
      (((hΘc p hp.1).div_const _).sub continuousWithinAt_const).sub
        (hEc p hp.1 fun i hi => hp.2 (by rw [hi, (hb i).1]))
    exact h1.mono fun q hq => hq.1
  · have h2 := hΘ p hp
    rw [hw1 h1] at h2
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
    have h3 := isAngle_add_int (isAngle_arg_div h1) (-k - m)
    convert h3 using 1
    have h4 : (W p).arg = Θ p + 2 * π * ∑ i, s i * t i p + k * (2 * π) - 2 * π * E p := by
      linarith
    rw [h4]
    push_cast
    field_simp
    ring
  · simp only [hm p hp, hEK p hp.1, sub_self]
  · have h1 : Tendsto (fun p => Θ p / (2 * π) - m) (𝓝[S \ {γ i 1}] (γ i 1))
        (𝓝 (Θ (γ i 1) / (2 * π) - m)) :=
      ((((hΘc _ (hγS i 1)).mono sdiff_subset).div_const _).sub continuousWithinAt_const)
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hE i)] with p hp
    rw [hp]
    ring

end FurtherProofs.KuperbergFramed

end
