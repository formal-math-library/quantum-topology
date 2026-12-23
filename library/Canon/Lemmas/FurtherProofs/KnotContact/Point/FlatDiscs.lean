/-
Discs whose lengths add up to zero are tangent to the planes over the lines of the Reeb flow.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# Discs without energy

By Stokes the energy of a disc is the length of its positive chords less that of the negative ones.
If it is zero, then the disc is tangent to the planes over the lines of the Reeb flow.

## Main results

* `KnotContact.Compactness.IsFamily.density_eq_zero_of_action`: curves without energy.
* `KnotContact.LinkDisc.fderivWithin_mem_reebPlane`: discs without energy.
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KnotContact

namespace Compactness

variable {𝒯 : Set Target} {L : Set Phase} {T : Target} {u : ℂ → Phase}

/-- A curve on the half plane without finitely many real points has no energy if its actions at
these points add up to the action at infinity. -/
theorem IsFamily.density_eq_zero_of_action (h : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T ∈ 𝒯)
    {Z : Finset ℝ} (hu : IsCurve T.acs L upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)} u) {A : ℝ} {B : ℝ → ℝ}
    (hA : Tendsto (T.halfAction u 0) atTop (𝓝 A))
    (hB : ∀ a ∈ Z, Tendsto (T.halfAction u a) (𝓝[>] 0) (𝓝 (B a))) (hAB : ∑ a ∈ Z, B a = A) {z : ℂ}
    (hz : z ∈ upperHalf) (hzZ : ∀ a ∈ Z, z ≠ (a : ℂ)) : T.density upperHalf u z = 0 := by
  refine h.density_eq_zero (T := fun _ => T) (u := fun _ => u) hT
    ⟨tendstoSmoothlyOn_const _ _ _, tendstoSmoothlyOn_const _ _ _⟩ hu uniqueDiffOn_upperHalf
    upperHalf_subset_closure isClosed_upperHalf.measurableSet (tendstoSmoothlyOn_const _ _ _)
    (fun z hz => ?_) z ⟨hzZ, hz⟩
  obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 hu.isOpen z hz.1
  refine ⟨r / 2, half_pos hr, tendsto_const_nhds_iff.2 (nonpos_iff_eq_zero.1 ?_)⟩
  -- the half circles about zero and about the points
  have h1 : Tendsto (fun q : ℝ × ℝ => T.halfAction u 0 q.1 - ∑ a ∈ Z, T.halfAction u a q.2)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 (A - ∑ a ∈ Z, B a)) :=
    (hA.comp tendsto_fst).sub (tendsto_finsetSum _ fun a ha => (hB a ha).comp tendsto_snd)
  rw [hAB, sub_self] at h1
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → s + s < |a - b| :=
    (eventually_all_finset Z).2 fun a _ => (eventually_all_finset Z).2 fun b _ => by
      rcases eq_or_ne a b with rfl | hab
      · exact .of_forall fun _ h => absurd rfl h
      · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos (abs_pos.2
          (sub_ne_zero.2 hab))))] with s hs _
        linarith
  refine ge_of_tendsto h2 ?_
  filter_upwards [tendsto_snd.eventually h3, tendsto_snd.eventually self_mem_nhdsWithin,
    tendsto_fst.eventually ((eventually_all_finset Z).2 fun a _ => eventually_gt_atTop (|a| + 1)),
    tendsto_fst.eventually (eventually_gt_atTop (‖z‖ + r)), tendsto_snd.eventually
      (nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos (half_pos hr))))] with q h3 h4 h5 h6 h7
  obtain ⟨h7, h8⟩ := lt_min_iff.1 h7
  have h9 := (h.energy_eq hL hT hu (κ := Z) (x := 0) (r := q.1) (p := fun a => a)
    (s := fun _ => q.2) ((add_nonneg (norm_nonneg z) hr.le).trans_lt h6) (fun _ => h4)
    (fun a => by rw [sub_zero]; linarith [h5 a a.2])
    (fun a b hab => h3 a a.2 b b.2 fun h => hab (Subtype.ext h)) fun z hz a ha hza =>
      hz.1.2 (mem_iUnion.2 ⟨⟨a, ha⟩, by rw [hza]; exact mem_ball_self h4⟩)).2
  rw [Complex.ofReal_zero, Finset.sum_coe_sort Z fun a => T.halfAction u a q.2] at h9
  rw [← h9]
  refine lintegral_mono_set (inter_subset_inter_left _ fun y hy => ⟨?_, fun hy' => ?_⟩)
  · rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_le_norm_add_norm_sub' y z]
  · obtain ⟨⟨a, ha⟩, hay⟩ := mem_iUnion.1 hy'
    refine hrZ (mem_ball.2 ?_) a ha rfl
    linarith [dist_triangle_left (a : ℂ) z y, mem_closedBall.1 hay, mem_ball.1 hy]

end Compactness

open Compactness

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- Vectors without a part in the contact plane are in the plane over the line of the flow. -/
theorem mem_reebPlane_of_contactPart {x v : Phase} (hx : x.2 ≠ 0) (h : contactPart x v = 0) :
    v ∈ reebPlane x := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 := (smul_eq_zero.1 h2).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hx))
  exact mem_reebPlane.2 ⟨⟪v.1, ‖x.2‖⁻¹ • x.2⟫ * ‖x.2‖⁻¹, ⟪v.2, ‖x.2‖⁻¹ • x.2⟫ * ‖x.2‖⁻¹,
    Prod.ext ((sub_eq_zero.1 h1).trans (smul_smul _ _ _))
      ((sub_eq_zero.1 h3).trans (smul_smul _ _ _))⟩

/-- **Discs without energy** are tangent to the planes over the lines of the flow. -/
theorem LinkDisc.fderivWithin_mem_reebPlane (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J)
    (h : ∑ i, (bif D.isPositive i then -(D.chord i).length else (D.chord i).length) = D.top.length)
    {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    fderivWithin ℝ D.toFun upperHalf z Complex.I ∈ reebPlane (D.toFun z) := by
  classical
  have hJ := D.cylindrical
  let T : Target := ⟨J, fun x => ‖x.2‖⁻¹⟩
  have hT : T ∈ cylindricalTargets J := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  set Z := Finset.univ.image D.puncture with hZdef
  have hZ (z : ℂ) : (∀ a ∈ Z, z ≠ (a : ℂ)) ↔ ∀ i, z ≠ D.puncture i := by simp [Z]
  have hm {z : ℂ} (hz : z ∈ {z : ℂ | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf) :
      z ∈ puncturedHalf D.puncture := ⟨hz.2, (hZ z).1 hz.1⟩
  have hD : IsOpen {z : ℂ | ∀ a ∈ Z, z ≠ (a : ℂ)} := by
    simpa only [ofPred_forall] using isOpen_biInter_finset fun b _ => isOpen_ne
  have hu : IsCurve T.acs (conormalCone K ∪ fibreCone p) upperHalf
      {z | ∀ a ∈ Z, z ≠ (a : ℂ)} D.toFun :=
    { isOpen := hD
      contDiffOn := D.contDiffOn.mono fun z hz => hm hz
      mapsTo := fun z hz => D.fibre_ne_zero z (hm hz)
      holomorphic := fun z hz => D.holomorphic z (hm hz)
      boundary := fun z hz => by
        have hz0 : z = (z.re : ℂ) := Complex.ext rfl (frontier_upperHalf.subset hz.2)
        rw [hz0]
        exact D.boundary z.re fun i hi => (hZ z).1 hz.1 i (hz0.trans (congrArg _ hi)) }
  -- the actions at the ends
  let c' (c : LinkChord K p) : Chord univ :=
    ⟨c.start, c.length, c.length_pos, c.norm_start, mem_univ _, mem_univ _⟩
  have hx (c : LinkChord K p) (b : Bool) :
      ‖(bif b then reebFlow (c' c).length (c' c).start else (c' c).start).2‖ = 1 := by
    cases b <;> exact c.norm_start
  have hA : Tendsto (T.halfAction D.toFun 0) atTop (𝓝 D.top.length) := by
    refine tendsto_halfAction_end hT hu.contDiffOn hD hu.mapsTo D.top.norm_start ?_
      D.asymptotic_top (eventually_gt_atTop 0) (by simpa using Real.tendsto_log_atTop)
    filter_upwards [tendsto_exp_infinity.eventually ((eventually_all_finset Z).2 fun b _ =>
      eventually_ne_cobounded (b : ℂ))] with w hw b hb
    simpa using hw b hb
  let g (i : Fin D.arity) : ℝ :=
    bif D.isPositive i then -(D.chord i).length else (D.chord i).length
  have hg (i : Fin D.arity) : Function.extend D.puncture g 0 (D.puncture i) = g i :=
    D.puncture_strictMono.injective.extend_apply _ _ _
  have hB : ∀ a ∈ Z, Tendsto (T.halfAction D.toFun a) (𝓝[>] 0)
      (𝓝 (Function.extend D.puncture g 0 a)) := fun a ha => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    have h0 : IsAsymptoticToCylinder D.toFun (D.puncture j) (-1)
        (stripCylinder (c' (D.chord j), D.isPositive j)) := D.asymptotic j
    rw [stripCylinder_eq] at h0
    rw [hg]
    refine tendsto_halfAction_end hT hu.contDiffOn hD hu.mapsTo (hx (D.chord j) (D.isPositive j)) ?_
      h0 self_mem_nhdsWithin (by simpa using Real.tendsto_log_nhdsGT_zero)
    refine (eventually_all_finset Z).2 fun b _ => ?_
    by_cases hb : b = D.puncture j
    · exact .of_forall fun w h => Complex.exp_ne_zero w (by simp [hb] at h)
    · have h1 : Tendsto (fun w => (D.puncture j : ℂ) + Complex.exp w) (stripEnd (-1))
          (𝓝 (D.puncture j)) := by simpa using tendsto_exp_zero.const_add (D.puncture j : ℂ)
      exact h1.eventually_ne (by exact_mod_cast Ne.symm hb)
  have h0 := (isFamily_cylindricalTargets hJ).density_eq_zero_of_action
    (isLagrangianCone_union hp) hT hu hA hB (by
      rw [hZdef, Finset.sum_image D.puncture_strictMono.injective.injOn, ← h]
      exact Finset.sum_congr rfl fun i _ => hg i) hz.1 ((hZ z).2 hz.2)
  -- the part of the derivative in the contact plane
  have hne := D.fibre_ne_zero z hz
  obtain ⟨C, hC, h1⟩ := hJ.exists_le_liouvillePairing_contactPart ‖(D.toFun z).1‖
  have h2 := h1 _ hne le_rfl (fderivWithin ℝ D.toFun upperHalf z Complex.I)
  rw [Target.density, Target.area_eq hT hne, eq_neg_of_add_eq_zero_left (D.holomorphic z hz),
    ← neg_one_smul ℝ, contactPart_smul] at h0
  refine mem_reebPlane_of_contactPart hne (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm ?_
    (sq_nonneg _))))
  simp only [liouvillePairing, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right] at h2 h0
  nlinarith

end KnotContact

end
