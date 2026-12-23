/-
Rigid framed discs of the ends of a setting are slices.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Frame
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SymmetryVelocity
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PieceTerms
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedKernel

/-!
# Rigid discs are slices

A disc `w` of the half plane moves with velocity `(a z + b) w' + c · (radial field)` along a family
of reparametrisations and scalings. Read in the complex frame, this velocity solves the linearised
equation wherever the symmetry keeps the almost complex structure, and the motions of the punctures
of a framed disc undo it near every puncture, up to terms that decay: there the disc is close to a
cylinder, along which dilations and scalings move it alike. The difference lies in the kernel of the
bordered operator, which is invertible, so that it vanishes, and the symmetry is the identity.

## Main results

* `KnotContact.Gluing.isBigO_dilation`: at a puncture of a disc, the velocity of the dilations
  about the puncture differs from a multiple of that of the scalings by terms that decay.
* `KnotContact.Gluing.isBigO_symmetry`: at infinity the velocities of the symmetries are bounded.
* `KnotContact.Gluing.fderiv_symmetry_eq_zero`: they are tangent to the boundary condition.
* `KnotContact.Gluing.MarkedDisc.isSlice`: rigid framed discs are slices.
-/

open Set Filter Topology MeasureTheory Asymptotics Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc IsFamily relDist punctured)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {N : Phase → Phase}
  {k n : ℕ} {c : ν} {e : Fin k → ν}

/-- The targets of a family have complex frames. -/
theorem isComplex_complexFrame (h𝒯 : IsFamily 𝒯) {T : Target} (hT : T ∈ 𝒯)
    (b : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) :
    (⟨T.acs, complexFrame T.acs, b⟩ : FramedTarget).IsComplex where
  contDiffOn_acs := h𝒯.contDiffOn_acs T hT
  apply_apply := h𝒯.apply_apply T hT
  contDiffOn_frame _ hx := (contDiffAt_complexFrame (h𝒯.contDiffOn_acs T hT) hx).contDiffWithinAt
  bijective x hx := by
    obtain ⟨_, -, h⟩ := exists_complexFrame_bound h𝒯 ‖x.1‖
    exact (h T hT x hx le_rfl).1.bijective
  map_I_smul x hx ζ := by
    rw [complexFrame_smul (h𝒯.apply_apply T hT x hx)]
    simp [turn]

/-- A holomorphic map is a disc that tends to itself. -/
theorem isDisc_self {J : Phase → Phase →L[ℝ] Phase} {x : Fin k → ℝ} (hx : StrictMono x)
    {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (puncturedHalf x))
    (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0)
    (hJ : ∀ z ∈ puncturedHalf x,
      fderivWithin ℝ u upperHalf z 1 + J (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) :
    IsDisc univ J x u (fun w => u ((0 : ℝ) + Complex.exp w))
      fun i w => u (x i + Complex.exp w) := by
  have h (σ a : ℝ) : IsAsymptoticToCylinder u a σ fun w => u (a + Complex.exp w) := by
    refine ⟨1, one_pos, fun m => ⟨1, one_pos, 0, 0, fun w _ _ => ?_⟩⟩
    simp [← Prod.zero_eq_mk]
  exact ⟨hx, hu, h0, hJ, fun _ _ => mem_univ _, h 1 0, fun i => h (-1) (x i)⟩

/-- Near a conic map, dilations and scalings have velocities that are nearly proportional. -/
theorem norm_sub_radial_le {w W : ℂ → Phase} {z ζ : ℂ} {κ : ℝ}
    (hW : fderivWithin ℝ W upperHalf z ζ = (0, κ • (W z).2)) {Y : Phase}
    (hY : Y = fderivWithin ℝ w upperHalf z ζ - (0, κ • (w z).2)) :
    ‖Y.1‖ + ‖(W z).2‖⁻¹ * ‖Y.2‖ ≤ (1 + |κ|) * jetDist ‖ζ‖ W w z := by
  set A := fderivWithin ℝ w upperHalf z - fderivWithin ℝ W upperHalf z with hA
  have h1 : fderivWithin ℝ w upperHalf z ζ = A ζ + (0, κ • (W z).2) := by
    rw [← hW, hA, sub_apply, sub_add_cancel]
  have h2 : Y = ((A ζ).1, (A ζ).2 - κ • ((w z).2 - (W z).2)) := by
    rw [hY, h1]
    ext1
    · simp
    · simp [smul_sub]
      abel
  have h3 : ‖(A ζ).1‖ ≤ ‖ζ‖ * ‖(ContinuousLinearMap.fst ℝ Space Space).comp A‖ := by
    rw [mul_comm]
    exact ((ContinuousLinearMap.fst ℝ Space Space).comp A).le_opNorm ζ
  have h4 : ‖(A ζ).2‖ ≤ ‖ζ‖ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp A‖ := by
    rw [mul_comm]
    exact ((ContinuousLinearMap.snd ℝ Space Space).comp A).le_opNorm ζ
  have h5 : ‖Y.2‖ ≤ ‖(A ζ).2‖ + |κ| * ‖(w z).2 - (W z).2‖ := by
    rw [h2, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_sub_le _ _
  have h6 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add_left h4 _))
    (inv_nonneg.2 (norm_nonneg (W z).2))
  have h7 : ‖Y.1‖ ≤ ‖ζ‖ * ‖(ContinuousLinearMap.fst ℝ Space Space).comp A‖ := by
    rw [h2]
    exact h3
  rw [jetDist, relDist]
  have h8 := abs_nonneg κ
  have h9 : 0 ≤ ‖ζ‖ * ‖(ContinuousLinearMap.fst ℝ Space Space).comp A‖ := by positivity
  have h10 : 0 ≤ ‖(W z).2‖⁻¹ * (‖ζ‖ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp A‖) := by
    positivity
  have h11 : 0 ≤ ‖(W z).2‖⁻¹ * ‖(w z).2 - (W z).2‖ := by positivity
  have h12 := norm_nonneg ((w z).1 - (W z).1)
  nlinarith [mul_nonneg h8 h9, mul_nonneg h8 h10, mul_nonneg h8 h12]

/-- The velocity of a cylinder along the dilations about its end. -/
theorem fderivWithin_cylinder {W : ℂ → Phase} {κ s : ℝ} {a : ℝ} {z : ℂ}
    (hκ : ∀ t : ℝ, 0 < t → W (t * (z - a)) = scaleFibre (t ^ κ) (W (z - a)))
    (hW : DifferentiableWithinAt ℝ W upperHalf (z - a)) (hz : z ∈ upperHalf) :
    fderivWithin ℝ (fun y => scaleFibre s (W (y - a))) upperHalf z (z - a) =
      (0, κ • (scaleFibre s (W (z - a))).2) := by
  have hza : z - a ∈ upperHalf := by simpa [upperHalf] using hz
  have h1 : HasFDerivWithinAt (fun y : ℂ => y - (a : ℂ)) (.id ℝ ℂ) upperHalf z :=
    (hasFDerivWithinAt_id z upperHalf).sub_const _
  have h2 := hW.hasFDerivWithinAt.comp z h1 fun y hy => by simpa [upperHalf] using hy
  have h3 := ((Compactness.fibreScaling s).hasFDerivAt (x := W (z - a))).comp_hasFDerivWithinAt z h2
  refine (congrArg (· (z - a)) (h3.fderivWithin (uniqueDiffOn_upperHalf z hz))).trans ?_
  have h4 := Compactness.fderivWithin_self hκ hW hza
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h4]
  simp [Compactness.fibreScaling, scaleFibre, smul_comm κ]

/-- At a puncture a disc moves along a cylinder: up to terms that decay, the velocity of the
dilations about the puncture is a multiple of that of the scalings. -/
theorem isBigO_dilation (h : IsSetting 𝒯 L R V) {δ : ℝ} (hδ : 0 < δ) (hr : HasRate 𝒯 L R V δ)
    {T : Target} (hT : T ∈ 𝒯) {Z : Finset ℝ} {e : ℝ → ν} {w : ℂ → Phase}
    (hw : Compactness.HasCylinderEnds T L R V Z c e w) {a : ℝ} (ha : a ∈ Z) {κ : ℝ}
    (hκ : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e a) (t * z) = scaleFibre (t ^ κ) (V.map (e a) z)) :
    (fun z => (complexFrame T.acs (w z)).inverse
      (fderivWithin ℝ w upperHalf z (z - a) - (0, κ • (w z).2)))
        =O[𝓝[{z ∈ upperHalf | ∀ b ∈ Z, z ≠ (b : ℂ)}] (a : ℂ)] fun z => ‖z - a‖ ^ δ := by
  obtain ⟨s, hs, h1⟩ := hr.exists_end hT hw ha
  obtain ⟨r, hr1, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨C, hC⟩ := hr1.exists
  obtain ⟨B, hB, hframe⟩ := exists_complexFrame_bound h.isFamily R
  obtain ⟨T', -, hV, -⟩ := h.isBoundedCurve (e a)
  have hlim : Tendsto (fun z : ℂ => C * ‖z - a‖ ^ δ) (𝓝 (a : ℂ)) (𝓝 0) := by
    have h2 : Continuous fun z : ℂ => C * ‖z - a‖ ^ δ :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const fun _ => .inr hδ.le)
    simpa [hδ.ne'] using h2.tendsto (a : ℂ)
  refine .of_bound (2 * B * (1 + |κ|) * C) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr0),
    mem_nhdsWithin_of_mem_nhds (hlim.eventually_le_const one_half_pos)] with z ⟨hz, hzZ⟩ hzr hd
  have hza : z - a ∈ upperHalf := by simpa [upperHalf] using hz
  have hza0 : z - (a : ℂ) ≠ 0 := sub_ne_zero.2 (hzZ a ha)
  set W : ℂ → Phase := fun y => scaleFibre s (V.map (e a) (y - a))
  have hVd : DifferentiableWithinAt ℝ (V.map (e a)) upperHalf (z - a) :=
    (hV.contDiffOn.differentiableOn (by simp) _ ⟨hza0, hza⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hV.isOpen.mem_nhds hza0)) self_mem_nhdsWithin)
  have hW0 : (W z).2 ≠ 0 := smul_ne_zero hs.ne' (hV.mapsTo ⟨hza0, hza⟩)
  have hw0 : (w z).2 ≠ 0 := hw.mapsTo ⟨hzZ, hz⟩
  have h2 := hC z hz (hzZ a ha) (mem_ball_iff_norm.1 hzr)
  have h3 := norm_sub_radial_le (w := w)
    (fderivWithin_cylinder (s := s) (fun t ht => hκ t ht _ hza hza0) hVd hz) rfl
  obtain ⟨hi, h4⟩ := hframe T hT (w z) hw0 (hw.norm_le z ⟨hzZ, hz⟩)
  set Y := fderivWithin ℝ w upperHalf z (z - a) - (0, κ • (w z).2)
  have h5 := (h4 ((complexFrame T.acs (w z)).inverse Y)).1
  rw [hi.self_apply_inverse, inv_mul_le_iff₀ hB] at h5
  have h6 : ‖(w z).2‖⁻¹ ≤ 2 * ‖(W z).2‖⁻¹ := by
    have h7 : relDist (w z) (W z) ≤ 1 / 2 :=
      (le_add_of_nonneg_right (by positivity)).trans (h2.trans hd)
    have h8 := (Compactness.norm_snd_sub_le hW0 (w z)).trans
      (mul_le_mul_of_nonneg_right h7 (norm_nonneg _))
    have h9 := norm_sub_norm_le (W z).2 (w z).2
    rw [norm_sub_rev] at h9
    rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hW0), inv_mul_le_iff₀ (norm_pos_iff.2 hw0)]
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  refine h5.trans ?_
  have h7 := norm_nonneg Y.1
  have h8 := mul_le_mul_of_nonneg_right h6 (norm_nonneg Y.2)
  have h9 := abs_nonneg κ
  calc B * (‖Y.1‖ + ‖(w z).2‖⁻¹ * ‖Y.2‖) ≤ B * (2 * (‖Y.1‖ + ‖(W z).2‖⁻¹ * ‖Y.2‖)) := by
        gcongr
        linarith
    _ ≤ B * (2 * ((1 + |κ|) * (C * ‖z - a‖ ^ δ))) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = _ := by ring

/-- At infinity the velocities of the symmetries of a bounded map are bounded. -/
theorem isBigO_symmetry (h𝒯 : IsFamily 𝒯) {T : Target} (hT : T ∈ 𝒯) {X : Finset ℂ}
    (hX : X.Nonempty) {C : ℝ} {w : ℂ → Phase} (hw : IsBoundedMap L X C w) (a b c : ℝ) :
    (fun z : ℂ => (complexFrame T.acs (w z)).inverse
      (fderivWithin ℝ w upperHalf z (a * z + b) + (0, c • (w z).2)))
        =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun _ => (1 : ℝ) := by
  obtain ⟨B, hB, hframe⟩ := exists_complexFrame_bound h𝒯 C
  obtain ⟨K, hK, hs⟩ := (isTheta_scale_cobounded hX).2.exists_pos
  refine .of_bound (B * ((|a| + |b|) * K * C + |c|)) ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _), mem_inf_of_left hs.bound,
    mem_inf_of_left (eventually_cobounded_le_norm (1 : ℝ)),
    mem_inf_of_left (isBounded_def.1 X.finite_toSet.isBounded)] with z hz h1 h2 h3
  have hw0 := hw.fibre_ne_zero z ⟨hz, h3⟩
  obtain ⟨hi, h4⟩ := hframe T hT (w z) hw0 (hw.norm_le z ⟨hz, h3⟩)
  set Y := fderivWithin ℝ w upperHalf z (a * z + b) + (0, c • (w z).2)
  have h5 := (h4 ((complexFrame T.acs (w z)).inverse Y)).1
  rw [hi.self_apply_inverse, inv_mul_le_iff₀ hB] at h5
  rw [norm_one, mul_one]
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  have h6 : ‖Y.1‖ + ‖(w z).2‖⁻¹ * ‖Y.2‖ ≤
      ‖a * z + b‖ * Compactness.gradientSize upperHalf w z + |c| := by
    set A := fderivWithin ℝ w upperHalf z
    have h9 : ‖Y.1‖ ≤ ‖(ContinuousLinearMap.fst ℝ Space Space).comp A‖ * ‖a * z + b‖ := by
      simpa [Y] using ((ContinuousLinearMap.fst ℝ Space Space).comp A).le_opNorm (a * z + b)
    have h10 : ‖Y.2‖ ≤ ‖(ContinuousLinearMap.snd ℝ Space Space).comp A‖ * ‖a * z + b‖ +
        |c| * ‖(w z).2‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul c]
      exact norm_add_le_of_le (((ContinuousLinearMap.snd ℝ Space Space).comp A).le_opNorm _) le_rfl
    have h11 := mul_le_mul_of_nonneg_left h10 (inv_nonneg.2 (norm_nonneg (w z).2))
    have h12 : ‖(w z).2‖⁻¹ * (|c| * ‖(w z).2‖) = |c| := by
      field_simp [norm_ne_zero_iff.2 hw0]
    rw [mul_add, h12] at h11
    rw [Compactness.gradientSize]
    linarith
  have h7 : ‖(a * z + b : ℂ)‖ ≤ (|a| + |b|) * (K * ScaledHalfPlane.scale X z) := by
    rw [norm_norm, Real.norm_of_nonneg (ScaledHalfPlane.scale_pos hX h3).le] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    gcongr
    exact le_mul_of_one_le_right (abs_nonneg b) h2
  have h8 := hw.gradient_le z ⟨hz, h3⟩
  have h9 : 0 ≤ Compactness.gradientSize upperHalf w z := by
    unfold Compactness.gradientSize
    positivity
  calc _ ≤ _ := h6
    _ ≤ (|a| + |b|) * (K * ScaledHalfPlane.scale X z) * Compactness.gradientSize upperHalf w z +
        |c| := by gcongr
    _ = (|a| + |b|) * K *
        (ScaledHalfPlane.scale X z * Compactness.gradientSize upperHalf w z) + |c| := by ring
    _ ≤ _ := by gcongr

/-- The velocities of the symmetries are tangent to the boundary condition. -/
theorem fderiv_symmetry_eq_zero (hL : Compactness.IsLagrangianCone L) (hN : IsRetraction L N)
    {X : Finset ℂ} {C : ℝ} {w : ℂ → Phase} (hw : IsBoundedMap L X C w) {s : ℝ} (hs : (s : ℂ) ∉ X)
    (r c : ℝ) : fderiv ℝ N (w s) (fderivWithin ℝ w upperHalf s r + (0, c • (w s).2)) = 0 := by
  have hsX : (s : ℂ) ∈ upperHalf \ (X : Set ℂ) := ⟨by simp [upperHalf], hs⟩
  have h1 : HasDerivAt (fun t : ℝ => ((s + t * r : ℝ) : ℂ)) r 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r).const_add s).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => w ((s + t * r : ℝ) : ℂ)) (fderivWithin ℝ w upperHalf s r)
      0 := by
    have h3 := ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hw.contDiffOn hsX).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
    exact h3.comp_hasDerivAt_of_eq (0 : ℝ) h1 (.of_forall fun t => by simp [upperHalf]) (by simp)
  have h3 : HasDerivAt (fun t : ℝ => 1 + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
  refine hN.fderiv_eq_zero (hw.fibre_ne_zero _ hsX)
    (c := fun t => scaleFibre (1 + t * c) (w ((s + t * r : ℝ) : ℂ))) ?_ (by simp [scaleFibre]) ?_
  · refine (((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).prodMk
      (h3.smul ((ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h2))).congr_deriv ?_
    ext1 <;> simp
  · have h4 : ∀ᶠ t : ℝ in 𝓝 0, ((s + t * r : ℝ) : ℂ) ∉ X :=
      h1.continuousAt.eventually (X.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hs))
    filter_upwards [h4, h3.continuousAt.eventually_const_lt (by simp : (0 : ℝ) < 1 + 0 * c)]
      with t h5 h6 using hL.scale_mem _ (hw.boundary _ h5) _ h6

/-- **Rigid framed discs are slices**: the equations tell their symmetries apart. -/
theorem MarkedDisc.isSlice (h : IsSetting 𝒯 L R V) (hN : IsRetraction L N) {δ δ₀ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) {D : MarkedDisc k n} (hT : D.target ∈ 𝒯)
    (hD : D.IsSpread) (hdisc : IsEndDisc D.target L R V D.point c e D.map) {m : ℕ} {C M : ℝ}
    (hf : D.openPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ 0)) {S : Subgroup ℝˣ}
    (hS : S = ⊥ ∧ n = 2 ∨ S = Units.posSubgroup ℝ ∧ n = 3 ∧
      (∀ s : ℝ, 0 < s → (D.target.scale s).IsSame D.target) ∧
        (k = 1 → ∑ i, V.action (e i) < V.action c)) : D.IsSlice N S := by
  refine ⟨hS.imp_right fun h1 => ⟨h1.1, h1.2.1⟩, fun a b c₀ hc hval => ?_⟩
  have hne : c₀ = 0 ∨ (∀ s : ℝ, 0 < s → (D.target.scale s).IsSame D.target) ∧
      (k = 1 → ∑ i, V.action (e i) < V.action c) :=
    hS.imp (fun h1 => hc h1.1) fun h1 => h1.2.2
  have h𝒯 := h.isFamily
  have hX : ScaledHalfPlane.IsMarking D.marks := hf.isAdmissible.isMarking
  obtain ⟨Z, e', hZ, he', hw⟩ := hdisc.2
  have hset : upperHalf \ (D.marks : Set ℂ) = {z ∈ upperHalf | ∀ b ∈ Z, z ≠ (b : ℂ)} := by
    ext z
    refine and_congr_right fun hz => ⟨fun h1 b hb hzb => h1 ?_, fun h1 h2 => ?_⟩
    · obtain ⟨i, rfl⟩ : b ∈ range D.point := hZ ▸ hb
      simp [marks, hzb]
    · simp only [marks, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, image_univ] at h2
      obtain rfl | ⟨i, rfl⟩ := h2
      · norm_num [upperHalf] at hz
      · exact h1 _ (hZ.subset (mem_range_self i)) rfl
  set x' : Fin Z.card → ℝ := ⇑(Z.orderEmbOfFin rfl) with hx'
  have hset' : puncturedHalf x' = upperHalf \ (D.marks : Set ℂ) := by
    rw [hset]
    ext z
    refine and_congr_right fun _ =>
      ⟨fun h1 b hb => ?_, fun h1 i => h1 _ (Z.orderEmbOfFin_mem rfl i)⟩
    obtain ⟨i, rfl⟩ : b ∈ range x' := by rwa [hx', Finset.range_orderEmbOfFin]
    exact h1 i
  choose κ hκ0 hκ using h.exists_exponent
  -- the parameters of the motions that undo the symmetry near the punctures
  let q : Fin k × Fin 2 → ℝ := fun j =>
    if j.2 = 0 then (a * D.point j.1 + b) / D.radius else a + c₀ / κ (e j.1)
  let g : ℂ → ℂ := fun z => a * z + b - ∑ j, q j • endField D.point D.radius j z
  have hfield := contDiff_endField (x := D.point) hD.radius_pos
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).sub
      (ContDiff.sum fun j _ => (hfield j).const_smul (q j))
  let F : FramedTarget := ⟨D.target.acs, complexFrame D.target.acs, fun _ => 0⟩
  have hF : F.IsComplex := isComplex_complexFrame h𝒯 hT _
  have hu : IsBoundedMap L D.marks C D.map := hf.isBoundedMap
  have hd : IsDisc univ F.acs x' D.map _ _ := isDisc_self (Z.orderEmbOfFin rfl).strictMono
    (hset' ▸ hu.contDiffOn) (hset' ▸ hu.fibre_ne_zero) (by
      rw [hset', hset]
      exact fun z hz => hw.holomorphic z ⟨hz.2, hz.1⟩)
  set v : ℂ → Vec := F.field x' D.map (fun z => fderivWithin ℝ D.map upperHalf z (g z)) +
    c₀ • F.radialField x' D.map with hv
  have hvz : ∀ z ∈ upperHalf \ (D.marks : Set ℂ),
      v z = (complexFrame D.target.acs (D.map z)).inverse
        (fderivWithin ℝ D.map upperHalf z (g z) + (0, c₀ • (D.map z).2)) := fun z hz => by
    rw [← hset'] at hz
    rw [hv, Pi.add_apply, Pi.smul_apply, FramedTarget.radialField, FramedTarget.field,
      FramedTarget.field, if_pos hz, if_pos hz, ← map_smul, ← map_add]
    simp [F]
  have hrad : ContDiffOn ℝ ∞ (F.radialField x' D.map) (puncturedHalf x') :=
    hF.contDiffOn_field hd.contDiffOn hd.fibre_ne_zero (contDiffOn_const.prodMk hd.contDiffOn.snd)
  have hvs : ContDiffOn ℝ ∞ v (upperHalf \ (D.marks : Set ℂ)) := by
    rw [← hset']
    exact (hd.contDiffOn_field_fderivWithin hF hg).add (hrad.const_smul c₀)
  have hframe : ∀ z ∈ upperHalf \ (D.marks : Set ℂ),
      (complexFrame D.target.acs (D.map z)).IsInvertible :=
    fun z hz => hF.isInvertible (hu.fibre_ne_zero z hz)
  have hvb : ∀ s : ℝ, (s : ℂ) ∉ D.marks → v s ∈ boundarySpace N D.target.acs (D.map s) := by
    intro s hs
    have hsX : (s : ℂ) ∈ upperHalf \ (D.marks : Set ℂ) := ⟨by simp [upperHalf], hs⟩
    have h1 : g s = ((g s).re : ℂ) := by
      refine Complex.ext rfl ?_
      simp [g, Complex.im_sum, im_endField]
    change fderiv ℝ N (D.map s) (complexFrame D.target.acs (D.map s) (v s)) = 0
    rw [hvz s hsX, (hframe s hsX).self_apply_inverse, h1]
    exact fderiv_symmetry_eq_zero h.isLagrangianCone hN hu hs _ _
  have hsym (z : ℂ) (hz : 0 < z.im) (hgz : g z = a * z + b) :
      symmetryVelocity D.map a b c₀ z = complexFrame D.target.acs (D.map z) (v z) := by
    have hzX := ScaledHalfPlane.subset_diff_of_pos hX subset_rfl hz
    rw [hvz z hzX, (hframe z hzX).self_apply_inverse, hgz, symmetryVelocity,
      fderivWithin_of_mem_nhds]
    exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun y (hy : 0 < y.im) => (hy.le : 0 ≤ y.im)
  -- the added equations read values where the motions are the identity
  have hvf : ∀ j, ((D.form j).sum fun z ℓ => ℓ (v z)) = 0 := fun j => by
    refine (Finsupp.sum_congr fun z hz => ?_).trans (congrFun hval j)
    obtain ⟨h1, -, h2⟩ := hD.form_mem j z hz
    have hzX := ScaledHalfPlane.subset_diff_of_pos hX subset_rfl h1
    rw [Pi.zero_apply, (hasFDerivAt_nearby_zero hN.contDiffOn (hu.fibre_ne_zero z hzX)).fderiv,
      hsym z h1 (by simp [g, endField_eq_zero hD.radius_pos fun i => (h2 i).le]),
      (hframe z hzX).inverse_apply_self]
  have hveq : ∀ z ∈ upperHalf \ (D.marks : Set ℂ), fderivWithin ℝ v upperHalf z 1 +
      Complex.I • fderivWithin ℝ v upperHalf z Complex.I + linearTerm N D.target.acs D.map z (v z) +
        ∑ j, (-q) j • (D.openPiece.operator N (endWeight D.marks δ 0)).vector j z = 0 := by
    intro z hz
    have hz' := hset'.symm ▸ hz
    have h1 : linearTerm N D.target.acs D.map z = F.potential D.map z :=
      linearTerm_eq_linearPotential hN.contDiffOn hF.contDiffOn_acs (eqOn_refl _ _) hz.1
        ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hz).differentiableWithinAt
          (by simp)) (hu.fibre_ne_zero z hz) (hframe z hz) (hd.holomorphic z hz')
    have h2 : c₀ • dbarOperator x' (F.potential D.map) (F.radialField x' D.map) z = 0 := by
      obtain h2 | ⟨h2, -⟩ := hne
      · rw [h2, zero_smul]
      · rw [hd.dbarOperator_radialField hF hz', smul_zero]
        filter_upwards [eventually_gt_nhds one_pos] with r hr' y
        have h3 := DFunLike.congr_fun ((h2 r hr').1 (hu.fibre_ne_zero z hz)) y
        rw [← h3]
        have h4 (t : ℝ) (y : Phase) : Compactness.fibreScaling t y = scaleFibre t y := rfl
        have h5 (y : Phase) : scaleFibre r (scaleFibre r⁻¹ y) = y := by
          simp [scaleFibre, smul_smul, hr'.ne']
        simp [Target.scale, h4, F, h5]
    have h3 := hd.dbarOperator_fderivWithin hF hz'
      (hg.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
    have h4 : dbarOperator x' (F.potential D.map) v z =
        (fderiv ℝ g z Complex.I - Complex.I * fderiv ℝ g z 1) •
          (F.frame (D.map z)).inverse (fderivWithin ℝ D.map upperHalf z Complex.I) := by
      rw [hv, dbarOperator_add (η := c₀ • F.radialField x' D.map)
        (hd.contDiffOn_field_fderivWithin hF hg) (hrad.const_smul c₀), Pi.add_apply, h3,
        dbarOperator_smul hrad, Pi.smul_apply, h2, add_zero]
    rw [dbarOperator, if_pos hz'] at h4
    rw [h1, h4]
    have h5 (j) : (D.openPiece.operator N (endWeight D.marks δ 0)).vector j z =
        (Complex.I * fderiv ℝ (endField D.point D.radius j) z 1 -
          fderiv ℝ (endField D.point D.radius j) z Complex.I) •
            (F.frame (D.map z)).inverse (fderivWithin ℝ D.map upperHalf z Complex.I) := by
      rw [← hf.isMotion.part_ofFields (fun j => (hfield j).differentiable (by simp)) j hz.1]
      rfl
    have h6 : HasFDerivAt g _ z :=
      (((hasDerivAt_id z).const_mul (a : ℂ)).add_const
        (b : ℂ)).hasFDerivAt.restrictScalars ℝ |>.sub (HasFDerivAt.fun_sum fun j _ =>
          ((hfield j).differentiable (by simp) z).hasFDerivAt.const_smul (q j))
    have h7 : fderiv ℝ g z Complex.I - Complex.I * fderiv ℝ g z 1 =
        ∑ j, q j • (Complex.I * fderiv ℝ (endField D.point D.radius j) z 1 -
          fderiv ℝ (endField D.point D.radius j) z Complex.I) := by
      rw [h6.fderiv]
      simp only [sub_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, sum_apply, smul_apply, smul_sub,
        Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_smul_comm, smul_eq_mul]
      ring
    rw [h7, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by
      rw [h5, Pi.neg_apply, neg_smul, smul_assoc, add_neg_cancel]
  have hvm : MemLp v 4 (ScaledHalfPlane.area D.marks (endWeight D.marks δ 0)) := by
    refine memLp_endWeight hX hvs.continuousOn (fun a' ha' => ⟨δ₀, hδ₀, ?_⟩) ⟨0, by linarith, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, D.point i = a' := by
        simpa [marks, Complex.ext_iff] using ha'
      have h1 := isBigO_dilation h (hδ.trans hδ₀) hr hT hw (hZ.subset (mem_range_self i)) (hκ _)
      rw [hset]
      refine (h1.const_smul_left (-(c₀ / κ (e i)))).congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds _ hD.radius_pos)] with z hz hzi
      have h2 : g z = -(c₀ / κ (e i)) • (z - D.point i) := by
        have h3 (x : Fin k) : q (x, 0) • endField D.point D.radius (x, 0) z +
            q (x, 1) • endField D.point D.radius (x, 1) z =
              if x = i then a * D.point i + b + (a + c₀ / κ (e i)) * (z - D.point i) else 0 := by
          rw [endField_eq hD.radius_pos hD.apart (mem_ball_iff_norm.1 hzi).le,
            endField_eq hD.radius_pos hD.apart (mem_ball_iff_norm.1 hzi).le]
          by_cases hx : x = i
          · have h4 := Complex.ofReal_ne_zero.2 hD.radius_pos.ne'
            simp [q, hx, h4]
          · simp [hx]
        simp only [g, Fintype.sum_prod_type, Fin.sum_univ_two, h3, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        simp
        ring
      have h3 : -(c₀ / κ (e i)) • ((0, κ (e i) • (D.map z).2) : Phase) =
          -(0, c₀ • (D.map z).2) := by
        rw [Prod.smul_mk, smul_smul, neg_mul, div_mul_cancel₀ _ (hκ0 _)]
        simp
      rw [hvz z (hset ▸ hz), h2, Pi.smul_apply, he' i, ← map_smul, map_smul (fderivWithin _ _ _ _),
        smul_sub, h3, sub_neg_eq_add]
    · have h1 := isBigO_symmetry h𝒯 hT hX.1 hu a b c₀
      refine h1.congr' ?_ (by simp)
      have h2 : ∀ᶠ z : ℂ in cobounded ℂ, ∀ i, 2 * D.radius ≤ ‖z - D.point i‖ :=
        eventually_all.2 fun i => by
          filter_upwards [eventually_cobounded_le_norm (2 * D.radius + ‖(D.point i : ℂ)‖)] with z hz
          linarith [norm_sub_norm_le z (D.point i)]
      filter_upwards [mem_inf_of_right (mem_principal_self _), mem_inf_of_left h2,
        mem_inf_of_left (isBounded_def.1 D.marks.finite_toSet.isBounded)] with z hz h3 h4
      rw [hvz z ⟨hz, h4⟩]
      simp [g, endField_eq_zero hD.radius_pos h3]
  obtain ⟨hq0, hv0⟩ := hf.isInvertible.eq_zero hf.isAdmissible hvs hvb hvm hveq hvf
  refine eq_zero_of_symmetryVelocity h hT hdisc hne fun z hz => ?_
  have hq : q = 0 := neg_eq_zero.1 hq0
  rw [hsym z hz (by simp [g, hq]), hv0 z (ScaledHalfPlane.subset_diff_of_pos hX subset_rfl hz),
    map_zero]

end KnotContact.Gluing

end
