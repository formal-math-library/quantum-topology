/-
The velocity of a solution of the equation of anti-self-duality on an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CutVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.PieceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut

/-!
# The velocity of a solution

On an end of a four-manifold the equation of anti-self-duality does not change in the direction of
the time.  So the velocity of a solution, that is, its curvature in the direction of the time,
solves the linearised equation there.  Its norm is the density of the energy.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.cutVelocity W k ψ A`: the velocity on an end,
  multiplied by a function of the time.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsSolutionOn.deformation_smul_curvatureForm`: the
  velocity on the cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_cutVelocity`: the velocity on an end,
  cut off.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **The velocity of a solution** on the cylinder.  Multiplied by a function of the time it solves
the linearised equation where the function is constant. -/
theorem SliceTerm.IsSolutionOn.deformation_smul_curvatureForm {N : SliceDatum J} {s : Set ℝ}
    {A : ℝ × N.Slice → FormSpace} (h : N.term.IsSolutionOn s A) :
    N.bundle.cylinder.IsConnection (fun p => N.bundle.cylinder.curvatureForm A p 0) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → ∀ p : ℝ × N.Slice, s ∈ 𝓝 p.1 →
        N.bundle.cylinder.deformation A
            (fun q => χ q.1 • N.bundle.cylinder.curvatureForm A q 0) p +
          N.perturbation.deriv A (fun q => χ q.1 • N.bundle.cylinder.curvatureForm A q 0) p =
            deriv χ p.1 • N.bundle.cylinder.curvatureForm A p 0 := by
  obtain ⟨u, hu, -, hu0⟩ := N.bundle.exists_temporalGauge h.isConnection
  have hB := h.gaugeTransform hu
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hw := inv_mem_gaugeGroup hu
  have hA : N.bundle.cylinder.gaugeTransform (fun y => (u y)⁻¹)
      (N.bundle.cylinder.gaugeTransform u A) = A := by
    rw [← gaugeTransform_mul hu hw, show u * (fun y => (u y)⁻¹) = 1 from funext fun y =>
      mul_inv_cancel₀ (h0 y), gaugeTransform_one]
  set B := N.bundle.cylinder.gaugeTransform u A
  have hf : N.term.IsFlowLine s (timeSlice B) :=
    N.term.isFlowLine_timeSlice hB.isConnection hu0 hB.selfDualCurvature_add
  have hBp : pathForm (timeSlice B) = B :=
    funext fun p => PiLp.ext (Fin.cases (hu0 p).symm fun i => rfl)
  have hv := hf.isConnectionPath.velocity.isConnection_pathForm
  have hvA (p : ℝ × N.Slice) : N.bundle.cylinder.curvatureForm A p 0 =
      conjForm (fun y => (u y)⁻¹) (pathForm (pathVelocity (timeSlice B))) p := by
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · have h1 : N.bundle.cylinder.curvature A 0 0 p = 0 := by
        linear_combination (norm := module) (1 / 2 : ℝ) • N.bundle.cylinder.curvature_swap A 0 0 p
      refine h1.trans ?_
      show (0 : ℍ[ℝ]) = ((u p)⁻¹)⁻¹ * 0 * (u p)⁻¹
      simp
    · show N.bundle.cylinder.curvature A 0 i.succ p =
        ((u p)⁻¹)⁻¹ * pathVelocity (timeSlice B) p.1 p.2 i * (u p)⁻¹
      rw [← hf.isConnectionPath.curvature_pathForm_zero, hBp,
        curvature_gaugeTransform (h.isConnection.1.isDiffAt p) (hu.1.isSmoothAt p) (h0 p), inv_inv,
        mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel₀ (h0 p), mul_one,
        mul_inv_cancel_left₀ (h0 p)]
  simp only [hvA]
  refine ⟨hv.conjForm hw, fun χ hχ p hp => ?_⟩
  · set v := pathForm (pathVelocity (timeSlice B))
    set a : ℝ × N.Slice → FormSpace := fun q => χ q.1 • v q
    have ha : N.bundle.cylinder.IsConnection a := hv.smul (hχ.contMDiff.comp contMDiff_fst)
    have hs : (fun q => χ q.1 • conjForm (fun y => (u y)⁻¹) v q) =
        conjForm (fun y => (u y)⁻¹) a := by
      funext q
      ext i : 1
      show χ q.1 • (((u q)⁻¹)⁻¹ * v q i * (u q)⁻¹) = ((u q)⁻¹)⁻¹ * (χ q.1 • v q i) * (u q)⁻¹
      rw [mul_smul_comm, smul_mul_assoc]
    have h1 := SliceDatum.deformation_smul_velocity hf hχ hp
    rw [hBp] at h1
    have h2 : N.bundle.cylinder.deformation A (conjForm (fun y => (u y)⁻¹) a) p =
        conjForm (fun y => (u y)⁻¹) (N.bundle.cylinder.deformation B a) p := by
      rw [← deformation_gaugeTransform (hw.1.isSmoothAt p) (inv_ne_zero (h0 p)) (ha.1.isDiffAt p),
        hA]
    have h3 : N.perturbation.deriv A (conjForm (fun y => (u y)⁻¹) a) p =
        conjForm (fun y => (u y)⁻¹) (N.perturbation.deriv B a) p := by
      have h4 := congrFun (N.term.deriv_gaugeTransform
        (hB.isConnection.isConnectionPath_timeSlice.isConnection p.1)
        (ha.isConnectionPath_timeSlice.isConnection p.1) (slice_mem_gaugeGroup hw p.1)) p.2
      rw [← timeSlice_gaugeTransform hw.1, hA] at h4
      have h5 (C c : ℝ × N.Slice → FormSpace) : N.perturbation.deriv C c p =
          headForm 3 ℍ[ℝ] (N.term.deriv (timeSlice C p.1) (timeSlice c p.1) p.2) := one_smul ℝ _
      refine (h5 _ _).trans ((congrArg (headForm 3 ℍ[ℝ]) h4).trans ?_)
      refine PiLp.ext fun i => ?_
      show _ = ((u p)⁻¹)⁻¹ * N.perturbation.deriv B a p i * (u p)⁻¹
      rw [h5]
      refine Fin.cases ?_ (fun i => rfl) i
      exact (by simp : (0 : ℍ[ℝ]) = ((u p)⁻¹)⁻¹ * 0 * (u p)⁻¹)
    rw [hs, h2, h3]
    ext i : 1
    have h4 : N.bundle.cylinder.deformation B a p i + N.perturbation.deriv B a p i =
        deriv χ p.1 • v p i := congrArg (fun w : FormSpace => w i) h1
    show ((u p)⁻¹)⁻¹ * N.bundle.cylinder.deformation B a p i * (u p)⁻¹ +
      ((u p)⁻¹)⁻¹ * N.perturbation.deriv B a p i * (u p)⁻¹ =
        deriv χ p.1 • (((u p)⁻¹)⁻¹ * v p i * (u p)⁻¹)
    rw [← add_mul, ← mul_add, h4, mul_smul_comm, smul_mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

/-- The velocity of the connection `A` on the end `k`, that is, its curvature in the direction of
the time, multiplied by the function `ψ` of the time. -/
def cutVelocity (W : F.Ends N ε) (k : κ) (ψ : ℝ → ℝ) (A : M → FormSpace) : M → FormSpace :=
  (W.endAt k).map.target.indicator fun x => ψ (W.time x) • F.curvatureForm A x 0

omit [J.Boundaryless] in
/-- The norm of the velocity is the density of the energy. -/
theorem enorm_cutVelocity_sq (W : F.Ends N ε) (k : κ) (ψ : ℝ → ℝ) (A : M → FormSpace) (x : M) :
    ‖W.cutVelocity k ψ A x‖ₑ ^ 2 = (W.endAt k).map.target.indicator
      (fun x => ‖ψ (W.time x)‖ₑ ^ 2 * F.endDensity W.time A x) x := by
  by_cases hx : x ∈ (W.endAt k).map.target
  · have h0 : 0 < W.time x := by
      have h1 := (W.endAt k).map.map_target hx
      rw [← (W.endAt k).map.right_inv hx]
      exact (((W.endAt k).mem_source_map _).1 h1).trans_eq (W.isEndSystem.apply_map k _ h1).symm
    have h1 : F.curvature A 0 0 x = 0 := by
      linear_combination (norm := module) (1 / 2 : ℝ) • F.curvature_swap A 0 0 x
    have h2 : ‖F.curvatureForm A x 0‖ ^ 2 = ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      simp [curvatureForm, h1]
    rw [cutVelocity, indicator_of_mem hx, indicator_of_mem hx, enorm_smul, mul_pow, endDensity,
      if_pos h0, ← h2, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · rw [cutVelocity, indicator_of_notMem hx, indicator_of_notMem hx]
    simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] {W : F.Ends N ε} {P : Perturbation F}
  {R : ℝ}

/-- **The velocity of a solution on an end**, multiplied by a function of the time.  Far out it
solves the linearised equation where the function is constant. -/
theorem exists_cutVelocity (hR : 0 ≤ R) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) :
    ∃ R', ∀ {A}, F.IsConnection A → ∀ (k : κ) {ψ : ℝ → ℝ} {a b c : ℝ}, R' < a → b < c →
      (∀ x ∈ W.piece k (Iio c), P.equation A x = 0) → ContDiff ℝ ∞ ψ → (∀ t ∉ Icc a b, ψ t = 0) →
        F.IsConnection (W.cutVelocity k ψ A) ∧ HasCompactSupport (W.cutVelocity k ψ A) ∧
          ∀ᵐ x ∂T.volume, ‖F.deformation A (W.cutVelocity k ψ A) x +
            P.deriv A (W.cutVelocity k ψ A) x‖ₑ = ‖W.cutVelocity k (deriv ψ) A x‖ₑ := by
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact (W.isEndSystem.isCompact_le R)
  obtain ⟨R₁, hR₁⟩ := (hL.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max R R₁, fun {A} hA k ψ a b c ha hbc hA0 hψ h0 => ?_⟩
  have hRa : R < a := (le_max_left _ _).trans_lt ha
  have hR₁a : R₁ < a := (le_max_right _ _).trans_lt ha
  obtain ⟨r, hRr, hra⟩ := exists_between hRa
  obtain ⟨D, hD, hDA, -⟩ := exists_isSolutionOn_piece (hP k) hA hR hRr (Θ := Ico r c)
    (fun t ht => ht.1) fun x hx => hA0 x ⟨hx.1, hx.2.2⟩
  obtain ⟨hv, hv'⟩ := hD.deformation_smul_curvatureForm
  set v := fun p => (N k).bundle.cylinder.curvatureForm D p 0
  set e := W.endAt k
  have hε := W.sign_mul_self k
  -- the cut-off velocity on the cylinder
  set χ : ℝ → ℝ := fun t => ψ (ε k * t)
  have hχ : ContDiff ℝ ∞ χ := hψ.comp (contDiff_const.mul contDiff_id)
  set w : ℝ × (N k).Slice → FormSpace := fun p => χ p.1 • v p
  have hw : (N k).bundle.cylinder.IsConnection w := hv.smul (hχ.contMDiff.comp contMDiff_fst)
  set K : Set (ℝ × (N k).Slice) := ((ε k * ·) ⁻¹' Icc a b) ×ˢ univ
  have hK : IsCompact K := ((Homeomorph.mulLeft₀ (ε k)
    (left_ne_zero_of_mul_eq_one hε)).isCompact_preimage.2 isCompact_Icc).prod isCompact_univ
  have hKe : K ⊆ e.map.source := fun p hp =>
    (e.mem_source_map p).2 ((hR.trans_lt hRa).trans_le hp.1.1)
  have hK0 : ∀ p ∉ K, w p = 0 := fun p hp => by
    show ψ (ε k * p.1) • v p = 0
    rw [h0 _ fun h => hp ⟨h, mem_univ _⟩, zero_smul]
  have htime {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : W.time (e.map p) = ε k * p.1 :=
    W.isEndSystem.apply_map k p ((e.mem_source_map p).2 hp)
  have hvA {p : ℝ × (N k).Slice} (hp : r ≤ ε k * p.1) :
      F.curvatureForm A (e.map p) 0 = v p := PiLp.ext fun i => by
    refine Eq.trans ?_ (curvature_congr (hDA p hp) (i := 0) (j := i)).symm
    exact (curvature_comp (F' := (N k).bundle.cylinder) e.isIdentification
      ((e.mem_source_map p).2 ((hR.trans_lt hRr).trans_le hp)) (hA.1.isDiffAt _) 0 i).symm
  have hcut (φ : ℝ → ℝ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      W.cutVelocity k φ A (e.map p) = φ (ε k * p.1) • F.curvatureForm A (e.map p) 0 :=
    (indicator_of_mem (e.map.map_source ((e.mem_source_map p).2 hp)) _).trans
      (congrArg (fun t => φ t • F.curvatureForm A (e.map p) 0) (htime hp))
  have hum {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : W.cutVelocity k ψ A (e.map p) = w p := by
    rw [hcut ψ hp]
    rcases le_or_gt r (ε k * p.1) with h | h
    · rw [hvA h]
    · rw [hK0 _ fun h' => (h.trans hra).not_ge h'.1.1,
        h0 _ fun h' => (h.trans hra).not_ge h'.1, zero_smul]
  obtain ⟨hu, hu0⟩ := e.isIdentification.forms.isSmooth_indicator hw.1 hK hKe hK0
  have hue : e.map.target.indicator (w ∘ e.map.symm) = W.cutVelocity k ψ A := by
    funext x
    by_cases hx : x ∈ e.map.target
    · rw [indicator_of_mem hx, Function.comp_apply,
        ← hum ((e.mem_source_map _).1 (e.map.map_target hx)), e.map.right_inv hx]
    · rw [indicator_of_notMem hx]
      exact (indicator_of_notMem hx _).symm
  have huc : F.IsConnection (W.cutVelocity k ψ A) :=
    hue ▸ ⟨hu, re_indicator_eq_zero fun x i => hw.2 _ i⟩
  rw [hue] at hu hu0
  set u := W.cutVelocity k ψ A
  have hKc := hK.image_of_continuousOn (e.map.continuousOn.mono hKe)
  have hus : HasCompactSupport u := .intro hKc hu0
  refine ⟨huc, hus, ?_⟩
  · filter_upwards [Perturbation.ae_majorant_ne_top (P := P) hu (hu.memLp 2 hus).2.ne] with x hx
    by_cases hxa : x ∈ e.map.target ∧ W.time x ∈ Icc a b
    · obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × (N k).Slice, 0 < ε k * p.1 ∧ e.map p = x :=
        ⟨_, (e.mem_source_map _).1 (e.map.map_target hxa.1), e.map.right_inv hxa.1⟩
      have hpa : ε k * p.1 ∈ Icc a b := htime hp ▸ hxa.2
      have hrp : r < ε k * p.1 := hra.trans_le hpa.1
      have hc : Continuous fun q : ℝ × (N k).Slice => ε k * q.1 := by fun_prop
      have h1 := deformation_add_deriv_map (hP k) hR hA huc (A' := D) (a' := w)
        (hRa.trans_le hpa.1) hx (fun y => (hDA (p.1, y) hrp.le).self_of_nhds)
        (fun y => (hum (p := (p.1, y)) hp).symm)
        (mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds hp) fun q hq => (hum hq).symm)
      have h2 : {t | ε k * t ∈ Ico r c} ∈ 𝓝 p.1 := mem_of_superset
        ((isOpen_Ioo.preimage (continuous_const_mul (ε k))).mem_nhds ⟨hrp, hpa.2.trans_lt hbc⟩)
          (preimage_mono Ioo_subset_Ico_self)
      have h3 : ‖ε k‖ₑ = 1 := by rcases mul_self_eq_one_iff.1 hε with h | h <;> simp [h]
      rw [h1, hv' χ hχ p h2, hcut _ hp, hvA hrp.le,
        show deriv χ p.1 = _ from deriv_comp_mul_left _ _ _, smul_assoc, enorm_smul, h3, one_mul]
    · have h1 : x ∉ e.map '' K := by
        rintro ⟨p, hp, rfl⟩
        exact hxa ⟨e.map.map_source (hKe hp),
          (htime (hR.trans_lt (hRa.trans_le hp.1.1))).symm ▸ hp.1⟩
      have h2 : u =ᶠ[𝓝 x] 0 := mem_of_superset (hKc.isClosed.isOpen_compl.mem_nhds h1) hu0
      have h3 : P.deriv A u x = 0 := by
        rcases le_or_gt (W.time x) R with hτ | hτ
        · have h4 := P.enorm_deriv_le x hA huc
          rw [hPL _ (fun _ => 0) (fun y hy => ?_) hτ] at h4
          · have h5 : P.majorant.toFun (fun _ => 0) x = 0 := by
              simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
            rwa [h5, nonpos_iff_eq_zero, enorm_eq_zero] at h4
          · show ‖u y‖ₑ = 0
            rw [hu0, enorm_zero]
            rintro ⟨p, hp, rfl⟩
            exact (hR₁ (mem_image_of_mem _ hy)).not_gt (hR₁a.trans_le (hp.1.1.trans_eq
              (htime (hR.trans_lt (hRa.trans_le hp.1.1))).symm))
        · obtain ⟨l, q, hq, rfl⟩ : ∃ l, ∃ q ∈ (W.endAt l).map.source, (W.endAt l).map q = x :=
            W.isEndSystem.exists_map_eq (hR.trans_lt hτ)
          have h4 : W.time ((W.endAt l).map q) = ε l * q.1 := W.isEndSystem.apply_map l q hq
          have hq0 : 0 < ε l * q.1 := ((W.endAt l).mem_source_map q).1 hq
          have h5 (z : (N l).Slice) : u ((W.endAt l).map (q.1, z)) = 0 := hu0 _ (by
            rintro ⟨p, hp, hpz⟩
            have hqz := ((W.endAt l).mem_source_map (q.1, z)).2 hq0
            have h6 : W.time ((W.endAt l).map (q.1, z)) = ε l * q.1 :=
              W.isEndSystem.apply_map l _ hqz
            obtain rfl : k = l := by_contra fun h => disjoint_left.1 (W.isEndSystem.disjoint h)
              (e.map.map_source (hKe hp)) (hpz ▸ (W.endAt l).map.map_source hqz)
            refine hxa ⟨e.map.map_source hq, ?_⟩
            rw [h4, ← h6, ← hpz, htime (hR.trans_lt (hRa.trans_le hp.1.1))]
            exact hp.1)
          have h6 : (W.toEnd l).slice u q.1 = (0 : ℝ) • (W.toEnd l).slice A q.1 :=
            funext fun z => PiLp.ext fun i => by
              refine (congrArg (fun v : FormSpace => v i.succ) (h5 z)).trans ?_
              simp
          have h7 := (W.toEnd l).isConnection_slice hA hq0
          refine ((hP l).deriv_eq hR hA huc (hτ.trans_eq h4) hx).trans ?_
          rw [h6, (W.toEnd l).term.deriv_smul 0 h7 h7, zero_smul]
          exact PiLp.ext (Fin.cases rfl fun i => rfl)
      rw [deformation_eq_zero A h2, h3, add_zero]
      refine congrArg enorm (indicator_apply_eq_zero.2 fun h => ?_).symm
      have h4 : ψ =ᶠ[𝓝 (W.time x)] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds fun h' => hxa ⟨h, h'⟩] with t ht
        exact h0 t ht
      rw [h4.deriv_eq]
      simp

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
