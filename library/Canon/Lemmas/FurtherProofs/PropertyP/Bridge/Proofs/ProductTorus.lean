/-
Odd tori in the product of a surface and a circle.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.CyclicFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.SeamSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SliceTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CrossingBand

/-!
# Odd tori in the product of a surface and a circle

A crossing map of a surface is `-1` on one curve, and in the product of the surface and a circle
there is a torus over this curve.  The covering given by two maps to the circle is connected over it
if the determinant of their degrees is odd.

## Main results

* `FurtherProofs.PropertyP.IsCrossing.exists_isAnnularBand`
* `FurtherProofs.PropertyP.IsCircleProduct.exists_isSliceTorus`
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Canon (IsAnnularBand)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map to the circle with two periods has an angle, which grows by the degrees. -/
theorem exists_angle_of_periods {F : (Fin 2 → ℝ) × ℝ → ℂ} (hF : Continuous F)
    (hF1 : ∀ p, ‖F p‖ = 1) (hp : ∀ (i : Fin 2) p, F (p + (Pi.single i 1, 0)) = F p) {d : Fin 2 → ℤ}
    (hd : ∀ i, HasDegree F (fun t => (Pi.single i t, 0)) (d i)) :
    ∃ θ : (Fin 2 → ℝ) × ℝ → ℝ, Continuous θ ∧
      (∀ p, F p = Complex.exp (2 * Real.pi * θ p * Complex.I)) ∧
      ∀ (q q' : Fin 2 → ℝ) h (m : Fin 2 → ℤ), (∀ i, q' i = q i + m i) →
        θ (q', h) = θ (q, h) + ∑ i, d i * m i := by
  let G : C((Fin 2 → ℝ) × ℝ, Circle) :=
    ⟨fun q => ⟨F q, mem_sphere_zero_iff_norm.2 (hF1 _)⟩, hF.subtype_mk _⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (G 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 a ha
  have hLf : ∀ q, F q = Complex.exp (2 * Real.pi * ((2 * Real.pi)⁻¹ * L q : ℝ) * Complex.I) :=
    fun q => by
      have h : ((Circle.exp (L q) : Circle) : ℂ) = F q :=
        congrArg ((↑) : Circle → ℂ) (congrFun hL q)
      rw [← h, Circle.coe_exp]
      push_cast
      field_simp
  have hLc : Continuous fun q => (2 * Real.pi)⁻¹ * L q := by fun_prop
  set θ : (Fin 2 → ℝ) × ℝ → ℝ := fun q => (2 * Real.pi)⁻¹ * L q
  have hadd (i : Fin 2) (t : ℝ) : ((Pi.single i t, 0) : (Fin 2 → ℝ) × ℝ) + (Pi.single i 1, 0) =
      (Pi.single i (t + 1), 0) := by
    rw [Prod.mk_add_mk, ← Pi.single_add, add_zero]
  have h1 (i : Fin 2) (p) : θ (p + (Pi.single i 1, 0)) = θ p + d i := by
    obtain ⟨k, hk⟩ := exists_int_eq_add (α := fun p => θ (p + (Pi.single i 1, 0))) (by fun_prop) hLc
      fun q => by rw [← hLf, ← hLf, hp]
    obtain rfl : k = d i := HasDegree.unique (f := F) (c := fun t => (Pi.single i t, 0))
      ⟨fun t => θ (Pi.single i t, 0),
        hLc.comp ((continuous_single (A := fun _ => ℝ) i).prodMk continuous_const),
        fun t => (congrArg θ (hadd i t)).symm.trans (hk (Pi.single i t, 0)), fun t => hLf _⟩ (hd i)
    exact hk p
  have h2 (i : Fin 2) (p) (m : ℤ) : θ (p + (Pi.single i (m : ℝ), 0)) = θ p + d i * m := by
    have h3 : Periodic (fun t : ℝ => θ (p + (Pi.single i t, 0)) - d i * t) 1 := fun t => by
      have h4 := h1 i (p + (Pi.single i t, 0))
      rw [add_assoc, hadd] at h4
      simp only [h4]
      ring
    have h4 := h3.int_mul m 0
    have h5 : p + (Pi.single i (0 : ℝ), (0 : ℝ)) = p := by
      rw [Pi.single_zero]
      exact add_zero p
    simp only [zero_add, mul_one, mul_zero, sub_zero, h5] at h4
    linarith
  refine ⟨θ, hLc, hLf, fun q q' h m hm => ?_⟩
  have h3 : ((q', h) : (Fin 2 → ℝ) × ℝ) = (q, h) + (Pi.single 0 (m 0 : ℝ), 0) +
      (Pi.single 1 (m 1 : ℝ), 0) := by
    refine Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) ?_ <;> simp [hm]
  rw [h3, h2, h2, Fin.sum_univ_two]
  push_cast
  ring

/-- A basis of a lattice in which two maps with an odd determinant are standard modulo two. -/
theorem exists_standard_basis {d d' : Fin 2 → ℤ} (h : Odd (d 0 * d' 1 - d 1 * d' 0)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, IsUnit M.det ∧ (Odd (∑ k, d k * M k 0) ∧
      Even (∑ k, d k * M k 1)) ∧ Even (∑ k, d' k * M k 0) ∧ Odd (∑ k, d' k * M k 1) := by
  refine ⟨!![d' 1 % 2, d 1 % 2; d' 0 % 2, d 0 % 2], ?_⟩
  simp only [Matrix.det_fin_two_of, Int.isUnit_iff, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.odd_iff, Int.even_iff] at h ⊢
  rcases Int.emod_two_eq_zero_or_one (d 0) with h0 | h0 <;>
  rcases Int.emod_two_eq_zero_or_one (d 1) with h1 | h1 <;>
  rcases Int.emod_two_eq_zero_or_one (d' 0) with h2 | h2 <;>
  rcases Int.emod_two_eq_zero_or_one (d' 1) with h3 | h3 <;>
  simp [Int.sub_emod, Int.mul_emod, Int.add_emod, h0, h1, h2, h3] at h ⊢

/-- The coordinates of a band as a logarithm. -/
private theorem exists_log_coordinates : ∃ E : ℝ × ℝ → ℂ, (∀ p, (E p).re = 2⁻¹ * tubeTime p.2) ∧
    (∀ p, (E p).im = 2 * Real.pi * p.1) ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ E := by
  refine ⟨fun p => (2⁻¹ * tubeTime p.2 : ℝ) + (2 * Real.pi * p.1 : ℝ) * Complex.I, fun p => by simp,
    fun p => by simp, fun p => ?_⟩
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2⁻¹ * tubeTime p.2 :=
    contDiff_const.mul (contDiff_tubeTime.comp contDiff_snd)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => 2⁻¹ * tubeTime p.2)
      ((2⁻¹ : ℝ) • deriv tubeTime p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((contDiff_tubeTime.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_snd).const_mul _
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp p h2).add ((Complex.ofRealCLM.hasFDerivAt.comp p
    ((hasFDerivAt_fst (p := p)).const_mul (2 * Real.pi))).mul_const Complex.I)
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ =>
    ((Complex.ofRealCLM.contDiff.comp h1).add ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_fst)).mul contDiff_const)).contDiffAt) h3 ?_
  have h4 := (deriv_tubeTime_pos p.2).ne'
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · have h5 := congrArg Complex.re hv
    have h6 := congrArg Complex.im hv
    simp [h4] at h5 h6
    exact Prod.ext h6 h5
  · refine ⟨((2 * Real.pi)⁻¹ * w.im, 2 * (deriv tubeTime p.2)⁻¹ * w.re), Complex.ext ?_ ?_⟩ <;>
    · simp [-Complex.ofReal_mul, -Complex.ofReal_inv]
      field_simp

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [T2Space S] [CompactSpace S] {J : S × ℝ → N} {g : S → ℂ}

/-- **The band of a crossing map** with the coordinates of an annular band. -/
theorem IsCrossing.exists_isAnnularBand {b : S → ℂ} (hg : IsCrossing g b) (hb : Continuous b)
    (hb1 : ∀ s, ‖b s‖ = 1) :
    ∃ e : ℝ × ℝ → S, IsAnnularBand (𝓡 2) e ∧ range (fun t => e (t, 0)) = {s | g s = -1} := by
  obtain ⟨c, r, -, hci, hc, -, himg⟩ := hg.exists_annulus hb hb1
  obtain ⟨E, hre, him, hE⟩ := exists_log_coordinates
  have hlog (p) : Real.log ‖Complex.exp (E p)‖ = 2⁻¹ * tubeTime p.2 := by
    rw [Complex.norm_exp, Real.log_exp, hre]
  have hA (p) : |Real.log ‖Complex.exp (E p)‖| < Real.pi := by
    rw [hlog, abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_tubeTime_lt p.2, Real.pi_gt_three]
  have he : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun p => c (Complex.exp (E p)) := fun p =>
    ((hE p).comp _ _ (isLocalDiffeomorphAt_of_analyticAt (by fun_prop) (by simp))).comp _ _
      (hc _ (hA p) (Complex.exp_ne_zero _)).1
  refine ⟨fun p => c (Complex.exp (E p)), ⟨fun p => (he p).contMDiffAt, fun x s => ?_,
    fun p q h => ?_, fun p => ?_⟩, Set.ext fun s => ⟨?_, fun hs => ?_⟩⟩
  · refine congrArg c (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, Complex.ext ?_ ?_⟩) <;>
    simp [hre, him, mul_add]
  · obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hci ⟨hA p, Complex.exp_ne_zero _⟩
      ⟨hA q, Complex.exp_ne_zero _⟩ h)
    have h1 := congrArg Complex.re hm
    have h2 := congrArg Complex.im hm
    simp [hre, him] at h1 h2
    refine ⟨strictMono_tubeTime.injective h1, -m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linarith
  · exact ((he p).mfderivToContinuousLinearEquiv (by simp)).bijective
  · rintro ⟨t, rfl⟩
    refine (hc _ (hA (t, 0)) (Complex.exp_ne_zero _)).2.1.trans ?_
    rw [hlog, tubeTime_eq_self (by simp)]
    simp
  · obtain ⟨u, ⟨hu, hu0⟩, rfl⟩ := himg.ge (show g s ≠ 1 by
      rw [show g s = -1 from hs]
      norm_num)
    have h1 : Complex.exp (Real.log ‖u‖ * Complex.I) = 1 :=
      neg_injective ((hc u hu hu0).2.1.symm.trans hs)
    have h2 := Complex.arg_exp_mul_I (Real.log ‖u‖)
    rw [h1, Complex.arg_one, eq_comm, (toIocMod_eq_self _).2
      ⟨(abs_lt.1 hu).1, by linarith [(abs_lt.1 hu).2]⟩] at h2
    have h3 : ‖u‖ = 1 := by rw [← Real.exp_log (norm_pos_iff.2 hu0), h2, Real.exp_zero]
    have h4 := Complex.norm_mul_exp_arg_mul_I u
    rw [h3, Complex.ofReal_one, one_mul] at h4
    refine ⟨u.arg / (2 * Real.pi), congrArg c (Eq.trans (congrArg Complex.exp ?_) h4)⟩
    refine Complex.ext ?_ ?_
    · simp [hre, tubeTime_eq_self]
    · rw [him, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      simp

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] in
/-- The torus over the core of a band. -/
private theorem IsCircleProduct.exists_isSliceTorus_band (hJ : IsCircleProduct J) {e : ℝ × ℝ → S}
    (he : IsAnnularBand (𝓡 2) e) {a b u : N → ℂ}
    (ha : IsCircleMap a) (hb : IsCircleMap b) (hu : ∀ s t, u (J (s, t)) = -1 → ∃ r, e (r, 0) = s)
    {d d' : Fin 2 → ℤ} (ha0 : HasDegree a (fun t => J (e (0, 0), 2 * Real.pi * t)) (d 0))
    (ha1 : HasDegree a (fun t => J (e (t, 0), 0)) (d 1))
    (hb0 : HasDegree b (fun t => J (e (0, 0), 2 * Real.pi * t)) (d' 0))
    (hb1 : HasDegree b (fun t => J (e (t, 0), 0)) (d' 1)) (h : Odd (d 0 * d' 1 - d 1 * d' 0)) :
    ∃ c, IsSliceTorus a b u c := by
  -- the coordinates in the band
  let E : (Fin 2 → ℝ) × ℝ → N := fun p => J (e (p.1 1, p.2), 2 * Real.pi * p.1 0)
  have hE : Continuous E := by
    have h1 := hJ.isLocalDiffeomorph.contMDiff.continuous
    have h2 := he.contMDiff.continuous
    fun_prop
  have hE1 (q q' : Fin 2 → ℝ) (h h' : ℝ) :
      E (q, h) = E (q', h') ↔ h = h' ∧ ∀ i, ∃ m : ℤ, q' i = q i + m := by
    constructor
    · intro h1
      obtain ⟨h2, k, hk⟩ := hJ.eq_iff.1 h1
      obtain ⟨h3, m, hm⟩ := he.injective_mod _ _ h2
      refine ⟨h3, Fin.forall_fin_two.2 ⟨⟨k, ?_⟩, m, hm⟩⟩
      have hk' : 2 * Real.pi * q' 0 = 2 * Real.pi * q 0 + k * (2 * Real.pi) := hk
      exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    · rintro ⟨rfl, hm⟩
      obtain ⟨k, hk⟩ := hm 0
      obtain ⟨m, hm⟩ := hm 1
      refine hJ.eq_iff.2 ⟨?_, k, ?_⟩
      · show e (q 1, h) = e (q' 1, h)
        rw [hm, he.apply_add_int]
      · show 2 * Real.pi * q' 0 = 2 * Real.pi * q 0 + k * (2 * Real.pi)
        rw [hk]
        ring
  -- the angles
  have key {f : N → ℂ} (hf : IsCircleMap f) {d : Fin 2 → ℤ}
      (h0 : HasDegree f (fun t => J (e (0, 0), 2 * Real.pi * t)) (d 0))
      (h1 : HasDegree f (fun t => J (e (t, 0), 0)) (d 1)) :
      ∃ θ : (Fin 2 → ℝ) × ℝ → ℝ, Continuous θ ∧
        (∀ p, f (E p) = Complex.exp (2 * Real.pi * θ p * Complex.I)) ∧
        ∀ (q q' : Fin 2 → ℝ) h (m : Fin 2 → ℤ), (∀ i, q' i = q i + m i) →
          θ (q', h) = θ (q, h) + ∑ i, d i * m i := by
    refine exists_angle_of_periods (F := f ∘ E) (hf.contMDiff.continuous.comp hE)
      (fun _ => hf.norm_eq_one _) (fun i p => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · refine congrArg f ((hE1 _ _ _ _).2 ⟨by simp, fun k => ⟨-(Pi.single i 1 : Fin 2 → ℤ) k, ?_⟩⟩)
      by_cases hk : k = i
      · subst hk
        simp
      · simp [hk]
    · obtain ⟨θ, h2, h3, h4⟩ := h0
      exact ⟨θ, h2, h3, fun t => by simpa [E] using h4 t⟩
    · obtain ⟨θ, h2, h3, h4⟩ := h1
      exact ⟨θ, h2, h3, fun t => by simpa [E] using h4 t⟩
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := key ha ha0 ha1
  obtain ⟨θ', hθ', hθ1', hθ2'⟩ := key hb hb0 hb1
  -- a basis over which the covering is standard
  obtain ⟨M, hM, hM1, hM2⟩ := exists_standard_basis h
  let P := (Int.castRingHom ℝ).mapMatrix (m := Fin 2)
  have hP1 : P M⁻¹ * P M = 1 := by rw [← map_mul, Matrix.nonsing_inv_mul _ hM, map_one]
  have hP2 : P M * P M⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hM, map_one]
  have hPm (L : Matrix (Fin 2) (Fin 2) ℤ) (s s' : Fin 2 → ℝ) (m : Fin 2 → ℤ)
      (hm : ∀ i, s' i = s i + m i) (i) :
      (P L).mulVec s' i = (P L).mulVec s i + (L.mulVec m i : ℤ) := by
    simp only [P, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hm,
      Fin.sum_univ_two, eq_intCast]
    push_cast
    ring
  have hPi (s : Fin 2 → ℝ) : (P M⁻¹).mulVec ((P M).mulVec s) = s := by
    rw [Matrix.mulVec_mulVec, hP1, Matrix.one_mulVec]
  refine ⟨fun p => E ((P M).mulVec p.1, p.2), ⟨fun p => ?_, fun p p' => ?_, fun x hx => ?_, ?_⟩⟩
  · let T : (Fin 2 → ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
      { toFun := fun p => (((P M).mulVec p.1 1, p.2), 2 * Real.pi * (P M).mulVec p.1 0)
        map_add' := fun p p' => by
          simp [Matrix.mulVec_add, mul_add]
        map_smul' := fun r p => by
          simp [Matrix.mulVec_smul, mul_left_comm] }
    have hT : Function.Injective T := fun p p' hp => by
      have h1 : (P M).mulVec p.1 = (P M).mulVec p'.1 := funext (Fin.forall_fin_two.2
        ⟨mul_left_cancel₀ Real.two_pi_pos.ne' (congrArg (fun w => w.2) hp),
          congrArg (fun w => w.1.1) hp⟩)
      exact Prod.ext (by rw [← hPi p.1, h1, hPi]) (congrArg (fun w => w.1.2) hp)
    have hT' : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hT
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, (Fin 2 → ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ T p :=
      isLocalDiffeomorphAt_of_hasFDerivAt_bijective (f' := T.toContinuousLinearMap)
        (.of_forall fun _ => T.toContinuousLinearMap.contDiff.contDiffAt)
        T.toContinuousLinearMap.hasFDerivAt ⟨hT, hT'⟩
    have h2 := (he.isLocalDiffeomorph (T p).1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (T p).2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact (h1.comp _ _ h2).comp _ _ (hJ.isLocalDiffeomorph _)
  · rw [hE1]
    refine and_congr Iff.rfl ⟨fun h1 => ?_, fun h1 => ?_⟩
    · choose m hm using h1
      refine fun i => ⟨-M⁻¹.mulVec m i, ?_⟩
      have h2 := hPm M⁻¹ _ _ m hm i
      rw [hPi, hPi] at h2
      rw [h2]
      simp
    · choose m hm using h1
      refine fun i => ⟨-M.mulVec m i, ?_⟩
      rw [hPm M _ _ m hm i]
      simp
  · obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective x
    obtain ⟨r, rfl⟩ := hu s t hx
    refine ⟨(P M⁻¹).mulVec ![t / (2 * Real.pi), r], ?_⟩
    show J (e ((P M).mulVec _ 1, 0), 2 * Real.pi * (P M).mulVec _ 0) = _
    rw [Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec]
    simp [mul_div_cancel₀]
  · have hsign {x y : ℤ} (hx : Odd x) (hy : Even y) (k l : ℤ) :
        (-1 : ℂ) ^ (x * k + y * l) = (-1) ^ k := by
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_mul, hx.neg_one_zpow, hy.neg_one_zpow, one_zpow,
        mul_one]
    have hA : Continuous fun p : (Fin 2 → ℝ) × ℝ => ((P M).mulVec p.1, p.2) :=
      (continuous_const.matrix_mulVec continuous_fst).prodMk continuous_snd
    have hsum (c : Fin 2 → ℤ) (m : Fin 2 → ℤ) : ∑ k, c k * M.mulVec m k =
        (∑ k, c k * M k 0) * m 0 + (∑ k, c k * M k 1) * m 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    refine ⟨![fun p => Complex.exp (Real.pi * θ ((P M).mulVec p.1, p.2) * Complex.I),
      fun p => Complex.exp (Real.pi * θ' ((P M).mulVec p.1, p.2) * Complex.I)],
      Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun s s' h m hm => ?_, fun s s' h m hm => ?_⟩⟩
    · have := hθ.comp hA
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp this)).mul
        continuous_const).cexp
    · have := hθ'.comp hA
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp this)).mul
        continuous_const).cexp
    · refine Eq.trans ?_ (hθ1 _).symm
      rw [Matrix.cons_val_zero, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    · refine Eq.trans ?_ (hθ1' _).symm
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    · show Complex.exp (Real.pi * θ ((P M).mulVec s', h) * Complex.I) =
        _ * Complex.exp (Real.pi * θ ((P M).mulVec s, h) * Complex.I)
      rw [hθ2 _ _ h _ (hPm M s s' m hm), Complex.ofReal_add, Complex.ofReal_intCast,
        exp_pi_mul_add_int, hsum, hsign hM1.1 hM1.2]
    · show Complex.exp (Real.pi * θ' ((P M).mulVec s', h) * Complex.I) =
        _ * Complex.exp (Real.pi * θ' ((P M).mulVec s, h) * Complex.I)
      rw [hθ2' _ _ h _ (hPm M s s' m hm), Complex.ofReal_add, Complex.ofReal_intCast,
        exp_pi_mul_add_int, hsum, add_comm, hsign hM2.2 hM2.1]

/-- **The torus over the curve of a crossing map** is odd if the determinant of the degrees of the
two labels is. -/
theorem IsCircleProduct.exists_isSliceTorus (hJ : IsCircleProduct J) {p : N → S} {z : N → ℂ}
    (hp : ∀ q, p (J q) = q.1) (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I))
    (o : Manifold.Orientation (𝓡 2) S) {l r : S → ℂ} (hl : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ l)
    (hl1 : ∀ s, ‖l s‖ = 1) (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r) (hr1 : ∀ s, ‖r s‖ = 1)
    (hg : IsCrossing g r) {i j : ℕ} {m : ℤ} (hm : circlePairing o g l = m) (h : Odd (i + j * m)) :
    ∃ c, IsSliceTorus (fun x => l (p x) * z x ^ i) (fun x => r (p x) * z x ^ j)
      (fun x => g (p x)) c := by
  obtain ⟨e, he, heg⟩ := hg.exists_isAnnularBand hr.continuous hr1
  have hc : Continuous fun t : ℝ => e (t, 0) := he.contMDiff.continuous.comp (by fun_prop)
  have hi : InjOn (fun t : ℝ => e (t, 0)) (Ico 0 1) := fun t ht t' ht' h => by
    obtain ⟨-, k, hk⟩ := he.injective_mod _ _ h
    have hk' : t' = t + k := hk
    have h1 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
    have h2 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
    obtain rfl : k = 0 := by
      norm_cast at h1 h2
      omega
    simp [hk']
  have key {f : S → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1) (i : ℕ) {m : ℤ}
      (hm : circlePairing o g f = m) : ∃ d : ℤ, (d = m ∨ d = -m) ∧
        HasDegree (fun x => f (p x) * z x ^ i) (fun t => J (e (t, 0), 0)) d ∧
        HasDegree (fun x => f (p x) * z x ^ i) (fun t => J (e (0, 0), 2 * Real.pi * t)) i := by
    obtain ⟨d, hd⟩ := exists_hasDegree (f := f) (hf.continuous.comp hc) (fun _ => hf1 _)
      fun t => he.periodic t 0
    have h1 := abs_circlePairing_eq o hg.contMDiff hg.norm_eq_one hf hf1
      (fun s hs => hg.mfderiv_ne_zero s (by rw [hs]; norm_num))
      ⟨hc, fun t => he.periodic t 0, fun t => heg.le ⟨t, rfl⟩⟩ hi heg hd
    rw [hm] at h1
    obtain ⟨θ, h2, h3, h4⟩ := hd
    refine ⟨d, abs_eq_abs.1 (by exact_mod_cast h1.symm), ⟨θ, h2, h3, fun t => ?_⟩,
      fun t => θ 0 + i * t, by fun_prop, fun t => by push_cast; ring, fun t => ?_⟩
    · simpa [hp, hz] using h4 t
    · beta_reduce
      rw [hp, hz, h4, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  obtain ⟨m', hm', hgr⟩ := hg.exists_odd hr hr1 o
  obtain ⟨d, hd, hd1, hd0⟩ := key hl hl1 i hm
  obtain ⟨d', hd', hd1', hd0'⟩ := key hr hr1 j hgr
  have hmap {f : S → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1) (i : ℕ) :
      IsCircleMap fun x => f (p x) * z x ^ i := hJ.isCircleMap_mul hp hz hf hf1
  refine hJ.exists_isSliceTorus_band he (hmap hl hl1 i) (hmap hr hr1 j) (fun s t hst => heg.ge ?_)
    (d := ![i, d]) (d' := ![j, d']) hd0 hd1 hd0' hd1' ?_
  · rwa [hp] at hst
  · have h1 : Odd d' := by rcases hd' with rfl | rfl <;> simp [hm']
    have h2 : Odd d ↔ Odd m := by rcases hd with rfl | rfl <;> simp
    show Odd ((i : ℤ) * d' - d * j)
    simp only [Int.odd_sub, Int.odd_add, Int.odd_mul, h1, h2, ← Int.not_odd_iff_even] at h ⊢
    tauto

end FurtherProofs.PropertyP
