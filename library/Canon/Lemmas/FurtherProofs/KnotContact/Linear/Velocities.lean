/-
The velocities of the symmetries of a disc solve its linearised equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ZeroTerm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Velocities

A holomorphic map stays holomorphic when the domain is moved by automorphisms, and when its
covectors are scaled, if the almost complex structure does not see the scale.  So the velocities of
these motions solve the linearised equation.

## Main results

* `KnotContact.FramedTarget.IsComplex.contDiffOn_potential`: the term of order zero is smooth.
* `KnotContact.FramedTarget.IsComplex.dbarOperator_field`: the linearised equation of a velocity.
* `KnotContact.IsDisc.dbarOperator_fderivWithin`: the motions of the domain.
* `KnotContact.IsDisc.dbarOperator_velocity`: the automorphisms of the domain.
* `KnotContact.IsDisc.dbarOperator_radialField`: the scaling of covectors.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {u V : ℂ → Phase} {z : ℂ}

/-- Off the punctures the derivative of a smooth function is smooth. -/
theorem contDiffOn_fderivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ξ : ℂ → F}
    (h : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ ξ upperHalf) (puncturedHalf x) := fun z hz =>
  (((h z hz).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz)).fderivWithin_right
    uniqueDiffOn_upperHalf (by simp) hz.1).mono fun _ h => h.1

/-- The term of order zero of the linearised equation is smooth off the punctures. -/
theorem FramedTarget.IsComplex.contDiffOn_potential (hT : T.IsComplex)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0) :
    ContDiffOn ℝ ∞ (T.potential u) (puncturedHalf x) := by
  have h1 := contDiffOn_fderivWithin hu
  refine (hT.contDiffOn_zeroTerm hu h0 h1 (h1.clm_apply
    (contDiffOn_const (c := Complex.I)))).congr fun z hz => ?_
  exact hT.termOn_eq (uniqueDiffOn_upperHalf z hz.1) (((hu z hz).mono_of_mem_nhdsWithin
    (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)) (h0 z hz)

/-- **The linearised equation of a velocity** `V` along the map `u`. -/
theorem FramedTarget.IsComplex.dbarOperator_field (hT : T.IsComplex) (hz : z ∈ puncturedHalf x)
    (hu : DifferentiableWithinAt ℝ u upperHalf z) (h0 : (u z).2 ≠ 0)
    (hV : DifferentiableWithinAt ℝ V upperHalf z) :
    dbarOperator x (T.potential u) (T.field x u V) z = (T.frame (u z)).inverse
      (fderivWithin ℝ V upperHalf z 1 + T.acs (u z) (fderivWithin ℝ V upperHalf z Complex.I) +
        fderiv ℝ T.acs (u z) (V z) (fderivWithin ℝ u upperHalf z Complex.I)) := by
  have hi := hT.isInvertible h0
  have hF : DifferentiableWithinAt ℝ (fun w => T.frame (u w)) upperHalf z :=
    DifferentiableAt.comp_differentiableWithinAt (g := T.frame) z
      ((hT.contDiffAt_frame h0).differentiableAt (by simp)) hu
  set ξ := T.field x u V with hξ
  have hn : ∀ᶠ w in 𝓝[upperHalf] z, w ∈ puncturedHalf x ∧ (u w).2 ≠ 0 :=
    inter_mem (puncturedHalf_mem_nhdsWithin hz) (hu.continuousWithinAt.snd.eventually_ne h0)
  have hξw : ∀ w ∈ puncturedHalf x, ξ w = (T.frame (u w)).inverse (V w) := fun w hw => if_pos hw
  have hξd : DifferentiableWithinAt ℝ ξ upperHalf z := by
    refine DifferentiableWithinAt.congr_of_eventuallyEq
      (f := fun w => (T.frame (u w)).inverse (V w)) ?_ (hn.mono fun w hw => hξw w hw.1) (hξw z hz)
    exact (DifferentiableAt.comp_differentiableWithinAt (g := ContinuousLinearMap.inverse) z
      (hi.contDiffAt_map_inverse.differentiableAt (n := ∞) (by simp)) hF).clm_apply hV
  have hVw : ∀ w ∈ puncturedHalf x, (u w).2 ≠ 0 → V w = T.frame (u w) (ξ w) := fun w hw hw' => by
    rw [hξw w hw, (hT.isInvertible hw').self_apply_inverse]
  have hd : ∀ a, fderivWithin ℝ V upperHalf z a =
      fderivWithin ℝ (fun w => T.frame (u w)) upperHalf z a (ξ z) +
        T.frame (u z) (fderivWithin ℝ ξ upperHalf z a) := fun a => by
    have h := (hF.hasFDerivWithinAt.clm_apply hξd.hasFDerivWithinAt).congr_of_eventuallyEq (f₁ := V)
      (hn.mono fun w hw => hVw w hw.1 hw.2) (hVw z hz h0)
    rw [h.fderivWithin (uniqueDiffOn_upperHalf z hz.1)]
    simp [add_comm]
  rw [dbarOperator, if_pos hz, hd, hd, hVw z hz h0, map_add (T.acs (u z))]
  have hB : T.potential u z (ξ z) = (T.frame (u z)).inverse
      (fderivWithin ℝ (fun w => T.frame (u w)) upperHalf z 1 (ξ z) +
        T.acs (u z) (fderivWithin ℝ (fun w => T.frame (u w)) upperHalf z Complex.I (ξ z)) +
          fderiv ℝ T.acs (u z) (T.frame (u z) (ξ z)) (fderivWithin ℝ u upperHalf z Complex.I)) :=
    rfl
  rw [hB]
  simp only [map_add, hT.inverse_acs h0, hi.inverse_apply_self]
  abel

variable {L : Set Phase} {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}

/-- **Motions of the domain.**  The linearised equation of the velocity of a disc along a vector
field of the domain. -/
theorem IsDisc.dbarOperator_fderivWithin (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    (hz : z ∈ puncturedHalf x) {c : ℂ → ℂ} {c' : ℂ →L[ℝ] ℂ}
    (hc : HasFDerivWithinAt c c' upperHalf z) :
    dbarOperator x (T.potential u) (T.field x u fun w => fderivWithin ℝ u upperHalf w (c w)) z =
      (c' Complex.I - Complex.I * c' 1) •
        (T.frame (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I) := by
  have hn := puncturedHalf_mem_nhdsWithin hz
  have h0 := hu.fibre_ne_zero z hz
  have hus : ContDiffWithinAt ℝ ∞ u upperHalf z := (hu.contDiffOn z hz).mono_of_mem_nhdsWithin hn
  have hud := hus.differentiableWithinAt (by simp)
  have hS := uniqueDiffOn_upperHalf z hz.1
  set A : ℂ → ℂ →L[ℝ] Phase := fderivWithin ℝ u upperHalf with hA
  have hAd : DifferentiableWithinAt ℝ A upperHalf z :=
    ((contDiffOn_fderivWithin hu.contDiffOn z hz).mono_of_mem_nhdsWithin hn).differentiableWithinAt
      (by simp)
  set A' := fderivWithin ℝ A upperHalf z with hA'
  have hsymm : ∀ v w, A' v w = A' w v := by
    refine ContDiffWithinAt.isSymmSndFDerivWithinAt hus
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) uniqueDiffOn_upperHalf ?_ hz.1
    rw [show interior upperHalf = {z : ℂ | 0 < z.im} from Complex.interior_setOfPred_le_im 0,
      Complex.closure_setOfPred_lt_im]
    exact hz.1
  have hV : HasFDerivWithinAt (fun w => A w (c w)) _ upperHalf z :=
    hAd.hasFDerivWithinAt.clm_apply hc
  have hJd : HasFDerivWithinAt (fun w => T.acs (u w)) _ upperHalf z :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := T.acs) z
      ((hT.contDiffAt_acs h0).differentiableAt (by simp)).hasFDerivAt hud.hasFDerivWithinAt
  have hE : HasFDerivWithinAt (fun w => A w 1 + T.acs (u w) (A w Complex.I)) _ upperHalf z :=
    (hAd.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const (1 : ℂ) z upperHalf)).add
      (hJd.clm_apply (hAd.hasFDerivWithinAt.clm_apply
        (hasFDerivWithinAt_const Complex.I z upperHalf)))
  have hE0 := (hE.congr_of_eventuallyEq (f₁ := fun _ => 0) (mem_of_superset hn fun w hw =>
    (hu.holomorphic w hw).symm) (hu.holomorphic z hz).symm).fderivWithin hS
  rw [hT.dbarOperator_field hz hud h0 hV.differentiableWithinAt, hV.fderivWithin hS]
  have h1 : A' (c z) 1 + (T.acs (u z) (A' (c z) Complex.I) +
      fderiv ℝ T.acs (u z) (A z (c z)) (A z Complex.I)) = 0 := by
    simpa using (DFunLike.congr_fun hE0 (c z)).symm
  have h2 (a : ℂ) : (T.frame (u z)).inverse (A z a) =
      (-(Complex.I * a)) • (T.frame (u z)).inverse (A z Complex.I) := by
    have h3 : A z a = a.re • A z 1 + a.im • A z Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      exact Complex.ext (by simp) (by simp)
    rw [h3, eq_neg_of_add_eq_zero_left (hu.holomorphic z hz), map_add, map_smul, map_smul, map_neg,
      hT.inverse_acs h0, ← neg_smul, ← Complex.coe_smul, ← Complex.coe_smul a.im, smul_smul,
      ← add_smul]
    congr 1
    conv_rhs => rw [← Complex.re_add_im a]
    linear_combination (a.im : ℂ) * Complex.I_mul_I
  change (T.frame (u z)).inverse (A z (c' 1) + A' 1 (c z) +
    T.acs (u z) (A z (c' Complex.I) + A' Complex.I (c z)) +
      fderiv ℝ T.acs (u z) (A z (c z)) (A z Complex.I)) = _
  have h4 : A z (c' 1) + A' 1 (c z) + T.acs (u z) (A z (c' Complex.I) + A' Complex.I (c z)) +
      fderiv ℝ T.acs (u z) (A z (c z)) (A z Complex.I) =
        A z (c' 1) + T.acs (u z) (A z (c' Complex.I)) := by
    rw [map_add, hsymm 1, hsymm Complex.I, ← add_zero (A z (c' 1) + T.acs _ _), ← h1]
    abel
  rw [h4, map_add, hT.inverse_acs h0, h2, h2 (c' Complex.I), smul_smul, ← add_smul]
  congr 1
  linear_combination (-c' Complex.I) * Complex.I_mul_I

/-- **Automorphisms of the domain.**  The velocity of a disc along a holomorphic vector field of the
domain solves the linearised equation. -/
theorem IsDisc.dbarOperator_velocity (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    (hz : z ∈ puncturedHalf x) {c : ℂ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' z) :
    dbarOperator x (T.potential u) (T.field x u fun w => fderivWithin ℝ u upperHalf w (c w)) z =
      0 := by
  rw [hu.dbarOperator_fderivWithin hT hz (hc.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt]
  simp

/-- The derivative along the covectors of a structure that does not see their scale. -/
theorem fderiv_radial {J : Phase → Phase →L[ℝ] Phase} {y : Phase} (hJ : DifferentiableAt ℝ J y)
    (h : ∀ᶠ c : ℝ in 𝓝 1, ∀ v, J (scaleFibre c y) (scaleFibre c v) = scaleFibre c (J y v))
    (v : Phase) : fderiv ℝ J y (0, y.2) v + J y (0, v.2) = (0, (J y v).2) := by
  have hs : ∀ w : Phase, HasDerivAt (fun c : ℝ => scaleFibre c w) (0, w.2) 1 := fun w =>
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const w.2)
  have h1 : scaleFibre 1 y = y := by simp [scaleFibre]
  have h2 : HasDerivAt (fun c : ℝ => J (scaleFibre c y)) (fderiv ℝ J y (0, y.2)) 1 :=
    HasFDerivAt.comp_hasDerivAt (l := J) 1 (by rw [h1]; exact hJ.hasFDerivAt) (hs y)
  have h3 := (h2.clm_apply (hs v)).unique ((hs (J y v)).congr_of_eventuallyEq
    (h.mono fun c hc => hc v))
  simpa [scaleFibre] using h3

/-- **Scaling of covectors.**  Where the structure does not see the scale of covectors the radial
field solves the linearised equation. -/
theorem IsDisc.dbarOperator_radialField (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    (hz : z ∈ puncturedHalf x) (h : ∀ᶠ c : ℝ in 𝓝 1, ∀ v,
      T.acs (scaleFibre c (u z)) (scaleFibre c v) = scaleFibre c (T.acs (u z) v)) :
    dbarOperator x (T.potential u) (T.radialField x u) z = 0 := by
  have h0 := hu.fibre_ne_zero z hz
  have hud : DifferentiableWithinAt ℝ u upperHalf z :=
    ((hu.contDiffOn z hz).mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)
  have hV : HasFDerivWithinAt (fun w => ((0 : Space), (u w).2)) _ upperHalf z :=
    (hasFDerivWithinAt_const _ _ _).prodMk hud.hasFDerivWithinAt.snd
  have h1 := fderiv_radial ((hT.contDiffAt_acs h0).differentiableAt (by simp)) h
    (fderivWithin ℝ u upperHalf z Complex.I)
  have h2 := congrArg Prod.snd (hu.holomorphic z hz)
  rw [FramedTarget.radialField, hT.dbarOperator_field hz hud h0 hV.differentiableWithinAt,
    hV.fderivWithin (uniqueDiffOn_upperHalf z hz.1)]
  refine (congrArg _ ?_).trans (map_zero (T.frame (u z)).inverse)
  change ((0 : Space), (fderivWithin ℝ u upperHalf z 1).2) +
    T.acs (u z) (0, (fderivWithin ℝ u upperHalf z Complex.I).2) +
      fderiv ℝ T.acs (u z) (0, (u z).2) (fderivWithin ℝ u upperHalf z Complex.I) = 0
  rw [add_assoc, add_comm (T.acs _ _), h1]
  exact Prod.ext (add_zero 0) h2

end KnotContact

end
