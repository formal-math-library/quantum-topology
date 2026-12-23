import Canon.Lemmas.GukovManolescu.TorusPlumbing.PunctureShift
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Manifold3.SlamDunk.Squash
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Manifold3.SurgeryMap

/-!
# Splitting a surgery coefficient by a meridian

Let a surgery map have the coefficient `p / q` on the component `j`, and let `k` be an integer.
Append to the link the meridian of `j`.  Then the same manifold is the surgery on the longer link
with the coefficient `0` on `j`, along the tube twisted `k` times and squeezed, and with the
coefficient `q / (k q - p)` on the meridian, along a tube whose parallel is a concentric circle.
So `p / q = k - 1 / (q / (k q - p))`.  The map changes only inside the tube of `j`.

## Main results

* `Knot.Tube.withMeridianLink`, `Knot.Tube.splitTube`: the longer link and its tube.
* `Manifold3.IsSurgeryMap.split`: the slam-dunk.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Knot

/-- The squeeze of the plane into the disc of radius `1/4`. -/
abbrev quarterShrink (w : ℂ) : ℂ := radialShrink 16 w

/-- The squeeze has values in the disc of radius `1/4`. -/
theorem norm_quarterShrink_lt (w : ℂ) : ‖quarterShrink w‖ < 1 / 4 :=
  norm_radialShrink_lt (by norm_num) (by norm_num) w

/-- The squeeze does not change the angle. -/
theorem exists_quarterShrink_exp (u : ℝ) :
    ∃ ρ : ℝ, ∀ θ : ℝ, quarterShrink (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((ρ : ℂ) + (θ : ℂ) * Complex.I) := by
  have hpos : (0 : ℝ) < (√(1 + 16 * Real.exp u ^ 2))⁻¹ := by positivity
  refine ⟨Real.log (√(1 + 16 * Real.exp u ^ 2))⁻¹ + u, fun θ => ?_⟩
  rw [quarterShrink, radialShrink, Complex.normSq_eq_norm_sq, Complex.norm_exp,
    Complex.real_smul, Complex.ofReal_add, add_assoc, Complex.exp_add (Real.log _ : ℂ),
    ← Complex.ofReal_exp (Real.log _), Real.exp_log hpos]
  simp

/-- The squeeze is smooth. -/
theorem contDiff_quarterShrink : ContDiff ℝ ∞ quarterShrink :=
  contDiff_radialShrink (g := fun _ : ℂ => (16 : ℝ)) contDiff_const contDiff_id fun _ => by norm_num

/-- The squeeze preserves the orientation of the plane. -/
theorem det_fderiv_quarterShrink_pos (w : ℂ) : 0 < (fderiv ℝ quarterShrink w).det := by
  set f : ℂ → ℝ := fun w => (fderiv ℝ quarterShrink w).det
  have hc : Continuous f := ContinuousLinearMap.continuous_det.comp
    (contDiff_quarterShrink.continuous_fderiv (by simp))
  have hne : ∀ w, f w ≠ 0 := fun w h => by
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (fderiv_radialShrink_injective (s := 16) (by norm_num) w)] at h1
    exact lt_irrefl _ h1
  have h0 : f 0 = 1 := by
    change LinearMap.det _ = (1 : ℝ)
    rw [(hasFDerivAt_radialShrink_zero 16).fderiv, ContinuousLinearMap.coe_id, LinearMap.det_id]
  by_contra h
  obtain ⟨z, hz⟩ := intermediate_value_univ w 0 hc ⟨not_lt.1 h, h0.symm ▸ zero_le_one⟩
  exact hne z hz

/-- A map of the solid torus that is the identity on the circle and, in the disc, lifts a map with
positive Jacobian through the exponential preserves orientation. -/
theorem preservesAt_discLift {F ψ : ℂ → ℂ} {z : ℝ × ℂ} (hF : ContDiffAt ℝ ∞ F z.2)
    (hψ : 0 < (fderiv ℝ ψ z.2).det) (h : (fun w => Complex.exp (F w)) =ᶠ[𝓝 z.2] ψ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun y : ℝ × ℂ => (y.1, F y.2)) z := by
  have hG : DifferentiableAt ℝ (fun y : ℝ × ℂ => (y.1, F y.2)) z :=
    differentiableAt_fst.prodMk ((hF.differentiableAt (by simp)).comp z differentiableAt_snd)
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Manifold3.expCoord)
    (Manifold3.preservesAt_expCoord _) ?_
    (Manifold3.hasFDerivAt_expCoord _).differentiableAt.mdifferentiableAt hG.mdifferentiableAt
  have hψd : DifferentiableAt ℝ ψ z.2 :=
    h.differentiableAt_iff.1 ((hF.differentiableAt (by simp)).cexp)
  have hev : (fun y : ℝ × ℂ => (y.1, ψ y.2)) =ᶠ[𝓝 z]
      Manifold3.expCoord ∘ fun y : ℝ × ℂ => (y.1, F y.2) := by
    filter_upwards [continuous_snd.continuousAt.eventually h] with y hy
    exact Prod.ext rfl hy.symm
  refine (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_).congr_of_eventuallyEq hev
  have hd : HasFDerivAt (fun y : ℝ × ℂ => (y.1, ψ y.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ z.2)) z :=
    (hasFDerivAt_id z.1).prodMap z hψd.hasFDerivAt
  rw [hd.fderiv]
  change 0 < LinearMap.det _
  rw [ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_prodMap,
    LinearMap.det_id, one_mul]
  exact hψ

/-- One plus a squeezed number lies in the slit plane. -/
theorem one_add_quarterShrink_mem_slitPlane (w : ℂ) :
    1 + quarterShrink w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h := (Complex.abs_re_le_norm (quarterShrink w)).trans_lt (norm_quarterShrink_lt w)
  simp only [Complex.add_re, Complex.one_re]
  linarith [(abs_lt.1 h).1]

/-- One minus a squeezed number lies in the slit plane. -/
theorem one_sub_quarterShrink_mem_slitPlane (w : ℂ) :
    1 - quarterShrink w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h := (Complex.abs_re_le_norm (quarterShrink w)).trans_lt (norm_quarterShrink_lt w)
  simp only [Complex.sub_re, Complex.one_re]
  linarith [(abs_lt.1 h).2]

/-- The logarithm of one plus a squeezed number is smooth. -/
theorem contDiff_log_one_add_quarterShrink :
    ContDiff ℝ ∞ fun w => Complex.log (1 + quarterShrink w) :=
  contDiff_iff_contDiffAt.2 fun w =>
    ((Complex.contDiffAt_log (one_add_quarterShrink_mem_slitPlane w)).restrict_scalars ℝ).comp
      (f := fun w => 1 + quarterShrink w) w (contDiff_const.add contDiff_quarterShrink).contDiffAt

/-- The branch of the logarithm of a squeezed number minus one is smooth. -/
theorem contDiff_log_quarterShrink_sub_one :
    ContDiff ℝ ∞ fun w => Complex.log (1 - quarterShrink w) + Real.pi * Complex.I :=
  contDiff_iff_contDiffAt.2 fun w =>
    (((Complex.contDiffAt_log (one_sub_quarterShrink_mem_slitPlane w)).restrict_scalars ℝ).comp
      (f := fun w => 1 - quarterShrink w) w
      (contDiff_const.sub contDiff_quarterShrink).contDiffAt).add contDiffAt_const

/-- The branch is a logarithm of the squeezed number minus one. -/
theorem exp_log_quarterShrink_sub_one (w : ℂ) :
    Complex.exp (Complex.log (1 - quarterShrink w) + Real.pi * Complex.I) =
      quarterShrink w - 1 := by
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero
    (one_sub_quarterShrink_mem_slitPlane w)), Complex.exp_pi_mul_I]
  ring

namespace Tube

open Manifold3 (stdOrientationRealComplex angleChange)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {n : ℕ} {L : Link (𝓡 3) Y n} (T : Tube L) (j : Fin n)

/-- The link followed by the meridian of the component `j`. -/
def withMeridianLink : Link (𝓡 3) Y (n + 1) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := Fin.lastCases (T.meridian j 0) fun a => L a
  contMDiff' := Fin.lastCases (by simpa using (T.meridian j).contMDiff 0)
    fun a => by simpa using L.contMDiff a
  periodic' := Fin.lastCases (by simpa using (T.meridian j).periodic 0)
    fun a => by simpa using L.periodic a
  mfderiv_ne_zero' := Fin.lastCases (fun t => by
      rw [Fin.lastCases_last]; exact (T.meridian j).mfderiv_ne_zero 0 t)
    fun a t => by rw [Fin.lastCases_castSucc]; exact L.mfderiv_ne_zero a t
  injective' a b s t h := by
    have key : ∀ c s t, L c s ≠ T.meridian j 0 t := fun c s t e => by
      rw [← T.core c s] at e
      exact Complex.exp_ne_zero _ (T.injective e).2.1.symm
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · exact ⟨rfl, ((T.meridian j).injective h).2⟩
    · exact absurd h.symm (key _ _ _)
    · exact absurd h (key _ _ _)
    · exact ⟨congrArg _ (L.injective h).1, (L.injective h).2⟩

/-- The longer link keeps the old components. -/
theorem withMeridianLink_castSucc (a : Fin n) (t : ℝ) :
    T.withMeridianLink j a.castSucc t = L a t :=
  congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ → Y) a) t

/-- The new component is the meridian. -/
theorem withMeridianLink_last (t : ℝ) :
    T.withMeridianLink j (Fin.last n) t = T j (0, Complex.exp (t * Complex.I)) :=
  congrFun (Fin.lastCases_last (motive := fun _ => ℝ → Y)) t

variable (k : ℤ)

/-- The old solid tori, that of `j` twisted `k` times and squeezed. -/
def splitBase : Tube L :=
  (T.twist (Pi.single j k)).squash (Pi.single j 16) fun i => by
    rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- The old torus of `j` is twisted and squeezed. -/
theorem splitBase_self (t : ℝ) (w : ℂ) :
    T.splitBase j k j (t, w) = T j (t, Complex.exp (k * (t : ℂ) * Complex.I) * quarterShrink w) := by
  rw [splitBase, squash_apply, twist_apply, Pi.single_eq_same, Pi.single_eq_same]

/-- The other old tori are unchanged. -/
theorem splitBase_of_ne {i : Fin n} (h : i ≠ j) (x : ℝ × ℂ) :
    T.splitBase j k i x = T i x := by
  obtain ⟨t, w⟩ := x
  rw [splitBase, squash_apply_of_eq_zero _ _ _ (Pi.single_eq_of_ne h _), twist_apply,
    Pi.single_eq_of_ne h]
  simp

/-- The tube of the meridian: its parallel is a concentric circle. -/
def meridianTubeMap (x : ℝ × ℂ) : Y :=
  T.puncture j k (-x.1, Complex.log (1 + quarterShrink (starRingEnd ℂ x.2)))

/-- The core of the tube of the meridian is the meridian. -/
theorem meridianTubeMap_zero (t : ℝ) :
    T.meridianTubeMap j k (t, 0) = T j (0, Complex.exp (t * Complex.I)) := by
  rw [meridianTubeMap, puncture_apply]
  simp

variable [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The tube of the meridian is smooth. -/
theorem contMDiff_meridianTubeMap :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T.meridianTubeMap j k) :=
  (T.contMDiff_puncture j k).comp
    (contDiff_fst.neg.prodMk (contDiff_log_one_add_quarterShrink.comp
      (Complex.conjCLE.contDiff.comp contDiff_snd))).contMDiff

/-- The tube of the meridian preserves orientation. -/
theorem preservesAt_meridianTubeMap (hT : T.PreservesOrientation oY) (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oY
      (T.meridianTubeMap j k) x := by
  set G : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, Complex.log (1 + quarterShrink y.2))
  set A := angleChange (-1) 0 0 (-1)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ G :=
    (contDiff_fst.prodMk (contDiff_log_one_add_quarterShrink.comp contDiff_snd)).contMDiff
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A x :=
    A.differentiableAt.mdifferentiableAt
  have he : T.meridianTubeMap j k = T.puncture j k ∘ G ∘ A := by
    funext y
    simp only [meridianTubeMap, Function.comp_apply, G, A,
      Manifold3.angleChange_neg_one_neg_one]
  rw [he]
  refine (T.preservesAt_puncture j k hT _).comp ?_
    ((T.contMDiff_puncture j k).mdifferentiableAt (by simp))
    ((hG.mdifferentiableAt (by simp)).comp x hA)
  refine Manifold.Orientation.PreservesAt.comp ?_
    (Manifold3.preservesAt_angleChange (by norm_num) x) (hG.mdifferentiableAt (by simp)) hA
  refine preservesAt_discLift (ψ := fun w => 1 + quarterShrink w)
    contDiff_log_one_add_quarterShrink.contDiffAt ?_ (.of_forall fun w => ?_)
  · rw [fderiv_const_add]
    exact det_fderiv_quarterShrink_pos _
  · exact Complex.exp_log (Complex.slitPlane_ne_zero (one_add_quarterShrink_mem_slitPlane w))

variable (hT : T.PreservesOrientation oY)

/-- The tube of the link with the meridian appended. -/
def splitTube : Tube (T.withMeridianLink j) where
  toFun := Fin.lastCases (T.meridianTubeMap j k) fun a => T.splitBase j k a
  contMDiff' := Fin.lastCases (by
      rw [Fin.lastCases_last, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact T.contMDiff_meridianTubeMap j k)
    fun a => by simpa using (T.splitBase j k).contMDiff a
  periodic' := Fin.lastCases (fun t w => by
      rw [Fin.lastCases_last, meridianTubeMap, meridianTubeMap, puncture_eq_iff]
      exact ⟨rfl, -1, by simp⟩)
    fun a => by simpa using (T.splitBase j k).periodic a
  mfderiv_injective' := Fin.lastCases (fun p => by
      rw [Fin.lastCases_last, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
        (T.preservesAt_meridianTubeMap j k hT p)).1)
    fun a p => by rw [Fin.lastCases_castSucc]; exact (T.splitBase j k).mfderiv_injective a p
  injective' a b s t w w' h := by
    have hsep : ∀ c s t w w', T.splitBase j k c (s, w) ≠ T.meridianTubeMap j k (t, w') := by
      intro c s t w w' e
      rcases eq_or_ne c j with rfl | hc
      · rw [splitBase_self, meridianTubeMap, puncture_apply] at e
        have h1 := congrArg norm (T.disc_eq_of_apply_eq e)
        set z := quarterShrink (starRingEnd ℂ w')
        have hne : 1 + z ≠ 0 :=
          Complex.slitPlane_ne_zero (one_add_quarterShrink_mem_slitPlane _)
        have h2 : 3 / 4 < ‖1 + z‖ := by
          have h := norm_sub_le (1 + z) z
          rw [add_sub_cancel_right, norm_one] at h
          linarith [norm_quarterShrink_lt (starRingEnd ℂ w')]
        simp only [norm_mul, Complex.norm_exp, Complex.log_re] at h1
        simp [Real.exp_log (norm_pos_iff.2 hne)] at h1
        linarith [norm_quarterShrink_lt w]
      · rw [splitBase_of_ne _ _ _ hc] at e
        exact T.puncture_ne j k hc _ _ e.symm
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · simp only [meridianTubeMap, puncture_eq_iff, Complex.exp_log (Complex.slitPlane_ne_zero
        (one_add_quarterShrink_mem_slitPlane _)), add_right_inj] at h
      obtain ⟨h1, m, hm⟩ := h
      exact ⟨rfl, (starRingEnd ℂ).injective (radialShrink_injective (by norm_num) h1), -m, by
        push_cast; linarith⟩
    · exact absurd h.symm (hsep _ _ _ _ _)
    · exact absurd h (hsep _ _ _ _ _)
    · exact ⟨congrArg _ ((T.splitBase j k).injective h).1, ((T.splitBase j k).injective h).2⟩
  core' := Fin.lastCases (fun t => by
      rw [Fin.lastCases_last, meridianTubeMap_zero, withMeridianLink_last])
    fun a t => by rw [Fin.lastCases_castSucc, withMeridianLink_castSucc]; exact
      (T.splitBase j k).core a t

/-- The split tube keeps the old tori. -/
theorem splitTube_castSucc (a : Fin n) (x : ℝ × ℂ) :
    T.splitTube j k hT a.castSucc x = T.splitBase j k a x :=
  congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ × ℂ → Y) a) x

/-- The split tube ends with the tube of the meridian. -/
theorem splitTube_last (x : ℝ × ℂ) :
    T.splitTube j k hT (Fin.last n) x = T.meridianTubeMap j k x :=
  congrFun (Fin.lastCases_last (motive := fun _ => ℝ × ℂ → Y)) x

/-- The old tori preserve orientation. -/
theorem preservesOrientation_splitBase (hT : T.PreservesOrientation oY) :
    (T.splitBase j k).PreservesOrientation oY :=
  squash_preservesOrientation (fun i => (twist_preserves_iff _).2 (hT i)) _ _

/-- The split tube preserves orientation. -/
theorem preservesOrientation_splitTube : (T.splitTube j k hT).PreservesOrientation oY := by
  refine Fin.lastCases (fun x => ?_) (fun a => ?_)
  · rw [show (T.splitTube j k hT (Fin.last n) : ℝ × ℂ → Y) = T.meridianTubeMap j k from
      funext (T.splitTube_last j k hT)]
    exact T.preservesAt_meridianTubeMap j k hT x
  · rw [show (T.splitTube j k hT a.castSucc : ℝ × ℂ → Y) = T.splitBase j k a from
      funext (T.splitTube_castSucc j k hT a)]
    exact T.preservesOrientation_splitBase j k hT a

end Tube

end Knot

end
