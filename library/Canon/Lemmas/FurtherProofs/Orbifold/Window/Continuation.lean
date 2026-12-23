/-
Unique continuation for paths of one-forms on open sets of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Jets

/-!
# Unique continuation for paths of one-forms

A path of coclosed one-forms over a three-orbifold, which moves by its covariant curl, is a section
over the cylinder which solves an equation of Dirac type.  So it vanishes on a connected open set if
it does so on an open part of it.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.deformation_pathForm`: the linearised
  equation of anti-self-duality for paths of one-forms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.eq_zero_of_isPreconnected`: unique
  continuation.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (isDiracSymbol_valueSymbol pathForm pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath

open OrbifoldSpace
open InstantonKnot.MetricBundle (isSmoothAt_iff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {a w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The linearised equation of anti-self-duality** for paths of one-forms. -/
theorem deformation_pathForm (hw : F.IsConnectionPath w)
    (a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ) (x : N) :
    F.cylinder.deformation (pathForm a) (pathForm w) (t, x) =
      WithLp.toLp 2 (Fin.cons (F.covDivergence (a t) (w t) x) fun i =>
        pathVelocity w t x i + F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x) := by
  have hd := hw.isConnection_pathForm.1.isDiffAt (t, x)
  have h0 (i : Fin 3) : F.deriv i (fun _ => 0) x = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
      (MetricBundle.gradient_eq_zero_of_notMem_tsupport (F := F.toMetricBundle) (by simp))
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · have h1 : F.cylinder.divergence (pathForm w) (t, x) =
      _root_.deriv (fun _ : ℝ => (0 : ℍ[ℝ])) t + F.divergence (w t) x :=
      MetricBundle.divergence_cylinder hd
    rw [QuaternionBundle.deformation_apply_zero, h1, Fin.sum_univ_succ]
    show _ + _ + (⁅(0 : ℍ[ℝ]), (0 : ℍ[ℝ])⁆ + ∑ i, ⁅a t x i, w t x i⁆) = F.covDivergence _ _ x
    rw [deriv_const, zero_add, Ring.lie_def, zero_mul, sub_zero, zero_add]
    rfl
  · have h1 : F.cylinder.extDeriv (pathForm w) 0 i.succ (t, x) =
      _root_.deriv (fun t => w t x i) t - F.deriv i (fun _ => 0) x :=
      MetricBundle.extDeriv_cylinder_zero hd i
    have h2 : F.cylinder.extDeriv (pathForm w) (i + 1).succ (i + 2).succ (t, x) =
      F.extDeriv (w t) (i + 1) (i + 2) x := MetricBundle.extDeriv_cylinder_succ hd _ _
    rw [QuaternionBundle.deformation_apply_succ, PropertyP.selfDual, QuaternionBundle.covExtDeriv,
      QuaternionBundle.covExtDeriv, h1, h2, h0]
    have h4 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t
      (MetricBundle.hasDerivAt_cylinder
        (hw.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt).deriv
    rw [show _root_.deriv (fun t => w t x i) t = _ from h4]
    show pathVelocity w t x i - 0 + ⁅(0 : ℍ[ℝ]), w t x i⁆ - ⁅a t x i, (0 : ℍ[ℝ])⁆ +
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x = pathVelocity w t x i + _
    simp only [Ring.lie_def, zero_mul, mul_zero]
    abel

omit [I.Boundaryless] in
/-- Paths run in the opposite direction. -/
private theorem comp_neg (ha : F.IsConnectionPath a) : F.IsConnectionPath fun t => a (-t) where
  isSmooth k := (ha.isSmooth k).comp (contMDiff_fst.neg.prodMk contMDiff_snd).contMDiffOn
    fun _ hp => hp
  re_eq_zero t := ha.re_eq_zero (-t)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]

/-- Unique continuation for the linearised equation of anti-self-duality. -/
private theorem eq_zero_of_neg (ha : F.IsConnectionPath a) (hw : F.IsConnectionPath w)
    {Ω : Set (ℝ × N)} (hΩ : IsOpen Ω) (hΩ' : IsPreconnected Ω)
    (hd : ∀ p ∈ Ω, HasDerivAt (fun t => w t p.2) (-WithLp.toLp 2 fun i =>
      F.covExtDeriv (a p.1) (w p.1) (i + 1) (i + 2) p.2) p.1)
    (h0 : ∀ p ∈ Ω, F.covDivergence (a p.1) (w p.1) p.2 = 0) {O : Set (ℝ × N)} (hO : IsOpen O)
    (hne : (Ω ∩ O).Nonempty) (hwO : ∀ p ∈ O, w p.1 p.2 = 0) : ∀ p ∈ Ω, w p.1 p.2 = 0 := by
  have hb := hw.isConnection_pathForm.1
  have h1 := hb.isLocalJet.ae_eq_zero isDiracSymbol_valueSymbol
    F.cylinder.isParallelSymbol_valueSymbol hΩ hΩ'
    (B := fun p => PropertyP.formBracket (pathForm a p)) (fun k p y hy => ?_)
    (.of_forall fun p hp => ?_) hO hne (.of_forall fun p hp => ?_)
  · have h2 := Measure.eqOn_open_of_ae_eq (f := fun p => ‖pathForm w p‖) (g := 0)
      ((ae_restrict_iff' hΩ.measurableSet).2 (h1.mono fun p hp hpΩ => by simp [hp hpΩ])) hΩ
        hb.continuous_norm.continuousOn continuousOn_const
    exact fun p hp => PiLp.ext fun i => congrArg (fun v : PropertyP.FormSpace => v i.succ)
      (norm_eq_zero.1 (h2 hp))
  · have h3 : F.cylinder.forms.cover.IsSmoothAt
        (fun z => (F.cylinder.forms.cover.turn k z).symm p) y :=
      (isSmoothAt_iff hy.1).2 (contMDiffAt_const.congr_of_eventuallyEq
        (.of_forall fun z => (F.cylinder.forms.cover.turn k z).apply_symm_apply p))
    exact ((isSmoothAt_iff hy.1).1 (F.cylinder.onCover.isParallelPairing_formBracket.isSmoothAt
      (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt (F := F.cylinder.forms.cover)
        ha.isConnection_pathForm.1 y) h3)).contMDiffWithinAt
  · have h2 := hw.deformation_pathForm a p.1 p.2
    rw [QuaternionBundle.deformation_eq] at h2
    refine h2.trans (PiLp.ext (Fin.cases (h0 p hp) fun i => ?_))
    have h3 : pathVelocity w p.1 p.2 i = _ :=
      congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (hd p hp).deriv
    exact (congrArg (· + _) h3).trans (neg_add_cancel _)
  · exact PiLp.ext (Fin.cases rfl fun i =>
      congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (hwO p hp))

/-- **Unique continuation for paths of one-forms** on a connected open set of the cylinder. -/
theorem eq_zero_of_isPreconnected (ha : F.IsConnectionPath a) (hw : F.IsConnectionPath w) {c : ℝ}
    (hc : c * c = 1) {Ω : Set (ℝ × N)} (hΩ : IsOpen Ω) (hΩ' : IsPreconnected Ω)
    (hd : ∀ p ∈ Ω, HasDerivAt (fun t => w t p.2) (c • WithLp.toLp 2 fun i =>
      F.covExtDeriv (a p.1) (w p.1) (i + 1) (i + 2) p.2) p.1)
    (h0 : ∀ p ∈ Ω, F.covDivergence (a p.1) (w p.1) p.2 = 0) {O : Set (ℝ × N)} (hO : IsOpen O)
    (hne : (Ω ∩ O).Nonempty) (hwO : ∀ p ∈ O, w p.1 p.2 = 0) : ∀ p ∈ Ω, w p.1 p.2 = 0 := by
  obtain rfl | rfl := mul_self_eq_one_iff.1 hc
  · let r : ℝ × N ≃ₜ ℝ × N := (Homeomorph.neg ℝ).prodCongr (.refl N)
    have h1 := ha.comp_neg.eq_zero_of_neg hw.comp_neg (hΩ.preimage r.continuous)
      (r.isPreconnected_preimage.2 hΩ') (fun p hp => ?_) (fun p hp => h0 (r p) hp)
      (hO.preimage r.continuous) (hne.preimage r.surjective) fun p hp => hwO (r p) hp
    · intro p hp
      have h2 : w (- -p.1) p.2 = 0 := h1 (r.symm p) (by rwa [mem_preimage, r.apply_symm_apply])
      rwa [neg_neg] at h2
    · have h2 : HasDerivAt (fun t => w t p.2) _ (-p.1) := hd (r p) hp
      exact (h2.scomp p.1 (hasDerivAt_neg p.1)).congr_deriv
        ((neg_one_smul ℝ _).trans (congrArg _ (one_smul ℝ _)))
  · simp only [neg_smul, one_smul] at hd
    exact ha.eq_zero_of_neg hw hΩ hΩ' hd h0 hO hne hwO

end FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath
