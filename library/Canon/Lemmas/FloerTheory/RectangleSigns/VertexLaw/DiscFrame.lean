/-
A representative of a disc read in a gauge that stands still near its ends.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Reframe
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends

/-!
# A disc in a gauge

The frame of a representative times a gauge that stands still near the ends, with the potential of
the operator of a path read in it, is again a representative.  The identity is a gauge of it, and
it orients the borders by evaluations as the first one does, with the forms read in the gauge.

## Main definitions

* `FloerTheory.RectangleSigns.gaugedRep`: the representative in the gauge.

## Main results

* `FloerTheory.RectangleSigns.isOver_gaugedRep`, `FloerTheory.RectangleSigns.isGauge_gaugedRep`.
* `FloerTheory.RectangleSigns.orientationSign_gaugedRep`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Continuation

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative `r` in the frame `G` of the operator of the path `J`. -/
def gaugedRep (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d X :=
  (r.map, fun p => (r.frame p).comp (G p), fun p => (Ring.inverse (G p)).comp (r.coframe p),
    fun p => Ring.inverse (G p) * (fderivWithin ℝ G strip p (1, 0) +
      lead r J p * fderivWithin ℝ G strip p (0, 1) + r.potential p * G p))

/-- Near an end where a field stands still its derivative in time vanishes. -/
theorem fderivWithin_time_of_static {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : DifferentiableOn ℝ f strip) {R : ℝ}
    (hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R ≤ |t| → R ≤ |t'| → f (s, t) = f (s, t'))
    {p : ℝ × ℝ} (hp : p ∈ strip) (hR : |R| < |p.2|) :
    fderivWithin ℝ f strip p (0, 1) = 0 := by
  obtain ⟨s, t⟩ := p
  have hline : HasDerivWithinAt (fun u : ℝ => ((s, u) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) univ t :=
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have h₁ : HasDerivWithinAt (fun u : ℝ => f (s, u))
      (fderivWithin ℝ f strip (s, t) (0, 1)) univ t :=
    (hf (s, t) hp).hasFDerivWithinAt.comp_hasDerivWithinAt t hline fun u _ => ⟨hp.1, mem_univ _⟩
  have h₂ : HasDerivAt (fun u : ℝ => f (s, u)) (0 : F) t := by
    refine (hasDerivAt_const t (f (s, t))).congr_of_eventuallyEq ?_
    have ho : IsOpen {u : ℝ | |R| < |u| ∧ 0 < t * u} :=
      (isOpen_lt continuous_const continuous_abs).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    have ht : t ≠ 0 := fun h => by simp [h] at hR; linarith [abs_nonneg R]
    filter_upwards [ho.mem_nhds ⟨hR, mul_self_pos.2 ht⟩] with u hu
    exact hst s hp.1 u t (by nlinarith [hu.2]) ((le_abs_self R).trans hu.1.le)
      ((le_abs_self R).trans hR.le)
  exact (hasDerivWithinAt_univ.1 h₁).unique h₂

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hG : IsGauge F r x y k G) {R : ℝ}
  (hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R ≤ |t| → R ≤ |t'| → G (s, t) = G (s, t'))
include hJ hr hG hst

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hJ hr in
/-- Near the ends its potential is that of the gauge. -/
theorem potential_gaugedRep {p : ℝ × ℝ} (hp : p ∈ strip) (hR : |R| < |p.2|) :
    (gaugedRep r J G).potential p = gaugePotential r G p := by
  have h := fderivWithin_time_of_static (hG.contDiffOn.differentiableOn (by simp)) hst hp hR
  show Ring.inverse (G p) * _ = _
  rw [gaugePotential_eq, h, mul_zero, mul_zero]

/-- **It is a representative.** -/
theorem isOver_gaugedRep : (gaugedRep r J G).IsOver φ := by
  obtain ⟨hcls, hinv, hsm, hpot, himg, hx, hy⟩ := id hr
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hd := hG.contDiffOn.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  have hpot' : ContDiffOn ℝ ∞ (gaugedRep r J G).potential strip :=
    (contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).mul
      (((hd.clm_apply contDiffOn_const).add
        ((hasBoundedDeriv_of_uniform (hasUniformDerivBounds_coefficients hr hJ.1).1).1.mul
          (hd.clm_apply contDiffOn_const))).add (hpot.mul hG.contDiffOn))
  have hend : ∀ {z : X} {σ : ℤˣ} {θ : Fin d → ℝ} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      r.HasEnd z σ → IsUnit A →
      ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
        (fun s => A.comp (TR.endRotation θ s)) σ →
      (gaugedRep r J G).HasEnd z σ := fun {z σ θ A} he hA hlim => by
    obtain ⟨R', l, hR', -, hm, -, -⟩ := exists_rep_end hr he
    have hH : ContDiffOn ℝ ∞ (fun s => A * TR.endRotation θ s) (Icc 0 1) :=
      contDiffOn_const.mul (contDiffOn_rotation θ)
    refine hasEnd_of_endLimits (R := R') (l := fun s => A * TR.endRotation θ s) hR'
      (fun s _ => hA.mul (isUnit_endRotation θ s)) hm
      ((hG.endLimit_frameInChart_mul hr he hH hlim).congr (T₀ := R') fun p hp _ => rfl) ?_
    refine ((hG.endLimit_gaugePotential hr he hA hlim).congr (T₀ := |R| + 1)
      fun p hp hR => ?_).congr_limit fun s hs => ?_
    · refine potential_gaugedRep hG hst hp ?_
      have : ((σ : ℤ) : ℝ) * p.2 ≤ |p.2| := (le_abs_self _).trans_eq (by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp)
      linarith
    · have hd' : derivWithin (fun s => A * TR.endRotation θ s) (Icc 0 1) s =
          A * (TR.endRotation θ s * diagI θ) :=
        (((TR.hasDerivAt_endRotation θ s).const_mul A).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs)
      show Ring.inverse (A * TR.endRotation θ s) * _ = diagI θ
      rw [hd', ← mul_assoc A,
        Ring.inverse_mul_cancel_left _ _ (hA.mul (isUnit_endRotation θ s))]
  refine ⟨hcls, fun p hp => ⟨?_, ?_⟩, ?_, hpot', fun t => ⟨?_, ?_⟩,
    hend hx (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hxI.2)) hG.left,
    hend hy (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hyI.2)) hG.right⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    show r.frame p ((G p * Ring.inverse (G p)) (r.coframe p v)) = v
    rw [Ring.mul_inverse_cancel _ (hG.isUnit hp)]
    exact DFunLike.congr_fun (hinv p hp).1 v
  · refine ContinuousLinearMap.ext fun v => ?_
    show Ring.inverse (G p) ((r.coframe p) (r.frame p (G p v))) = v
    rw [show r.coframe p (r.frame p (G p v)) = G p v from DFunLike.congr_fun (hinv p hp).2 _,
      ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hG.isUnit hp)]
    rfl
  · exact hsm.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, G a.1 a.2))
      (contDiffOn_fst.prodMk ((hG.contDiffOn.comp contDiffOn_fst fun a ha => ha.1).clm_apply
        contDiffOn_snd)).contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩
  · show (fun v => r.frame (1, t) (G (1, t) v)) '' realVectors d = _
    rw [show (fun v => r.frame (1, t) (G (1, t) v)) = ⇑(F.frameα (r.map (1, t))) from
      funext (hG.edge_one t)]
    exact F.image_α _ (map_edge_mem hr t).1
  · show (fun v => r.frame (0, t) (G (0, t) v)) '' realVectors d = _
    rw [show (fun v => r.frame (0, t) (G (0, t) v)) = ⇑(F.frameβ (r.map (0, t))) from
      funext (hG.edge_zero t)]
    exact F.image_β _ (map_edge_mem hr t).2

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hJ hr hst in
/-- **The identity is a gauge of it.** -/
theorem isGauge_gaugedRep : IsGauge F (gaugedRep r J G) x y k fun _ => 1 where
  contDiffOn := contDiffOn_const
  bijective _ _ := Function.bijective_id
  map_smul_I := hG.map_smul_I
  edge_zero := hG.edge_zero
  edge_one := hG.edge_one
  left := hG.left
  right := hG.right

variable (hF : F.ExtendsLocally) (hsgn : IsModelSigns sgn)
  (htr : ∀ a b, IsGeneric a → IsGeneric b → ∀ (S) (f : StripBorder d) (t : ℝ),
    IsPotential a b S → IsModelFraming f S →
      sgn a b (fun p => S (p.1, p.2 - t)) (f.transport (stripShift t) (stripShift (-t))) =
        sgn a b S f)
include hF hsgn htr

/-- **The orientation in the gauge.**  An evaluation that frames the operator frames it in the
gauge with the form read there, and has the same orientation. -/
theorem orientationSign_gaugedRep {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (evalBorder p₀ ℓ).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) :
    (evalBorder p₀ (ℓ.comp (G p₀))).IsFraming ((gaugedRep r J G).operator J) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      orientationSign sgn F x y J (gaugedRep r J G) (evalBorder p₀ (ℓ.comp (G p₀))) =
        orientationSign sgn F x y J r (evalBorder p₀ ℓ) := by
  have hq := isOver_gaugedRep hJ hr hG hst
  set q := gaugedRep r J G
  have hm : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - 0) := fun p _ => by rw [sub_zero]; rfl
  have hone : ∀ p ∈ strip, ∀ v, G p (Ring.inverse (G p) v) = v := fun p hp v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hp)) v
  have hout : ∀ ξ : ℝ × ℝ → Fin d → ℂ, ∀ p ∈ strip,
      r.reframe q 0 ξ p = Ring.inverse (G p) (ξ p) := fun ξ p hp => by
    show Ring.inverse (G p) (r.coframe p (r.frame (p.1, p.2 - 0) (ξ (p.1, p.2 - 0)))) = _
    rw [sub_zero]
    exact congrArg _ (DFunLike.congr_fun (hr.2.1 p hp).2 _)
  have hop : ∀ ξ ∈ stripSections d, ∀ p ∈ strip,
      q.operator J (r.reframe q 0 ξ) p = r.reframe q 0 (r.operator J ξ) p := fun ξ hξ p hp => by
    have hη : ContDiffOn ℝ ∞ (r.reframe q 0 ξ) strip :=
      ((contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).clm_apply hξ.1.2.1).congr
        fun p hp => hout ξ p hp
    have he : fieldOperator (lead r J) r.potential (fieldMul G (r.reframe q 0 ξ)) =
        fieldMul G (fieldOperator (lead q J) q.potential (r.reframe q 0 ξ)) := by
      refine fieldOperator_fieldMul hG.contDiffOn hη (fun p hp v => ?_) fun p hp v => ?_
      · show r.coframe p (GLUB.flatPath J p.1 (r.map p) (r.frame p (G p v))) =
          G p (Ring.inverse (G p) (r.coframe p _))
        rw [hone p hp]
        rfl
      · show _ = G p (Ring.inverse (G p) _)
        rw [hone p hp]
        rfl
    have hξe : fieldMul G (r.reframe q 0 ξ) = ξ := funext fun p => by
      by_cases hp : p ∈ strip
      · rw [fieldMul_apply, hout ξ p hp, hone p hp]
      · have h0 : ξ p = 0 := hξ.1.1 p hp
        rw [fieldMul_apply, h0]
        simp [StripRep.reframe, sub_zero, h0]
    rw [hξe] at he
    rw [hout _ p hp, operator_eq_fieldOperator, operator_eq_fieldOperator, he, fieldMul_apply,
      ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hG.isUnit hp)]
    rfl
  have hev : (evalBorder p₀ ℓ).transport (r.reframe q 0) (q.reframe r (-0)) =
      evalBorder p₀ (ℓ.comp (G p₀)) := by
    have e : ∀ u : ℝ × ℝ → Fin d → ℂ, ℓ (q.reframe r (-0) u p₀) = (ℓ.comp (G p₀)) (u p₀) :=
      fun u => by
        show ℓ (r.coframe p₀ (r.frame (p₀.1, p₀.2 - -0)
          (G (p₀.1, p₀.2 - -0) (u (p₀.1, p₀.2 - -0))))) = _
        rw [neg_zero, sub_zero]
        exact congrArg ℓ (DFunLike.congr_fun (hr.2.1 p₀ hp₀).2 _)
    exact congrArg₂ (fun a c => (⟨0, 1, a, c, 0⟩ : StripBorder d)) (funext fun j => j.elim0)
      (funext fun u => funext fun _ => e u)
  refine ⟨?_, hev ▸ orientationSign_reframe hJ hF hr hq hm hop hsgn htr hb⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hint := intertwines_scaledRep hJ hF hr hq hm hop h1
  rw [scaledRep_one, hJ.scalingOperator_one, hJ.scalingOperator_one] at hint
  exact hev ▸ (reframeChange hr hq hm).isFraming hint hb

end FloerTheory.RectangleSigns

end
