/-
Orientations of linearised equations over manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Problems
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Signs over manifolds and orbifolds

If an orbifold of dimension four with a bundle is a manifold with a bundle, then orientations of the
linearised equations over the manifold are ones over the orbifold.  The numbers of solutions with
these signs are the same.

## Main definition

* `FurtherProofs.Orbifold.Problem.IsPlain.signs`: the orientations over the orbifold.

## Main result

* `FurtherProofs.Orbifold.Problem.IsPlain.number_signs`: **the numbers of solutions.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot (ImaginaryForm carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : InstantonKnot.MetricFrame I M 4} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} (h : F.toMetricBundle.IsPlain G.toMetricBundle)
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {K K' : Set (Λ × (M → FormSpace))}

namespace MetricBundle.IsPlain

include h in
theorem sectionDist_eq (A B : M → FormSpace) : T.sectionDist A B = S.sectionDist A B := by
  rw [MetricFrame.sectionDist, h.volume_eq]
  rfl

/-- The pairs of a parameter and a field are the same. -/
def fields (_ : F.toMetricBundle.IsPlain G.toMetricBundle) (hK : K ⊆ K') (z : T.FieldSpace K) :
    S.FieldSpace K' := ⟨z.1, hK z.2⟩

omit [NormedSpace ℝ Λ] in
theorem continuous_fields (hK : K ⊆ K') : Continuous (h.fields hK) :=
  Isometry.continuous fun z w => congrArg (max (edist z.1.1 w.1.1))
    (h.sectionDist_eq z.1.2 w.1.2).symm

/-- The one-forms of class `L²_1` are the same. -/
abbrev formJets : F.imaginaryForms.jets ≃L[ℝ] G.imaginaryForms.jets :=
  h.imaginaryForms.jetEquiv.toContinuousLinearEquiv

/-- The square integrable one-forms are the same. -/
abbrev formLp : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 S.volume :=
  (h.imaginaryForms.lpEquiv _).toContinuousLinearEquiv

/-- **Gauge transformations** act on one-forms in the same way. -/
theorem exists_boundedGaugeGroup [T2Space M] (g : F.boundedGaugeGroup) :
    ∃ g' : G.boundedGaugeGroup, g'.1.1 = g.1.1 ∧
      (∀ J, InstantonKnot.QuaternionBundle.conjugateJets g' (h.formJets J) =
        h.formJets (QuaternionBundle.conjugateJets g J)) ∧
      ∀ f, InstantonKnot.QuaternionBundle.conjugateLp g'.1 (h.formLp f) =
        h.formLp (QuaternionBundle.conjugateLp g.1 f) := by
  obtain ⟨C, hC⟩ := g.2
  have h1 : g.1.1 ∈ G.gaugeGroup := h.gaugeGroup_eq ▸ g.1.2
  let g' : G.boundedGaugeGroup := ⟨⟨g.1.1, h1⟩, C, fun x i => by
    rw [← h.deriv_eq g.1.2.1]
    exact hC x i⟩
  refine ⟨g', rfl, fun J => ?_, fun f => ?_⟩
  · refine MetricBundle.jets_induction (P := fun J =>
      InstantonKnot.QuaternionBundle.conjugateJets g' (h.formJets J) =
        h.formJets (QuaternionBundle.conjugateJets g J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J w _ hJ => Subtype.ext ?_) J
    exact (InstantonKnot.QuaternionBundle.isJet_conjugateJets g'
      (h.imaginaryForms.isJet_jetEquiv_iff.2 hJ)).eq
        (h.imaginaryForms.isJet_jetEquiv_iff.2 (QuaternionBundle.isJet_conjugateJets g hJ))
  · refine Lp.ext ((InstantonKnot.QuaternionBundle.coeFn_conjugateLp g'.1 _).trans ?_)
    filter_upwards [(QuaternionBundle.coeFn_conjugateLp g.1 f).filter_mono
      (congrArg ae h.volume_eq).ge] with x hx
    have h3 (f) := congrFun (h.imaginaryForms.coeFn_lpEquiv (W := ImaginaryForm 4) f) x
    exact (congrArg (InstantonKnot.conjugate g.1.1 x) (h3 f)).trans (hx.symm.trans (h3 _).symm)

end MetricBundle.IsPlain

namespace Problem.IsPlain

variable {Q : Problem F.theory Λ Φ} {P : InstantonKnot.Problem G.theory Λ Φ} (hQ : Q.IsPlain P)

/-- **Orientations over the manifold** as ones over the orbifold. -/
def signs (hK : K ⊆ K') (o : P.Signs K') : Q.Signs K :=
  o.pullback (a := h.formJets) (b := h.formLp) (h.continuous_fields hK) fun _ =>
    hQ.fieldOperator_apply h

/-- Gauge transformations keep the signs over the orbifold if they keep those over the manifold. -/
theorem isInvariant_signs [T2Space M] {Q : Family F Λ} {P : InstantonKnot.Family G Λ}
    (hQ : (Q.problem fun _ _ => ()).IsPlain (P.problem fun _ _ => ())) {C C' : Set (M → FormSpace)}
    (hC : {z : Λ × (M → FormSpace) | z.2 ∈ C} ⊆ {z | z.2 ∈ C'}) {o : P.Signs C'}
    (ho : o.IsInvariant) : Family.Signs.IsInvariant (P := Q) (S := C) (hQ.signs h hC o) := by
  intro g z z' hz hz' p q L hL hi
  obtain ⟨g', h1, h2, h3⟩ := h.exists_boundedGaugeGroup g
  have h4 : carried h.formJets h.formLp (carried (QuaternionBundle.conjugateJets g)
      (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv L) =
        carried (InstantonKnot.QuaternionBundle.conjugateJets g')
          (InstantonKnot.QuaternionBundle.conjugateLp g'.1).toContinuousLinearEquiv
            (carried h.formJets h.formLp L) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h5 : (QuaternionBundle.conjugateJets g).symm (h.formJets.symm x.1) =
        h.formJets.symm ((InstantonKnot.QuaternionBundle.conjugateJets g').symm x.1) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, ContinuousLinearEquiv.symm_apply_eq, ← h2]
      simp
    exact Prod.ext ((congrArg (fun J => h.formLp (QuaternionBundle.conjugateLp g.1 (L (J, x.2)).1))
      h5).trans (h3 _).symm) (congrArg (fun J => (L (J, x.2)).2) h5)
  refine (congrArg (o.sign _) h4).trans (ho g' (h.fields hC z) (h.fields hC z')
    (h.isField_iff.1 hz) ?_ (InstantonKnot.Orientation.corner_carried_eq
      (D := fun _ : Unit => (Q.problem fun _ _ => ()).fieldOperator z.1)
      (D' := fun _ : Unit => (P.problem fun _ _ => ()).fieldOperator z.1) (z := ()) (z' := ())
      (hQ.fieldOperator_apply h) hL) (InstantonKnot.isInvertible_carried hi))
  refine hz'.trans (congrArg (Prod.mk z.1.1) ?_)
  rw [h1]
  exact h.gaugeTransform_eq (QuaternionBundle.inv_mem_gaugeGroup g.1.2)

variable [FiniteDimensional ℝ Λ] {Ψ : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [FiniteDimensional ℝ Ψ]

private theorem sgn_signs {o : P.Signs K'} (hK : K ⊆ K') {z : Λ × (M → FormSpace)} (hz : z ∈ K)
    (L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Ψ) :
    (hQ.signs h hK o).sgn z L = o.sgn z (h.operators Λ Ψ L) := by
  refine (dif_pos hz).trans (Eq.trans ?_ (dif_pos (hK hz)).symm)
  refine congrArg (o.sign (⟨z, hK hz⟩ : S.FieldSpace K')) (ContinuousLinearMap.ext fun x => ?_)
  have h1 := (congrArg (fun J => h.operators Λ Ψ L ((finBasis ℝ Λ).equivFunL.symm x.2, J))
    (h.formJets.apply_symm_apply x.1)).symm.trans (h.operators_apply L _ _)
  exact (congrArg (fun v : Lp (ImaginaryForm 4) 2 S.volume × Ψ =>
    (v.1, (finBasis ℝ Ψ).equivFunL v.2)) h1).symm

/-- **The numbers of solutions** of problems with further conditions are the same with these
signs. -/
theorem number_signs {Q' : Problem F.theory Λ Ψ} {P' : InstantonKnot.Problem G.theory Λ Ψ}
    (hQ' : Q'.IsPlain P') {o : P.Signs K'} (hK : K ⊆ K') {K₁ : Set (Λ × (M → FormSpace))}
    (hK₁ : K₁ ⊆ K) : Q'.number K₁ (hQ.signs h hK o).sgn = P'.number K₁ o.sgn :=
  hQ'.number_eq h fun z hz => (hQ.sgn_signs h hK (hK₁ hz.2) _).trans (congrArg (o.sgn z)
    (hQ'.linearization_eq h (h.isField_iff.2 hz.1.isField).1).symm)

end Problem.IsPlain

end FurtherProofs.Orbifold
