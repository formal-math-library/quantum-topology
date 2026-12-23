/-
The linearised flow equation on decaying sections as an operator over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DecayingSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FormBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DecayingPaths

/-!
# The linearised flow equation over the cylinder

The linearised flow equation along a path between non-degenerate connections acts on the sections
over the cylinder which decay at both ends.  It is realised by the linearised anti-self-duality
equation, an operator on the one-forms of class `L²_1` over the cylinder.

## Main definition

* `FurtherProofs.InstantonKnot.Official.decayingSpaces`: decaying sections as one-forms.

## Main result

* `FurtherProofs.InstantonKnot.Official.IsPathBetween.realises`: the linearised equation.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter Manifold MeasureTheory Module InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Admissible (restrictPair)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B)

omit [I.Boundaryless] [T2Space M] in
/-- The trivial connection is smooth. -/
private theorem isConnection_zero : (quaternionBundle (I := I) g ho hA hB).IsConnection 0 :=
  ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩

/-- The operator at the trivial connection. -/
private theorem exists_isDirac : ∃ a b,
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac
      (finBasis ℝ (EuclideanSpace ℝ (Fin 3)))
      (-(quaternionBundle (I := I) g ho hA hB).hessian (isConnection_zero g ho hA hB).1) a b :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian (isConnection_zero g ho hA hB).1
  ⟨_, _, isDirac_neg h⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- **The decaying sections as one-forms** over the cylinder. -/
def decayingSpaces : WeakSpaces (decayingSections P)
    (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2
      (frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume) :=
  (isPathSpace_cylinderSections g ho hA hB
    (exists_isDirac g ho hA hB).choose_spec.choose_spec).formSpaces

variable {α β : FrameOneForm A} {C : ℝ → FrameOneForm A}

include hB in
omit [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A path of connections tends uniformly to its ends. -/
private theorem tendstoUniformly_toForm (hα : P.IsConnection α) (hC : ∀ t, P.IsConnection (C t))
    {s : Set ℝ} (h : IsExpSmall s fun t => ((0 : FrameZeroForm A), C t - α)) {l : Filter ℝ}
    (hs : s ∈ l) (hl : Tendsto (fun t => |t|) l atTop) : TendstoUniformly
      (fun t => toForm (I := I) g ho hA (C t - B)) (toForm (I := I) g ho hA (α - B)) l := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨K, hK⟩ := exists_norm_toForm_le_mul (I := I) g ho hA hB (b := fun t : s => C t - α)
    (fun t => isOneForm_sub (hC t) hα) (fun t => (Real.exp_pos (-δ * |(t : ℝ)|)).le)
    fun i K hK hKi => (h i K hK hKi 0).imp fun c hc t x hx μ => by
      simpa only [norm_iteratedFDeriv_zero] using (hc t t.2 x hx).2 μ
  have h1 : Tendsto (fun t => K * Real.exp (-δ * |t|)) l (𝓝 0) := by
    rw [← mul_zero K]
    exact (Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul K
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [hs, h1.eventually_lt_const hε] with t ht h2 p
  have h3 : toForm (I := I) g ho hA (C t - α) p =
      toForm (I := I) g ho hA (C t - B) p - toForm (I := I) g ho hA (α - B) p := by
    rw [← Pi.sub_apply, ← toForm_sub, sub_sub_sub_cancel_right]
  rw [dist_comm, dist_eq_norm, ← h3]
  exact (hK ⟨t, ht⟩ p).trans_lt h2

variable {w : Set M} {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))}
  {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)

include hS

/-- The Hessian at a non-degenerate connection has no kernel. -/
private theorem eq_zero_of_hessian_eq_zero (hα : P.IsConnection α) (hn : IsNondegenerate g π L α)
    (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)
    (hv : S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB)) v = 0) : v = 0 :=
  (isNondegenerate_iff g ho hA hB hS hα).1 hn v fun p =>
    congrArg (fun u : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs =>
      (u p).1) hv

/-- **The linearised flow equation on decaying sections** is realised by the linearised
anti-self-duality equation over the cylinder. -/
theorem IsPathBetween.realises [SecondCountableTopology M] (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (h : IsPathBetween P α β C) (hnα : IsNondegenerate g π L α)
    (hnβ : IsNondegenerate g π L β) {A' : ℝ × M → FormSpace}
    (hA' : (quaternionBundle (I := I) g ho hA hB).cylinder.IsConnection A')
    (hb : ∃ K, ∀ p, ‖A' p‖ ≤ K) {K : ℝ≥0}
    (hK : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsEmbedded K) {φ : ℝ → ℝ}
    {hφ : ContDiff ℝ ∞ φ} {hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C} (hφ1 : ∀ t, φ t = 1)
    (e : ∀ p, A' p = liftForm (toForm (I := I) g ho hA (C p.1 - B) p.2)) :
    (decayingSpaces g ho hA hB).Realises (fun u t => restrictPair (linearizedOperator g π L C u t))
      ((S.perturbation φ hφ hφ').sliceDeriv hA' hb hK 0) := by
  have hd := (exists_isDirac g ho hA hB).choose_spec.choose_spec
  have ha := isConnectionPath_toForm (I := I) g ho hA hB h.isConnection h.contDiffOn
  obtain ⟨B', hB'⟩ := S.exists_isOrderZero_hessian (isConnection_zero g ho hA hB) ha
    (h.exists_orderSize_le g ho hA hB hα hβ) hd
  have hD := isPathOperator_linearizedOperator g ho hA hB π hS hd ha h.isConnection
  simp only [← sub_eq_add_neg] at hD
  exact (isPathSpace_cylinderSections g ho hA hB hd).realises_sliceDeriv
    (hasSmoothCore_of_isDirac hd) ha hB' hD (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))
    (isConnection_toForm g ho hA hB (isOneForm_sub hβ hB))
    (tendstoUniformly_toForm g ho hA hB hα h.isConnection h.left (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop)
    (tendstoUniformly_toForm g ho hA hB hβ h.isConnection h.right (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop)
    (eq_zero_of_hessian_eq_zero g ho hA hB hS hα hnα)
    (eq_zero_of_hessian_eq_zero g ho hA hB hS hβ hnβ) hA' e hφ1 hb hK

end FurtherProofs.InstantonKnot.Official
