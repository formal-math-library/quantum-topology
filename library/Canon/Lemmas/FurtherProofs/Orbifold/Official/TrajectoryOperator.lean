/-
The linearised equation along a trajectory of a marked bundle over a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelCokernel
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DecayingPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DecayingPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Ends

/-!
# The linearised equation along a trajectory

The linearised flow equation along a trajectory between non-degenerate critical connections acts on
the sections over the cylinder which decay at both ends.  It is realised by the linearised
anti-self-duality equation, an operator on the one-forms of class `L²_1` over the cylinder, and so
it has the index of this operator and is onto exactly when this operator is.

## Main definition

* `FurtherProofs.Orbifold.Official.decayingSpaces`: decaying sections as one-forms.

## Main results

* `FurtherProofs.Orbifold.Official.realises_of_isTrajectory`: the linearised equation.
* `FurtherProofs.Orbifold.Official.hasIndex_of_realises`: its index.
* `FurtherProofs.Orbifold.Official.isRegular_iff_surjective`: regular trajectories.
-/

open scoped ContDiff Quaternion NNReal
open MeasureTheory Module InstantonWeb GaugeAnalysis
open ContinuousLinearMap (IsFredholm)
open FarTopology.Excision (restrictToCharts)
open FurtherProofs.InstantonKnot
  (ImaginaryForm WeakSpaces hasSmoothCore_of_isDirac isDirac_neg pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 3 I M K}
  {P : BifoldBundle A}

section Connection

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)
  {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : (quaternionBundle g ho hA hB).IsConnection a)

include ha

/-- A function gives a connection. -/
theorem isConnection_add_ofForm : P.IsConnection (B + ofForm g hA P a) :=
  isConnection_add hB (isOneForm_ofForm g ho hA hB ha.1)

/-- The function of this connection. -/
theorem toForm_add_ofForm_sub : toForm g hA (B + ofForm g hA P a - B) = a := by
  rw [add_sub_cancel_left, toForm_ofForm g hA P ha.2]

end Connection

/-- Equality on the charts with a path of pairs of forms. -/
theorem agreeOnCharts_iff {u v : ℝ → FramePair A} (hv : ∀ t, v t ∈ pairForms P) :
    AgreeOnCharts u v ↔ (fun t => restrictToCharts (u t)) = v := by
  constructor
  · intro h
    funext t
    rw [← restrictToCharts_eq_self (hv t)]
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i
    · simp [restrictToCharts, hx, (h t i x hx).1]
    · simp [restrictToCharts, hx]
    · simp [restrictToCharts, hx, (h t i x hx).2]
    · simp [restrictToCharts, hx]
  · rintro rfl t i x hx
    exact ⟨by simp [restrictToCharts, hx], funext fun μ => by simp [restrictToCharts, hx]⟩

/-- Equality on the charts up to a path of pairs of forms. -/
theorem agreeOnCharts_add_iff {u v y : ℝ → FramePair A} (hv : ∀ t, v t ∈ pairForms P)
    (hy : ∀ t, y t ∈ pairForms P) :
    AgreeOnCharts (u + v) y ↔ (fun t => restrictToCharts (u t)) + v = y := by
  have h1 : (fun t => restrictToCharts (u t)) + v = fun t => restrictToCharts ((u + v) t) :=
    funext fun t => ((restrictToCharts_add (u t) (v t)).trans
      (congrArg (restrictToCharts (u t) + ·) (restrictToCharts_eq_self (hv t)))).symm
  rw [h1]
  exact agreeOnCharts_iff hy

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The trivial connection is smooth. -/
private theorem isConnection_zero : (quaternionBundle g ho hA hB).IsConnection 0 :=
  ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩

/-- The operator at the trivial connection. -/
private theorem exists_isDirac : ∃ a b,
    (quaternionBundle g ho hA hB).imaginaryPairs.readings.IsDirac (finBasis ℝ (Coord 3))
      (-(quaternionBundle g ho hA hB).hessian (isConnection_zero g ho hA hB).1) a b :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian (isConnection_zero g ho hA hB).1
  ⟨_, _, isDirac_neg h⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- **The decaying sections as one-forms** over the cylinder. -/
def decayingSpaces : WeakSpaces (decayingSections P)
    (quaternionBundle g ho hA hB).cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2
      (metricFrame g ho hA).cylinder.volume) :=
  (isPathSpace_decayingSections g ho hA hB
    (exists_isDirac g ho hA hB).choose_spec.choose_spec).formSpaces

variable {U w : Set M} {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))}
  {C : ℝ → FrameOneForm A}

section Trajectory

variable [IsManifold I ∞ M] {S : SliceTerm (quaternionBundle g ho hA hB)}
  (hS : IsTermOf g ho hA π L hB S) {X Y : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

include hS

/-- Non-degenerate critical connections. -/
theorem isNondegenerate_add_ofForm (hS' : S.IsRegular) (hX : S.IsCritical X) :
    IsNondegenerate g π L (B + ofForm g hA P X) := by
  have h1 := isConnection_add_ofForm g ho hA hB hX.1
  have h2 := toForm_add_ofForm_sub g ho hA hB hX.1
  have h3 {b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : b = X)
      (hs : (quaternionBundle g ho hA hB).forms.IsSmooth b)
      {v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs}
      (hv : ∀ p, ((quaternionBundle g ho hA hB).hessian hs v p).1 +
        WithLp.toLp 2 (0, S.deriv b (fun y => (v y).1.snd) p) = 0) : v = 0 := by
    subst hb
    exact hS' b hX v (DFunLike.ext _ _ fun p => Subtype.ext (hv p))
  exact (isNondegenerate_iff g ho hA hB hS h1).2 fun v hv => h3 h2 _ hv

/-- **The linearised flow equation along a trajectory** is realised by the linearised
anti-self-duality equation. -/
theorem realises_of_isTrajectory [SecondCountableTopology (Bifold A)]
    {a : ℝ → Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a)
    (hS' : S.IsRegular) (ha : (quaternionBundle g ho hA hB).cylinder.IsConnection (pathForm a))
    (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) {C : ℝ≥0}
    (hC : (quaternionBundle g ho hA hB).cylinder.imaginaryForms.IsEmbedded C) :
    (decayingSpaces g ho hA hB).Realises (fun u t => restrictToCharts (linearizedOperator g π L
      (fun t => B + ofForm g hA P (a t)) u t)) (S.line.sliceDeriv ha hb hC 0) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hX := (h.exists_orderSize_left_le hE).1
  have hY := (h.exists_orderSize_right_le hE).1
  have hd := (exists_isDirac g ho hA hB).choose_spec.choose_spec
  have hp := h.isFlowLine.isConnectionPath
  have he (t : ℝ) := toForm_add_ofForm_sub g ho hA hB (hp.isConnection t)
  have hp' : (quaternionBundle g ho hA hB).IsConnectionPath
      fun t => toForm g hA (B + ofForm g hA P (a t) - B) := by simpa only [he] using hp
  obtain ⟨B', hB'⟩ := S.exists_isOrderZero_hessian (isConnection_zero g ho hA hB) hp
    (h.exists_orderSize_path_le hE) hd
  have hD := isPathOperator_linearizedOperator g ho hA hB hS hd hp'
    fun t => isConnection_add_ofForm g ho hA hB (hp.isConnection t)
  simp only [he, ← sub_eq_add_neg] at hD
  exact (isPathSpace_decayingSections g ho hA hB hd).realises_sliceDeriv
    (hasSmoothCore_of_isDirac hd) hp hB' hD hX.1 hY.1 (h.tendstoUniformly_ends hE).1
    (h.tendstoUniformly_ends hE).2 (hS' X hX) (hS' Y hY) ha (fun _ => rfl) (fun _ => rfl) hb hC

end Trajectory

variable {g ho hA hB} {T : (quaternionBundle g ho hA hB).cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 (metricFrame g ho hA).cylinder.volume}
  (h : (decayingSpaces g ho hA hB).Realises
    (fun u t => restrictToCharts (linearizedOperator g π L C u t)) T) (hT : IsFredholm T)

include h hT

/-- **The index of the linearised flow equation** is that of the operator which realises it. -/
theorem hasIndex_of_realises : HasIndex g π L C T.toLinearMap.index := by
  obtain ⟨k, m, v, z, hk, hv, hv0, hs, hz, hy⟩ := h.exists_mem_kernel_cokernel hT
  refine ⟨k, m, v, z, hk, hv, fun j => ⟨(hv0 j).1, ?_⟩, fun u hu h0 => hs u hu ?_, hz,
    fun y hyP => (existsUnique_congr fun c => exists_congr fun u => and_congr_right fun hu =>
      ?_).1 (hy y hyP)⟩
  · exact (agreeOnCharts_iff (P := P) fun _ => (pairForms P).zero_mem).2 (hv0 j).2
  · exact (agreeOnCharts_iff (P := P) fun _ => (pairForms P).zero_mem).1 h0
  · have h1 : ∑ j, c j • z j ∈ decayingSections P :=
      (decayingSections P).sum_mem fun j _ => (decayingSections P).smul_mem _ (hz j)
    exact (agreeOnCharts_add_iff h1.1 hyP.1).symm

/-- **The linearised flow equation is onto** if and only if the operator which realises it is. -/
theorem isRegular_iff_surjective : IsRegular g π L C ↔ Function.Surjective T := by
  refine Iff.trans ⟨fun hC v => ?_, fun hs v hv => ?_⟩ (h.surjective_iff hT)
  · obtain ⟨u, hu, h1⟩ := hC v v.2
    exact ⟨⟨u, hu⟩, (agreeOnCharts_iff (P := P) v.2.1).1 h1⟩
  · obtain ⟨u, hu⟩ := hs ⟨v, hv⟩
    exact ⟨u, u.2, (agreeOnCharts_iff (P := P) hv.1).2 hu⟩

end FurtherProofs.Orbifold.Official
