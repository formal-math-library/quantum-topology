/-
Perturbations over closed and open parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Part

/-!
# Perturbations over closed and open parts

A perturbation of the Chern-Simons function of a bundle over an orbifold of dimension three is
restricted to a closed and open part: connections over the part are extended by zero.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.restrictTerm`: the restricted perturbation.
* `FurtherProofs.Orbifold.SliceTerm.onPart`: the perturbation over a closed and open part.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory TopologicalSpace
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The velocity of a path which is extended by zero. -/
theorem deriv_extend_path {X X' V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : X' → X} (hj : Function.Injective j) (A : ℝ → X' → V) (t : ℝ) :
    (fun x => _root_.deriv (fun s => Function.extend j (A s) 0 x) t) =
      Function.extend j (fun y => _root_.deriv (fun s => A s y) t) 0 :=
  funext fun x => by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [hj.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, deriv_const]

namespace MetricBundle.IsClopenPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']

/-- Averages in an orbifold as averages in the part. -/
def restrictMajorant {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {G : MetricBundle T' V}
    (h : F.IsClopenPart G j) (J : Majorant T.volume) : Majorant T'.volume where
  toFun f := J.toFun (Function.extend j f 0) ∘ j
  bound := J.bound
  mono {f g} hfg y := J.mono (fun x => by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simpa only [h.injective.extend_apply] using hfg y
    · simp only [Function.extend_apply' _ _ _ hx, le_refl]) (j y)
  add_le {f g} hf hg y := by
    have hj := h.isOpenEmbedding.measurableEmbedding
    have h1 := J.add_le (hj.measurable_extend hf measurable_zero)
      (hj.measurable_extend hg measurable_zero) (j y)
    rwa [← Function.extend_add, add_zero] at h1
  smul c f hf := by
    have hj := h.isOpenEmbedding.measurableEmbedding
    have h1 : Function.extend j (fun y => c * f y) 0 = fun x => c * Function.extend j f 0 x :=
      funext fun x => by
        by_cases hx : ∃ y, j y = x
        · obtain ⟨y, rfl⟩ := hx
          simp only [h.injective.extend_apply]
        · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, mul_zero]
    rw [h1, J.smul c (hj.measurable_extend hf measurable_zero)]
    rfl
  measurable {f} hf := by
    have hj := h.isOpenEmbedding.measurableEmbedding
    exact (J.measurable (hj.measurable_extend hf measurable_zero)).comp hj.measurable
  eLpNorm_le {f p} hf hp := by
    have hj := h.isOpenEmbedding.measurableEmbedding
    refine (h.eLpNorm_comp_le _ p).trans ((J.eLpNorm_le
      (hj.measurable_extend hf measurable_zero) hp).trans_eq ?_)
    rw [h.eLpNorm_extend]

section Path

variable {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} {F : QuaternionBundle T}
  {G : QuaternionBundle T'} (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X'] in
/-- The sizes of the restriction of a path of connections. -/
theorem orderSize_path_comp {A : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A)
    (m : ℕ) (t : ℝ) (y : X') :
    G.forms.cylinder.orderSize m (fun p => A p.1 (j p.2)) (t, y) =
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, j y) :=
  congrFun (h.forms.cylinder.orderSize_comp m hA.isSmooth) (t, y)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X'] in
/-- The sizes of the extension of a path of connections. -/
theorem orderSize_path_extend {A : ℝ → X' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : G.IsConnectionPath A) (m : ℕ) (t : ℝ) :
    (fun x => F.forms.cylinder.orderSize m (fun p => Function.extend j (A p.1) 0 p.2) (t, x)) =
      Function.extend j (fun y => G.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, y)) 0 := by
  funext x
  have h1 := congrFun (h.forms.cylinder.orderSize_extend m hA.isSmooth) (t, x)
  have h2 := MetricBundle.IsWindow.extend_prodMap h.injective
    (G.forms.cylinder.orderSize m fun p => A p.1 p.2) (t, x)
  refine Eq.trans ?_ (h1.trans h2)
  exact congrArg (fun a => F.forms.cylinder.orderSize m a (t, x)) (funext fun p =>
    (MetricBundle.IsWindow.extend_prodMap h.injective (fun q : ℝ × X' => A q.1 q.2) p).symm)

end Path

section Field

variable {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} {F : QuaternionBundle T}
  {G : QuaternionBundle T'} (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j)

/-- The averages over the slices of the cylinder. -/
theorem restrictMajorant_slice (J : Majorant T.volume) (f : ℝ × X' → ℝ≥0∞) :
    (fun p : ℝ × X' => (h.restrictMajorant J).toFun (fun y => f (p.1, y)) p.2) =
      (fun p : ℝ × X => J.toFun
        (fun x => Function.extend (Prod.map id j) f 0 (p.1, x)) p.2) ∘ Prod.map id j :=
  funext fun p => congrArg (fun g => J.toFun g (j p.2)) (funext fun x =>
    (MetricBundle.IsWindow.extend_prodMap h.injective f (p.1, x)).symm)

/-- **The restriction of a field** to a closed and open part. -/
def restrictField (P : SliceField F) : SliceField G where
  toFun A := P.toFun (Function.extend j A 0) ∘ j
  deriv A a := P.deriv (Function.extend j A 0) (Function.extend j a 0) ∘ j
  majorant := h.restrictMajorant P.majorant
  bound := P.bound
  isConnectionPath hA := h.isConnectionPath_comp (P.isConnectionPath (h.isConnectionPath_extend hA))
  isConnectionPath_deriv hA ha := h.isConnectionPath_comp
    (P.isConnectionPath_deriv (h.isConnectionPath_extend hA) (h.isConnectionPath_extend ha))
  hasDerivAt {A} t y hA := by
    have h1 := P.hasDerivAt t (j y) (h.isConnectionPath_extend hA)
    rwa [deriv_extend_path h.injective] at h1
  deriv_add {A a b} hA ha hb := by
    have h1 := P.deriv_add (h.isConnection_extend hA) (h.isConnection_extend ha)
      (h.isConnection_extend hb)
    rw [← Function.extend_add, add_zero] at h1
    rw [h1]
    rfl
  deriv_smul {A a} c hA ha := by
    have h1 := P.deriv_smul c (h.isConnection_extend hA) (h.isConnection_extend ha)
    rw [← Function.extend_smul, smul_zero] at h1
    rw [h1]
    rfl
  enorm_le y hA := P.enorm_le (j y) (h.isConnection_extend hA)
  enorm_mul_sub_le {A B f} y hA hB hf := by
    have h1 := P.enorm_mul_sub_le (j y) (h.isConnection_extend hA) (h.isConnection_extend hB)
      (h.isSmooth_extend hf)
    rw [h.injective.extend_apply] at h1
    refine h1.trans_eq (congrArg (fun g => P.majorant.toFun g (j y)) ?_)
    rw [← h.enorm_extend]
    funext x
    refine congrArg enorm (PiLp.ext fun i => ?_)
    show F.deriv i (Function.extend j f 0) x + _ * _ - _ * _ = _
    rw [h.deriv_extend hf]
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hx]
  enorm_deriv_le {A a} y hA ha := by
    have h1 := P.enorm_deriv_le (j y) (h.isConnection_extend hA) (h.isConnection_extend ha)
    rwa [h.enorm_extend] at h1
  enorm_deriv_sub_le {A a b} y hA ha hb := by
    have h1 := P.enorm_deriv_sub_le (j y) (h.isConnection_extend hA) (h.isConnection_extend ha)
      (h.isConnection_extend hb)
    rwa [h.enorm_extend, h.enorm_extend, ← Function.extend_add, add_zero] at h1
  enorm_secondDifference_le {A a b c} y hA ha hb hc := by
    have h1 := P.enorm_secondDifference_le (j y) (h.isConnection_extend hA)
      (h.isConnection_extend ha) (h.isConnection_extend hb) (h.isConnection_extend hc)
    rwa [h.enorm_extend, h.enorm_extend, h.enorm_extend,
      ← Function.extend_add, ← Function.extend_add, ← Function.extend_add, add_zero, add_zero] at h1
  measurable_majorant {f} hf := by
    have hj := h.cylinder.isOpenEmbedding.measurableEmbedding
    rw [h.restrictMajorant_slice]
    exact (P.measurable_majorant (hj.measurable_extend hf measurable_zero)).comp hj.measurable
  majorant_one_le y := by
    refine le_trans (P.majorant.mono (fun x => ?_) (j y)) (P.majorant_one_le (j y))
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hx]
      exact zero_le
  eLpNorm_six_le {a} ha := by
    have h1 : F.cylinder.IsConnection (Function.extend (Prod.map id j) a 0) :=
      isConnection_extend (F := F.cylinder) (G := G.cylinder) h.cylinder ha
    have h2 : F.cylinder.forms.orderSize 1 (Function.extend (Prod.map id j) a 0) =
        Function.extend (Prod.map id j) (G.cylinder.forms.orderSize 1 a) 0 :=
      h.cylinder.forms.orderSize_extend 1 ha.1
    have h3 : Function.extend (Prod.map id j) (fun p => ‖a p‖ₑ) 0 = fun p => ‖Function.extend
        (Prod.map id j) a 0 p‖ₑ := (h.cylinder.enorm_extend a).symm
    rw [h.restrictMajorant_slice P.majorant fun p => ‖a p‖ₑ, h3]
    refine (h.cylinder.eLpNorm_comp_le _ 6).trans ((P.eLpNorm_six_le h1).trans_eq ?_)
    rw [h2]
    exact congrArg _ (h.cylinder.eLpNorm_extend _ 2)
  orderSize_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_le m
    refine ⟨C, fun A t y R hA hR h1 => ?_⟩
    have hA' := h.isConnectionPath_extend hA
    refine (h.orderSize_path_comp (P.isConnectionPath hA') m t y).trans_le
      (hC _ t (j y) R hA' hR fun i hi him => ?_)
    rw [h.orderSize_path_extend hA i t]
    exact h1 i hi him
  orderSize_deriv_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
    refine ⟨C, fun A a t y R B hA ha hR h1 h2 => ?_⟩
    have hA' := h.isConnectionPath_extend hA
    have ha' := h.isConnectionPath_extend ha
    refine (h.orderSize_path_comp (P.isConnectionPath_deriv hA' ha') m t y).trans_le
      (hC _ _ t (j y) R B hA' ha' hR (fun i hi him => ?_) fun i him => ?_)
    · rw [h.orderSize_path_extend hA i t]
      exact h1 i hi him
    · rw [h.orderSize_path_extend ha i t]
      exact h2 i him

/-- **The restriction of a perturbation** to a closed and open part. -/
def restrictTerm (P : SliceTerm F) : SliceTerm G where
  toSliceField := h.restrictField P.toSliceField
  function A := P.function (Function.extend j A 0)
  abs_function_le hA := P.abs_function_le (h.isConnection_extend hA)
  function_gaugeTransform {A u} hA hu := by
    rw [← h.gaugeTransform_extend hu]
    exact P.function_gaugeTransform (h.isConnection_extend hA) (h.extend_mem_gaugeGroup hu)
  hasDerivAt_function {A} t hA := by
    refine (P.hasDerivAt_function t (h.isConnectionPath_extend hA)).congr_deriv ?_
    rw [← h.integral_extend]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 := congrFun (deriv_extend_path h.injective A t) x
    refine (congrArg (fun v => ⟪P.toFun (Function.extend j (A t) 0) x, v⟫) h1).trans ?_
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.injective.extend_apply, h.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]
      exact inner_zero_right _

end Field

end MetricBundle.IsClopenPart

section Part

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The perturbation over the closed and open part `O`: connections are extended by the given
connection of the bundle. -/
def SliceTerm.onPart (S : SliceTerm F) (O : Opens N) (hO : IsClosed (O : Set N)) [h : Nonempty O]
    [MeasurableSpace O] [BorelSpace O] : SliceTerm (F.onPart O) :=
  (F.toMetricBundle.isClopenPart_onPart hO h).restrictTerm S

end Part

end FurtherProofs.Orbifold
