/-
The constant trajectory at the zero connection of the twisted three-torus has index zero.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusMarking
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.TwistedTorus
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# A trajectory of index zero

On the flat three-torus with the twisted bundle the connection with zero components is a
non-degenerate critical point of the unperturbed functional.  The linearised operator of its
constant trajectory is the operator `cylinderOp` in each component, so it is bijective on the
smooth exponentially decaying sections: the trajectory is regular, has index zero and no other.

## Main results

* `GaugeAnalysis.WebIndexValue.isFlowLine_zero`: the constant path is a trajectory.
* `GaugeAnalysis.WebIndexValue.isRegular_zero`, `GaugeAnalysis.WebIndexValue.hasIndex_zero`: regularity
  and index zero.
* `GaugeAnalysis.WebIndexValue.hasIndex_zero_iff`: zero is its only index.
* `GaugeAnalysis.WebIndexValue.exists_hasIndex_zero`,
  `GaugeAnalysis.WebIndexValue.circleConnection_hasIndex`: the same for the marked connection with no
  marked region, and for the connection marked along the dual circle.
-/

open Set Filter
open scoped ContDiff Topology
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible.TorusModel (Torus atlas metric self_mem_domain jacobian_lift)
open GaugeAnalysis.TwistedTorus (bundle coordinate zero_mem_criticalSet circleConnection dualCircle
  isNondegenerate_zero)

noncomputable section

namespace GaugeAnalysis.WebIndexValue

variable {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w)))

/-- A 1-form of the twisted bundle is three sections. -/
theorem isOneForm_iff {b : FrameOneForm atlas} :
    bundle.IsOneForm b ↔ ∀ μ, bundle.IsZeroForm fun i x => b i x μ := by
  refine ⟨fun h μ => ⟨fun i => h.1 i μ, fun i x hx => congrFun (h.2.1 i x hx) μ,
    fun i x => h.2.2.1 i x μ, fun i j V ψ hl r hr hf => ?_⟩,
    fun h => ⟨fun i μ => (h μ).1 i, fun i x hx => funext fun μ => (h μ).2.1 i x hx,
      fun i x μ => (h μ).2.2.1 i x, fun i j V ψ hl r hr hf μ => ?_⟩⟩
  · simpa [jacobian_lift hl hr, Matrix.one_apply, zero_smul_end] using h.2.2.2 i j V ψ hl r hr hf μ
  · simpa [jacobian_lift hl hr, Matrix.one_apply, zero_smul_end] using
      (h μ).2.2.2 i j V ψ hl r hr hf

/-- A path of pairs of forms is four paths of sections. -/
theorem isZeroForm_slot {u : ℝ → FramePair atlas}
    (hu : ∀ t, bundle.IsZeroForm (u t).1 ∧ bundle.IsOneForm (u t).2) (k : Fin 4)
    (t : ℝ) : bundle.IsZeroForm (slot u k t) := by
  refine Fin.cases ?_ (fun μ => ?_) k
  · exact (hu t).1
  · exact isOneForm_iff.1 (hu t).2 μ

/-- A path of pairs is that of its components. -/
theorem pairOf_component {u : ℝ → FramePair atlas}
    (hu : ∀ t, bundle.IsZeroForm (u t).1 ∧ bundle.IsOneForm (u t).2) :
    pairOf (fun k => component (slot u k)) = u := by
  funext t
  refine Prod.ext ?_ (funext fun i => funext fun x => funext fun μ => ?_)
  · exact congrFun (fieldOf_component (isZeroForm_slot hu 0)) t
  · exact congrFun (congrFun (congrFun (fieldOf_component (isZeroForm_slot hu μ.succ)) t) i) x

/-- The components of small paths decay and are twisted. -/
theorem components_spec {u : ℝ → FramePair atlas} {δ : ℝ}
    (hu : ∀ t, bundle.IsZeroForm (u t).1 ∧ bundle.IsOneForm (u t).2)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ atlas.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ atlas.domain i))
    (hb : ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ atlas.domain i → ∀ k : ℕ, ∃ c : ℝ,
      ∀ t ∈ (univ : Set ℝ), ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
            c * Real.exp (-δ * |t|) ∧
          ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
            c * Real.exp (-δ * |t|))
    (l : Fin 3) :
    (∀ k, IsDecaying δ (component (slot u k) l)) ∧
      IsTwisted (periodSign l) fun k => component (slot u k) l := by
  refine ⟨fun k => isDecaying_component (isZeroForm_slot hu k) ?_ ?_ l,
    fun k t x n => component_translate (isZeroForm_slot hu k) l t x n⟩
  · intro i
    refine Fin.cases ?_ (fun μ => ?_) k
    exacts [(hs i).1, (hs i).2 μ]
  · intro i C hC hCi j
    obtain ⟨c, hc⟩ := hb i C hC hCi j
    refine ⟨c, fun t x hx => ?_⟩
    refine Fin.cases ?_ (fun μ => ?_) k
    exacts [(hc t (mem_univ t) x hx).1, (hc t (mem_univ t) x hx).2 μ]

/-- Twisted decaying components give decaying sections. -/
theorem pairOf_mem_cylinderSections {δ : ℝ} (hδ : 0 < δ) {F : Quadruples}
    (hF : ∀ l, (∀ k, IsDecaying δ (F k l)) ∧ IsTwisted (periodSign l) fun k => F k l) :
    pairOf F ∈ cylinderSections bundle := by
  have hz : ∀ k t, bundle.IsZeroForm (fieldOf (F k) t) := fun k t =>
    isZeroForm_fieldOf (fun l => ((hF l).1 k).contDiff) (fun l => (hF l).2 k) t
  have hn := fun k => norm_iteratedFDeriv_fieldOf_le fun l => (hF l).1 k
  refine ⟨fun t => ⟨hz 0 t, isOneForm_iff.2 fun μ => hz μ.succ t⟩,
    fun i => ⟨(hn 0).1 i, fun μ => (hn μ.succ).1 i⟩, δ, hδ, fun i C _ hCi k => ?_⟩
  choose c hc using fun j => (hn j).2 k
  refine ⟨∑ j, |c j|, fun t _ x hx => ?_⟩
  have hle : ∀ j, c j * Real.exp (-δ * |t|) ≤ (∑ j, |c j|) * Real.exp (-δ * |t|) := fun j =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ j))) (Real.exp_pos _).le
  exact ⟨(hc 0 i t x (hCi hx)).trans (hle 0),
    fun μ => (hc μ.succ i t x (hCi hx)).trans (hle μ.succ)⟩

/-- The linearised operator at the product connection is `opOf` in the components. -/
theorem linearizedOperator_pairOf {F : Quadruples} (hF : ∀ k l, ContDiff ℝ ∞ (F k l)) :
    AgreeOnCharts
      (linearizedOperator metric ([] : Perturbation atlas U w) L (fun _ => 0) (pairOf F))
      (pairOf (opOf F)) := by
  intro t i x hx
  have hsp : ∀ k μ, pderiv μ (fun y => fieldOf (F k) t i y) x =
      ofEntries fun l => spaceDiff μ (F k l) (toPlain (t, x)) := fun k μ =>
    pderiv_fieldOf (hF k) hx μ
  have htm : ∀ k, deriv (fun s => fieldOf (F k) s i x) t =
      ofEntries fun l => timeDiff (F k l) (toPlain (t, x)) := fun k => deriv_fieldOf (hF k) hx
  have hraise : ∀ μ, raised metric (pairOf F t).2 i μ = fun y => fieldOf (F μ.succ) t i y :=
    fun μ => funext fun y => InstantonFloer.Admissible.TorusModel.raised_metric _ i μ y
  have hgd : ∀ μ, Perturbation.gradientDeriv ([] : Perturbation atlas U w) metric L 0
      (pairOf F t).2 i x μ = 0 := fun μ => by
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  refine ⟨?_, funext fun μ => ?_⟩
  · show deriv (fun s => fieldOf (F 0) s i x) t + -covAdjoint metric 0 (pairOf F t).2 i x =
      fieldOf (opOf F 0) t i x
    simp only [covAdjoint, hraise, hsp, htm, InstantonFloer.Admissible.TorusModel.gram_metric,
      Matrix.det_one, Real.sqrt_one, inv_one, one_smul, Pi.zero_apply, zero_mul, mul_zero,
      sub_zero, add_zero, neg_neg]
    simp only [fieldOf, if_pos hx, valueAt, ← map_add, ← map_sum]
    refine congrArg ofEntries (funext fun l => ?_)
    simp [opOf, cylinderOp]
  · show deriv (fun s => fieldOf (F μ.succ) s i x) t +
      (starTwo metric (covCurl 0 (pairOf F t).2) i x μ +
        Perturbation.gradientDeriv ([] : Perturbation atlas U w) metric L 0 (pairOf F t).2 i x μ -
        covDeriv 0 (pairOf F t).1 i x μ) = fieldOf (opOf F μ.succ) t i x
    rw [hgd]
    simp only [starTwo, covCurl, covDeriv, pairOf, InstantonFloer.Admissible.TorusModel.gram_metric,
      Matrix.det_one, Real.sqrt_one, inv_one, one_smul, Matrix.one_apply, Pi.zero_apply, zero_mul,
      mul_zero, sub_zero, add_zero, ite_smul, zero_smul_end, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [show fieldOf (F 0) t i = fun y => fieldOf (F 0) t i y from rfl, hsp, hsp, hsp, htm]
    simp only [fieldOf, if_pos hx, valueAt, ← map_sub, ← map_add]
    refine congrArg ofEntries (funext fun l => ?_)
    simp [opOf, cylinderOp]
    ring

/-- A path of pairs in the kernel whose derivatives are bounded on the charts is zero. -/
theorem eq_zero_of_linearizedOperator_eq_zero {u : ℝ → FramePair atlas} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ t, bundle.IsZeroForm (u t).1 ∧ bundle.IsOneForm (u t).2)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ atlas.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ atlas.domain i))
    (hb : ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ atlas.domain i → ∀ k : ℕ, ∃ c : ℝ,
      ∀ t ∈ (univ : Set ℝ), ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
            c * Real.exp (-δ * |t|) ∧
          ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
            c * Real.exp (-δ * |t|))
    (h : AgreeOnCharts
      (linearizedOperator metric ([] : Perturbation atlas U w) L (fun _ => 0) u) 0) : u = 0 := by
  let F : Quadruples := fun k => component (slot u k)
  have hF := components_spec hu hs hb
  have he : pairOf F = u := pairOf_component hu
  have hop := linearizedOperator_pairOf L (F := F) fun k l => ((hF l).1 k).contDiff
  rw [he] at hop
  have hz : pairOf (0 : Quadruples) = 0 := by
    funext t
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
      · simp [pairOf, fieldOf, valueAt]
        exact fun _ => map_zero ofEntries
  have hzero : opOf F = 0 := eq_of_agreeOnCharts (F := opOf F) fun t i x hx => by
    rw [hz]
    exact ⟨((hop t i x hx).1.symm.trans (h t i x hx).1),
      ((hop t i x hx).2.symm.trans (h t i x hx).2)⟩
  have hF0 : F = 0 := by
    funext k l
    exact congrFun (eq_zero_of_cylinderOp_eq_zero_twisted (periodSign l) hδ (hF l).1 (hF l).2
      fun j p => congrFun (congrFun (congrFun hzero j) l) p) k
  rw [← he, hF0, hz]

/-- The constant trajectory is regular: its linearised operator is onto. -/
theorem isRegular_zero :
    IsRegular metric ([] : Perturbation atlas U w) L fun _ => (0 : FrameOneForm atlas) := by
  rintro v ⟨hv, hvs, δ, hδ, hvb⟩
  have hV := components_spec hv hvs hvb
  choose δ' hδ' F hF hFt he using fun l =>
    exists_cylinderOp_eq_twisted (periodSign l) hδ (hV l).1 (hV l).2
  let G : Quadruples := fun k l => F l k
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ l, η ≤ δ' l :=
    ⟨min (δ' 0) (min (δ' 1) (δ' 2)), lt_min (hδ' 0) (lt_min (hδ' 1) (hδ' 2)),
      fun l => by fin_cases l <;> simp⟩
  refine ⟨pairOf G, pairOf_mem_cylinderSections hη fun l =>
    ⟨fun k => (hF l k).mono (hle l), hFt l⟩, fun t i x hx => ?_⟩
  have hop := linearizedOperator_pairOf L (F := G) (fun k l => (hF l k).contDiff) t i x hx
  have e : opOf G = fun k => component (slot v k) := funext fun k => funext fun l => funext (he l k)
  rw [e, pairOf_component hv] at hop
  exact hop

/-- The constant trajectory has index zero. -/
theorem hasIndex_zero :
    HasIndex metric ([] : Perturbation atlas U w) L (fun _ => (0 : FrameOneForm atlas)) 0 := by
  refine ⟨0, 0, Fin.elim0, Fin.elim0, by simp, linearIndependent_empty_type, fun j => j.elim0,
    fun u hu h => ?_, fun j => j.elim0, fun y hy => ⟨Fin.elim0, ?_, fun c _ => Subsingleton.elim _ _⟩⟩
  · obtain ⟨hu₁, hu₂, δ, hδ, hb⟩ := hu
    rw [eq_zero_of_linearizedOperator_eq_zero L hδ.le hu₁ hu₂ hb h]
    exact zero_mem _
  · obtain ⟨u, hu, he⟩ := isRegular_zero L y hy
    exact ⟨u, hu, by simpa using he⟩

/-- Zero is the only index of the constant trajectory. -/
theorem hasIndex_zero_iff {d : ℤ} :
    HasIndex metric ([] : Perturbation atlas U w) L (fun _ => (0 : FrameOneForm atlas)) d ↔
      d = 0 :=
  ⟨fun h => hasIndex_nil_unique metric L h (hasIndex_zero L), fun h => h ▸ hasIndex_zero L⟩

/-- The constant trajectory is a trajectory from the connection to itself. -/
theorem isFlowLine_zero :
    IsFlowLine metric ([] : Perturbation atlas U w) L 0 0 fun _ => (0 : FrameOneForm atlas) :=
  (isFlowLine_const_iff (zero_mem_criticalSet L).1 (zero_mem_criticalSet L).1).2
    ⟨zero_mem_criticalSet L, rfl, rfl⟩

/-- **A value of the index:** on the three-torus marked along the circle dual to its bundle the
constant trajectory at the non-degenerate critical connection is regular, has index zero and no
other. -/
theorem circleConnection_hasIndex :
    circleConnection.form ∈
        criticalForms metric ([] : Perturbation atlas univ dualCircle) circleConnection.spin ∧
      IsNondegenerate metric ([] : Perturbation atlas univ dualCircle) circleConnection.spin
        circleConnection.form ∧
      IsFlowLine metric ([] : Perturbation atlas univ dualCircle) circleConnection.spin
        circleConnection.form circleConnection.form (fun _ => circleConnection.form) ∧
      IsRegular metric ([] : Perturbation atlas univ dualCircle) circleConnection.spin
        (fun _ => circleConnection.form) ∧
      ∀ d, HasIndex metric ([] : Perturbation atlas univ dualCircle) circleConnection.spin
        (fun _ => circleConnection.form) d ↔ d = 0 :=
  ⟨zero_mem_criticalSet _, isNondegenerate_zero _, isFlowLine_zero _, isRegular_zero _,
    fun _ => hasIndex_zero_iff _⟩

/-- With no marked region as well there is a non-degenerate critical marked connection whose
constant trajectory is regular, has index zero and no other. -/
theorem exists_hasIndex_zero : ∃ c : MarkedConnection atlas (∅ : Set Torus) ∅,
    c.form ∈ criticalForms metric ([] : Perturbation atlas (∅ : Set Torus) ∅) c.spin ∧
      IsNondegenerate metric ([] : Perturbation atlas (∅ : Set Torus) ∅) c.spin c.form ∧
      IsFlowLine metric ([] : Perturbation atlas (∅ : Set Torus) ∅) c.spin c.form c.form
        (fun _ => c.form) ∧
      IsRegular metric ([] : Perturbation atlas (∅ : Set Torus) ∅) c.spin (fun _ => c.form) ∧
      ∀ d, HasIndex metric ([] : Perturbation atlas (∅ : Set Torus) ∅) c.spin
        (fun _ => c.form) d ↔ d = 0 :=
  ⟨GaugeAnalysis.TwistedTorus.markedConnection, zero_mem_criticalSet _, isNondegenerate_zero _,
    isFlowLine_zero _, isRegular_zero _, fun _ => hasIndex_zero_iff _⟩

end GaugeAnalysis.WebIndexValue

end
