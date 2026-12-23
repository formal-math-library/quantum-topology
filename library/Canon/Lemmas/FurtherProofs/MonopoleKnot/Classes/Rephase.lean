/-
Spin-c structures with other identifications of the fibres.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local

/-!
# Other identifications of the fibres

The fibres of the bundles of spinors are identified with the quaternions, without continuity.  Other
identifications, turned by a measurable function of length one, give an isomorphic structure.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.turnFibres`: a bundle with other identifications.
* `FurtherProofs.MonopoleKnot.SpincBundle.rephase`: the same for a spin-c structure.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isIso_rephase`: it is isomorphic to the given one.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.exists_measurable`: isomorphisms are measurable.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace InstantonKnot.MetricBundle

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The same bundle with other identifications of the fibres. -/
def turnFibres (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
    (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p)) :
    MetricBundle T V where
  turn k x := (U x).symm.trans (F.turn k x)
  measurable_turn := hU
  contMDiffOn_turn k l p := (F.contMDiffOn_turn k l p).congr fun x _ => by simp
  form := F.form
  contMDiffOn_form := F.contMDiffOn_form
  inner_form := F.inner_form
  turn_form k l i x p hk hl := by simpa using F.turn_form k l i x p hk hl

variable (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
  (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p))
  {u : M → V} {x : M}

theorem isSmoothAt_turnFibres :
    (F.turnFibres U hU).IsSmoothAt u x ↔ F.IsSmoothAt (fun y => (U y).symm (u y)) x := Iff.rfl

theorem deriv_turnFibres (i : Fin n) :
    (F.turnFibres U hU).deriv i u x = U x (F.deriv i (fun y => (U y).symm (u y)) x) := rfl

end InstantonKnot.MetricBundle

namespace MonopoleKnot

open InstantonKnot

variable {T : MetricFrame I M 4} {f : M → ℂ}

private theorem measurable_turn_phase (F : MetricBundle T ℍ[ℝ]) (h1 : ∀ x, ‖f x‖ = 1)
    (hf : @Measurable M ℂ (borel M) (borel ℂ) f) (k : T.Index) (p : ℍ[ℝ]) :
    @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x =>
      F.turn k x ((phaseIsometry (h1 x)).symm p) := by
  borelize M ℍ[ℝ]
  have h2 : StronglyMeasurable fun x => phase (f x)⁻¹ p :=
    ((phase.flip p).toContinuousLinearMap.continuous.measurable.comp
      (Measurable.inv (BorelSpace.measurable_eq (α := ℂ) ▸ hf))).stronglyMeasurable
  exact (F.stronglyMeasurable_turn k h2).measurable

/-- **The same spin-c structure** with the identifications of the fibres turned by a function of
length one. -/
def SpincBundle.rephase [CompleteSpace E] (S : SpincBundle T) (h1 : ∀ x, ‖f x‖ = 1)
    (hf : @Measurable M ℂ (borel M) (borel ℂ) f) : SpincBundle T where
  plus := S.plus.turnFibres (fun x => phaseIsometry (h1 x)) (measurable_turn_phase S.plus h1 hf)
  minus := S.minus.turnFibres (fun x => phaseIsometry (h1 x)) (measurable_turn_phase S.minus h1 hf)
  isParallel_plus :=
    { turn := fun {k x} hk p => by
        show S.plus.turn k x (phase (f x)⁻¹ (phase Complex.I p)) = _
        rw [phase_comm]
        exact S.isParallel_plus.turn hk _
      form := S.isParallel_plus.form }
  isParallelPairing_clifford :=
    { turn := fun {k x} hk v p => by
        show S.minus.turn k x (phase (f x)⁻¹ (clifford v p)) = _
        rw [← clifford_phase]
        exact S.isParallelPairing_clifford.turn hk _ _
      form := S.isParallelPairing_clifford.form }

variable [FiniteDimensional ℝ E]

/-- The structure with turned identifications is isomorphic to the given one. -/
theorem SpincBundle.isIso_rephase (S : SpincBundle T) (h1 : ∀ x, ‖f x‖ = 1)
    (hf : @Measurable M ℂ (borel M) (borel ℂ) f) : (S.rephase h1 hf).IsIso S (.refl M) f where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_frame i x _ := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x =>
    L (T.frame i x)) mfderiv_id
  norm_eq_one x _ := h1 x
  isSmoothAt_iff φ x _ := iff_of_eq (congrArg (S.plus.IsSmoothAt · x) (funext fun y =>
    (phaseIsometry (h1 y)).symm_apply_apply (φ y)))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M} {g : N → ℂ} {S' : SpincBundle T'} {S : SpincBundle T}

/-- **Isomorphisms are measurable**, and they extend by one off an open set. -/
theorem SpincBundle.IsIso.exists_measurable (h : S'.IsIso S j g) {W : Set M} (hW : IsOpen W)
    (hWj : W ⊆ j.target) : ∃ f : M → ℂ, @Measurable M ℂ (borel M) (borel ℂ) f ∧ (∀ y, ‖f y‖ = 1) ∧
      (∀ y ∈ W, f y = g (j.symm y)) ∧ ∀ y, y ∉ W → f y = 1 := by
  classical
  let U (x : N) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if hx : ‖g x‖ = 1 then (phaseIsometry hx).symm else .refl ℝ ℍ[ℝ]
  have hU {x : N} (hx : x ∈ j.source) : U x = (phaseIsometry (h.norm_eq_one x hx)).symm :=
    dif_pos (h.norm_eq_one x hx)
  obtain ⟨w, hw, hw1⟩ := MetricBundle.measurable_of_isCovered (MetricBundle.isCovered_of_forall
    (F' := S'.plus) (F := S.plus) (j := j) (U := U) fun φ x hx hφ =>
      ((h.isSmoothAt_iff φ x hx).2 hφ).congr_of_eventuallyEq (by
        filter_upwards [j.open_source.mem_nhds hx] with y hy
        rw [hU hy]
        rfl)) 1
  have h2 {y : M} (hy : y ∈ j.target) : (⟨(w y).re, -(w y).imI⟩ : ℂ) = g (j.symm y) := by
    have h3 := h.norm_eq_one _ (j.map_target hy)
    have h4 : w y = ((g (j.symm y))⁻¹ : ℂ) := by
      rw [hw1 y hy, hU (j.map_target hy)]
      exact one_mul _
    rw [h4, Complex.inv_def, Complex.normSq_eq_norm_sq, h3]
    exact Complex.ext (by simp) (by simp)
  refine ⟨fun y => if y ∈ W then ⟨(w y).re, -(w y).imI⟩ else 1, ?_, fun y => ?_, fun y hy =>
    (if_pos hy).trans (h2 (hWj hy)), fun y hy => if_neg hy⟩
  · borelize M ℍ[ℝ] ℂ
    have h3 : Continuous fun q : ℍ[ℝ] => (⟨q.re, -q.imI⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (Quaternion.continuous_re.prodMk Quaternion.continuous_imI.neg)
    exact (h3.measurable.comp hw).ite hW.measurableSet measurable_const
  · show ‖if y ∈ W then (⟨(w y).re, -(w y).imI⟩ : ℂ) else 1‖ = 1
    split_ifs with hy
    · rw [h2 (hWj hy), h.norm_eq_one _ (j.map_target (hWj hy))]
    · exact norm_one

end MonopoleKnot

end FurtherProofs
