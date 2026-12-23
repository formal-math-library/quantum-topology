/-
A path from the constant equation on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Segment
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.WeightedEquation

/-!
# Paths from the constant equation

On the cylinder over a datum of monopole Floer theory a path of equations leads from the constant
equation to one whose perturbation has a weight, with a self-dual form.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_start`: the path.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {D : SliceDatum}
  {W : S.Cobordism (fun _ : Unit => D) fun _ : Unit => D}
  {j : Unit → OpenPartialHomeomorph (ℝ × D.Slice) M} (h : W.IsCylinder j)
  {c : D.Slice → Fin 3 → ℝ} (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0)) {β : ℝ → ℝ}
  (hβ : ContDiff ℝ ∞ β) {R : ℝ} (hβR : ∀ t, R < |t| → β t = 1) {η : M → PairSpace} (hη : S.IsForm η)
include hβ hβR hη

/-- A family of equations whose weight and whose form depend on the parameter. -/
private theorem exists_isOn {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃ P : S.Family (Unit × ℝ), h.IsOn P ∧ ∀ s, P.equation ((), s) =
      (h.equation hc fun t => 1 - f s + f s * β t).add fun _ => g s • η := by
  let Q : S.NeckTerm :=
    { toNeck := (h.neck ()).perturb hc
      weight := fun t => 1 - β t
      contDiff_weight := contDiff_const.sub hβ
      tsupport_weight_subset := subset_univ _
      isClosed_image := h.isClosed_image () ((isClosed_tsupport _).prod isClosed_univ) }
  let r (i : Bool) : S.NeckTerm :=
    if i then h.term () (hβ.sub contDiff_const) (w := fun t => β t - 1) else Q
  have hr (i) : HasCompactSupport (r i).weight := by
    refine .intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
    have h1 := hβR t (not_le.1 fun h1 => ht (abs_le.1 h1))
    cases i
    exacts [sub_eq_zero.2 h1.symm, sub_eq_zero.2 h1]
  have h0 : S.IsForm 0 := ⟨MetricBundle.isSmooth_zero, .zero, fun _ => ⟨rfl, rfl⟩⟩
  have h1 := h.isOn_family (Λ := Unit × ℝ) (w := fun _ => 1) contDiff_const (R := 0) fun _ _ => rfl
  have h2 := h1.addTerms hr (fun i => ⟨(), by
    cases i
    exacts [⟨_, hc, rfl⟩, Neck.isPerturbation_refl _]⟩) (fun _ => h0) (b := fun _ s => f s.2)
      fun _ => hf.comp contDiff_snd
  refine ⟨_, h2.addForm (b := fun s => g s.2) (hg.comp contDiff_snd) hη, fun s =>
    (Equation.mk.injEq ..).mpr ⟨rfl, funext₂ fun v x => ?_⟩⟩
  rw [Family.addForm_term, Family.addTerms_term, family_term_eq_sum]
  refine congrArg (· + g s • η x) ?_
  rw [Fintype.sum_bool, Fintype.sum_unique]
  have h3 (β : ℝ → ℝ) := (h.neck ()).term_eq_smul β v x
  have h4 (β : ℝ → ℝ) := ((h.neck ()).perturb hc).term_eq_smul β v x
  change (h.neck ()).term (fun _ => 1) v x + (f s • (0 + (h.neck ()).term (fun t => β t - 1) v x) +
      f s • (0 + ((h.neck ()).perturb hc).term (fun t => 1 - β t) v x)) =
    (h.neck ()).term (fun t => 1 - f s + f s * β t) v x +
      ((h.neck ()).perturb hc).term (fun t => 1 - (1 - f s + f s * β t)) v x
  rw [h3, h3 fun t => β t - 1, h3 fun t => 1 - f s + f s * β t, h4, h4 fun t => 1 - (_ + _)]
  change _ + (_ + f s • (0 + (1 - β ((h.neck ()).map.symm x).1) • _)) =
    _ + (1 - (1 - f s + f s * β ((h.neck ()).map.symm x).1)) • _
  module

/-- **A path from the constant equation.**  First the weight changes, then the form is switched
on. -/
theorem exists_start : ∃ P : S.Family (Unit × ℝ), h.IsOn P ∧
    (∀ s < -1 / 2, P.equation ((), s) = h.equation hc fun _ => 1) ∧
    (∀ s > 1 / 2, P.equation ((), s) = (h.equation hc β).add fun _ => η) ∧
    ∀ s, (∃ l ∈ Icc (0 : ℝ) 1, P.equation ((), s) = h.equation hc fun t => 1 - l + l * β t) ∨
      ∃ l ∈ Icc (0 : ℝ) 1, P.equation ((), s) = (h.equation hc β).add fun _ => l • η := by
  obtain ⟨P, hP, h1⟩ := h.exists_isOn hc hβ hβR hη (f := fun s => smoothTransition (2 * s + 1))
    (g := fun s => smoothTransition (2 * s)) (smoothTransition.contDiff.comp (by fun_prop))
    (smoothTransition.contDiff.comp (by fun_prop))
  have h2 {s : ℝ} (hs : s ≤ 0) : P.equation ((), s) = h.equation hc fun t =>
      1 - smoothTransition (2 * s + 1) + smoothTransition (2 * s + 1) * β t := by
    rw [h1, smoothTransition.zero_of_nonpos (x := 2 * s) (by linarith), zero_smul]
    exact (Equation.mk.injEq ..).mpr ⟨rfl, funext fun v => add_zero _⟩
  have h3 {s : ℝ} (hs : 0 ≤ s) :
      P.equation ((), s) = (h.equation hc β).add fun _ => smoothTransition (2 * s) • η := by
    rw [h1, smoothTransition.one_of_one_le (by linarith)]
    simp
  refine ⟨P, hP, fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩
  · rw [h2 (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [h3 (by linarith), smoothTransition.one_of_one_le (by linarith), one_smul]
  · exact (le_total s 0).imp
      (fun hs => ⟨_, ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, h2 hs⟩)
      fun hs => ⟨_, ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, h3 hs⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
