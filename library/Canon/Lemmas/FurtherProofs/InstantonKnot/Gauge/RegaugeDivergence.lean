/-
The divergence does not depend on the chosen frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion

/-!
# The divergence in other frames

A change of the frames of a manifold and of the identifications of the fibres keeps the gauges, so
it keeps the divergence of a one-form.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.divergence_regauge`: the divergence in other frames.
-/

open scoped Manifold ContDiff MeasureTheory Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {S : M → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel M] fun x => S x i j)

include hS in
/-- The gauges do not depend on the frames. -/
private theorem sum_turn_regauge {W : Type*} [AddCommGroup W] [Module ℝ W] (k : T.Index)
    (i : Fin n) (x : M) (v : Fin n → W) : ∑ j, (T.turn k x * (S x)ᵀ) i j • ∑ l, S x j l • v l =
      ∑ j, T.turn k x i j • v j := by
  rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (hS x), mul_one]

theorem MetricFrame.gauge_regauge (k : T.Index) : (T.regauge S hS hm).gauge k = T.gauge k :=
  funext fun i => funext fun x => sum_turn_regauge hS k i x fun j => T.frame j x

/-- The structure functions of frames which agree. -/
private theorem coeff_congr {e e' : Fin n → (x : M) → TangentSpace I x} {s : Set M} (h : e = e')
    (he : IsLocalFrameOn I E ∞ e s) (he' : IsLocalFrameOn I E ∞ e' s) (i j m : Fin n) (x : M) :
    he.coeff m x (VectorField.mlieBracket I (e i) (e j) x) =
      he'.coeff m x (VectorField.mlieBracket I (e' i) (e' j) x) := by
  subst h
  rfl

theorem MetricFrame.bracket_regauge (k : T.Index) (i j m : Fin n) (x : M) :
    (T.regauge S hS hm).bracket k i j m x = T.bracket k i j m x :=
  coeff_congr (T.gauge_regauge hS hm k) _ _ i j m x

namespace MetricBundle

variable (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
  (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p))
  [CompleteSpace E] [FiniteDimensional ℝ V]

/-- One-forms in the gauges. -/
theorem forms_read_regauge (k : T.Index) (a : M → PiLp 2 fun _ : Fin n => V) (x : M) (i : Fin n) :
    (F.regauge hS hm U hU).forms.read k
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • a x j)) x i = F.forms.read k a x i := by
  have h1 : (F.regauge hS hm U hU).forms.read k
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • a x j)) x i =
        ∑ l, (T.turn k x * (S x)ᵀ) i l •
          F.turn k x ((U x).symm (U x (∑ j, S x l j • a x j))) := rfl
  rw [h1]
  simp only [LinearIsometryEquiv.symm_apply_apply, map_sum, map_smul]
  exact sum_turn_regauge hS k i x fun j => F.turn k x (a x j)

/-- Differentiable one-forms are the same. -/
theorem isDiffAt_forms_regauge {a : M → PiLp 2 fun _ : Fin n => V} {x : M} :
    (F.regauge hS hm U hU).forms.IsDiffAt
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • a x j)) x ↔ F.forms.IsDiffAt a x := by
  have h : (F.regauge hS hm U hU).forms.read (T.index x)
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • a x j)) = F.forms.read (T.index x) a :=
    funext fun y => PiLp.ext fun i => F.forms_read_regauge hS hm U hU (T.index x) a y i
  exact iff_of_eq (congrArg (MDifferentiableAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) · x) h)

/-- **The divergence** does not depend on the frames. -/
theorem divergence_regauge {a : M → PiLp 2 fun _ : Fin n => V} {x : M}
    (ha : F.forms.IsDiffAt a x) : (F.regauge hS hm U hU).divergence
      (fun x => WithLp.toLp 2 fun i => U x (∑ j, S x i j • a x j)) x = U x (F.divergence a x) := by
  have hk := T.mem_source_index x
  set k := T.index x
  set a' : M → PiLp 2 fun _ : Fin n => V := fun x => WithLp.toLp 2 fun i =>
    U x (∑ j, S x i j • a x j)
  set F₁ := F.regauge hS hm U hU
  have h0 : F₁.forms.read k a' = F.forms.read k a :=
    funext fun y => PiLp.ext fun i => F.forms_read_regauge hS hm U hU k a y i
  have ha' : F₁.forms.IsDiffAt a' x := (F.isDiffAt_forms_regauge hS hm U hU).2 ha
  have h1 := turn_divergence (T := T.regauge S hS hm) hk ha'
  have h2 := turn_divergence hk ha
  refine (F₁.turn k x).injective (h1.trans (Eq.trans ?_ (h2.symm.trans ?_)))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h0, T.gauge_regauge hS hm]
    simp only [T.bracket_regauge hS hm]
    refine congrArg _ ?_
    have h3 (p : Fin n) : F₁.form k p x (F.forms.read k a x i) =
        ∑ j, S x p j • F.form k j x (F.forms.read k a x i) := by
      have h4 : F₁.form k p x = ∑ j, S x p j • F.form k j x := rfl
      simp only [h4, LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [h3]
    exact sum_turn_regauge hS k i x fun j => F.form k j x (F.forms.read k a x i)
  · exact congrArg (F.turn k x) ((U x).symm_apply_apply _).symm

end MetricBundle

end FurtherProofs.InstantonKnot
