/-
Two-forms given by their components in a frame, and their exterior derivative.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.FrameForm

/-!
# Two-forms given by their components in a frame

For a smooth frame `e` and antisymmetric functions `F i j` there is one two-form with the value
`F i j` on `e i`, `e j`.  It is half of the sum of the products of the forms of the dual frame with
the one-forms of the components `F i`.

## Main definitions

* `FurtherProofs.PropertyP.ofComponents he F`: the two-form of the components `F`.

## Main results

* `FurtherProofs.PropertyP.isSmoothForm_ofComponents`: it is smooth if the components are.
* `FurtherProofs.PropertyP.extDeriv_ofComponents_apply`: its exterior derivative on three fields
  of the frame.
-/

open Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}

/-- The two-form with the value `F i j` on the fields `e i` and `e j` of a frame, for antisymmetric
components `F`. -/
def ofComponents (he : IsLocalFrameOn I E ∞ e univ) (F : ι → ι → M → ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i, (2⁻¹ : ℝ) • wedgeOne I (ContinuousLinearMap.mul ℝ ℝ)
    (ofFrame he fun k _ => if k = i then 1 else 0) (ofFrame he (F i))

variable (he : IsLocalFrameOn I E ∞ e univ) {F : ι → ι → M → ℝ}

/-- The components of `FurtherProofs.PropertyP.ofComponents he F`. -/
theorem ofComponents_apply (hF : ∀ i j x, F j i x = -F i j x) (i j : ι) (x : M) :
    ofComponents he F x ![e i x, e j x] = F i j x := by
  have h : ofComponents he F x ![e i x, e j x] = ∑ k, (2⁻¹ : ℝ) •
      (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (ofFrame he fun l _ => if l = k then 1 else 0)
        (ofFrame he (F k)) x ![e i x, e j x]) := by
    rw [ofComponents, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    rfl
  rw [h, ← Finset.smul_sum]
  simp only [wedgeOne_apply_one, ofFrame_apply_frame, ContinuousLinearMap.mul_apply', ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    hF i j, smul_eq_mul]
  ring

variable [BoundarylessManifold I M] (hs : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (F i j))

include hs in
/-- The form of smooth components is smooth. -/
theorem isSmoothForm_ofComponents : IsSmoothForm I (ofComponents he F) :=
  CechDeRham.isSmoothForm_sum _ fun i _ => ((isSmoothForm_ofFrame he fun _ =>
    contMDiff_const).wedgeOne _ (isSmoothForm_ofFrame he (hs i))).const_smul _

include hs in
/-- **The exterior derivative of a two-form in a frame.** -/
theorem extDeriv_ofComponents_apply (hF : ∀ i j x, F j i x = -F i j x) (i j k : ι) (x : M) :
    Manifold.extDeriv I (ofComponents he F) x ![e i x, e j x, e k x] =
      frameDeriv e i (F j k) x + frameDeriv e j (F k i) x + frameDeriv e k (F i j) x -
        ∑ l, (structureFunction he i j l x * F l k x + structureFunction he j k l x * F l i x +
          structureFunction he k i l x * F l j x) := by
  have h1 : ∀ m, IsSmoothForm I (ofFrame he fun l (_ : M) => if l = m then (1 : ℝ) else 0) :=
    fun m => isSmoothForm_ofFrame he fun _ => contMDiff_const
  have h2 := fun m => isSmoothForm_ofFrame he (hs m)
  have h : Manifold.extDeriv I (ofComponents he F) x ![e i x, e j x, e k x] = ∑ m, (2⁻¹ : ℝ) •
      (Manifold.extDeriv I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ)
        (ofFrame he fun l _ => if l = m then 1 else 0) (ofFrame he (F m))) x
          ![e i x, e j x, e k x]) := by
    rw [ofComponents, CechDeRham.extDeriv_sum _ fun m _ => ((h1 m).wedgeOne _ (h2 m)).const_smul _,
      Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    simp only [Manifold.extDeriv_smul]
    rfl
  have hθ : ∀ m p q, Manifold.extDeriv I (ofFrame he fun l (_ : M) => if l = m then (1 : ℝ) else 0)
      x ![e p x, e q x] = -structureFunction he p q m x := fun m p q => by
    have hc : ∀ l r, frameDeriv e r (fun _ : M => if l = m then (1 : ℝ) else 0) x = 0 :=
      fun l r => by
        rw [frameDeriv, mfderiv_const]
        rfl
    rw [extDeriv_ofFrame_apply he fun _ => contMDiff_const, hc, hc]
    simp
  have hc : ∀ p q r, structureFunction he q p r x = -structureFunction he p q r x := fun p q r => by
    unfold structureFunction
    rw [VectorField.mlieBracket_swap_apply, map_neg]
  have hd : ∀ p q r, frameDeriv e p (F r q) x = -frameDeriv e p (F q r) x := fun p q r => by
    rw [show F r q = -F q r from funext fun y => hF q r y]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e p x))
      (mfderiv_neg (I := I) (f := F q r) (x := x))
  rw [h, ← Finset.smul_sum]
  simp only [extDeriv_wedgeOne_apply_one _ (h1 _) (h2 _), ofFrame_apply_frame, hθ,
    extDeriv_ofFrame_apply he (hs _), ContinuousLinearMap.mul_apply', ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    smul_eq_mul, hd j k i, hd k i j, hd i j k, hF _ i, hF _ j, hF _ k, hc k i, neg_mul, mul_neg,
    neg_neg, Finset.sum_neg_distrib]
  ring

end FurtherProofs.PropertyP
