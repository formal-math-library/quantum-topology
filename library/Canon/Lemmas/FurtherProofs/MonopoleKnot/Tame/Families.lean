/-
Derivatives of all orders of a smooth map of pairs depend smoothly on parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families

/-!
# Smooth maps of pairs on families with several parameters

A map of pairs which takes smooth families to smooth families does so for parameters in every
space of finite dimension, and its derivatives of all orders along smooth families of directions are
smooth families.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothFamily_lineDeriv`: derivatives in the parameter.
* `FurtherProofs.MonopoleKnot.IsSmoothMap.isSmoothFamily_apply`: families with several parameters.
* `FurtherProofs.MonopoleKnot.isSmoothFamily_fieldDerivative`: derivatives of all orders.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

universe u

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] {P' : Type*} [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {z w : P → MonopoleFloer.Field Y}

/-- A smooth change of the parameters of a smooth family. -/
theorem isSmoothFamily_comp (hz : IsSmoothFamily z) {f : P' → P} (hf : ContDiff ℝ ∞ f) :
    IsSmoothFamily fun p => z (f p) :=
  have h : ContMDiff (𝓘(ℝ, P').prod (𝓡 3)) (𝓘(ℝ, P).prod (𝓡 3)) ∞
      fun p : P' × Y => (f p.1, p.2) :=
    (hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  ⟨hz.1.comp h, hz.2.comp h⟩

/-- Sums of smooth families are smooth. -/
theorem isSmoothFamily_add (hz : IsSmoothFamily z) (hw : IsSmoothFamily w) :
    IsSmoothFamily fun p => z p + w p :=
  ⟨hz.1.add hw.1, hz.2.add hw.2⟩

/-- Products of smooth families with smooth functions of the parameter are smooth. -/
theorem isSmoothFamily_smul (hz : IsSmoothFamily z) {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsSmoothFamily fun p => f p • z p :=
  have h : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : P × Y => f p.1 :=
    hf.contMDiff.comp contMDiff_fst
  ⟨h.smul hz.1, h.smul hz.2⟩

/-- Finite sums of smooth families are smooth. -/
theorem isSmoothFamily_sum {ι : Type*} (s : Finset ι) {z : ι → P → MonopoleFloer.Field Y}
    (hz : ∀ i, IsSmoothFamily (z i)) : IsSmoothFamily fun p => ∑ i ∈ s, z i p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨contMDiff_const, contMDiff_const⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact isSmoothFamily_add (hz i) ih

variable [IsManifold (𝓡 3) ∞ Y]

/-- The derivatives in the parameter of a smooth family form a smooth family. -/
theorem isSmoothFamily_lineDeriv (hz : IsSmoothFamily z) (v : P) : IsSmoothFamily fun p =>
    ((fun y => fderiv ℝ (fun r => (z r).1 y) p v, fun y => fderiv ℝ (fun r => (z r).2 y) p v) :
      MonopoleFloer.Field Y) := by
  have h1 := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
    (hz.1.contMDiffOn (s := univ ×ˢ univ))
  have h2 := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
    (hz.2.contMDiffOn (s := univ ×ˢ univ))
  rw [univ_prod_univ, contMDiffOn_univ] at h1 h2
  exact ⟨h1.clm_apply contMDiff_const, h2.clm_apply contMDiff_const⟩

/-- The derivatives in one more parameter of a smooth family form a smooth family. -/
theorem isSmoothFamily_deriv {z : P → ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily fun p : P × ℝ => z p.1 p.2) : IsSmoothFamily fun p : P × ℝ =>
      ((fun y => deriv (fun s => (z p.1 s).1 y) p.2, fun y => deriv (fun s => (z p.1 s).2 y) p.2) :
        MonopoleFloer.Field Y) := by
  have h := isSmoothFamily_lineDeriv hz (0, 1)
  have hl : ∀ p : P × ℝ, HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : P), (1 : ℝ)) p.2 := fun p =>
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hc := fun y => contDiff_of_isSmoothFamily hz y
  refine ⟨h.1.congr fun p => ?_, h.2.congr fun p => ?_⟩
  · exact (((hc p.2).1.differentiable (by simp) p.1).hasFDerivAt.comp_hasDerivAt p.1.2
      (hl p.1)).deriv
  · exact (((hc p.2).2.differentiable (by simp) p.1).hasFDerivAt.comp_hasDerivAt p.1.2
      (hl p.1)).deriv

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A smooth map takes smooth families with several parameters to smooth families. -/
theorem IsSmoothMap.isSmoothFamily_apply [FiniteDimensional ℝ P] (hq : IsSmoothMap q)
    (hz : IsSmoothFamily z) : IsSmoothFamily fun p => q (z p) := by
  have L := (Module.finBasis ℝ P).equivFunL
  have h := isSmoothFamily_comp (hq _ _ (isSmoothFamily_comp hz L.symm.contDiff)) L.contDiff
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

/-- **Derivatives of all orders** of a smooth map along smooth families form smooth families. -/
theorem isSmoothFamily_fieldDerivative [FiniteDimensional ℝ P] (hq : IsSmoothMap q) {m : ℕ}
    {h : Fin m → P → MonopoleFloer.Field Y} (hh : ∀ i, IsSmoothFamily (h i))
    (hz : IsSmoothFamily z) : IsSmoothFamily fun p => fieldDerivative q (fun i => h i p) (z p) := by
  induction m generalizing P with
  | zero => exact hq.isSmoothFamily_apply hz
  | succ m ih =>
    have h1 := isSmoothFamily_deriv (z := fun p s =>
      fieldDerivative q (fun i : Fin m => h i.succ p) (z p + s • h 0 p))
      (ih (P := P × ℝ) (fun i => isSmoothFamily_comp (hh i.succ) contDiff_fst)
        (isSmoothFamily_add (isSmoothFamily_comp hz contDiff_fst)
          (isSmoothFamily_smul (isSmoothFamily_comp (hh 0) contDiff_fst) contDiff_snd)))
    exact isSmoothFamily_comp h1 (contDiff_id.prodMk contDiff_const)

end FurtherProofs.MonopoleKnot
