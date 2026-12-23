/-
Continuity and derivatives of products of endomorphisms.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Calculus of families of endomorphisms

Continuous endomorphisms of a normed space form a normed space and a normed algebra.  The statements
here differentiate products of families in the normed space, so they apply without comparing the two
structures, and give the continuity of sums and products as instances that do not go through the
algebra.
-/

open scoped ContDiff

namespace FurtherProofs.Endo

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {x : E}
  {n : WithTop ℕ∞} {f g : E → F →L[𝕜] F}

/-- The real line, over the seminormed group of its normed group. -/
@[reducible] noncomputable def lineNormedSpace :
    @NormedSpace ℝ ℝ (@NontriviallyNormedField.toNormedField ℝ _)
      (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ _) :=
  inferInstance

/-- Euclidean space, over the seminormed group of its normed group. -/
@[reducible] noncomputable def euclideanNormedSpace (ι : Type*) [Fintype ι] :
    @NormedSpace ℝ (EuclideanSpace ℝ ι) (@NontriviallyNormedField.toNormedField ℝ _)
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ _) :=
  inferInstance

/-- Pairs, over the seminormed group of their normed group. -/
@[reducible] noncomputable def prodNormedSpace :
    @NormedSpace 𝕜 (E × F) (@NontriviallyNormedField.toNormedField 𝕜 _)
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ _) := inferInstance

/-- Families, over the seminormed group of their normed group. -/
@[reducible] noncomputable def piNormedSpace {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] :
    @NormedSpace 𝕜 (∀ i, V i) (@NontriviallyNormedField.toNormedField 𝕜 _)
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ _) := inferInstance

/-- The normed space of continuous linear maps, over the seminormed group of its normed group. -/
@[reducible] noncomputable def mapNormedSpace : @NormedSpace 𝕜 (E →L[𝕜] F) _
    (@NormedAddCommGroup.toSeminormedAddCommGroup _ ContinuousLinearMap.toNormedAddCommGroup) :=
  ContinuousLinearMap.toNormedSpace

/-- Sums of continuous linear maps are continuous. -/
theorem mapContinuousAdd : ContinuousAdd (E →L[𝕜] F) := IsTopologicalAddGroup.toContinuousAdd

/-- Products of continuous endomorphisms are continuous. -/
theorem endoContinuousMul : ContinuousMul (F →L[𝕜] F) := inferInstance

/-- The product of two smooth families on a set. -/
theorem ContDiffOn.endoMul (hf : ContDiffOn 𝕜 n f s) (hg : ContDiffOn 𝕜 n g s) :
    ContDiffOn 𝕜 n (fun x => f x * g x) s := hf.clm_comp hg

/-- The product of two smooth families at a point within a set. -/
theorem ContDiffWithinAt.endoMul (hf : ContDiffWithinAt 𝕜 n f s x)
    (hg : ContDiffWithinAt 𝕜 n g s x) : ContDiffWithinAt 𝕜 n (fun x => f x * g x) s x :=
  hf.clm_comp hg

/-- The product of two smooth families at a point. -/
theorem ContDiffAt.endoMul (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun x => f x * g x) x := hf.clm_comp hg

/-- The product of two smooth families. -/
theorem ContDiff.endoMul (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g) :
    ContDiff 𝕜 n fun x => f x * g x := hf.clm_comp hg

/-- Inversion is smooth at a unit. -/
theorem contDiffAt_endoInverse [CompleteSpace F] (u : (F →L[𝕜] F)ˣ) :
    ContDiffAt 𝕜 n Ring.inverse (u : F →L[𝕜] F) := contDiffAt_ringInverse 𝕜 u

section Deriv

variable {c d : 𝕜 → F →L[𝕜] F} {c' d' : F →L[𝕜] F} {t : Set 𝕜} {y : 𝕜}

/-- The derivative of a product of curves within a set. -/
theorem HasDerivWithinAt.endoMul (hc : HasDerivWithinAt c c' t y)
    (hd : HasDerivWithinAt d d' t y) :
    HasDerivWithinAt (c * d) (c' * d y + c y * d') t y := hc.clm_comp hd

/-- The derivative of a product of curves. -/
theorem HasDerivAt.endoMul (hc : HasDerivAt c c' y) (hd : HasDerivAt d d' y) :
    HasDerivAt (c * d) (c' * d y + c y * d') y := hc.clm_comp hd

end Deriv

end FurtherProofs.Endo
