import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Extension of homomorphisms from real to complex smooth functions

A homomorphism from the smooth real functions on a manifold to an algebra over `ℂ` extends to the
smooth complex functions.

## Main definitions

* `FurtherTheory.complexify`: the extension.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type*} {D : Subalgebra ℂ (Y → ℂ)} {e : X → Y}
  (he : ∀ f ∈ D, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => f (e x))

/-- A real linear map applied to the values of a complex function, on a manifold where the complex
functions in question are smooth. -/
def realPart (L : ℂ →L[ℝ] ℝ) (f : D) : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => L (f.1 (e x)), L.contMDiff.comp (he f.1 f.2)⟩

variable {B : Type*} [Ring B] [Algebra ℂ B] [Algebra ℝ B] [IsScalarTower ℝ ℂ B]
  (φ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] B)

/-- The complex linear extension of a homomorphism from the real functions. -/
def complexify : D →ₐ[ℂ] B where
  toFun f := φ (realPart he Complex.reCLM f) + Complex.I • φ (realPart he Complex.imCLM f)
  map_one' := by
    rw [show realPart he Complex.reCLM 1 = 1 from ContMDiffMap.ext fun _ => Complex.one_re,
      show realPart he Complex.imCLM 1 = 0 from ContMDiffMap.ext fun _ => Complex.one_im, map_one,
      map_zero, smul_zero, add_zero]
  map_mul' f g := by
    rw [show realPart he Complex.reCLM (f * g) =
        realPart he Complex.reCLM f * realPart he Complex.reCLM g -
          realPart he Complex.imCLM f * realPart he Complex.imCLM g from
      ContMDiffMap.ext fun _ => Complex.mul_re _ _,
      show realPart he Complex.imCLM (f * g) =
        realPart he Complex.reCLM f * realPart he Complex.imCLM g +
          realPart he Complex.imCLM f * realPart he Complex.reCLM g from
      ContMDiffMap.ext fun _ => Complex.mul_im _ _]
    simp only [map_sub, map_add, map_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    abel
  map_zero' := by
    rw [show realPart he Complex.reCLM 0 = 0 from ContMDiffMap.ext fun _ => Complex.zero_re,
      show realPart he Complex.imCLM 0 = 0 from ContMDiffMap.ext fun _ => Complex.zero_im, map_zero,
      smul_zero, add_zero]
  map_add' f g := by
    rw [show realPart he Complex.reCLM (f + g) = realPart he Complex.reCLM f +
        realPart he Complex.reCLM g from ContMDiffMap.ext fun _ => Complex.add_re _ _,
      show realPart he Complex.imCLM (f + g) = realPart he Complex.imCLM f +
        realPart he Complex.imCLM g from ContMDiffMap.ext fun _ => Complex.add_im _ _,
      map_add, map_add, smul_add]
    abel
  commutes' z := by
    change φ (algebraMap ℝ _ z.re) + Complex.I • φ (algebraMap ℝ _ z.im) = _
    rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ ℂ B,
      IsScalarTower.algebraMap_apply ℝ ℂ B, Algebra.smul_def, ← map_mul, ← map_add, mul_comm]
    exact congrArg _ (Complex.re_add_im z)

theorem complexify_apply {f : D} {g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯} (h : ∀ x, f.1 (e x) = (g x : ℝ)) :
    complexify he φ f = φ g := by
  change φ (realPart he Complex.reCLM f) + Complex.I • φ (realPart he Complex.imCLM f) = φ g
  rw [show realPart he Complex.reCLM f = g from ContMDiffMap.ext fun x => by
      exact (congrArg Complex.re (h x)).trans (Complex.ofReal_re _),
    show realPart he Complex.imCLM f = 0 from ContMDiffMap.ext fun x => by
      exact (congrArg Complex.im (h x)).trans (Complex.ofReal_im _), map_zero, smul_zero, add_zero]

end FurtherTheory

end
