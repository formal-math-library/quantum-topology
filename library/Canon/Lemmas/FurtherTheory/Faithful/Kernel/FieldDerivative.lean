/-
Derivatives of functions along vector fields.
-/
import Canon.Lemmas.Manifold.DerivativeSection
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Lemmas.Manifold.LeviCivitaSmooth

/-!
# Derivatives along vector fields

The derivative of a function with values in a normed space along a vector field
(`FurtherTheory.Faithful.fieldDeriv`) is smooth if both are, also in families of functions; it obeys
the rule of Leibniz and commutes with continuous linear maps.
-/

open Bundle Manifold Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem contMDiff_mfderiv_apply [IsManifold I ∞ X] {f : X → G} {W : Π x : X, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, G) ∞ f)
    (hW : ContMDiff I I.tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle I X)) :
    ContMDiff I 𝓘(ℝ, G) ∞ fun x => (mfderiv I 𝓘(ℝ, G) f x (W x) : G) := fun x =>
  contMDiffAt_mfderiv_section isOpen_univ (Set.mem_univ x) hf.contMDiffOn (hW x)

/-- The derivatives along a smooth vector field of a smooth family of functions are one. -/
theorem contMDiff_mfderiv_family [IsManifold I ∞ X] {f : P × X → G} {W : Π x : X, TangentSpace I x}
    (hf : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, G) ∞ f)
    (hW : ContMDiff I I.tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle I X)) :
    ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, G) ∞
      fun q : P × X => (mfderiv I 𝓘(ℝ, G) (fun x => f (q.1, x)) q.2 (W q.2) : G) := by
  have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  let V : Π q : P × X, TangentSpace (𝓘(ℝ, P).prod I) q := fun q => ((0 : P), W q.2)
  have hV : ContMDiff (𝓘(ℝ, P).prod I) (𝓘(ℝ, P).prod I).tangent ∞
      fun q => (⟨q, V q⟩ : TangentBundle (𝓘(ℝ, P).prod I) (P × X)) := by
    have h0 : ContMDiff (𝓘(ℝ, P).prod I) (𝓘(ℝ, P).tangent.prod I.tangent) ∞
        fun q : P × X => ((⟨q.1, (0 : P)⟩ : TangentBundle 𝓘(ℝ, P) P),
          (⟨q.2, W q.2⟩ : TangentBundle I X)) :=
      ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, P) : P → Type _)).comp contMDiff_fst).prodMk
        (hW.comp contMDiff_snd)
    exact contMDiff_equivTangentBundleProd_symm.comp h0
  refine (contMDiff_mfderiv_apply hf hV).congr fun q => ?_
  have h2 : MDifferentiableAt I (𝓘(ℝ, P).prod I) (fun x : X => (q.1, x)) q.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mfderiv_comp q.2 (hf.mdifferentiableAt (by simp) (x := (q.1, q.2))) h2
  rw [mfderiv_prod_right] at h
  exact congrArg (fun L : TangentSpace I q.2 →L[ℝ] G => L (W q.2)) h

end Family

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

section Derivative

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of a function along a vector field. -/
def fieldDeriv (W : Π x : X, TangentSpace (𝓡 n) x) (f : X → G) (x : X) : G :=
  mfderiv (𝓡 n) 𝓘(ℝ, G) f x (W x)

/-- The derivative of a smooth function along a smooth field is smooth. -/
theorem contMDiff_fieldDeriv {f : X → G} {W : Π x : X, TangentSpace (𝓡 n) x}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ f)
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) X)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ (fieldDeriv W f) :=
  contMDiff_mfderiv_apply hf hW

/-- The derivative along a smooth field of a smooth family of functions is a smooth family. -/
theorem contMDiff_fieldDeriv_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × X → G} {W : Π x : X, TangentSpace (𝓡 n) x}
    (hf : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, G) ∞ f)
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) X)) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, G) ∞
      fun q : P × X => fieldDeriv W (fun x => f (q.1, x)) q.2 :=
  contMDiff_mfderiv_family hf hW

end Derivative

omit [IsManifold (𝓡 n) ∞ X] in
/-- The rule of Leibniz. -/
theorem fieldDeriv_mul {G : Type*} [NormedCommRing G] [NormedAlgebra ℝ G]
    (W : Π x : X, TangentSpace (𝓡 n) x) {f h : X → G} {x : X}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) f x) (hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) h x) :
    fieldDeriv W (fun y => f y * h y) x = f x * fieldDeriv W h x + fieldDeriv W f x * h x := by
  have h1 := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] G => L (W x))
    (hf.hasMFDerivAt.mul hh.hasMFDerivAt).mfderiv
  refine h1.trans ?_
  show f x * fieldDeriv W h x + h x * fieldDeriv W f x = _
  rw [mul_comm (h x)]

omit [IsManifold (𝓡 n) ∞ X] in
/-- The derivative along a field commutes with continuous linear maps. -/
theorem fieldDeriv_clm_comp {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (L : G →L[ℝ] G')
    (W : Π x : X, TangentSpace (𝓡 n) x) {f : X → G} {x : X}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) f x) :
    fieldDeriv W (fun y => L (f y)) x = L (fieldDeriv W f x) :=
  congrArg (fun A : TangentSpace (𝓡 n) x →L[ℝ] G' => A (W x))
    (L.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv

/-- Products of smooth complex functions are smooth. -/
theorem contMDiff_complex_mul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {f h : Y → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℂ) ∞ h) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => f y * h y :=
  contDiff_mul.contMDiff.comp (hf.prodMk_space hh)

end FurtherTheory.Faithful

end
