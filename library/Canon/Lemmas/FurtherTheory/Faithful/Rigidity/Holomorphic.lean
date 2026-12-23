/-
Complex functions that are holomorphic for an almost complex structure.
-/
import Canon.QuantumRep.SUn.Representation
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Holomorphic functions for an almost complex structure

Let `M` be a real manifold with an endomorphism `J m` of each tangent space.  A complex function
is holomorphic at `m` when it is smooth there and its differential is complex linear over `J m`.
Such functions are closed under the operations of an algebra and under composition with analytic
functions of several complex variables.

## Main definitions

* `FurtherTheory.Faithful.dComplex`: the differential of a complex function on tangent vectors
  read in the model space;
* `FurtherTheory.Faithful.IsHolomorphicFunctionAt`: holomorphic functions;
* `FurtherTheory.Faithful.IsHolomorphicModuliFunctionAt`: those on the irreducible locus of a
  quantised moduli space, for the complex structure of a point of Teichmüller space.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential at `m` of a complex function on `M`, on tangent vectors read in the model
space. -/
def dComplex (f : M → ℂ) (m : M) : E →L[ℝ] ℂ :=
  mfderiv I 𝓘(ℝ, ℂ) f m

/-- The complex function `f` is holomorphic at `m` for the endomorphisms `J` of the tangent
spaces: it is smooth there, with complex linear differential. -/
def IsHolomorphicFunctionAt (J : M → E → E) (f : M → ℂ) (m : M) : Prop :=
  ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f m ∧ ∀ v, dComplex I f m (J m v) = Complex.I * dComplex I f m v

/-- The vector field `X` is holomorphic: it differentiates holomorphic functions into holomorphic
functions. -/
def IsHolomorphicField (J : M → E → E) (X : M → E) : Prop :=
  ∀ (f : M → ℂ) (m : M), (∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) →
    ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J (fun y => dComplex I f y (X y)) x

/-- The differential at `m` of a map of `M` to itself, on tangent vectors read in the model
space. -/
def dSelf (T : M → M) (m : M) : E →L[ℝ] E :=
  mfderiv I I T m

/-- The smooth map `T` of `M` to itself is holomorphic: its differentials commute with the
endomorphisms `J`. -/
def IsHolomorphicSelfMap (J : M → E → E) (T : M → M) : Prop :=
  ContMDiff I I ∞ T ∧ ∀ m v, dSelf I T m (J m v) = J (T m) (dSelf I T m v)

variable {I} {J : M → E → E} {f f' : M → ℂ} {m : M}

theorem dComplex_congr (h : f =ᶠ[𝓝 m] f') : dComplex I f m = dComplex I f' m :=
  h.mfderiv_eq

@[simp]
theorem dComplex_const (c : ℂ) : dComplex I (fun _ : M => c) m = 0 :=
  mfderiv_const

theorem dComplex_add (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f m) (hf' : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f' m) :
    dComplex I (fun x => f x + f' x) m = dComplex I f m + dComplex I f' m :=
  ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.add
    (hf'.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

theorem dComplex_mul (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f m) (hf' : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f' m)
    (v : E) : dComplex I (fun x => f x * f' x) m v =
      f m * dComplex I f' m v + f' m * dComplex I f m v :=
  congrArg (fun L : E →L[ℝ] ℂ => L v) ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hf'.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

/-- The chain rule for a function of several complex variables. -/
theorem dComplex_comp {ι : Type*} [Fintype ι] {z : M → ι → ℂ} {F : (ι → ℂ) → ℂ}
    (hz : ∀ a, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => z x a) m) (hF : DifferentiableAt ℝ F (z m))
    (v : E) : dComplex I (fun x => F (z x)) m v =
      fderiv ℝ F (z m) fun a => dComplex I (fun x => z x a) m v := by
  have hz' : ContMDiffAt I 𝓘(ℝ, ι → ℂ) ∞ z m := contMDiffAt_pi_space.2 hz
  have hd := (hz'.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (hF.hasFDerivAt.hasMFDerivAt.comp m hd).mfderiv
  have h2 : ∀ a, dComplex I (fun x => z x a) m v =
      (id (mfderiv I 𝓘(ℝ, ι → ℂ) z m v) : ι → ℂ) a := fun a =>
    congrArg (fun L : E →L[ℝ] ℂ => L v)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) a).hasMFDerivAt).comp m hd).mfderiv
  simp only [h2]
  exact congrArg (fun L : E →L[ℝ] ℂ => L v) h1

/-- The chain rule for a map of the manifold to itself. -/
theorem dComplex_comp_self {T : M → M} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f (T m))
    (hT : ContMDiff I I ∞ T) (v : E) :
    dComplex I (f ∘ T) m v = dComplex I f (T m) (dSelf I T m v) :=
  congrArg (fun L : E →L[ℝ] ℂ => L v)
    (mfderiv_comp m (hf.mdifferentiableAt (by simp)) ((hT m).mdifferentiableAt (by simp)))

namespace IsHolomorphicFunctionAt

theorem comp_self {T : M → M} (hf : IsHolomorphicFunctionAt I J f (T m))
    (hT : IsHolomorphicSelfMap I J T) : IsHolomorphicFunctionAt I J (f ∘ T) m :=
  ⟨hf.1.comp m (hT.1 m), fun v => by
    rw [dComplex_comp_self hf.1 hT.1, dComplex_comp_self hf.1 hT.1, hT.2, hf.2]⟩

theorem congr_of_eventuallyEq (hf : IsHolomorphicFunctionAt I J f m) (h : f' =ᶠ[𝓝 m] f) :
    IsHolomorphicFunctionAt I J f' m :=
  ⟨hf.1.congr_of_eventuallyEq h, by rw [dComplex_congr h]; exact hf.2⟩

theorem const (c : ℂ) : IsHolomorphicFunctionAt I J (fun _ => c) m :=
  ⟨contMDiffAt_const, by simp⟩

/-- Analytic functions of holomorphic functions are holomorphic. -/
theorem comp {ι : Type*} [Fintype ι] {z : M → ι → ℂ} {F : (ι → ℂ) → ℂ}
    (hF : AnalyticAt ℂ F (z m)) (hz : ∀ a, IsHolomorphicFunctionAt I J (fun x => z x a) m) :
    IsHolomorphicFunctionAt I J (fun x => F (z x)) m := by
  refine ⟨?_, fun v => ?_⟩
  · exact ((hF.contDiffAt (n := ∞)).restrict_scalars ℝ).contMDiffAt.comp m
      (contMDiffAt_pi_space.2 fun a => (hz a).1)
  · have hd := hF.differentiableAt
    rw [dComplex_comp (fun a => (hz a).1) (hd.restrictScalars ℝ),
      dComplex_comp (fun a => (hz a).1) (hd.restrictScalars ℝ), hd.fderiv_restrictScalars ℝ,
      ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul, ← map_smul]
    congr 1
    exact funext fun a => (hz a).2 v

theorem add (hf : IsHolomorphicFunctionAt I J f m) (hf' : IsHolomorphicFunctionAt I J f' m) :
    IsHolomorphicFunctionAt I J (fun x => f x + f' x) m :=
  ⟨hf.1.add hf'.1, fun v => by
    rw [dComplex_add hf.1 hf'.1, add_apply, add_apply, hf.2, hf'.2, mul_add]⟩

theorem mul (hf : IsHolomorphicFunctionAt I J f m) (hf' : IsHolomorphicFunctionAt I J f' m) :
    IsHolomorphicFunctionAt I J (fun x => f x * f' x) m :=
  ⟨contDiff_mul.contMDiff.contMDiffAt.comp m (hf.1.prodMk_space hf'.1), fun v => by
    rw [dComplex_mul hf.1 hf'.1, dComplex_mul hf.1 hf'.1, hf.2, hf'.2]
    ring⟩

theorem const_mul (c : ℂ) (hf : IsHolomorphicFunctionAt I J f m) :
    IsHolomorphicFunctionAt I J (fun x => c * f x) m :=
  (const c).mul hf

theorem sub (hf : IsHolomorphicFunctionAt I J f m) (hf' : IsHolomorphicFunctionAt I J f' m) :
    IsHolomorphicFunctionAt I J (fun x => f x - f' x) m := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hf.add (hf'.const_mul (-1))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → M → ℂ}
    (hf : ∀ i ∈ s, IsHolomorphicFunctionAt I J (f i) m) :
    IsHolomorphicFunctionAt I J (fun x => ∑ i ∈ s, f i x) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem inv (hf : IsHolomorphicFunctionAt I J f m) (h : f m ≠ 0) :
    IsHolomorphicFunctionAt I J (fun x => (f x)⁻¹) m :=
  comp (ι := Unit) (z := fun x _ => f x) (F := fun c => (c ())⁻¹)
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).analyticAt _).inv h)
    fun _ => hf

end IsHolomorphicFunctionAt

end General

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The complex function `f` on the irreducible locus is holomorphic at `m` for the complex
structure of the point `h` of Teichmüller space. -/
def IsHolomorphicModuliFunctionAt (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (f : irreducibleModuli g n d → ℂ) (m : irreducibleModuli g n d) :
    Prop :=
  letI := Q.charted
  IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) f m

end FurtherTheory.Faithful

end
