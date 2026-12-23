/-
Integrals of forms over images of smooth singular chains.
-/
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Integrals over images of chains

The integral of a form over the image of a chain under a smooth map is the integral of the
pull-back of the form over the chain.  A form of degree greater than the dimension vanishes, so
the image in any manifold of a chain of a surface integrates every form of degree three to zero.
The integral of a form over a multiple of a chain is the multiple of the integral.
-/

open CategoryTheory MeasureTheory
open scoped Manifold ContDiff

universe u v

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]

/-- A simplex composed with a map, read in affine coordinates, is the composite. -/
theorem SmoothSimplex.affine_map {f : M → N} (hf : ContMDiff I J ∞ f) {k : ℕ}
    (σ : SmoothSimplex I M k) (x : Fin k → ℝ) : (σ.map hf).affine J x = f (σ.affine I x) := by
  unfold SmoothSimplex.affine
  split_ifs <;> rfl

/-- The integral over a composite simplex is the integral of the pull-back. -/
theorem SmoothSimplex.integral_map {f : M → N} (hf : ContMDiff I J ∞ f) {k : ℕ}
    (σ : SmoothSimplex I M k) (Ω : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ) :
    (σ.map hf).integral J Ω = σ.integral I (pullback I J f Ω) := by
  refine MeasureTheory.setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet fun x hx => ?_
  obtain ⟨V, g, hV, hsub, hg, hσ⟩ := σ.exists_contMDiffOn_affine
  have hgx : MDifferentiableWithinAt 𝓘(ℝ, Fin k → ℝ) I (σ.affine I) (affineSimplex k) x :=
    ((((hg x (hsub hx)).contMDiffAt (hV.mem_nhds (hsub hx))).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).congr (fun y hy => hσ y hy) (hσ x hx)
  have hfx : MDifferentiableAt I J f (σ.affine I x) := (hf _).mdifferentiableAt (by simp)
  have hd : mfderivWithin 𝓘(ℝ, Fin k → ℝ) J (f ∘ σ.affine I) (affineSimplex k) x =
      (mfderiv I J f (σ.affine I x)).comp
        (mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (σ.affine I) (affineSimplex k) x) :=
    mfderiv_comp_mfderivWithin x hfx hgx (AffineSimplex.uniqueMDiffWithinAt hx)
  have ha : (σ.map hf).affine J = f ∘ σ.affine I := funext (σ.affine_map hf)
  have h2 : (fun j => mfderivWithin 𝓘(ℝ, Fin k → ℝ) J (f ∘ σ.affine I) (affineSimplex k) x
      (Pi.single j (1 : ℝ)) : Fin k → E') = fun j => mfderiv I J f (σ.affine I x)
        (mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (σ.affine I) (affineSimplex k) x (Pi.single j (1 : ℝ))) :=
    funext fun j => congrArg (fun L : (Fin k → ℝ) →L[ℝ] E' => L (Pi.single j (1 : ℝ))) hd
  rw [ha]
  exact congrArg (show E' [⋀^Fin k]→L[ℝ] ℝ from Ω (f (σ.affine I x))) h2

/-- The integral over the image of a chain is the integral of the pull-back over the chain. -/
theorem chainIntegral_pushChain {f : M → N} (hf : ContMDiff I J ∞ f) {k : ℕ}
    (Ω : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ) (c : SmoothSimplex I M k →₀ ℤ) :
    chainIntegral J Ω (pushChain hf k c) = chainIntegral I (pullback I J f Ω) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single σ n => rw [pushChain_single, chainIntegral_single, chainIntegral_single,
      σ.integral_map hf]

/-- A form of degree greater than the dimension of the manifold is zero. -/
theorem form_eq_zero_of_finrank_lt [FiniteDimensional ℝ E] {k : ℕ}
    (hk : Module.finrank ℝ E < k) (Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : Ω = 0 := by
  funext x
  ext v
  let w : Fin k → E := v
  have hv : ¬ LinearIndependent ℝ w := fun h => by
    have h2 := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at h2
    exact hk.not_ge h2
  exact AlternatingMap.map_linearDependent
    (show E [⋀^Fin k]→L[ℝ] ℝ from Ω x).toAlternatingMap w hv

/-- The image of a chain of a manifold of dimension less than `k` integrates every form of
degree `k` to zero. -/
theorem chainIntegral_pushChain_eq_zero [FiniteDimensional ℝ E] {f : M → N}
    (hf : ContMDiff I J ∞ f) {k : ℕ} (hk : Module.finrank ℝ E < k)
    (Ω : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ) (c : SmoothSimplex I M k →₀ ℤ) :
    chainIntegral J Ω (pushChain hf k c) = 0 := by
  rw [chainIntegral_pushChain, form_eq_zero_of_finrank_lt hk (pullback I J f Ω),
    chainIntegral_zero]

/-- The integral of a real multiple of a form over a chain. -/
theorem chainIntegral_const_smul {k : ℕ} (r : ℝ)
    (Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (c : SmoothSimplex I M k →₀ ℤ) :
    chainIntegral I (r • Ω) c = r * chainIntegral I Ω c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, mul_add]
  | single σ n =>
    have h : σ.integral I (r • Ω) = r * σ.integral I Ω := MeasureTheory.integral_const_mul _ _
    rw [chainIntegral_single, chainIntegral_single, h]
    ring

end Manifold
