import Canon.Lemmas.Geometry.Manifold.SmoothArc.Star
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Producing smooth embedded arcs

Two ways of checking that a map of the real line is a smooth embedded arc on a set of parameters:
through a smooth real function on the manifold which is affine along the arc, and by an affine
change of the parameter of a known arc.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

/-- The affine map `t ↦ a * t + b` with `a ≠ 0`, restricted to a set, is an embedding. -/
theorem isEmbedding_affine_comp_val {a b : ℝ} (ha : a ≠ 0) (J : Set ℝ) :
    IsEmbedding fun t : J => a * (t : ℝ) + b :=
  (((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).isEmbedding).comp
    IsEmbedding.subtypeVal

/-- The derivative within a set with unique derivatives of the affine map `t ↦ a * t + b`. -/
theorem mfderivWithin_affine {a b : ℝ} {J : Set ℝ} {t : ℝ} (ht : UniqueDiffWithinAt ℝ J t) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a * t + b) J t =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a := by
  rw [mfderivWithin_eq_fderivWithin]
  have hd : HasDerivAt (fun t : ℝ => a * t + b) (a * 1) t :=
    ((hasDerivAt_id t).const_mul a).add_const b
  rw [mul_one] at hd
  exact hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin ht

/-- A continuous linear map on the real line which vanishes after a nonzero rescaling of the line
is zero. -/
theorem eq_zero_of_comp_smulRight_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) {a : ℝ} (ha : a ≠ 0)
    (h : L.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) = 0) : L = 0 := by
  refine ContinuousLinearMap.ext_ring ?_
  have h1 := DFunLike.congr_fun h 1
  have h2 : L (a • (1 : ℝ)) = 0 := by simpa using h1
  rw [map_smul] at h2
  simpa using (smul_eq_zero.1 h2).resolve_left ha

/-- A map `γ` of the real line which is smooth on a set `J` of parameters is a smooth embedded arc
on `J` as soon as some smooth real function `g` on the manifold is affine and not constant along
it: `g (γ t) = a * t + b` on `J` with `a ≠ 0`. -/
theorem IsSmoothArcOn.of_comp {γ : ℝ → M} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {a b : ℝ}
    (ha : a ≠ 0) (h : ∀ t ∈ J, g (γ t) = a * t + b) : IsSmoothArcOn I γ J := by
  refine ⟨hγ, ?_, ?_⟩
  · intro t ht h0
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t := (hJ t ht).uniqueMDiffWithinAt
    have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, ℝ)) t
      (hg.mdifferentiableAt (by simp)) ((hγ t ht).mdifferentiableWithinAt (by simp)) hu
    rw [h0] at hcomp
    have hcongr : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ γ) J t =
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a * t + b) J t :=
      mfderivWithin_congr (fun s hs => h s hs) (h t ht)
    rw [hcongr, mfderivWithin_affine (hJ t ht)] at hcomp
    have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hcomp
    simp at this
    exact ha this
  · refine IsEmbedding.of_comp hγ.continuousOn.domRestrict hg.continuous ?_
    have : g ∘ J.domRestrict γ = fun t : J => a * (t : ℝ) + b := by
      funext t
      exact h t t.2
    rw [this]
    exact isEmbedding_affine_comp_val ha J

/-- An affine change of parameter `t ↦ a * t + b`, `a ≠ 0`, which maps a set `K` with unique
derivatives into the parameters `J` of a smooth embedded arc, gives a smooth embedded arc on
`K`. -/
theorem IsSmoothArcOn.comp_affine {γ : ℝ → M} {J K : Set ℝ} (hγ : IsSmoothArcOn I γ J) {a b : ℝ}
    (ha : a ≠ 0) (hK : UniqueDiffOn ℝ K) (hmaps : MapsTo (fun t : ℝ => a * t + b) K J) :
    IsSmoothArcOn I (fun t => γ (a * t + b)) K := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => a * t + b := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  refine ⟨hγ.1.comp hφ.contMDiffOn hmaps, ?_, ?_⟩
  · intro t ht h0
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K t := (hK t ht).uniqueMDiffWithinAt
    have hcomp := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) t
      (g := γ) (f := fun t : ℝ => a * t + b) (u := J)
      ((hγ.1 _ (hmaps ht)).mdifferentiableWithinAt (by simp))
      ((hφ.mdifferentiableAt (by simp)).mdifferentiableWithinAt) hmaps hu
    have hcomp' : mfderivWithin 𝓘(ℝ, ℝ) I (fun t => γ (a * t + b)) K t =
        (mfderivWithin 𝓘(ℝ, ℝ) I γ J (a * t + b)).comp
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a * t + b) K t) := hcomp
    rw [h0, mfderivWithin_affine (hK t ht)] at hcomp'
    exact hγ.2.1 _ (hmaps ht) (eq_zero_of_comp_smulRight_eq_zero (F := E) _ ha hcomp'.symm)
  · have hψ : IsEmbedding fun t : K => (⟨a * (t : ℝ) + b, hmaps t.2⟩ : J) := by
      refine IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_
      exact isEmbedding_affine_comp_val ha K
    exact hγ.2.2.comp hψ

end Manifold
