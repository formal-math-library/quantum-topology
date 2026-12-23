import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize

/-!
# Bases of the first homology of a surface from linking numbers

Closed curves in a Seifert surface that have a unimodular matrix of linking numbers with closed
curves off the surface form a basis of its first homology, if there are as many of them as its
rank.

## Main results

* `FurtherNotions.PlanarSurface.onSurface_of_isUnit_det`
-/

open scoped Manifold ContDiff Topology
open Knot

noncomputable section

namespace FurtherNotions.PlanarSurface

/-- **Curves that are unimodularly linked with curves off the surface.**  The matrix of their
linking numbers with their push-offs is a matrix of the Seifert form. -/
theorem onSurface_of_isUnit_det {m g r : ℕ} (hr : r = 2 * g + m)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (hg : Surface.IsOfType F g (m + 1) 0)
    {α c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ∀ i, ContDiff ℝ ∞ (α i))
    (hαp : ∀ i, Function.Periodic (α i) (2 * Real.pi)) (hαF : ∀ i t, α i t ∈ F)
    (hc : ∀ k, ContDiff ℝ 1 (c k)) (hcp : ∀ k, Function.Periodic (c k) (2 * Real.pi))
    (hcF : ∀ k t, c k t ∉ F)
    (hu : IsUnit (Matrix.of fun k i => curveLinkingNumber (c k) (α i)).det)
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OfCurves ν α S) :
    IsSeifertMatrix.OnSurface F ν S := by
  subst hr
  obtain ⟨V, x₀, -, b, -, -, -⟩ := h.exists_onSurface_of_isOfType hg
  have hpc : PathConnectedSpace F := hg.pathConnectedSpace
  let a : Fin (2 * g + m) → C(Circle, F) := fun i =>
    curveLoop (fun t => (⟨α i t, hαF i t⟩ : F)) ((hα i).continuous.subtype_mk _)
      fun t => Subtype.ext (hαp i t)
  have ha : ∀ i t, (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = α i t := fun i t =>
    congrArg Subtype.val (curveLoop_exp _ _ _ t)
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x₀ (a i)
  let f : ∀ k, C(F, ↥(Set.range (c k))ᶜ) := fun k =>
    ⟨fun x => ⟨x, fun ⟨t, ht⟩ => hcF k t (ht ▸ x.2)⟩, by fun_prop⟩
  let φ : ∀ k, Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ := fun k =>
    MonoidHom.toAdditiveLeft (Abelianization.lift
      ((linkingHom (hc k) (hcp k) (f k x₀)).comp (FundamentalGroup.map (f k) x₀)))
  let v : Fin (2 * g + m) → Additive (Abelianization (FundamentalGroup F x₀)) := fun i =>
    Additive.ofMul (Abelianization.of (γ i))
  have hφ : ∀ k i, φ k (v i) = curveLinkingNumber (c k) (α i) := fun k i => by
    have hℓ : ∀ z, curveLoop (α i) (hα i).continuous (hαp i) z ∉ Set.range (c k) := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rintro ⟨s, hs⟩
      exact hcF k s (by rw [hs, curveLoop_exp]; exact hαF i t)
    have h1 := linkingHom_eq_linkingWith (hc k) (hcp k) (f k) (hγ i) _ hℓ fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [curveLoop_exp]
      exact (ha i t).symm
    rw [curveLinkingNumber_eq_linkingWith (hc k) (hcp k) ((hα i).of_le (by simp)) _ hℓ
      fun t => curveLoop_exp _ _ _ t]
    exact congrArg Multiplicative.toAdd h1
  have hA : IsUnit (b.toMatrix v).det := by
    refine isUnit_of_mul_isUnit_right (x := (Matrix.of fun k j => φ k (b j)).det) ?_
    rw [← Matrix.det_mul]
    convert hu using 2
    ext k i
    rw [Matrix.mul_apply, Matrix.of_apply, ← hφ k i]
    conv_rhs => rw [← b.sum_repr (v i), map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, smul_eq_mul, mul_comm]
      rfl
  refine ⟨x₀, a, b.map (Matrix.toLinearEquiv b _ hA), fun i => ?_, fun i => ⟨γ i, hγ i, ?_⟩, ?_⟩
  · simp only [ha]
    exact hα i
  · rw [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
    exact b.sum_repr (v i)
  · simpa only [ha] using hS

end FurtherNotions.PlanarSurface
