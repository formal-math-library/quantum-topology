/-
The product of a surface and the circle, with a torus of orbits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.FibreCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwistedRotation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Lemmas.Surface.TorusType

/-!
# The rotation of a product with a torus of orbits

The product of the circle and a surface has the rotation of the circle.  A map of the surface to the
circle, with a section, gives a torus of orbits and a circle which crosses it.

## Main results

* `InstantonKnot.isTwistedRotation_of_diffeomorph`: the rotation.
* `InstantonKnot.IsTwistedRotation.isTwistedProduct`,
  `InstantonKnot.IsTwistedRotation.isTwistedProduct_div`: the marked manifolds.
-/

open scoped Manifold ContDiff
open Set Function
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {R Y : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R]
  [IsManifold (𝓡 2) ∞ R] [CompactSpace R] [T2Space R] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {g : ℕ}

/-- A map of a surface to the circle with a section gives a torus of orbits in the product. -/
theorem isTwistedRotation_of_diffeomorph (hR : Surface.IsOfType R g 0 0)
    (Ψ : (Circle × R) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y) {f : R → Circle} {c : Circle → R}
    (hf : ContMDiff (𝓡 2) (𝓡 1) ∞ f) (hc : ContMDiff (𝓡 1) (𝓡 2) ∞ c) (h : LeftInverse f c)
    {x : R} (hx : x ∉ range c) (hfx : f x ≠ 1) (hcon : IsConnected {x | f x = 1})
    (hreg : ∀ x, f x = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (f x : ℂ)) x ≠ 0) :
    IsTwistedRotation g (fun y => (Ψ.symm y).1) (fun y => f (Ψ.symm y).2)
      (fun b y => Ψ (b * (Ψ.symm y).1, (Ψ.symm y).2)) (fun ζ => Ψ (-1, c ζ)) (Ψ (1, x)) := by
  have h1 : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => (Ψ.symm y).1 := contMDiff_fst.comp Ψ.symm.contMDiff
  have h2 : ContMDiff (𝓡 3) (𝓡 2) ∞ fun y => (Ψ.symm y).2 := contMDiff_snd.comp Ψ.symm.contMDiff
  refine ⟨⟨fun _ => mapsTo_univ _ _, fun y _ => by simp, fun a b y _ => by simp [mul_assoc],
    fun b y _ e => ?_, ?_⟩, h1, hf.comp h2, Ψ.contMDiff.comp (contMDiff_const.prodMk hc),
    fun b y => by simp, fun b y => by simp, fun ζ => by simp, fun ζ => by simp [h ζ], by simp,
    by simpa using hfx, fun b ζ e => hx ?_, fun y hy h0 => ?_, ?_, ?_⟩
  · have h3 := congrArg (fun y => (Ψ.symm y).1) e
    simpa using h3
  · exact (Ψ.contMDiff.comp ((contMDiff_fst.mul (h1.comp contMDiff_snd)).prodMk
      (h2.comp contMDiff_snd))).contMDiffOn
  · have h3 := congrArg (fun y => (Ψ.symm y).2) e
    exact ⟨ζ, by simpa using h3.symm⟩
  · refine hreg (Ψ.symm y).2 hy ?_
    have hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (f (Ψ.symm y).2 : ℂ) :=
      Manifold.contMDiff_circle_coe.comp (hf.comp h2)
    have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun r => Ψ ((Ψ.symm y).1, r) :=
      Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have h3 : Ψ ((Ψ.symm y).1, (Ψ.symm y).2) = y := Ψ.apply_symm_apply y
    have h4 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => (f (Ψ.symm y).2 : ℂ))
        (Ψ ((Ψ.symm y).1, (Ψ.symm y).2)) 0 := by
      rw [h3]
      exact h0 ▸ (hτ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := h4.comp (Ψ.symm y).2 (hj.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h5
    refine HasMFDerivAt.mfderiv (h5.congr_of_eventuallyEq (.of_forall fun r => ?_))
    simp
  · exact hR.of_homeomorph
      { toFun := fun r => ⟨Ψ (1, r), by simp⟩
        invFun := fun y => (Ψ.symm y).2
        left_inv := fun r => by simp
        right_inv := fun y => Subtype.ext ((congrArg Ψ (Prod.ext y.2.symm rfl :
          (1, (Ψ.symm y).2) = Ψ.symm y)).trans (Ψ.apply_symm_apply _))
        continuous_toFun := (Ψ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk
          fun r => by simp
        continuous_invFun := h2.continuous.comp continuous_subtype_val }
  · have h3 := nonempty_homeomorph_circle_of_fibre (e := fun x => (f x : ℂ))
      (Manifold.contMDiff_circle_coe.comp hf) (fun _ => Circle.norm_coe _)
      (fun p hp => hreg p (Circle.ext hp)) (by rwa [setOf_coe_eq_one])
    rw [setOf_coe_eq_one] at h3
    obtain ⟨φ⟩ := h3
    exact Surface.isOfType_torus.of_homeomorph (((Homeomorph.refl Circle).prodCongr φ.symm).trans
      { toFun := fun q => ⟨Ψ (q.1, q.2), by simp [show f q.2 = 1 from q.2.2]⟩
        invFun := fun y => ((Ψ.symm y).1, ⟨(Ψ.symm y).2, y.2⟩)
        left_inv := fun q => by simp
        right_inv := fun y => Subtype.ext (Ψ.apply_symm_apply _)
        continuous_toFun := (Ψ.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk fun q => by
            simp [show f q.2 = 1 from q.2.2]
        continuous_invFun := (h1.continuous.comp continuous_subtype_val).prodMk
          ((h2.continuous.comp continuous_subtype_val).subtype_mk _) })

section Marked

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {g : ℕ} {σ τ : Y → Circle}
  {act : Circle → Y → Y} {c : Circle → Y} {y₀ : Y}

/-- A manifold with a twisted rotation is a product with a twisted bundle. -/
theorem IsTwistedRotation.isTwistedProduct (h : IsTwistedRotation g σ τ act c y₀)
    (o : Manifold.Orientation (𝓡 3) Y) : (h.isOddSurface_height.marked o).IsTwistedProduct g :=
  ⟨h.isOddSurface_height, act, ⟨h.toIsFreeCircleAction, fun b y =>
    (congrArg ((↑) : Circle → ℂ) (h.height_act b y)).trans (Circle.coe_mul _ _)⟩,
    _, h.isOddSurface_turn, fun b y => congrArg _ (h.turn_act b y)⟩

/-- It is also a product with the surface where the height is the value of `τ`. -/
theorem IsTwistedRotation.isTwistedProduct_div (h : IsTwistedRotation g σ τ act c y₀)
    (o : Manifold.Orientation (𝓡 3) Y) : (h.isOddSurface_div.marked o).IsTwistedProduct g := by
  have h1 (b : Circle) (y : Y) : σ (act b y) / τ (act b y) = b * (σ y / τ y) := by
    rw [h.height_act, h.turn_act, mul_div_assoc]
  exact ⟨h.isOddSurface_div, act, ⟨h.toIsFreeCircleAction, fun b y =>
    (congrArg ((↑) : Circle → ℂ) (h1 b y)).trans (Circle.coe_mul _ _)⟩,
    _, h.isOddSurface_turn_circle, fun b y => congrArg _ (h.turn_act b y)⟩

end Marked

end FurtherProofs.InstantonKnot
