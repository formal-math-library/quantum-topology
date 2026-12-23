/-
Quotients of spheres by finite groups of isometries.
-/
import Canon.Lemmas.Manifold.NullZeros
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space

/-!
# Quotients of spheres

A finite group of linear isometries acts on the unit sphere, and the quotient is an orbifold.

## Main definition

* `FurtherProofs.Orbifold.sphereAction G`: the action of the group `G`.

## Main result

* `FurtherProofs.Orbifold.isFiniteQuotient_sphere`
-/

open scoped ContDiff RealInnerProductSpace
open Metric Module Manifold MeasureTheory

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A group of linear isometries acts on the unit sphere. -/
@[implicit_reducible]
def sphereAction (G : Subgroup (E ≃ₗᵢ[ℝ] E)) : MulAction G (sphere (0 : E) 1) where
  smul g := sphereEquiv g.1
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The quotient of a sphere** by a finite group of linear isometries. -/
theorem isFiniteQuotient_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)] (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    letI := sphereAction G
    IsFiniteQuotient (𝓡 n) G (Quotient.mk (MulAction.orbitRel G (sphere (0 : E) 1))) := by
  let _ := sphereAction G
  have hs (g : G) : ContMDiff (𝓡 n) (𝓡 n) ∞ (g • · : sphere (0 : E) 1 → sphere (0 : E) 1) :=
    (contMDiff_sphereEquiv g.1).of_le (by simp)
  have : ContinuousConstSMul G (sphere (0 : E) 1) := ⟨fun g => (hs g).continuous⟩
  refine ⟨hs, continuous_quot_mk, isOpenMap_quotient_mk'_mul, Quotient.mk_surjective,
    Quotient.eq.trans MulAction.mem_orbit_symm, fun {_ _ g} c hg => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, g.1 v ≠ v := by
    by_contra! h
    exact hg (Subtype.ext (LinearIsometryEquiv.ext h))
  -- fixed points are orthogonal to the difference
  set w := g.1 v - v with hw
  refine measure_mono_null ?_ (addHaar_zeros (I := 𝓡 n)
    (f := fun y : sphere (0 : E) 1 => ⟪w, (y : E)⟫) _
    ((innerSL ℝ w).contDiff.contMDiff.comp contMDiff_coe_sphere) (fun y hy h0 => ?_) c)
  · rintro z ⟨hz, hz'⟩
    have h1 : g.1 ((extChartAt (𝓡 n) c).symm z) = (extChartAt (𝓡 n) c).symm z :=
      congrArg Subtype.val hz'
    refine ⟨hz, ?_⟩
    show ⟪w, ((extChartAt (𝓡 n) c).symm z : E)⟫ = 0
    rw [hw, inner_sub_left, ← h1, g.1.inner_map_map, h1, sub_self]
  · obtain ⟨u, hu⟩ := exists_mfderiv_comp_coe_sphere_eq (n := n) (fun u => ⟪w, u⟫) y
      (innerSL ℝ w).differentiableAt (w := w) (by rw [real_inner_comm]; exact hy)
    have h1 : fderiv ℝ (fun u => ⟪w, u⟫) (y : E) w = ⟪w, w⟫ :=
      congrArg (fun L : E →L[ℝ] ℝ => L w) (innerSL ℝ w).fderiv
    rw [h1] at hu
    refine hv (sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 (hu.symm.trans ?_)))
    exact congrArg (fun L : TangentSpace (𝓡 n) y →L[ℝ] ℝ => L u) h0

end FurtherProofs.Orbifold
