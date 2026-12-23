/-
The signs of ordered tetrahedra in an ideal triangulation of an oriented manifold.
-/
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.StraightenedSign
import Canon.Lemmas.Ptolemy.Relabelling
import Canon.FurtherNotions.OrderSign

/-!
# The signs of ordered tetrahedra

The vertices of a tetrahedron of an ideal triangulation are numbered against the orientation of the
manifold, so the sign of an order is minus the sign of the permutation that gives it.

## Main results

* `FurtherNotions.ShapedTriangulation.orderSign_eq`: the sign of an order as that of a permutation.
* `FurtherNotions.ShapedTriangulation.orderSign_eq_iff`: the sign of an order as a local degree.
-/

noncomputable section

open Ptolemy
open scoped Manifold

namespace FurtherNotions

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **Relabelled tetrahedra.**  A map that reads the coordinates at the last three vertices in the
order `σ` becomes, after relabelling by `τ`, one that reads them in the order `τ⁻¹ * σ`. -/
theorem ShapedTriangulation.eq_of_permuteThrough (K : ShapedTriangulation.{u, v} o ρ)
    {t : K.tri.Tet} {σ : Equiv.Perm (Fin 4)} (τ : Equiv.Perm (Fin 4))
    {g : EuclideanSpace ℝ (Fin 3) → M}
    (hg : ∀ (y : EuclideanSpace ℝ (Fin 3)) (x : TuraevViro.truncatedTetrahedron (K.tri.ideal t))
      (hx : K.tri.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, K.tri.cuspTorus h)ᶜ),
      (∀ i : Fin 3, (x : Fin 4 → ℝ) ((τ * σ).symm i.succ) = y i) → g y = K.homeo ⟨_, hx⟩)
    (y : EuclideanSpace ℝ (Fin 3)) (x : TuraevViro.truncatedTetrahedron (K.tri.ideal t))
    (hx : K.tri.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, K.tri.cuspTorus h)ᶜ)
    (h : ∀ i : Fin 3, (x : Fin 4 → ℝ) (σ.symm i.succ) = y i) :
    g (permuteThrough τ y) = K.homeo ⟨_, hx⟩ := by
  have hy : simplexPoint y = (x : Fin 4 → ℝ) ∘ σ.symm := by
    rw [← simplexPoint_toLp (x := (x : Fin 4 → ℝ) ∘ σ.symm)
      ((Equiv.sum_comp σ.symm (x : Fin 4 → ℝ)).trans x.2.1.2)]
    exact congrArg simplexPoint (PiLp.ext fun i => (h i).symm)
  exact hg _ x hx fun i => (congrFun hy (τ.symm i.succ)).symm

/-- **The sign of an order** of the vertices is that of the permutation to the order `0, 1, 3, 2`,
which orients the tetrahedron as the manifold is oriented. -/
theorem ShapedTriangulation.orderSign_eq (K : ShapedTriangulation.{u, v} o ρ)
    (b : K.tri.Tet → Equiv.Perm (Fin 4)) (t : K.tri.Tet) :
    K.orderSign b t = (Equiv.Perm.sign (b t * Equiv.swap 2 3) : ℤ) := by
  have hs : (Equiv.Perm.sign (b t * Equiv.swap 2 3) : ℤ) = -Equiv.Perm.sign (b t) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), mul_neg_one]
    rfl
  obtain ⟨g, hg, h⟩ := K.oriented t
  rw [hs, orderSign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (b t)) with h1 | h1
  · rw [if_neg, h1]
    · rfl
    rintro ⟨f, hf, h'⟩
    have h2 := hasLocalSign_comp_permuteThrough (b t)
      ((permuteThrough_barycentre (b t)).symm ▸ h')
    refine absurd (StraightenedSign.localSign_eq K.isOrientedIdeal.1 (φ := K.homeo) hg
      (K.eq_of_permuteThrough (σ := 1) (b t) (by rwa [mul_one])) h h2) ?_
    rw [h1]
    norm_num
  · rw [if_pos, h1]
    · rfl
    have h2 := hasLocalSign_comp_permuteThrough (b t)⁻¹
      ((permuteThrough_barycentre (b t)⁻¹).symm ▸ h)
    refine ⟨fun y => g (permuteThrough (b t)⁻¹ y),
      K.eq_of_permuteThrough (b t)⁻¹ (by rw [inv_mul_cancel]; exact hg), ?_⟩
    rw [Equiv.Perm.sign_inv, h1] at h2
    exact h2

/-- **The sign is a local degree.**  An order of the vertices has the sign `s` exactly if the map
that reads the barycentric coordinates at its last three vertices as the coordinates of `ℝ³` has the
local sign `s` at the barycentre.  In particular the sign is `-1` exactly if the order orients the
tetrahedron against the manifold. -/
theorem ShapedTriangulation.orderSign_eq_iff (K : ShapedTriangulation.{u, v} o ρ)
    (b : K.tri.Tet → Equiv.Perm (Fin 4)) (t : K.tri.Tet) (s : ℤ) :
    K.orderSign b t = s ↔ ∃ g : EuclideanSpace ℝ (Fin 3) → M,
      (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : TuraevViro.truncatedTetrahedron (K.tri.ideal t))
          (hx : K.tri.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, K.tri.cuspTorus h)ᶜ),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) ((b t).symm i.succ) = y i) → g y = K.homeo ⟨_, hx⟩) ∧
      o.HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) s := by
  have hs : (K.orderSign b t : ℤ) = Equiv.Perm.sign (b t) * -1 := by
    rw [K.orderSign_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide)]
    rfl
  obtain ⟨g, hg, h⟩ := K.oriented t
  constructor
  · rintro rfl
    have h2 := hasLocalSign_comp_permuteThrough (b t)⁻¹
      ((permuteThrough_barycentre (b t)⁻¹).symm ▸ h)
    rw [Equiv.Perm.sign_inv, ← hs] at h2
    exact ⟨fun y => g (permuteThrough (b t)⁻¹ y),
      K.eq_of_permuteThrough (b t)⁻¹ (by rw [inv_mul_cancel]; exact hg), h2⟩
  · rintro ⟨f, hf, h'⟩
    have h2 := StraightenedSign.localSign_eq K.isOrientedIdeal.1 (φ := K.homeo) hg
      (K.eq_of_permuteThrough (σ := 1) (b t) (by rwa [mul_one])) h
      (hasLocalSign_comp_permuteThrough (b t) ((permuteThrough_barycentre (b t)).symm ▸ h'))
    rw [hs, h2, ← mul_assoc, Int.units_coe_mul_self, one_mul]

end FurtherNotions

end
