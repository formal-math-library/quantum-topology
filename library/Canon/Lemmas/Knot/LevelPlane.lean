/-
Coordinates on the planes `x = c` of `ℝ³`, and the local nature of regular levels.
-/
import Canon.Lemmas.Knot.Spanning

/-!
# The planes `x = c` of `ℝ³`

A spanning surface is cut by the planes on which the first coordinate is constant.  Such a plane
is identified with the complex line: the second and third coordinates of `ℝ³` are the real and
the imaginary part.

## Main definitions

* `Knot.levelPoint c z`: the point of the plane `x = c` with complex coordinate `z`.
* `Knot.planeCoord p`: the complex coordinate of the projection of `p` to a plane `x = const`.

## Main results

* `Knot.contDiff_levelPoint`, `Knot.contDiff_planeCoord`: both are smooth.
* `Knot.IsVelocityIn.of_inter_eq`: the velocities of a set at a point depend only on the set
  near the point.
* `Knot.IsRegularLevel.congr`: the regularity of a level depends only on the surface near its
  points on the level.
-/

open scoped Topology ContDiff
open Set

namespace Knot

/-- The point of the plane `x = c` with complex coordinate `z`: the second and third coordinates
of `ℝ³` are the real and the imaginary part. -/
def levelPoint (c : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[c, z.re, z.im]

/-- The complex coordinate `y + i z` of the projection of a point `(x, y, z)` of `ℝ³` to a plane
`x = const`. -/
def planeCoord (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨p 1, p 2⟩

@[simp] theorem levelPoint_apply_zero (c : ℝ) (z : ℂ) : levelPoint c z 0 = c := rfl

@[simp] theorem levelPoint_apply_one (c : ℝ) (z : ℂ) : levelPoint c z 1 = z.re := rfl

@[simp] theorem levelPoint_apply_two (c : ℝ) (z : ℂ) : levelPoint c z 2 = z.im := rfl

@[simp] theorem planeCoord_levelPoint (c : ℝ) (z : ℂ) : planeCoord (levelPoint c z) = z := rfl

/-- A point of `ℝ³` is the point of its own level with its plane coordinate. -/
theorem levelPoint_planeCoord (p : EuclideanSpace ℝ (Fin 3)) :
    levelPoint (p 0) (planeCoord p) = p := by
  ext i
  fin_cases i <;> rfl

/-- Distinct complex coordinates give distinct points of a plane `x = c`. -/
theorem levelPoint_injective (c : ℝ) : Function.Injective (levelPoint c) := fun z w h => by
  rw [← planeCoord_levelPoint c z, h, planeCoord_levelPoint]

/-- The parametrisation of the plane `x = c` by the complex line is smooth. -/
theorem contDiff_levelPoint (c : ℝ) : ContDiff ℝ ∞ (levelPoint c) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_const, Complex.reCLM.contDiff, Complex.imCLM.contDiff]

/-- The parametrisation of the plane `x = c` by the complex line is continuous. -/
theorem continuous_levelPoint (c : ℝ) : Continuous (levelPoint c) :=
  (contDiff_levelPoint c).continuous

/-- The plane coordinate is a smooth function on `ℝ³`. -/
theorem contDiff_planeCoord : ContDiff ℝ ∞ planeCoord :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (f := fun p : EuclideanSpace ℝ (Fin 3) => (p 1, p 2)) (by fun_prop)

/-- A velocity of a set at a point is a velocity of every set that agrees with it near the
point. -/
theorem IsVelocityIn.of_inter_eq {S T U : Set (EuclideanSpace ℝ (Fin 3))}
    {p w : EuclideanSpace ℝ (Fin 3)} (h : IsVelocityIn S p w)
    (hU : IsOpen U) (hp : p ∈ U) (hST : S ∩ U = T ∩ U) : IsVelocityIn T p w := by
  obtain ⟨γ, h0, hγ, hd⟩ := h
  have hev : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), γ s ∈ U :=
    hd.continuousWithinAt.eventually (hU.mem_nhds (by rwa [h0]))
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ s, 0 ≤ s → s < δ → γ s ∈ U := by
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨δ, hδ, fun s hs hsδ => hVU ⟨hball ?_, hs⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs]
    exact hsδ
  refine ⟨fun s => γ (min s (δ / 2)), by simp [le_of_lt (half_pos hδ), h0], fun s hs => ?_, ?_⟩
  · have h1 : 0 ≤ min s (δ / 2) := le_min hs (half_pos hδ).le
    have h2 : min s (δ / 2) < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have h3 : γ (min s (δ / 2)) ∈ S ∩ U := ⟨hγ _ h1, hδU _ h1 h2⟩
    rw [hST] at h3
    exact h3.1
  · refine hd.congr_of_eventuallyEq ?_ (by simp [le_of_lt (half_pos hδ)])
    have hmem : Iio (δ / 2) ∈ 𝓝[Ici 0] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hδ))
    filter_upwards [hmem] with s hs
    have hs' : s < δ / 2 := hs
    show γ (min s (δ / 2)) = γ s
    rw [min_eq_left hs'.le]

/-- **Regularity of a level is local.**  If `c` is a regular level of the surface `F` with edge
`C`, and near each of its points on the plane `x = c` the set `F'` agrees with `F`, then `c` is a
regular level of `F'` with edge `C`. -/
theorem IsRegularLevel.congr {C F F' : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    (h : IsRegularLevel C F c)
    (hloc : ∀ p ∈ F', p 0 = c →
      ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧ F' ∩ U = F ∩ U) :
    IsRegularLevel C F' c := by
  refine ⟨fun p hp hpc => ?_, h.2⟩
  obtain ⟨U, hU, hpU, hFU⟩ := hloc p hp hpc
  have hpF : p ∈ F := by
    have h3 : p ∈ F' ∩ U := ⟨hp, hpU⟩
    rw [hFU] at h3
    exact h3.1
  obtain ⟨w, hw, hw0⟩ := h.1 p hpF hpc
  exact ⟨w, hw.of_inter_eq hU hpU hFU.symm, hw0⟩

end Knot
