/-
Links in Euclidean 3-space and in the 3-sphere have the same isotopy classes: the statements for
the inverse stereographic projection.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.SphereRotation

/-!
# The inverse stereographic projection and isotopy classes of links

Post-composition with the inverse stereographic projection `Knot.stereoInv : ℝ³ → S³` carries
links in `ℝ³` to links in the 3-sphere.  This file proves that it induces a bijection on isotopy
classes:

* `Knot.Link.exists_isotopic_map_stereoInv`: every link in `S³` is isotopic to the image of a
  link in `ℝ³`;
* `Knot.Link.isotopic_map_stereoInv_iff`: two links in `ℝ³` are isotopic if and only if their
  images in `S³` are.

The statements are about `Knot.Link.map` applied to `Knot.stereoInv`, so that this file does not
depend on the module defining `Knot.Link.toSphere`; the versions for `toSphere` are in
`Canon/Lemmas/Knot/SphereEquivalence.lean`.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric Set

namespace Knot

/-- A point of the 3-sphere other than the pole has last coordinate different from `1`. -/
theorem apply_three_ne_one_of_ne_spherePole {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ≠ spherePole) : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
  have h : y ∈ Set.range stereoInv := by
    rw [range_stereoInv_eq_compl_pole]
    exact hy
  obtain ⟨x, rfl⟩ := h
  exact stereoInv_apply_three_ne_one x

/-- The inverse stereographic projection misses the pole of the 3-sphere. -/
theorem stereoInv_ne_spherePole (x : EuclideanSpace ℝ (Fin 3)) : stereoInv x ≠ spherePole :=
  fun h => stereoInv_ne_pole x (congrArg Subtype.val h)

/-- On the 3-sphere minus the pole, the inverse stereographic projection undoes the stereographic
projection. -/
theorem stereoInv_stereoProj_of_ne_spherePole {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ≠ spherePole) : stereoInv (stereoProj y) = y :=
  Subtype.ext (stereoInv_stereoProj (by simp) (apply_three_ne_one_of_ne_spherePole hy))

/-- The stereographic projection `y ↦ (y₀, y₁, y₂) / (1 - y₃)` is smooth on the open set `y₃ ≠ 1`
of `ℝ⁴`. -/
theorem contDiffOn_stereoProj :
    ContDiffOn ℝ ∞ stereoProj {y : EuclideanSpace ℝ (Fin 4) | y 3 ≠ 1} := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have h1 : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => (1 - z 3)⁻¹)
      {y : EuclideanSpace ℝ (Fin 4) | y 3 ≠ 1} :=
    (contDiff_const.sub (hc 3)).contDiffOn.inv fun y hy => sub_ne_zero.2 (Ne.symm hy)
  have h2 : ContDiff ℝ ∞
      fun z : EuclideanSpace ℝ (Fin 4) => (!₂[z 0, z 1, z 2] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact h1.smul h2.contDiffOn

/-- The stereographic projection is a smooth map from the 3-sphere minus the pole to `ℝ³`. -/
theorem contMDiffOn_stereoProj_coe :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y) {spherePole}ᶜ := by
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 3) ∞ stereoProj
      {y : EuclideanSpace ℝ (Fin 4) | y 3 ≠ 1} := contDiffOn_stereoProj.contMDiffOn
  have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      {spherePole}ᶜ := (contMDiff_coe_sphere (n := 3)).contMDiffOn
  exact h1.comp h2 fun y hy => apply_three_ne_one_of_ne_spherePole hy

namespace Link

variable {n : ℕ}

/-- **Every link in the 3-sphere is a rotated copy of a link of `ℝ³`**: some rotation `A` of the
sphere carries the link `L` onto the image of a link in `ℝ³` under the inverse stereographic
projection, and `L` is isotopic to its rotated copy. -/
theorem exists_rotate_eq_map_stereoInv
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      L.rotate A = k.map stereoInv contMDiff_stereoInv stereoInv_injective
        mfderiv_stereoInv_injective ∧ L.IsotopicB (L.rotate A) :=
  exists_rotate_eq_map_of_sphere (n := 3) contMDiff_stereoInv stereoInv_injective
    mfderiv_stereoInv_injective contMDiffOn_stereoProj_coe
    (fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx) (by norm_num) L

/-- **Every link in the 3-sphere comes from a link in `ℝ³`**: it is isotopic to the image of a
link in `ℝ³` under the inverse stereographic projection. -/
theorem exists_isotopic_map_stereoInv
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB (k.map stereoInv contMDiff_stereoInv stereoInv_injective
        mfderiv_stereoInv_injective) :=
  exists_isotopic_map_of_sphere (n := 3) contMDiff_stereoInv stereoInv_injective
    mfderiv_stereoInv_injective contMDiffOn_stereoProj_coe
    (fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx) (by norm_num) L

/-- **Links in `ℝ³` whose images in the 3-sphere are isotopic are isotopic in `ℝ³`.** -/
theorem isotopic_of_isotopic_map_stereoInv {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : (k.map stereoInv contMDiff_stereoInv stereoInv_injective
      mfderiv_stereoInv_injective).IsotopicB
        (k'.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective)) :
    k.IsotopicB k' :=
  isotopic_of_isotopic_map_sphere (n := 3) contMDiff_stereoInv stereoInv_injective
    mfderiv_stereoInv_injective contMDiffOn_stereoProj_coe stereoProj_stereoInv
    (fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx) stereoInv_ne_spherePole le_rfl h

/-- Two links in `ℝ³` are isotopic if and only if their images in the 3-sphere under the inverse
stereographic projection are isotopic. -/
theorem isotopic_map_stereoInv_iff {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    (k.map stereoInv contMDiff_stereoInv stereoInv_injective
      mfderiv_stereoInv_injective).IsotopicB
        (k'.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective) ↔
      k.IsotopicB k' :=
  ⟨isotopic_of_isotopic_map_stereoInv, fun h => h.map _ _ _ _⟩

end Link

end Knot
