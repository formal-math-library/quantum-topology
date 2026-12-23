import Canon.Other.Proofs.Lemmas.Topology.ArchComplement
import Canon.Published2.FlatPair.Meridian

/-!
# The circles round the arches

`Canon.Arch.obstacle` consists of vertical lines and arches in the product of a space with the
interval. Near the arch over a plane it is locally flat of codimension two: the difference of the
heights of a point and of the arch is a coordinate normal to the arch. In this flat chart the circle
`Canon.Arch.circle` round the arch is an official meridian.

## Main results

* `Published2.Links.ArchMeridian.isFlatChart_chart`: the flat chart near an arch.
* `Published2.Links.ArchMeridian.circle_eq_meridian`: the circle round the arch is a meridian.
-/

noncomputable section

open Set Topology Canon.Arch Published2.FlatPair
open scoped unitInterval

namespace Published2.Links.ArchMeridian

/-- The coordinates of a point over the plane that straighten the arch: two coordinates normal to
the arch, as a complex number, and the coordinate along the arch. -/
def straighten : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × I) (ℂ × ℝ) where
  toFun p := (⟨p.1 0, height (p.1 1) - p.2⟩, p.1 1)
  invFun w := (!₂[w.1.re, w.2], projIcc 0 1 zero_le_one (height w.2 - w.1.im))
  source := {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}
  target := {w | height w.2 - w.1.im ∈ Ioo (0 : ℝ) 1}
  map_source' p hp := by simpa using hp
  map_target' w hw := by
    simp only [mem_ofPred_eq]
    rwa [projIcc_of_mem _ (Ioo_subset_Icc_self hw)]
  left_inv' p hp := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i
      fin_cases i <;> rfl
    · simp
  right_inv' w hw := by
    refine Prod.ext (Complex.ext rfl ?_) rfl
    simp [projIcc_of_mem _ (Ioo_subset_Icc_self hw)]
  open_source := isOpen_Ioo.preimage (by fun_prop)
  open_target := isOpen_Ioo.preimage
    ((continuous_height.comp continuous_snd).sub (Complex.continuous_im.comp continuous_fst))
  continuousOn_toFun := by
    have h : Continuous fun p : EuclideanSpace ℝ (Fin 2) × I => height (p.1 1) - p.2 :=
      (continuous_height.comp (by fun_prop)).sub (by fun_prop)
    exact ((Complex.equivRealProdCLM.symm.continuous.comp
      ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 2) × I => p.1 0).prodMk h)).prodMk
        (by fun_prop)).continuousOn
  continuousOn_invFun := by
    have h : Continuous fun w : ℂ × ℝ => height w.2 - w.1.im :=
      (continuous_height.comp continuous_snd).sub (Complex.continuous_im.comp continuous_fst)
    exact ((by fun_prop : Continuous fun w : ℂ × ℝ => !₂[w.1.re, w.2]).prodMk
      (continuous_projIcc.comp h)).continuousOn

variable {X : Type} [TopologicalSpace X] {P : Set X} {n : ℕ}
  {κ : Fin n → EuclideanSpace ℝ (Fin 2) → X}

/-- The chart near the arch over the plane `κ i`. -/
def chart (hκ : ∀ i, IsOpenEmbedding (κ i)) (i : Fin n) : OpenPartialHomeomorph (X × I) (ℂ × ℝ) :=
  (isOpenEmbedding_planted hκ i).toOpenPartialHomeomorph.symm.trans straighten

variable (hκ : ∀ i, IsOpenEmbedding (κ i)) (hP : ∀ i, Disjoint (range (κ i)) P)
  (hd : Pairwise fun i j ↦ Disjoint (range (κ i)) (range (κ j))) (i : Fin n)

include hP hd in
/-- The chart near an arch is a flat chart of the lines and arches. -/
theorem isFlatChart_chart : IsFlatChart (obstacle P κ) (chart hκ i) := by
  rintro x ⟨⟨p, -, rfl⟩, -⟩
  have he : chart hκ i (planted κ i p) = straighten p :=
    congrArg straighten (isOpenEmbedding_planted hκ i).toOpenPartialHomeomorph_left_inv
  rw [he, planted_mem_obstacle hκ hP hd]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨congrArg Complex.re h, (sub_eq_zero.1 (congrArg Complex.im h)).symm⟩
  · rintro ⟨h0, h⟩
    exact ⟨Complex.ext h0 (sub_eq_zero.2 h.symm), mem_univ _⟩

/-- A disc of radius `1/6` normal to the arch at its highest point lies in the chart. -/
theorem mem_target_chart {z : ℂ} (hz : ‖z‖ ≤ radius) : (z, (0 : ℝ)) ∈ (chart hκ i).target := by
  refine ⟨?_, mem_univ _⟩
  have h := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  simp only [radius] at h
  change height 0 - z.im ∈ Ioo (0 : ℝ) 1
  simp only [height]
  constructor <;> linarith

/-- **The circle round an arch is a meridian.** For every arch the circle `Canon.Arch.circle` round
it is the official meridian of radius `1/6` about the highest point of the arch, in the flat chart
near the arch. -/
theorem circle_eq_meridian :
    circle hκ hP hd i = meridian (isFlatChart_chart hκ hP hd i) 0 (r := radius)
      (by norm_num [radius]) fun _ => mem_target_chart hκ i := by
  refine ContinuousMap.ext fun u => Subtype.ext ?_
  change planted κ i (circlePoint u) = planted κ i (straighten.symm (radius * u, 0))
  refine congrArg (planted κ i) (Prod.ext ?_ ?_)
  · ext j
    fin_cases j <;> simp [circlePoint, straighten]
  · simp [circlePoint, straighten, height]

end Published2.Links.ArchMeridian
