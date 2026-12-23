/-
Pushing points along the two sides of a level curve of a smooth sphere, and inside a level disc.
-/
import Canon.Lemmas.Jordan.Subdivision
import Canon.Lemmas.Knot.SmoothSphere
import Canon.Lemmas.Knot.SpanningLevelCurve
import Canon.Lemmas.Knot.SumPrinciple.BoxChart
import Canon.Lemmas.Knot.SumPrinciple.LevelPush

/-!
# Pushes beside and inside a level disc

A level disc is the closed cell, in a plane `x₀ = a` of `ℝ³`, of a Jordan curve of that plane.
This file moves points by smooth injective maps of `ℝ³` with positive Jacobian determinant in
two situations met when a sphere is compressed along such a disc.

## Main results

* `Knot.IsSmoothSphere.exists_sidePush`: two points of a smooth sphere, one in each of two
  disjoint connected pieces of the sphere away from the curve, are taken to two prescribed
  points of their pieces by one map which preserves the sphere and is the identity off a compact
  set that misses the level disc.
* `Knot.exists_discPush`: a point of the open level disc is taken to any other by a map which
  fixes a closed set missing the open disc pointwise and preserves the open disc, the plane and
  the half-space below the plane.
-/

open scoped ContDiff
open Set

namespace Knot

/-- The Jacobian determinant of a composite of two smooth maps of `ℝ³` with positive Jacobian
determinants is positive. -/
theorem det_fderiv_comp_pos {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ ∞ Ψ₁) (h₂ : ContDiff ℝ ∞ Ψ₂) (hd₁ : ∀ y, 0 < (fderiv ℝ Ψ₁ y).det)
    (hd₂ : ∀ y, 0 < (fderiv ℝ Ψ₂ y).det) (y : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (Ψ₂ ∘ Ψ₁) y).det := by
  have hd : fderiv ℝ (Ψ₂ ∘ Ψ₁) y = (fderiv ℝ Ψ₂ (Ψ₁ y)).comp (fderiv ℝ Ψ₁ y) :=
    fderiv_comp y ((h₂.differentiable (by simp)) _) ((h₁.differentiable (by simp)) y)
  rw [hd]
  show 0 < LinearMap.det (((fderiv ℝ Ψ₂ (Ψ₁ y)).comp (fderiv ℝ Ψ₁ y) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (hd₂ _) (hd₁ _)

/-- **Pushing two points on the two sides of a level curve.**  Let a Jordan curve lie in the
plane `x₀ = a`, with no point of the smooth sphere `S` over its inside.  Let `S ∩ O₁` and
`S ∩ O₂` be disjoint connected pieces of `S`, cut out by open sets `O₁`, `O₂` that miss the
curve.  Given points `p₀`, `p` of the first piece and `q₀`, `q` of the second, one smooth
injective map `Θ` of `ℝ³` with positive Jacobian determinant takes `p₀` to `p` and `q₀` to `q`,
preserves `S`, and is the identity off a compact set `K`, mapped into itself, that misses the
closed level disc of the curve. -/
theorem IsSmoothSphere.exists_sidePush {S O₁ O₂ : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    {γ : Circle → ℂ} (hS : IsSmoothSphere S) (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hc₁ : IsPreconnected (S ∩ O₁))
    (hc₂ : IsPreconnected (S ∩ O₂)) (hd : Disjoint (S ∩ O₁) (S ∩ O₂))
    (hγO : ∀ z ∈ range γ, levelPoint a z ∉ O₁ ∪ O₂)
    {p₀ p q₀ q : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ S ∩ O₁) (hp : p ∈ S ∩ O₁)
    (hq₀ : q₀ ∈ S ∩ O₂) (hq : q ∈ S ∩ O₂) :
    ∃ (Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Set (EuclideanSpace ℝ (Fin 3))), ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧
      (∀ y, 0 < (fderiv ℝ Θ y).det) ∧ (∀ y, Θ y ∈ S ↔ y ∈ S) ∧ IsCompact K ∧
      Disjoint K (levelPoint a '' Jordan.cell (range γ)) ∧ (∀ y, y ∉ K → Θ y = y) ∧
      (∀ y ∈ K, Θ y ∈ K) ∧ Θ p₀ = p ∧ Θ q₀ = q := by
  have hJ : Jordan.IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
  set D : Set (EuclideanSpace ℝ (Fin 3)) := levelPoint a '' Jordan.cell (range γ) with hD
  have hDc : IsClosed D := (hJ.isCompact_cell.image (continuous_levelPoint a)).isClosed
  -- the sphere meets the closed disc only along the curve, which the two open sets miss
  have hSD : ∀ y ∈ S, y ∈ O₁ ∪ O₂ → y ∉ D := by
    rintro _ hyS hyO ⟨z, hz | hz, rfl⟩
    · exact hin z hz hyS
    · exact hγO z hz hyO
  have hV₁ : IsOpen (O₁ \ D) := hO₁.sdiff hDc
  have hV₂ : IsOpen (O₂ \ D) := hO₂.sdiff hDc
  have hSV₁ : S ∩ (O₁ \ D) = S ∩ O₁ :=
    Subset.antisymm (inter_subset_inter_right S sdiff_subset)
      fun y hy => ⟨hy.1, hy.2, hSD y hy.1 (Or.inl hy.2)⟩
  have hSV₂ : S ∩ (O₂ \ D) = S ∩ O₂ :=
    Subset.antisymm (inter_subset_inter_right S sdiff_subset)
      fun y hy => ⟨hy.1, hy.2, hSD y hy.1 (Or.inr hy.2)⟩
  obtain ⟨Ψ₁, K₁, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_pointPush (S := S) hV₁ (fun y hy => hS.isSurfaceAt hy.1) (hSV₁ ▸ hc₁)
      (hSV₁ ▸ hp₀) (hSV₁ ▸ hp)
  obtain ⟨Ψ₂, K₂, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    exists_pointPush (S := S) hV₂ (fun y hy => hS.isSurfaceAt hy.1) (hSV₂ ▸ hc₂)
      (hSV₂ ▸ hq₀) (hSV₂ ▸ hq)
  -- the first push fixes `q₀` and the second fixes `p`, as the two pieces are disjoint
  have hq₀K : q₀ ∉ K₁ := fun h => disjoint_left.1 hd ⟨hq₀.1, (h6 h).1⟩ hq₀
  have hpK : p ∉ K₂ := fun h => disjoint_left.1 hd hp ⟨hp.1, (g6 h).1⟩
  refine ⟨Ψ₂ ∘ Ψ₁, K₁ ∪ K₂, g1.comp h1, g2.comp h2, det_fderiv_comp_pos h1 g1 h3 g3,
    fun y => ?_, h5.union g5, ?_, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
  · show Ψ₂ (Ψ₁ y) ∈ S ↔ y ∈ S
    rw [g4, h4]
  · exact disjoint_union_left.2
      ⟨disjoint_left.2 fun y hy hyD => (h6 hy).2 hyD,
        disjoint_left.2 fun y hy hyD => (g6 hy).2 hyD⟩
  · show Ψ₂ (Ψ₁ y) = y
    rw [h7 y fun h => hy (Or.inl h), g7 y fun h => hy (Or.inr h)]
  · show Ψ₂ (Ψ₁ y) ∈ K₁ ∪ K₂
    have hy1 : Ψ₁ y ∈ K₁ ∪ K₂ := by
      by_cases hyK : y ∈ K₁
      · exact Or.inl (h8 y hyK)
      · rw [h7 y hyK]
        exact hy
    by_cases hK2 : Ψ₁ y ∈ K₂
    · exact Or.inr (g8 _ hK2)
    · rw [g7 _ hK2]
      exact hy1
  · show Ψ₂ (Ψ₁ p₀) = p
    rw [h9, g7 p hpK]
  · show Ψ₂ (Ψ₁ q₀) = q
    rw [h7 q₀ hq₀K, g9]

/-- **Pushing a point inside a level disc.**  Let a Jordan curve lie in the plane `x₀ = a` of
`ℝ³` and let the closed set `S` have no point over the inside of the curve.  Any point of the
open level disc is taken to any other by a smooth injective map `Ψ` of `ℝ³` with positive
Jacobian determinant which fixes every point of `S`, preserves `S`, the open level disc, the
plane and the half-space below the plane. -/
theorem exists_discPush {S : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ} {γ : Circle → ℂ}
    (hS : IsClosed S) (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    {z₀ z₁ : ℂ} (h₀ : z₀ ∈ Jordan.inside (range γ)) (h₁ : z₁ ∈ Jordan.inside (range γ)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Ψ ∧
      Function.Injective Ψ ∧ (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y ∈ S, Ψ y = y) ∧
      (∀ y, Ψ y ∈ S ↔ y ∈ S) ∧
      (∀ y, Ψ y ∈ levelPoint a '' Jordan.inside (range γ) ↔
        y ∈ levelPoint a '' Jordan.inside (range γ)) ∧
      (∀ y, Ψ y 0 < a ↔ y 0 < a) ∧ (∀ y, Ψ y 0 = a ↔ y 0 = a) ∧
      Ψ (levelPoint a z₀) = levelPoint a z₁ := by
  obtain ⟨Ψ, K, h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ :=
    exists_levelPush (a := a) (Jordan.isOpen_inside (isCompact_range hγ).isClosed)
      (Jordan.isConnected_inside_range hγ hinj).isPreconnected hS.isOpen_compl hin h₀ h₁
  have hfix : ∀ y ∈ S, Ψ y = y := fun y hy => h8 y fun hK => (h7 hK).1 hy
  -- a point of the support in the plane lies over the inside of the curve
  have hK : ∀ y ∈ K, y 0 = a → y ∈ levelPoint a '' Jordan.inside (range γ) := fun y hy hya =>
    ⟨planeCoord y, (h7 hy).2 hya, by rw [← hya, levelPoint_planeCoord]⟩
  refine ⟨Ψ, h1, h2, h3, hfix, fun y => ⟨fun hy => ?_, fun hy => ?_⟩,
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩, h4, h5, h10⟩
  · by_cases hyK : y ∈ K
    · exact absurd hy (h7 (h9 y hyK)).1
    · rwa [h8 y hyK] at hy
  · rwa [hfix y hy]
  · by_cases hyK : y ∈ K
    · obtain ⟨z, -, hz⟩ := hy
      exact hK y hyK ((h5 y).1 (by rw [← hz, levelPoint_apply_zero]))
    · rwa [h8 y hyK] at hy
  · by_cases hyK : y ∈ K
    · obtain ⟨z, -, hz⟩ := hy
      exact hK (Ψ y) (h9 y hyK) ((h5 y).2 (by rw [← hz, levelPoint_apply_zero]))
    · rwa [h8 y hyK]

end Knot
