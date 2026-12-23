/-
Pushing a point of an open connected piece of a level plane of `ℝ³` to another point of the
piece.
-/
import Canon.Lemmas.Analysis.SmoothPush
import Canon.Lemmas.Knot.LevelCircle
import Canon.Lemmas.Knot.SeifertLevelSet

/-!
# Pushing a point inside a level plane

If `Ω` is an open connected set of the complex coordinate of the plane `x₀ = a` of `ℝ³`, any
point of the piece `levelPoint a '' Ω` is carried to any other by a smooth injective map of `ℝ³`
with positive Jacobian determinant which keeps the first coordinate of every point, and which is
the identity off a compact set that lies in a given neighbourhood of the piece and meets the
plane only in the piece (`Knot.exists_levelPush`).  The map is a composite of pushes along
segments of the plane.
-/

open scoped ContDiff Topology Manifold
open Set Metric

namespace Knot

/-- The segment between two points of a level plane consists of the points of the plane over the
segment between their complex coordinates. -/
theorem segment_levelPoint_subset (a : ℝ) (z z' : ℂ) :
    segment ℝ (levelPoint a z) (levelPoint a z') ⊆ levelPoint a '' segment ℝ z z' := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨s • z + t • z', ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
  ext i
  fin_cases i
  · show a = s * a + t * a
    rw [← add_mul, hst, one_mul]
  · simp [levelPoint]
  · simp [levelPoint]

/-- **Pushing along a segment of a level plane.**  If the segment between two points with the
same first coordinate lies in the open set `W`, some smooth injective map of `ℝ³` with positive
Jacobian determinant takes the first point to the second, keeps the first coordinate of every
point, and is the identity off a compact subset of `W` which it maps into itself. -/
theorem exists_push_of_segment {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    {p q : EuclideanSpace ℝ (Fin 3)} (hpq : p 0 = q 0) (hseg : segment ℝ p q ⊆ W) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Set (EuclideanSpace ℝ (Fin 3))), ContDiff ℝ ∞ Ψ ∧ Function.Injective Ψ ∧
      (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y 0 = y 0) ∧ IsCompact K ∧ K ⊆ W ∧
      (∀ y, y ∉ K → Ψ y = y) ∧ (∀ y ∈ K, Ψ y ∈ K) ∧ Ψ p = q := by
  obtain ⟨K, T, hK, hKW, hT, hTp⟩ := SmoothPush.exists_isPush_segment hW hseg
  refine ⟨T, K, hT.contDiff, T.injective, hT.det_pos, fun y => ?_, hK, hKW, hT.eq_self,
    fun y hy => ?_, hTp⟩
  · have h := hT.apply_eq
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (by simp [hpq]) y
    simpa using h
  · by_contra h
    have h1 : T (T y) = T y := hT.eq_self _ h
    rw [T.injective h1] at h
    exact h hy

/-- **Pushing a point inside a level plane.**  Let `Ω` be an open connected set of the complex
coordinate of the plane `x₀ = a` of `ℝ³` and `V` an open set containing the piece
`levelPoint a '' Ω` of the plane.  Any point of the piece is taken to any other by a smooth
injective map `Ψ` of `ℝ³` with positive Jacobian determinant which preserves the plane and the
half-space below it, and which is the identity off a compact set `K`, mapped into itself, that
lies in `V` and meets the plane only in the piece. -/
theorem exists_levelPush {a : ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hΩV : ∀ z ∈ Ω, levelPoint a z ∈ V)
    {z₀ z₁ : ℂ} (h₀ : z₀ ∈ Ω) (h₁ : z₁ ∈ Ω) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Set (EuclideanSpace ℝ (Fin 3))), ContDiff ℝ ∞ Ψ ∧ Function.Injective Ψ ∧
      (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y 0 < a ↔ y 0 < a) ∧ (∀ y, Ψ y 0 = a ↔ y 0 = a) ∧
      IsCompact K ∧ K ⊆ V ∩ {y | y 0 = a → planeCoord y ∈ Ω} ∧ (∀ y, y ∉ K → Ψ y = y) ∧
      (∀ y ∈ K, Ψ y ∈ K) ∧ Ψ (levelPoint a z₀) = levelPoint a z₁ := by
  set W : Set (EuclideanSpace ℝ (Fin 3)) := V ∩ {y | y 0 = a → planeCoord y ∈ Ω} with hW
  have hWo : IsOpen W := by
    have h1 : {y : EuclideanSpace ℝ (Fin 3) | y 0 = a → planeCoord y ∈ Ω} =
        {y : EuclideanSpace ℝ (Fin 3) | y 0 ≠ a} ∪ planeCoord ⁻¹' Ω := by
      ext y
      constructor
      · intro h
        by_cases hy : y 0 = a
        · exact Or.inr (h hy)
        · exact Or.inl hy
      · rintro (h | h) hy
        · exact absurd hy h
        · exact h
    rw [hW, h1]
    exact hV.inter ((isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 3)).continuous
      continuous_const).union (hΩ.preimage continuous_planeCoord))
  have hΩW : ∀ z ∈ Ω, levelPoint a z ∈ W := fun z hz =>
    ⟨hΩV z hz, fun _ => by rw [planeCoord_levelPoint]; exact hz⟩
  -- the relation `z'` is reached from `z`, with the first coordinate of every point kept
  let P : ℂ → ℂ → Prop := fun z z' =>
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Set (EuclideanSpace ℝ (Fin 3))), ContDiff ℝ ∞ Ψ ∧ Function.Injective Ψ ∧
      (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y 0 = y 0) ∧ IsCompact K ∧ K ⊆ W ∧
      (∀ y, y ∉ K → Ψ y = y) ∧ (∀ y ∈ K, Ψ y ∈ K) ∧ Ψ (levelPoint a z) = levelPoint a z'
  have hloc : ∀ x ∈ Ω, ∀ᶠ y in 𝓝[Ω] x, P x y ∧ P y x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
    have hseg : ∀ z ∈ ball x ε, ∀ z' ∈ ball x ε, P z z' := by
      intro z hz z' hz'
      have h1 : segment ℝ (levelPoint a z) (levelPoint a z') ⊆ W := by
        refine (segment_levelPoint_subset a z z').trans ?_
        rintro _ ⟨w, hw, rfl⟩
        exact hΩW w (hball ((convex_ball x ε).segment_subset hz hz' hw))
      exact exists_push_of_segment hWo rfl h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)] with y hy
    exact ⟨hseg x (mem_ball_self hε) y hy, hseg y hy x (mem_ball_self hε)⟩
  have htrans : ∀ x y z, x ∈ Ω → y ∈ Ω → z ∈ Ω → P x y → P y z → P x z := by
    rintro x y z - - - ⟨Ψ₁, K₁, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      ⟨Ψ₂, K₂, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    refine ⟨Ψ₂ ∘ Ψ₁, K₁ ∪ K₂, g1.comp h1, g2.comp h2, fun y => ?_, fun y => ?_, h5.union g5,
      union_subset h6 g6, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · have hd : fderiv ℝ (Ψ₂ ∘ Ψ₁) y = (fderiv ℝ Ψ₂ (Ψ₁ y)).comp (fderiv ℝ Ψ₁ y) :=
        fderiv_comp y ((g1.differentiable (by simp)) _) ((h1.differentiable (by simp)) y)
      rw [hd]
      show 0 < LinearMap.det (((fderiv ℝ Ψ₂ (Ψ₁ y)).comp (fderiv ℝ Ψ₁ y) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (g3 _) (h3 _)
    · show Ψ₂ (Ψ₁ y) 0 = y 0
      rw [g4, h4]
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
    · show Ψ₂ (Ψ₁ (levelPoint a x)) = levelPoint a z
      rw [h9, g9]
  obtain ⟨Ψ, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc.induction₂' P hloc htrans h₀ h₁
  exact ⟨Ψ, K, h1, h2, h3, fun y => by rw [h4], fun y => by rw [h4], h5, h6, h7, h8, h9⟩

end Knot
