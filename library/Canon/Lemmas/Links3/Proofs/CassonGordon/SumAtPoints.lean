/-
Two manifolds glued along the ends at paired points are their connected sum at these points.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.CornerGluing
import Canon.Published3.Topology.SumAtPoints

/-!
# Gluing at paired points is a connected sum at several points

The pairing construction for the invariants of Casson and Gordon takes the marked points out of two
manifolds and glues the ends that appear there.  In the coordinates `e^t u` of the ends the gluing
is the inversion, so the result is the connected sum at the marked points.

## Main results

* `Published3.Links.SumAtPoints.isSumAtPoints_pairGluing`: the glued space is the connected sum.
-/

open CassonGordon Manifold Metric Set Topology
open FurtherProofs.RationalSurgery.CassonGordon

noncomputable section

namespace Published3.Links.SumAtPoints

/-- The space as an open ball. -/
def shrinkHomeomorph {r : ℝ} (hr : 0 < r) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) where
  toFun := shrink r
  invFun := stretch r
  source := univ
  target := ball 0 r
  map_source' v _ := by
    have h : (0 : ℝ) < 1 + ‖v‖ := by positivity
    rw [mem_ball_zero_iff, shrink, norm_smul, Real.norm_of_nonneg (div_pos hr h).le,
      div_mul_eq_mul_div, div_lt_iff₀ h]
    linarith
  map_target' _ _ := mem_univ _
  left_inv' v _ := by
    by_cases h : v = 0
    · simp [h, shrink, stretch]
    · exact stretch_shrink hr h
  right_inv' w hw := by
    by_cases h : w = 0
    · simp [h, shrink, stretch]
    · exact shrink_stretch ⟨w, mem_puncturedBall.2 ⟨mem_ball_zero_iff.1 hw, h⟩⟩
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := ((continuous_const.div (continuous_const.add continuous_norm)
    fun v => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)).ne').smul
      continuous_id).continuousOn
  continuousOn_invFun := ((continuous_const.sub continuous_norm).continuousOn.inv₀
    fun w hw => (sub_pos.2 (mem_ball_zero_iff.1 hw)).ne').smul continuousOn_id

section Marked

variable {Γ P ι : Type} [CommGroup Γ] [TopologicalSpace P] [MulAction Γ P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] (C : CornerData Γ P ι)

/-- The ball around a marked point, as an image of the whole space. -/
def markedBall (q : ι) (v : EuclideanSpace ℝ (Fin 4)) : P := (C.chart q).symm (shrink C.radius v)

/-- The centre of the ball is the marked point. -/
theorem markedBall_zero (q : ι) : markedBall C q 0 = C.centre q := by
  rw [markedBall, shrink, smul_zero, ← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q)]

/-- The ball lies in the chart. -/
theorem shrink_mem_target (q : ι) (v : EuclideanSpace ℝ (Fin 4)) :
    shrink C.radius v ∈ (C.chart q).target :=
  C.closedBall_subset q <|
    ball_subset_closedBall ((shrinkHomeomorph C.radius_pos).map_source trivial)

/-- The ball in polar coordinates. -/
theorem markedBall_polarPoint (q : ι)
    (p : RotSphere (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) × ℝ) :
    markedBall C q (polarPoint p) = (C.chart q).symm (linkBall C.radius_pos p) :=
  congrArg _ (shrink_polarPoint C.radius_pos p)

/-- The ball around a marked point is open. -/
theorem isOpenEmbedding_markedBall (q : ι) : IsOpenEmbedding (markedBall C q) :=
  ((shrinkHomeomorph C.radius_pos).trans (C.chart q).symm).isOpenEmbedding <|
    eq_univ_of_forall fun v => ⟨trivial, shrink_mem_target C q v⟩

/-- The balls are disjoint. -/
theorem disjoint_markedBall {q q' : ι} (h : q ≠ q') :
    Disjoint (range (markedBall C q)) (range (markedBall C q')) :=
  (C.disjoint h).mono (range_subset_iff.2 fun v => (C.chart q).map_target (shrink_mem_target C q v))
    (range_subset_iff.2 fun v => (C.chart q').map_target (shrink_mem_target C q' v))

variable [T2Space P] [Finite ι]

/-- The space without the centres of the balls is the space without the marked points. -/
def puncturedHomeomorph : {x // ∀ q, x ≠ markedBall C q 0} ≃ₜ C.Punctured :=
  (Homeomorph.refl P).subtype fun x => by
    simp [markedBall_zero, CornerData.puncture, eq_comm]

end Marked

variable {Γ₁ Γ₂ P₁ P₂ ι : Type} [CommGroup Γ₁] [CommGroup Γ₂]
  [TopologicalSpace P₁] [T2Space P₁] [MulAction Γ₁ P₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P₁]
  [TopologicalSpace P₂] [T2Space P₂] [MulAction Γ₂ P₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P₂]
  [Finite ι] [Nonempty ι] (C₁ : CornerData Γ₁ P₁ ι) (C₂ : CornerData Γ₂ P₂ ι)

/-- The space glued along the ends at the marked points is the connected sum at these points. -/
theorem isSumAtPoints_pairGluing : IsSumAtPoints (markedBall C₁) (markedBall C₂)
    ((pairGluing C₁ C₂).inl ∘ puncturedHomeomorph C₁)
    ((pairGluing C₁ C₂).inr ∘ puncturedHomeomorph C₂) where
  isOpenEmbedding_left := isOpenEmbedding_markedBall C₁
  isOpenEmbedding_right := isOpenEmbedding_markedBall C₂
  disjoint_left _ _ := disjoint_markedBall C₁
  disjoint_right _ _ := disjoint_markedBall C₂
  isOpenEmbedding_inl :=
    (pairGluing C₁ C₂).isOpenEmbedding_inl.comp (puncturedHomeomorph C₁).isOpenEmbedding
  isOpenEmbedding_inr :=
    (pairGluing C₁ C₂).isOpenEmbedding_inr.comp (puncturedHomeomorph C₂).isOpenEmbedding
  union_range := by
    rw [(puncturedHomeomorph C₁).surjective.range_comp,
      (puncturedHomeomorph C₂).surjective.range_comp]
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨x | y, rfl⟩ := (pairGluing C₁ C₂).surjective_proj z
    exacts [.inl ⟨x, rfl⟩, .inr ⟨y, rfl⟩]
  eq_iff x y := by
    constructor
    · intro h
      obtain ⟨⟨l, t⟩, hx, hy⟩ := exists_of_inl_eq_inr h
      refine ⟨Sheets.index l, polarPoint (Sheets.proj l, -t), ?_, ?_⟩
      · rw [markedBall_polarPoint]
        exact (congrArg Subtype.val hx).symm
      · rw [inversion_polarPoint, markedBall_polarPoint]
        exact (congrArg Subtype.val hy).symm
    · rintro ⟨q, v, hx, hy⟩
      obtain ⟨⟨u, t⟩, rfl⟩ := exists_polarPoint_eq
        (R := (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))))
        (fun h => x.2 q (hx.trans (congrArg _ h)))
      rw [markedBall_polarPoint] at hx
      rw [inversion_polarPoint, markedBall_polarPoint] at hy
      have h := inl_end (ha := C₁.isOpenEmbedding_sphereEnd) (hb := C₂.isOpenEmbedding_sphereEnd)
        (Sheets.mk q u, -t)
      refine Eq.trans (congrArg (pairGluing C₁ C₂).inl (Subtype.ext ?_))
        (h.trans (congrArg (pairGluing C₁ C₂).inr (Subtype.ext ?_)))
      · rw [C₁.sphereEnd_mk, neg_neg]
        exact hx
      · rw [flipLine, C₂.sphereEnd_mk, neg_neg]
        exact hy.symm

end Published3.Links.SumAtPoints
