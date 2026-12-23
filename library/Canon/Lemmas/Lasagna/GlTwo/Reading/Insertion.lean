/-
The region and the equations of an inserted diagram.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.DiagramRegion
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer

/-!
# An inserted diagram near its two parts

When a diagram `D₁` is inserted into the ball `φ` of a diagram `D₂`, the ball carries region and
surface of `D₁` into those of the result, and the region of `D₂` lies in the new region, where the
new surface is that of `D₂`.  So equations of the new surface restrict to equations of both parts.

## Main definitions and results

* `Lasagna.GlTwo.mem_insertion_iff`, `Lasagna.GlTwo.mem_insertion_iff_of_mem_region`: the surface.
* `Lasagna.GlTwo.equation_inner`, `Lasagna.GlTwo.equation_outer`: the equations.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The parametrisation of a ball has positive Jacobian near the closed ball. -/
theorem det_fderiv_ball_pos (b : Ball (Manifold.Orientation.euclidean 4)) :
    ∃ U : Set E4, IsOpen U ∧ closedBall 0 1 ⊆ U ∧ ContDiffOn ℝ ∞ b.toFun U ∧ InjOn b.toFun U ∧
      ∀ y ∈ U, 0 < LinearMap.det (fderiv ℝ b.toFun y).toLinearMap := by
  obtain ⟨U, hU, hUc, hb, hinj, hpres, -⟩ := b.exists_open'
  exact ⟨U, hU, hUc, contMDiffOn_iff_contDiffOn.1 hb, hinj,
    fun y hy => det_fderiv_pos_of_euclidean_preservesAt (hpres y hy)⟩

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}
  (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)

omit [Finite ι₁] in
/-- The parametrisation of a ball is injective on the closed ball. -/
theorem eq_of_ball_eq (b : Ball (Manifold.Orientation.euclidean 4)) {y y' : E4}
    (hy : y ∈ closedBall (0 : E4) 1) (hy' : y' ∈ closedBall (0 : E4) 1)
    (he : b.toFun y = b.toFun y') : y = y' := by
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := b.exists_open'
  exact hinj (hUc hy) (hUc hy') he

include h in
/-- The ball carries exactly the inner surface into the new one. -/
theorem mem_insertion_iff {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    (D₂.ball none).toFun y ∈ D.surface.carrier ↔ y ∈ D₁.surface.carrier := by
  rw [h.2.2.1]
  constructor
  · rintro (h2 | ⟨y', hy', he⟩)
    · obtain ⟨u, hu, he⟩ := (D₂.inter_image' none).subset ⟨h2, y, hy, rfl⟩
      obtain rfl := eq_of_ball_eq _ (sphere_subset_closedBall u.2) hy he
      exact (D₁.crosses_standard'.1.symm.subset ⟨u, hu, rfl⟩).1
    · exact eq_of_ball_eq _ (D₁.carrier_subset' hy') hy he ▸ hy'
  · exact fun h1 => Or.inr ⟨y, h1, rfl⟩

include h in
/-- In the region of the outer diagram the new surface is the outer one. -/
theorem mem_insertion_iff_of_mem_region {x : E4} (hx : x ∈ diagramRegion D₂) :
    x ∈ D.surface.carrier ↔ x ∈ D₂.surface.carrier := by
  rw [h.2.2.1]
  refine ⟨?_, Or.inl⟩
  rintro (h2 | ⟨y, hy, rfl⟩)
  · exact h2
  · have h1 : ‖y‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 (D₁.carrier_subset' hy))
      (not_lt.1 fun hlt => hx.2 (mem_iUnion.2 ⟨none, y, mem_ball_zero_iff.2 hlt, rfl⟩))
    obtain ⟨u, hu, he⟩ := D₁.crosses_standard'.1.subset
      ⟨hy, ⟨y, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    obtain rfl : (u : E4) = y := he
    exact ((D₂.inter_image' none).symm.subset ⟨u, hu, rfl⟩).1

include h in
/-- The ball carries the inner region into the new one. -/
theorem mem_region_inner {y : E4} (hy : y ∈ diagramRegion D₁) :
    (D₂.ball none).toFun y ∈ diagramRegion D := by
  have hmem : (D₂.ball none).toFun y ∈ (D₂.ball none).image := ⟨y, hy.1, rfl⟩
  refine ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (D₂.image_subset' none hmem)).le,
    fun hm => ?_⟩
  obtain ⟨i | j, q, hq, he⟩ := mem_iUnion.1 hm
  · rw [h.1 i q (ball_subset_closedBall hq)] at he
    have hin := D₁.image_subset' i ⟨q, ball_subset_closedBall hq, rfl⟩
    exact hy.2 (mem_iUnion.2 ⟨i, q, hq,
      eq_of_ball_eq _ (ball_subset_closedBall hin) hy.1 he⟩)
  · rw [h.2.1 j q (ball_subset_closedBall hq)] at he
    exact Set.disjoint_left.1 (D₂.disjoint' (Option.some_ne_none j)) ⟨q, ball_subset_closedBall hq,
      he⟩ hmem

include h in
/-- The outer region lies in the new one. -/
theorem region_subset_insertion : diagramRegion D₂ ⊆ diagramRegion D := by
  rintro x ⟨hx1, hx2⟩
  refine ⟨hx1, fun hm => hx2 (mem_iUnion.2 ?_)⟩
  obtain ⟨i | j, q, hq, rfl⟩ := mem_iUnion.1 hm
  · rw [h.1 i q (ball_subset_closedBall hq)]
    exact ⟨none, _, D₁.image_subset' i ⟨q, ball_subset_closedBall hq, rfl⟩, rfl⟩
  · rw [h.2.1 j q (ball_subset_closedBall hq)]
    exact ⟨some j, q, hq, rfl⟩

include h in
/-- Equations of the new surface are equations of the outer one. -/
theorem equation_outer {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation D.surface (diagramRegion D) U g) :
    IsSurfaceEquation D₂.surface (diagramRegion D₂) U g where
  isOpen := hg.isOpen
  contDiffOn := hg.contDiffOn
  mem_iff y hy := (mem_insertion_iff_of_mem_region h hy.2).symm.trans
    (hg.mem_iff y ⟨hy.1, region_subset_insertion h hy.2⟩)
  surjective y hy hyS := hg.surjective y hy (h.2.2.1 ▸ Or.inl hyS)
  tangent p hp := hg.tangent p (h.2.2.2.1 ▸ Or.inl hp)
  positive p hp := hg.positive p (h.2.2.2.1 ▸ Or.inl hp)

include h in
/-- Equations of the new surface pull back along the ball to equations of the inner one. -/
theorem equation_inner {U U₀ : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation D.surface (diagramRegion D) U g) (hU₀ : IsOpen U₀)
    (hs : ContDiffOn ℝ ∞ (D₂.ball none).toFun U₀)
    (hdet : ∀ y ∈ U₀, 0 < LinearMap.det (fderiv ℝ (D₂.ball none).toFun y).toLinearMap) :
    IsSurfaceEquation D₁.surface (diagramRegion D₁) (U₀ ∩ (D₂.ball none).toFun ⁻¹' U)
      (g ∘ (D₂.ball none).toFun) := by
  set φ := (D₂.ball none).toFun with hφ
  have hd : ∀ y ∈ U₀ ∩ φ ⁻¹' U, ∀ v, fderiv ℝ (g ∘ φ) y v = fderiv ℝ g (φ y) (fderiv ℝ φ y v) :=
    fun y hy v => by
      rw [fderiv_comp y ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hy.2)).differentiableAt
        (by simp)) ((hs.contDiffAt (hU₀.mem_nhds hy.1)).differentiableAt (by simp))]
      rfl
  have hfr : ∀ p ∈ D₁.surface.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) φ) (tangentMap (𝓡 4) (𝓡 4) φ) p ∈ D.surface.frames :=
    fun p hp => h.2.2.2.1 ▸ Or.inr ⟨p, hp, rfl⟩
  have hvec : ∀ v : TangentBundle (𝓡 4) E4,
      vec (tangentMap (𝓡 4) (𝓡 4) φ v) = fderiv ℝ φ v.proj (vec v) := fun v => by
    show (mfderiv (𝓡 4) (𝓡 4) φ v.proj v.2 : E4) = _
    rw [mfderiv_eq_fderiv]
    rfl
  have hproj : ∀ p ∈ D₁.surface.frames, p.1.proj = p.2.proj :=
    fun _ hp => (proj_eq_of_mem_frames D₁.surface hp).symm
  refine ⟨hs.continuousOn.isOpen_inter_preimage hU₀ hg.isOpen,
    hg.contDiffOn.comp (hs.mono inter_subset_left) fun y hy => hy.2,
    fun y hy => (mem_insertion_iff h hy.2.1).symm.trans
      (hg.mem_iff _ ⟨hy.1.2, mem_region_inner h hy.2⟩),
    fun y hy hyS z => ?_, fun p hp hpU => ?_, fun p hp hpU a b ha hb => ?_⟩
  · obtain ⟨v, hv⟩ := hg.surjective _ hy.2 (h.2.2.1 ▸ Or.inr ⟨y, hyS, rfl⟩) z
    obtain ⟨u, hu⟩ := (LinearMap.range_eq_top.1 ((LinearMap.isUnit_iff_range_eq_top _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (hdet y hy.1).ne'.isUnit))) v
    refine ⟨u, ?_⟩
    rw [hd y hy]
    exact (congrArg _ hu).trans hv
  · obtain ⟨h1, h2⟩ := hg.tangent _ (hfr p hp) hpU.2
    change fderiv ℝ g (φ p.1.proj) (vec (tangentMap (𝓡 4) (𝓡 4) φ p.1)) = 0 at h1
    change fderiv ℝ g (φ p.1.proj) (vec (tangentMap (𝓡 4) (𝓡 4) φ p.2)) = 0 at h2
    rw [hvec] at h1 h2
    rw [← hproj p hp] at h2
    exact ⟨(hd _ hpU _).trans h1, (hd _ hpU _).trans h2⟩
  · rw [hd _ hpU] at ha hb
    have hpos : 0 < frameDet (spaceTime (vec (tangentMap (𝓡 4) (𝓡 4) φ p.1)))
        (spaceTime (vec (tangentMap (𝓡 4) (𝓡 4) φ p.2)))
        (spaceTime (fderiv ℝ φ p.1.proj a)) (spaceTime (fderiv ℝ φ p.1.proj b)) :=
      hg.positive _ (hfr p hp) hpU.2 _ _ ha hb
    rw [hvec, hvec, ← hproj p hp, frameDet_spaceTime_map] at hpos
    exact (mul_pos_iff_of_pos_left (hdet _ hpU.1)).1 hpos

end Lasagna.GlTwo

end
