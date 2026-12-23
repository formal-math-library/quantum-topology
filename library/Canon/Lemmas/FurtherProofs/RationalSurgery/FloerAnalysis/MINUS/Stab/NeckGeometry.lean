/-
The regions of a long neck.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The regions of a long neck

For a coordinate divided by `l` and `4 l ≤ ρ < 4` a point of the model is inside the circle
`‖ζ‖ = ρ`, on it, or the image of a point of the surface outside it.  The tuples on which the
split path at `ρ` is a product are those with one point inside and the others outside.

## Main results

* `FloerAnalysis.Stab.IsShrunkCoordinate.oldMap_mem_closure_innerSide_iff`: the closed side.
* `FloerAnalysis.Stab.IsShrunkCoordinate.mem_outerPiece_source`: the outer piece.
* `FloerAnalysis.Stab.IsShrunkCoordinate.cases_innerSide`: the cases.
* `FloerAnalysis.Stab.mem_splitChart_target_iff`: the product tuples.
* `FloerAnalysis.Stab.IsShrunkCoordinate.isPreconnected_neckBand`: bands are connected.
-/

open Set Metric Topology Filter SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l ρ : ℝ} (hc : IsShrunkCoordinate c c₀ l)

include hc in
/-- A point off the closed disc of radius `l / 4` is on the old piece. -/
theorem IsShrunkCoordinate.mem_oldMap_source {x : X}
    (hx : ¬ (x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ ≤ l / 4)) : x ∈ (oldMap c).source := by
  rw [oldMap_source]
  rintro ⟨w, hw, rfl⟩
  have hwt : w ∈ (c.coord 0).target := by
    rw [hc.target]; exact closedBall_subset_ball (by norm_num) hw
  have hs := (c.coord 0).map_target hwt
  refine hx ⟨((hc.mem_source _).1 hs).1, ?_⟩
  rw [hc.coord_eq _ hs, (c.coord 0).right_inv hwt, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc.pos.le]
  rw [mem_closedBall_zero_iff] at hw
  nlinarith [hc.pos]

include hc in
/-- **The closed side**, on the old piece. -/
theorem IsShrunkCoordinate.oldMap_mem_closure_innerSide_iff [CompactSpace X] (hρ : 4 * l ≤ ρ)
    (hρ4 : ρ < 4) {x : X} (hx : x ∈ (oldMap c).source) :
    oldMap c x ∈ closure (innerSide c c₀ ρ) ↔
      x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ ≤ ρ := by
  constructor
  · intro h
    rw [closure_eq_self_union_frontier] at h
    rcases h with h | h
    · exact ⟨((hc.oldMap_mem_innerSide_iff hρ hx).1 h).1,
        ((hc.oldMap_mem_innerSide_iff hρ hx).1 h).2.le⟩
    · obtain ⟨y, ⟨hy, hy₀, hyρ⟩, hye⟩ := hc.frontier_innerSide hρ hρ4 h
      obtain rfl := (oldMap c).injOn hy hx hye
      exact ⟨hy₀, (mem_sphere_zero_iff_norm.1 hyρ).le⟩
  · rintro ⟨hx₀, hle⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure ((hc.oldMap_mem_innerSide_iff hρ hx).2 ⟨hx₀, hlt⟩)
    set ζ := c₀.coord 0 x with hζ
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by linarith [hc.pos]) hρ
    set γ : ℝ → ModelSurface c := fun s => oldMap c ((c₀.coord 0).symm (s • ζ)) with hγ
    have hζt : ζ ∈ (c₀.coord 0).target := (c₀.coord 0).map_source hx₀
    have h1 : ContinuousAt γ 1 := by
      have hs : ContinuousAt (fun s : ℝ => (c₀.coord 0).symm (s • ζ)) 1 := by
        refine ContinuousAt.comp (g := (c₀.coord 0).symm) ?_ (by fun_prop)
        exact (c₀.coord 0).continuousAt_symm (by simpa using hζt)
      refine ContinuousAt.comp (g := oldMap c) ?_ hs
      exact (oldMap c).continuousAt (by simpa [hζ, (c₀.coord 0).left_inv hx₀] using hx)
    have hval : γ 1 = oldMap c x := by
      simp [hγ, hζ, (c₀.coord 0).left_inv hx₀]
    rw [← hval]
    refine h1.continuousWithinAt.mem_closure (s := Ico (1 / 2 : ℝ) 1) ?_ fun s hs => ?_
    · rw [closure_Ico (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      norm_num
    · have hn : ‖s • ζ‖ = s * ρ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1]), heq]
      have hst : s • ζ ∈ (c₀.coord 0).target := by
        rw [hc.target₀, mem_ball_zero_iff, hn]; nlinarith [hs.2]
      have hsrc := (c₀.coord 0).map_target hst
      have hnorm : ‖c₀.coord 0 ((c₀.coord 0).symm (s • ζ))‖ = s * ρ := by
        rw [(c₀.coord 0).right_inv hst, hn]
      have hold : (c₀.coord 0).symm (s • ζ) ∈ (oldMap c).source :=
        hc.mem_oldMap_source fun h => by nlinarith [h.2, hnorm, hs.1, hc.pos]
      exact (hc.oldMap_mem_innerSide_iff hρ hold).2 ⟨hsrc, by rw [hnorm]; nlinarith [hs.2]⟩

include hc in
/-- **The outer piece** is the surface outside the closed disc of radius `ρ`. -/
theorem IsShrunkCoordinate.mem_outerPiece_source [CompactSpace X] (hρ : 4 * l ≤ ρ) (hρ4 : ρ < 4)
    {x : X} : x ∈ (outerPiece c c₀ ρ).source ↔
      ¬ (x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ ≤ ρ) := by
  rw [outerPiece, OpenPartialHomeomorph.trans_source]
  simp only [OpenPartialHomeomorph.ofSet_source, mem_inter_iff, mem_preimage, mem_compl_iff]
  constructor
  · exact fun ⟨hx, h⟩ h' => h ((hc.oldMap_mem_closure_innerSide_iff hρ hρ4 hx).2 h')
  · intro h
    have hx : x ∈ (oldMap c).source := hc.mem_oldMap_source fun h' =>
      h ⟨h'.1, h'.2.trans (by linarith [hc.pos])⟩
    exact ⟨hx, fun h' => h ((hc.oldMap_mem_closure_innerSide_iff hρ hρ4 hx).1 h')⟩

/-- The image of the outer piece is the complement of the closed side in the old piece. -/
theorem mem_outerPiece_target {y : ModelSurface c} :
    y ∈ (outerPiece c c₀ ρ).target ↔
      y ∉ closure (innerSide c c₀ ρ) ∧ y ∈ (oldMap c).target := by
  rw [outerPiece, OpenPartialHomeomorph.trans_target]
  simp [OpenPartialHomeomorph.ofSet_symm]

omit hc in
/-- A point off the side of the torus is on the old piece. -/
theorem exists_oldMap_of_notMem_innerSide {y : ModelSurface c}
    (hy : y ∉ innerSide c c₀ ρ) : ∃ x ∈ (oldMap c).source, oldMap c x = y := by
  rcases mem_oldMap_target_or c y with h | h
  · exact ⟨_, (oldMap c).map_target h, (oldMap c).right_inv h⟩
  · exact absurd (Or.inl h) hy

include hc in
/-- **The cases**: a point is inside or is the image of a point not inside. -/
theorem IsShrunkCoordinate.cases_innerSide (hρ : 4 * l ≤ ρ) (y : ModelSurface c) :
    y ∈ innerSide c c₀ ρ ∨ ∃ x ∈ (oldMap c).source, oldMap c x = y ∧
      ¬ (x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ < ρ) := by
  by_cases hy : y ∈ innerSide c c₀ ρ
  · exact Or.inl hy
  · obtain ⟨x, hx, rfl⟩ := exists_oldMap_of_notMem_innerSide hy
    exact Or.inr ⟨x, hx, rfl, fun h => hy ((hc.oldMap_mem_innerSide_iff hρ hx).2 h)⟩

omit hc in
/-- Membership of a point of the old piece in a band. -/
theorem oldMap_mem_neckBand_iff {a b : ℝ} {x : X} (hx : x ∈ (oldMap c).source) :
    oldMap c x ∈ neckBand c c₀ a b ↔
      x ∈ (c₀.coord 0).source ∧ a < ‖c₀.coord 0 x‖ ∧ ‖c₀.coord 0 x‖ < b := by
  constructor
  · rintro ⟨y, ⟨hy, hy₀, hyab⟩, hye⟩
    obtain rfl := (oldMap c).injOn hy hx hye
    exact ⟨hy₀, hyab⟩
  · exact fun h => ⟨x, ⟨hx, h.1, h.2⟩, rfl⟩

omit hc in
/-- Bands are open. -/
theorem isOpen_neckBand (a b : ℝ) : IsOpen (neckBand c c₀ a b) :=
  (oldMap c).isOpen_image_of_subset_source ((oldMap c).open_source.inter
    ((c₀.coord 0).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))) inter_subset_left

include hc in
/-- **Bands are connected.** -/
theorem IsShrunkCoordinate.isPreconnected_neckBand {a b : ℝ} (ha : l ≤ a) (hb : b ≤ 4) :
    IsPreconnected (neckBand c c₀ a b) := by
  set f : ℝ × ℝ → ModelSurface c := fun q =>
    oldMap c ((c₀.coord 0).symm (q.1 * Complex.exp (q.2 * Complex.I))) with hf
  have hn : ∀ q ∈ Ioo a b ×ˢ (univ : Set ℝ), ‖(q.1 : ℂ) * Complex.exp (q.2 * Complex.I)‖ = q.1 :=
    fun q hq => by
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (by linarith [hq.1.1, hc.pos])]
  have hmem : ∀ q ∈ Ioo a b ×ˢ (univ : Set ℝ),
      (q.1 : ℂ) * Complex.exp (q.2 * Complex.I) ∈ (c₀.coord 0).target := fun q hq => by
    rw [hc.target₀, mem_ball_zero_iff, hn q hq]; linarith [hq.1.2]
  have hsrc : ∀ q ∈ Ioo a b ×ˢ (univ : Set ℝ),
      (c₀.coord 0).symm (q.1 * Complex.exp (q.2 * Complex.I)) ∈ (oldMap c).source := fun q hq =>
    hc.mem_oldMap_source fun h => by
      rw [(c₀.coord 0).right_inv (hmem q hq), hn q hq] at h
      linarith [h.2, hq.1.1, hc.pos]
  have heq : neckBand c c₀ a b = f '' (Ioo a b ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨x, ⟨-, hx₀, h1, h2⟩, rfl⟩
      refine ⟨(‖c₀.coord 0 x‖, (c₀.coord 0 x).arg), ⟨⟨h1, h2⟩, mem_univ _⟩, ?_⟩
      simp only [hf, Complex.norm_mul_exp_arg_mul_I, (c₀.coord 0).left_inv hx₀]
    · rintro ⟨q, hq, rfl⟩
      exact (oldMap_mem_neckBand_iff (hsrc q hq)).2 ⟨(c₀.coord 0).map_target (hmem q hq),
        by rw [(c₀.coord 0).right_inv (hmem q hq), hn q hq]; exact hq.1⟩
  rw [heq]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image f ?_
  refine ((oldMap c).continuousOn.comp ?_ hsrc)
  exact (c₀.coord 0).continuousOn_symm.comp (by fun_prop) hmem

open Classical in
/-- **The product tuples**: one point in `W`, the others in the image of `f`. -/
theorem mem_splitChart_target_iff {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [Nonempty S'] {d : ℕ} (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W)
    (hd : Disjoint f.target W) {y : SymmetricProductSpace S' (d + 1)} :
    y ∈ (splitChart (d := d) f hW hd).target ↔
      (∀ a ∈ points y, a ∈ f.target ∪ W) ∧ (points y).countP (· ∈ W) = 1 := by
  constructor
  · intro hy
    obtain ⟨hxs, hW'⟩ := (mem_splitChart_source f hW hd).1 ((splitChart f hW hd).map_target hy)
    set q := (splitChart f hW hd).symm y
    have hpts : points y = q.2 ::ₘ (points q.1).map f := by
      rw [← (splitChart f hW hd).right_inv hy, coe_splitChart, points_gluePoint]
    have hno : ∀ a ∈ (points q.1).map f, a ∈ f.target ∧ a ∉ W := fun a ha => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      exact ⟨f.map_source (hxs x hx), disjoint_left.1 hd (f.map_source (hxs x hx))⟩
    rw [hpts]
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 ha with rfl | ha
      exacts [Or.inr hW', Or.inl (hno a ha).1]
    · rw [Multiset.countP_cons_of_pos _ hW', Multiset.countP_eq_zero.2 fun a ha => (hno a ha).2]
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨z, e⟩, rfl, hzU, heW⟩ := exists_eq_appendPoint h1 h2
    have hz : z ∈ (mapPoints d f).target := hzU
    rw [show appendPoint (z, e) = splitChart f hW hd ((mapPoints d f).symm z, e) from ?_]
    · exact (splitChart f hW hd).map_source
        ((mem_splitChart_source f hW hd).2 ⟨(mapPoints d f).map_target hz, heW⟩)
    · rw [splitChart_apply]
      exact congrArg (fun t => appendPoint (t, e)) ((mapPoints d f).right_inv hz).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
