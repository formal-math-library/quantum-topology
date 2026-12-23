/-
Lemmas only: linking forbids real lifts of angles on the parts of a sheet at the edge.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExterior
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceAngle
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.Windings
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet

/-!
# Loops in a sheet of a linked exterior

A closed and relatively open part of the sheet of a link exterior that reaches the edge contains
the whole parallel there.  If every component links another, the angle about that other one winds
along the parallel, so it has no real lift on the part.

## Main results

* `FloerLinks.GrigsbyNi.exists_no_lift_of_sheet`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- **No disc in a sheet at a linked component.** -/
theorem exists_no_lift_of_sheet {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    {P : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : Detection.IsLinkExterior L T.circleTube P φ)
    (hlink : ∀ i, ∃ j, j ≠ i ∧ L.sphereLinkingNumber j i ≠ 0) {Z : Set SphereThree}
    (hsub : Z ⊆ sheet P.height φ) (hclosed : IsClosed Z)
    (hopen : ∃ W, IsOpen W ∧ Z = sheet P.height φ ∩ W) {x : SphereThree} (hx : x ∈ Z)
    (h0 : P.height x = 0) :
    ∃ f : C(Z, Circle), ¬∃ Θ : C(Z, ℝ), ∀ y, Circle.exp (Θ y) = f y := by
  -- the point is on a parallel
  obtain ⟨i, z₀, rfl⟩ : ∃ i z₀, T.circleTube i (z₀, 1) = x := by
    by_cases h : ∀ i, x ∉ T.circleTube i '' (univ ×ˢ ball 0 2)
    · linarith [hX.one_le_height x h]
    · push Not at h
      obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h
      rw [mem_ball_zero_iff] at hw
      rw [hX.height_tube i z w hw] at h0
      have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
      have h1 := (hsub hx).2
      rw [hX.angle_tube i z w (by rw [hw1]; norm_num) hw, hw1, Complex.ofReal_one, div_one] at h1
      exact ⟨i, z, by rw [h1]⟩
  obtain ⟨j, hji, hl⟩ := hlink i
  have hc : Continuous fun z : Circle => T.circleTube i (z, 1) :=
    (T.isOpenEmbedding_circleTube i).continuous.comp (continuous_id.prodMk continuous_const)
  -- the part contains the parallel
  have hpar : ∀ z : Circle, T.circleTube i (z, 1) ∈ Z := by
    obtain ⟨W, hW, hZ⟩ := hopen
    have hs : ∀ z : Circle, T.circleTube i (z, 1) ∈ sheet P.height φ := fun z =>
      ⟨by rw [hX.height_tube i z 1 (by norm_num)]; norm_num,
        by rw [hX.angle_tube i z 1 (by norm_num) (by norm_num)]; norm_num⟩
    have hclopen : IsClopen ((fun z : Circle => T.circleTube i (z, 1)) ⁻¹' Z) :=
      ⟨hclosed.preimage hc, by
        rw [hZ, preimage_inter, show (fun z : Circle => T.circleTube i (z, 1)) ⁻¹'
          sheet P.height φ = univ from eq_univ_of_forall hs, univ_inter]
        exact hW.preimage hc⟩
    exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨z₀, hx⟩)
  -- the angle about the linked component
  obtain ⟨T₁, -, hT₁, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (subset_univ _)
  obtain ⟨θ, hθ, hdeg⟩ := Detection.exists_meridianAngle T₁ j
  have hZj : ∀ y ∈ Z, y ∈ (range (L j))ᶜ := fun y hy hj => by
    have hs : y ∈ P.side := (hsub hy).1
    rw [hX.side_eq] at hs
    rw [← T.range_circleTube_core j] at hj
    obtain ⟨u, hu⟩ := hj
    exact hs (mem_iUnion.2 ⟨j, (u, 0), ⟨trivial, mem_ball_self one_pos⟩, hu⟩)
  refine ⟨⟨fun y => θ y, hθ.comp_continuous continuous_subtype_val fun y => hZj y y.2⟩,
    fun ⟨Θ, hΘ⟩ => hl ?_⟩
  refine SkeinStructure.NullType.sphereLinkingNumber_eq_degree hji (T₁.componentTube j)
    (fun _ p => hT₁ j p) hθ (fun f hf => hdeg f fun u => ?_) fun g hg => ?_
  · rw [hf, ← Circle.exp_zero, T₁.circleTube_exp]
    rfl
  · let p : C(Circle, Circle) :=
      ⟨fun z => θ (T.circleTube i (z, 1)), hθ.comp_continuous hc fun z => hZj _ (hpar z)⟩
    have hp : Circle.degree p = 0 := by
      refine degree_eq_of_eq_zpow_mul_exp (l := 0) (Λ := fun z => Θ ⟨_, hpar z⟩)
        (Θ.continuous.comp (hc.subtype_mk _)) fun z => ?_
      rw [zpow_zero, one_mul, hΘ]
      rfl
    rw [← hp]
    refine (Circle.degree_eq_of_homotopic (g := g) ⟨{
      toFun := fun q => θ (T.circleTube i (q.2, (((1 : ℝ) - q.1 : ℝ) : ℂ)))
      continuous_toFun := hθ.comp_continuous
        ((T.isOpenEmbedding_circleTube i).continuous.comp (by fun_prop))
        fun q => circleTube_mem_compl_range T q.2 (.inl hji)
      map_zero_left := fun u => by simp [p]
      map_one_left := fun u => ?_ }⟩).symm
    rw [hg]
    show θ (T.circleTube i (u, _)) = θ (L i _)
    rw [← T.core]
    simp [Knot.Tube.circleTube]

end FloerLinks.GrigsbyNi

end
