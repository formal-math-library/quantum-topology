import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Bands.Boundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Bands.SideMarking
import Mathlib.Algebra.Order.Ring.Star

/-!
# The cores in the standard surface

The band model is the complement of an open disc in the standard surface, its boundary chain
being the rim, and its cores are disjoint circles off the closed disc that do not separate the
standard surface.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands.disjoint_range_core`: the cores are
  disjoint.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands.exists_coreModel`: the model in the
  standard surface. -/

open Set Function Metric Topology Surface Surface.BandModel

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands

open _root_.FloerTheory.AbsoluteGrading.Bands

variable {g : ℕ}

/-- Different cores are disjoint. -/
theorem disjoint_range_core {i j : Fin g} (h : i ≠ j) :
    Disjoint (range (core g i)) (range (core g j)) := by
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
  have hne : j.rev ≠ i.rev := fun e => h (Fin.rev_injective e.symm)
  have e : ribbon g j.rev (z', middle) = ribbon g i.rev (z, middle) := congrArg Subtype.val hz'
  have key : ∀ (k : Fin g) {τ : ℝ}, chordSide g k (segPoint g k (middle : ℝ) τ) = 0 := fun k τ => by
    show chordSide g k (segPoint g k (1 / 2) τ) = 0
    rw [segPoint_half]
    exact (chordPoint_mem k).1
  rcases le_or_gt 0 (z : ℂ).im with hz | hz <;> rcases le_or_gt 0 (z' : ℂ).im with hz'' | hz''
  · rw [ribbon_of_im_nonneg _ hz, ribbon_of_im_nonneg _ hz''] at e
    exact (disjoint_range_bandV g hne).le_bot ⟨⟨_, e⟩, ⟨_, rfl⟩⟩
  · rw [ribbon_of_im_nonneg _ hz, ribbon_of_im_neg _ hz''] at e
    exact segPoint_ne_bandV _ _ _ _ (sq_re_lt_one hz'') e
  · rw [ribbon_of_im_neg _ hz, ribbon_of_im_nonneg _ hz''] at e
    exact segPoint_ne_bandV _ _ _ _ (sq_re_lt_one hz) e.symm
  · rw [ribbon_of_im_neg _ hz, ribbon_of_im_neg _ hz''] at e
    have hτ := (norm_segPoint_lt i.rev middle (sq_re_lt_one hz)).le
    have h1 := chordSide_lt_zero_of_nonneg hne hτ (key i.rev).ge
    rw [← (Prod.mk.inj e).1, key] at h1
    exact lt_irrefl _ h1

/-- **The band model in the standard surface**: the model is carried onto the complement of an
open disc, its boundary chain onto the rim, and the cores avoid the closed disc and do not
separate. -/
theorem exists_coreModel (hg : 0 < g) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → standard g) (h : C(↥(carrier g), standard g))
      (c : C(Circle, ↥(carrier g))),
      IsOpenEmbedding D ∧ IsEmbedding h ∧ range h = (D '' ball 0 1)ᶜ ∧
      (∀ u, h (c u) = D (circlePlane u)) ∧
      (∀ (i : ℕ) (hi : i < (chain g).length) (s : unitInterval),
        (c (Circle.exp (2 * Real.pi * ((i + s) / (chain g).length))) : ℂ × ℝ) = (chain g)[i] s) ∧
      (∀ u, (c u : ℂ × ℝ) ∉ cores g) ∧
      (∀ i, Disjoint (range (h.comp (core g i))) (D '' closedBall 0 1)) ∧
      IsConnected (⋃ i, range (h.comp (core g i)))ᶜ := by
  have hM := isMarked_carrier hg
  obtain ⟨D, Hh, hD, -, hH⟩ := hM.exists_homeomorph_compl_discs
  have hset : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = D 0 '' ball 0 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rwa [show j = 0 from Fin.ext (by omega)] at hj
    · exact fun h => ⟨0, h⟩
  let h : C(↥(carrier g), standard g) :=
    ⟨fun a => (Hh a : standard g), continuous_subtype_val.comp Hh.continuous⟩
  have hemb : IsEmbedding h := IsEmbedding.subtypeVal.comp Hh.isEmbedding
  have hrange : range h = (D 0 '' ball 0 1)ᶜ := by
    show range (Subtype.val ∘ Hh) = _
    rw [Hh.surjective.range_comp, Subtype.range_coe, hset]
  have hmem : ∀ u : Circle, D 0 (circlePlane u) ∈ range h := fun u => by
    rw [hrange]
    rintro ⟨v, hv, e⟩
    rw [(hD 0).injective e, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let c : C(Circle, ↥(carrier g)) :=
    ⟨fun u => hemb.toHomeomorph.symm ⟨D 0 (circlePlane u), hmem u⟩,
      hemb.toHomeomorph.symm.continuous.comp
        (((hD 0).continuous.comp continuous_circlePlane).subtype_mk _)⟩
  have hhc : ∀ u, h (c u) = D 0 (circlePlane u) := fun u =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨D 0 (circlePlane u), hmem u⟩)
  have hchain : ∀ (i : ℕ) (hi : i < (chain g).length) (s : unitInterval),
      (c (Circle.exp (2 * Real.pi * ((i + s) / (chain g).length))) : ℂ × ℝ) = (chain g)[i] s := by
    intro i hi s
    have hs : (chain g)[i] s ∈ carrier g := hM.subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    refine congrArg Subtype.val (show c _ = ⟨_, hs⟩ from hemb.injective ?_)
    rw [hhc, ← mul_div_assoc]
    exact (hH i hi s hs).symm
  have hoff : ∀ u, (c u : ℂ × ℝ) ∉ cores g := fun u => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    set n := (chain g).length with hn
    have hn0 : 0 < n := by simp [hn, chain, handleChain, hg]
    set t := Int.fract (θ / (2 * Real.pi))
    have hθ : Circle.exp θ = Circle.exp (2 * Real.pi * t) := by
      refine Circle.exp_eq_exp.2 ⟨⌊θ / (2 * Real.pi)⌋, ?_⟩
      simp only [t, Int.fract]
      field_simp
      exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)
    have hx0 : 0 ≤ t * n := mul_nonneg (Int.fract_nonneg _) n.cast_nonneg
    set i := ⌊t * n⌋₊
    have hi : i < n := (Nat.floor_lt hx0).2 (by
      have : (0 : ℝ) < n := by exact_mod_cast hn0
      exact mul_lt_of_lt_one_left this (Int.fract_lt_one (θ / (2 * Real.pi))))
    let s : unitInterval := ⟨t * n - i, sub_nonneg.2 (Nat.floor_le hx0),
      sub_le_iff_le_add'.2 (Nat.lt_floor_add_one (t * n)).le⟩
    have := chain_notMem_cores (List.getElem_mem hi) s
    rw [← hchain i hi s] at this
    rwa [show 2 * Real.pi * ((i + s) / n) = 2 * Real.pi * t by
      simp only [s]; field_simp; exact add_sub_cancel _ _, ← hθ] at this
  have hdisc : ∀ i, Disjoint (range (h.comp (core g i))) (D 0 '' closedBall 0 1) := fun i => by
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨v, hv, e⟩
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
    · have hin : h (core g i z) ∈ (D 0 '' ball 0 1)ᶜ := hrange ▸ mem_range_self _
      exact hin ⟨v, mem_ball_zero_iff.2 hlt, e⟩
    · obtain ⟨u, rfl⟩ : v ∈ range circlePlane := by
        rw [range_circlePlane]
        simpa using heq
      rw [← hhc] at e
      exact hoff u (mem_iUnion_core_iff.1 (mem_iUnion.2 ⟨i, z, (hemb.injective e).symm⟩))
  refine ⟨D 0, h, c, hD 0, hemb, hrange, hhc, hchain, hoff, hdisc, ?_⟩
  have heq : (⋃ i, range (h.comp (core g i)))ᶜ =
      h '' (Subtype.val ⁻¹' (carrier g \ cores g)) ∪ D 0 '' closedBall 0 1 := by
    ext x
    constructor
    · intro hx
      by_cases hb : x ∈ D 0 '' ball 0 1
      · exact .inr (image_mono ball_subset_closedBall hb)
      · obtain ⟨a, rfl⟩ : x ∈ range h := hrange ▸ hb
        refine .inl ⟨a, ⟨a.2, fun ha => hx ?_⟩, rfl⟩
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 (mem_iUnion_core_iff.2 ha)
        exact mem_iUnion.2 ⟨i, z, congrArg h hz⟩
    · rintro (⟨a, ⟨-, ha⟩, rfl⟩ | hx) hU
      · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hU
        exact ha (mem_iUnion_core_iff.1 (mem_iUnion.2 ⟨i, z, hemb.injective hz⟩))
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hU
        exact disjoint_left.1 (hdisc i) hi hx
  rw [heq]
  refine IsConnected.union ⟨h (c 1), ⟨c 1, ⟨(c 1).2, hoff 1⟩, rfl⟩, circlePlane 1, ?_, (hhc 1).symm⟩
    ?_ ((convex_closedBall 0 1).isConnected (nonempty_closedBall.2 zero_le_one) |>.image _
      (hD 0).continuous.continuousOn)
  · simp [norm_circlePlane]
  · refine IsConnected.image ?_ _ h.continuous.continuousOn
    refine ⟨⟨c 1, (c 1).2, hoff 1⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right sdiff_subset]
    exact (isPathConnected_compl_cores g).isConnected.isPreconnected

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands
