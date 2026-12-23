/-
The two sides of a cut as connected parts of the boundary in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Divide

/-!
# The connected sides of a cut

When a cut divides a ball, the boundary is the middle of the wall of the cut together with two
connected compact sides, and the boundary of each of the two balls is a side with its cap.

## Main definitions and results

* `HandleCalculus.Gamma4.Cut.Sides`
* `HandleCalculus.Gamma4.Cut.Divides.exists_sides`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.Cut

open Canon.Alexander (cylinder capAbove capBelow cutBox)

/-- A connected set in two disjoint closed sets lies in one of them. -/
theorem subset_or_subset_of_isClosed {K P Q : Set (ℂ × ℝ)} (hK : IsPreconnected K)
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q) (hsub : K ⊆ P ∪ Q) :
    K ⊆ P ∨ K ⊆ Q := by
  by_cases hp : (K ∩ P).Nonempty
  · refine Or.inl fun p hp' => (hsub hp').resolve_right fun hq => ?_
    obtain ⟨q, -, hqP, hqQ⟩ := isPreconnected_closed_iff.1 hK P Q hP hQ hsub hp ⟨p, hp', hq⟩
    exact disjoint_left.1 hPQ hqP hqQ
  · exact Or.inr fun p hp' => (hsub hp').resolve_left fun h' => hp ⟨p, hp', h'⟩

/-- The box of a cut in space. -/
def box (c : Cut) (κ : ℝ) : Set (ℂ × ℝ) :=
  c.map '' cutBox κ

/-- The wall of a cut over a set of the standard heights. -/
def wall (c : Cut) (I : Set ℝ) : Set (ℂ × ℝ) :=
  c.map '' cylinder I

/-- The sides `P`, `Q` of a cut dividing `B` into `B₁` and `B₂`, seen in a box of excess `κ`. -/
structure Sides (c : Cut) (B B₁ B₂ : Set (ℂ × ℝ)) (κ : ℝ) (P Q : Set (ℂ × ℝ)) : Prop where
  isBall : IsBall B
  isBall₁ : IsBall B₁
  isBall₂ : IsBall B₂
  pos : 0 < κ
  isCompact_upper : IsCompact P
  isCompact_lower : IsCompact Q
  disjoint : Disjoint P Q
  isPreconnected_upper : IsPreconnected P
  isPreconnected_lower : IsPreconnected Q
  upper_inter_box : P ∩ c.box κ = c.wall (Icc 2 5)
  lower_inter_box : Q ∩ c.box κ = c.wall (Icc (-5) (-2))
  frontier_eq : frontier B = P ∪ c.wall (Icc (-2) 2) ∪ Q
  frontier_eq₁ : frontier B₁ = Q ∪ c.map '' capAbove (-2)
  frontier_eq₂ : frontier B₂ = P ∪ c.map '' capBelow 2

variable {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} {κ : ℝ} {P Q : Set (ℂ × ℝ)}

/-- Walls over smaller sets of heights are smaller. -/
theorem wall_mono {I J : Set ℝ} (h : I ⊆ J) : c.wall I ⊆ c.wall J :=
  image_mono fun _ hp => ⟨hp.1, h hp.2⟩

/-- The wall of a cut is in its box. -/
theorem wall_subset_box (hκ : 0 ≤ κ) {I : Set ℝ} (hI : I ⊆ Icc (-5) 5) : c.wall I ⊆ c.box κ :=
  image_mono (cylinder_subset_cutBox hκ hI)

/-- The cap above height `-2` is in the box. -/
theorem capAbove_subset_box (hκ : 0 ≤ κ) : c.map '' capAbove (-2) ⊆ c.box κ :=
  image_mono fun _ hp => Canon.Alexander.mem_cutBox hκ (Canon.Alexander.mem_capAbove_bounds hp).2
    (by linarith [(Canon.Alexander.mem_capAbove_bounds hp).1.1])
    (by linarith [(Canon.Alexander.mem_capAbove_bounds hp).1.2])

/-- The cap below height `2` is in the box. -/
theorem capBelow_subset_box (hκ : 0 ≤ κ) : c.map '' capBelow 2 ⊆ c.box κ :=
  image_mono fun _ hp => Canon.Alexander.mem_cutBox hκ (Canon.Alexander.mem_capBelow_bounds hp).2
    (by linarith [(Canon.Alexander.mem_capBelow_bounds hp).1.1])
    (by linarith [(Canon.Alexander.mem_capBelow_bounds hp).1.2])

/-- Boxes are compact. -/
theorem isCompact_box : IsCompact (c.box κ) :=
  (Canon.Alexander.isCompact_cutBox κ).image c.map.continuous

/-- The box of the flipped cut. -/
theorem box_flip : c.flip.box κ = c.box κ := by
  rw [box, box, show ⇑c.flip.map = ⇑c.map ∘ flipPoint from funext c.map_flip, image_comp,
    image_flipPoint_cutBox]

/-- The wall of the flipped cut. -/
theorem wall_flip (I : Set ℝ) : c.flip.wall I = c.wall (Neg.neg ⁻¹' I) := by
  rw [wall, wall, show ⇑c.flip.map = ⇑c.map ∘ flipPoint from funext c.map_flip, image_comp,
    image_flipPoint_cylinder]

/-- The caps of the flipped cut. -/
theorem capAbove_flip : c.flip.map '' capAbove (-2) = c.map '' capBelow 2 := by
  rw [show ⇑c.flip.map = ⇑c.map ∘ flipPoint from funext c.map_flip, image_comp,
    image_flipPoint_capAbove, neg_neg]

/-- The caps of the flipped cut. -/
theorem capBelow_flip : c.flip.map '' capBelow 2 = c.map '' capAbove (-2) := by
  rw [show ⇑c.flip.map = ⇑c.map ∘ flipPoint from funext c.map_flip, image_comp,
    image_flipPoint_capBelow]

namespace Sides

/-- The boundary in the box is the wall. -/
theorem frontier_inter_box (h : c.Sides B B₁ B₂ κ P Q) :
    frontier B ∩ c.box κ = c.wall (Icc (-5) 5) := by
  rw [h.frontier_eq, union_inter_distrib_right, union_inter_distrib_right, h.upper_inter_box,
    h.lower_inter_box, inter_eq_left.2 (wall_subset_box h.pos.le
      (Icc_subset_Icc (by norm_num) (by norm_num))), wall, wall, wall, wall, ← image_union,
    ← image_union]
  congr 1
  ext p
  constructor
  · rintro ((h | h) | h) <;> exact ⟨h.1, by constructor <;> linarith [h.2.1, h.2.2]⟩
  · rintro ⟨h1, h2⟩
    rcases le_total p.2 (-2) with h3 | h3
    · exact Or.inr ⟨h1, h2.1, h3⟩
    rcases le_total p.2 2 with h4 | h4
    · exact Or.inl (Or.inr ⟨h1, h3, h4⟩)
    · exact Or.inl (Or.inl ⟨h1, h4, h2.2⟩)

/-- The sides divide. -/
theorem divides (h : c.Sides B B₁ B₂ κ P Q) : c.Divides B B₁ B₂ := by
  have hinj : Injective ⇑c.map := c.map.injective
  have hbox : ∀ (R : Set (ℂ × ℝ)) (I : Set ℝ), R ∩ c.box κ = c.wall I →
      c.map ⁻¹' R ∩ cutBox κ = cylinder I := fun R I e => by
    have h' := congrArg (c.map ⁻¹' ·) e
    simpa only [preimage_inter, box, wall, hinj.preimage_image] using h'
  refine ⟨h.isBall, h.isBall₁, h.isBall₂, κ, h.pos, c.map ⁻¹' P, c.map ⁻¹' Q,
    c.map.toHomeomorph.isCompact_preimage.2 h.isCompact_upper,
    c.map.toHomeomorph.isCompact_preimage.2 h.isCompact_lower, h.disjoint.preimage _,
    hbox P _ h.upper_inter_box, hbox Q _ h.lower_inter_box, ?_, ?_, ?_⟩
  · rw [h.frontier_eq, preimage_union, preimage_union, wall, hinj.preimage_image]
  · rw [h.frontier_eq₁, preimage_union, hinj.preimage_image]
  · rw [h.frontier_eq₂, preimage_union, hinj.preimage_image]

/-- The sides seen in a smaller box. -/
theorem shrink (h : c.Sides B B₁ B₂ κ P Q) {κ' : ℝ} (h0 : 0 < κ') (hle : κ' ≤ κ) :
    c.Sides B B₁ B₂ κ' P Q := by
  have hsub : c.box κ' ⊆ c.box κ :=
    image_mono (prod_mono (closedBall_subset_closedBall (by linarith)) Subset.rfl)
  have key : ∀ (R : Set (ℂ × ℝ)) (I : Set ℝ), I ⊆ Icc (-5) 5 → R ∩ c.box κ = c.wall I →
      R ∩ c.box κ' = c.wall I := fun R I hI e =>
    Subset.antisymm (fun p hp => e ▸ ⟨hp.1, hsub hp.2⟩)
      fun p hp => ⟨(e.symm.subset hp).1, wall_subset_box h0.le hI hp⟩
  exact { h with
    pos := h0
    upper_inter_box := key P _ (Icc_subset_Icc (by norm_num) le_rfl) h.upper_inter_box
    lower_inter_box := key Q _ (Icc_subset_Icc le_rfl (by norm_num)) h.lower_inter_box }

/-- The sides of the flipped cut. -/
theorem flip (h : c.Sides B B₁ B₂ κ P Q) : c.flip.Sides B B₂ B₁ κ Q P := by
  refine ⟨h.isBall, h.isBall₂, h.isBall₁, h.pos, h.isCompact_lower, h.isCompact_upper,
    h.disjoint.symm, h.isPreconnected_lower, h.isPreconnected_upper, ?_, ?_, ?_, ?_, ?_⟩
  · rw [box_flip, h.lower_inter_box, wall_flip]
    congr 1; ext z; simp [and_comm, neg_le, le_neg]
  · rw [box_flip, h.upper_inter_box, wall_flip]
    congr 1; ext z; simp
  · rw [h.frontier_eq, wall_flip,
      show Neg.neg ⁻¹' Icc (-2 : ℝ) 2 = Icc (-2) 2 by ext z; simp [and_comm, neg_le]]
    rw [union_comm _ Q, union_comm P, ← union_assoc]
  · rw [h.frontier_eq₂, capAbove_flip]
  · rw [h.frontier_eq₁, capBelow_flip]

end Sides

/-- A cut that divides has connected sides. -/
theorem Divides.exists_sides (h : c.Divides B B₁ B₂) :
    ∃ κ P Q, c.Sides B B₁ B₂ κ P Q := by
  obtain ⟨hB, h1, h2, κ, hκ, P, Q, hP, hQ, hPQ, hPb, hQb, e, e1, e2⟩ := h
  have hinj : Injective ⇑c.map := c.map.injective
  set S : Set (ℂ × ℝ) := c.map ⁻¹' frontier B
  have hSc : IsCompact S := c.map.toHomeomorph.isCompact_preimage.2 hB.isCompact_frontier
  obtain ⟨φ, -, rfl⟩ := id hB
  have hS : S = (φ.trans c.map.symm) '' Canon.Alexander.roundSphere := by
    rw [show S = c.map ⁻¹' frontier (φ '' unitBall) from rfl, frontier_image, Diffeomorph.coe_trans,
      image_comp]
    exact (c.map.toEquiv.image_symm_eq_preimage _).symm
  have hsep : Canon.Alexander.SeparatedByCircles S := hS ▸
    Canon.Alexander.separatedByCircles_image (Diffeomorph.continuous _).continuousOn
      (φ.trans c.map.symm).injective.injOn
  have hconn : IsConnected S := hS ▸
    Canon.Alexander.isConnected_roundSphere.image _ (Diffeomorph.continuous _).continuousOn
  have hbox : S ∩ cutBox κ = cylinder (Icc (-5) 5) := by
    rw [e, union_inter_distrib_right, union_inter_distrib_right, hPb, hQb,
      inter_eq_left.2 (cylinder_subset_cutBox hκ.le
        (Icc_subset_Icc (by norm_num) (by norm_num)))]
    ext p
    constructor
    · rintro ((h | h) | h) <;> exact ⟨h.1, by constructor <;> linarith [h.2.1, h.2.2]⟩
    · rintro ⟨h1, h2⟩
      rcases le_total p.2 (-2) with h3 | h3
      · exact Or.inr ⟨h1, h2.1, h3⟩
      rcases le_total p.2 2 with h4 | h4
      · exact Or.inl (Or.inr ⟨h1, h3, h4⟩)
      · exact Or.inl (Or.inl ⟨h1, h4, h2.2⟩)
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hd₀, hPb₀, hQb₀, e₀, hPc, hQc⟩ :=
    exists_parts hSc hconn hsep hκ hbox
  -- the connected parts are the given ones
  have hmemP : ∀ z ∈ Icc (2 : ℝ) 5, ((1 : ℂ), z) ∈ P ∧ ((1 : ℂ), z) ∈ P₀ := fun z hz =>
    have hc : ((1 : ℂ), z) ∈ cylinder (Icc 2 5) := ⟨by simp, hz⟩
    ⟨(hPb.symm.subset hc).1, (hPb₀.symm.subset hc).1⟩
  have hmemQ : ∀ z ∈ Icc (-5 : ℝ) (-2), ((1 : ℂ), z) ∈ Q ∧ ((1 : ℂ), z) ∈ Q₀ := fun z hz =>
    have hc : ((1 : ℂ), z) ∈ cylinder (Icc (-5) (-2)) := ⟨by simp, hz⟩
    ⟨(hQb.symm.subset hc).1, (hQb₀.symm.subset hc).1⟩
  have hboxmem : ∀ p : ℂ × ℝ, p ∈ cylinder (Icc (-2) 2) → p ∈ cutBox κ := fun p hp =>
    cylinder_subset_cutBox hκ.le (Icc_subset_Icc (by norm_num) (by norm_num)) hp
  have hPQsub : P₀ ∪ Q₀ ⊆ P ∪ Q := by
    intro p hp
    have hpS : p ∈ S := e₀ ▸ hp.elim (fun h => Or.inl (Or.inl h)) Or.inr
    rcases (e ▸ hpS : p ∈ P ∪ cylinder (Icc (-2) 2) ∪ Q) with (h | h) | h
    · exact Or.inl h
    · rcases hp with hp | hp
      · obtain ⟨h1, h2⟩ : p ∈ cylinder (Icc 2 5) := hPb₀ ▸ ⟨hp, hboxmem p h⟩
        exact Or.inl (hPb.symm.subset ⟨h1, h2⟩).1
      · obtain ⟨h1, h2⟩ : p ∈ cylinder (Icc (-5) (-2)) := hQb₀ ▸ ⟨hp, hboxmem p h⟩
        exact Or.inr (hQb.symm.subset ⟨h1, h2⟩).1
    · exact Or.inr h
  have hsplit : ∀ K : Set (ℂ × ℝ), IsPreconnected K → K ⊆ P ∪ Q → K ⊆ P ∨ K ⊆ Q :=
    fun K hK => subset_or_subset_of_isClosed hK hP.isClosed hQ.isClosed hPQ
  have hPP : P₀ ⊆ P := (hsplit P₀ hPc (subset_union_left.trans hPQsub)).resolve_right fun h =>
    disjoint_left.1 hPQ (hmemP 2 (by norm_num)).1 (h (hmemP 2 (by norm_num)).2)
  have hQQ : Q₀ ⊆ Q := (hsplit Q₀ hQc (subset_union_right.trans hPQsub)).resolve_left fun h =>
    disjoint_left.1 hPQ (h (hmemQ (-2) (by norm_num)).2) (hmemQ (-2) (by norm_num)).1
  have hPeq : P = P₀ := by
    refine Subset.antisymm (fun p hp => ?_) hPP
    rcases (e₀ ▸ (e ▸ Or.inl (Or.inl hp) : p ∈ S) : p ∈ P₀ ∪ cylinder (Icc (-2) 2) ∪ Q₀)
      with (h | h) | h
    · exact h
    · exact (hPb₀.symm.subset (hPb ▸ ⟨hp, hboxmem p h⟩)).1
    · exact absurd (hQQ h) (disjoint_left.1 hPQ hp)
  have hQeq : Q = Q₀ := by
    refine Subset.antisymm (fun p hp => ?_) hQQ
    rcases (e₀ ▸ (e ▸ Or.inr hp : p ∈ S) : p ∈ P₀ ∪ cylinder (Icc (-2) 2) ∪ Q₀)
      with (h | h) | h
    · exact absurd hp (disjoint_left.1 hPQ (hPP h))
    · exact (hQb₀.symm.subset (hQb ▸ ⟨hp, hboxmem p h⟩)).1
    · exact h
  have himg : ∀ T : Set (ℂ × ℝ), c.map '' (c.map ⁻¹' T) = T :=
    fun T => image_preimage_eq T c.map.surjective
  refine ⟨κ, c.map '' P, c.map '' Q, hB, h1, h2, hκ, hP.image c.map.continuous,
    hQ.image c.map.continuous, (disjoint_image_iff hinj).2 hPQ,
    (hPeq ▸ hPc).image _ c.map.continuous.continuousOn,
    (hQeq ▸ hQc).image _ c.map.continuous.continuousOn,
    by rw [box, ← image_inter hinj, hPb, wall], by rw [box, ← image_inter hinj, hQb, wall],
    ?_, ?_, ?_⟩
  · rw [← himg (frontier (φ '' unitBall)), show c.map ⁻¹' frontier (φ '' unitBall) = S from rfl, e,
      image_union, image_union, wall]
  · rw [← himg (frontier B₁), e1, image_union]
  · rw [← himg (frontier B₂), e2, image_union]

end HandleCalculus.Gamma4.Cut

end
