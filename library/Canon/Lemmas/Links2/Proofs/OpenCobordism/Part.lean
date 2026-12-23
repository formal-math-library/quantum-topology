/-
The parts of open cobordisms between two heights of their ends are official bordisms.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Extension

/-!
# Open cobordisms and official bordisms

The proofs about closed 4-manifolds use open cobordisms from `Y` to `Y'`: oriented 4-manifolds
without boundary, with two ends `ℝ × Y` and `ℝ × Y'`, compact between them.  Cut off at a height of
each end, such a manifold is an official bordism from `Y` to `Y'`; the collars are the ends.

## Main definitions

* `Published2.Links.OpenCobordism.IsPart H a b W j`: the official bordism `W` is, by `j`, the part
  of the open cobordism `H` from the height `a` to the height `b`.

## Main results

* `Published2.Links.OpenCobordism.exists_isPart`, `exists_heights_isPart`: the part exists if the
  ends, cut off at the heights, are disjoint; there are such heights.
* `Published2.Links.OpenCobordism.IsPart.equiv_of_isPart`: it is unique up to equivalence.
* `Published2.Links.OpenCobordism.isPart_flip_iff`: the open cobordism read backwards is the
  official bordism with the opposite orientation.
-/

open BordismB BordismPresentation.Signature Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published2.Links.OpenCobordism

variable {Y Y' : ClosedOrientedManifold 3}

/-- The points of an open cobordism from the height `a` of the incoming end to the height `b` of the
outgoing end. -/
def between (H : EndCobordism Y Y') (a b : ℝ) : Set H.carrier :=
  (H.inMap '' {p | p.1 < a} ∪ H.outMap '' {p | b < p.1})ᶜ

/-- The official bordism `W` is, by `j`, the part of the open cobordism `H` from the height `a` of
the incoming end to the height `b` of the outgoing end. -/
structure IsPart (H : EndCobordism Y Y') (a b : ℝ) (W : BordismB Y Y')
    (j : W.carrier → H.carrier) : Prop where
  disjoint : Disjoint (H.inMap '' {p | p.1 ≤ a}) (H.outMap '' {p | b ≤ p.1})
  injective : Injective j
  range_eq : range j = between H a b
  isLocalDiffeomorphAt : ∀ w ∈ (𝓡∂ (3 + 1)).interior W.carrier,
    IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡 4) ∞ j w
  preservesAt : ∀ w ∈ (𝓡∂ (3 + 1)).interior W.carrier,
    W.orientation.PreservesAt H.orientation j w
  exists_inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < ε →
    j (W.inCollar p) = H.inMap (a + p.1.1 0, p.2)
  exists_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y'.carrier, p.1.1 0 < ε →
    j (W.outCollar p) = H.outMap (b - p.1.1 0, p.2)

variable {H : EndCobordism Y Y'} {a b : ℝ} {W : BordismB Y Y'} {j : W.carrier → H.carrier}

/-! ### Cobordisms read backwards -/

/-- The incoming end of a cobordism read backwards, up to a height. -/
theorem flip_inMap_le (H : EndCobordism Y Y') (c : ℝ) :
    H.flip.inMap '' {p | p.1 ≤ c} = H.outMap '' {p | -c ≤ p.1} :=
  (EndCobordism.image_comp_flip H.outMap (Iic c)).trans (by simp [neg_le])

/-- The outgoing end of a cobordism read backwards, from a height on. -/
theorem flip_outMap_ge (H : EndCobordism Y Y') (c : ℝ) :
    H.flip.outMap '' {p | c ≤ p.1} = H.inMap '' {p | p.1 ≤ -c} :=
  (EndCobordism.image_comp_flip H.inMap (Ici c)).trans (by simp [le_neg])

/-- The points between two heights, read backwards. -/
theorem between_flip (H : EndCobordism Y Y') (a b : ℝ) :
    between H.flip a b = between H (-b) (-a) := by
  refine congrArg compl ((union_comm _ _).trans (congrArg₂ _ ?_ ?_))
  · exact (EndCobordism.image_comp_flip H.inMap (Ioi b)).trans (by simp [lt_neg])
  · exact (EndCobordism.image_comp_flip H.outMap (Iio a)).trans (by simp [neg_lt])

/-- Reading an open cobordism backwards is reversing the official bordism. -/
theorem IsPart.flip (h : IsPart H a b W j) : IsPart H.flip (-b) (-a) W.reverse j where
  disjoint := by
    rw [flip_inMap_le, flip_outMap_ge, neg_neg, neg_neg]
    exact h.disjoint.symm
  injective := h.injective
  range_eq := by
    rw [between_flip, neg_neg, neg_neg]
    exact h.range_eq
  isLocalDiffeomorphAt := h.isLocalDiffeomorphAt
  preservesAt w hw := (h.preservesAt w hw).neg
  exists_inCollar := by
    obtain ⟨ε, hε, hj⟩ := h.exists_outCollar
    refine ⟨ε, hε, fun p hp => (hj p hp).trans ?_⟩
    simp [EndCobordism.flip, Filling.flip, sub_eq_add_neg, add_comm]
  exists_outCollar := by
    obtain ⟨ε, hε, hj⟩ := h.exists_inCollar
    refine ⟨ε, hε, fun p hp => (hj p hp).trans ?_⟩
    simp [EndCobordism.flip, Filling.flip, add_comm]

/-- The official bordism reversed is a part of the cobordism read backwards exactly when the bordism
is a part of the cobordism. -/
theorem isPart_flip_iff : IsPart H.flip (-b) (-a) W.reverse j ↔ IsPart H a b W j := by
  refine ⟨fun h => ⟨?_, h.injective, ?_, h.isLocalDiffeomorphAt,
    fun w hw => Orientation.preservesAt_neg_neg_iff.1 (h.preservesAt w hw), ?_, ?_⟩, .flip⟩
  · have h1 := h.disjoint
    rw [flip_inMap_le, flip_outMap_ge, neg_neg, neg_neg] at h1
    exact h1.symm
  · exact h.range_eq.trans (by rw [between_flip, neg_neg, neg_neg])
  · obtain ⟨ε, hε, hj⟩ := h.exists_outCollar
    refine ⟨ε, hε, fun p hp => (hj p hp).trans ?_⟩
    simp [EndCobordism.flip, Filling.flip, add_comm]
  · obtain ⟨ε, hε, hj⟩ := h.exists_inCollar
    refine ⟨ε, hε, fun p hp => (hj p hp).trans ?_⟩
    simp [EndCobordism.flip, Filling.flip, sub_eq_add_neg, add_comm]

/-! ### The points between two heights -/

/-- Ends that are disjoint from given heights on are disjoint from a little before, on the incoming
side. -/
theorem exists_disjoint_add (h : Disjoint (H.inMap '' {p | p.1 ≤ a}) (H.outMap '' {p | b ≤ p.1})) :
    ∃ δ : ℝ, 0 < δ ∧
      Disjoint (H.inMap '' {p | p.1 ≤ a + δ}) (H.outMap '' {p | b ≤ p.1}) := by
  let C : Set (ℝ × Y.carrier) :=
    Icc a (a + 1) ×ˢ univ ∩ H.inMap ⁻¹' (H.outMap '' {p | b ≤ p.1})
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_univ).inter_right
    ((H.isClosed_image_ge b).preimage H.isOpenEmbedding_inMap.continuous)
  obtain ⟨m, hm, hmC⟩ : ∃ m, a < m ∧ ∀ p ∈ C, m ≤ p.1 := by
    rcases C.eq_empty_or_nonempty with h0 | h0
    · exact ⟨a + 1, lt_add_one a, fun p hp => absurd hp (h0 ▸ notMem_empty p)⟩
    · obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn h0 continuous_fst.continuousOn
      exact ⟨q.1, lt_of_not_ge fun hqa => disjoint_left.1 h ⟨q, hqa, rfl⟩ hq.2, hmin⟩
  refine ⟨min 1 ((m - a) / 2), lt_min one_pos (by linarith), disjoint_left.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hb
  have hp : p.1 ≤ a + min 1 ((m - a) / 2) := hp
  have h1 := min_le_left 1 ((m - a) / 2)
  have h2 := min_le_right 1 ((m - a) / 2)
  rcases le_or_gt p.1 a with ha | ha
  · exact disjoint_left.1 h ⟨p, ha, rfl⟩ hb
  · have := hmC p ⟨⟨⟨ha.le, by linarith⟩, mem_univ _⟩, hb⟩
    linarith

/-- Ends that are disjoint from given heights on are disjoint from a little before. -/
theorem exists_disjoint_add_sub
    (h : Disjoint (H.inMap '' {p | p.1 ≤ a}) (H.outMap '' {p | b ≤ p.1})) :
    ∃ δ : ℝ, 0 < δ ∧
      Disjoint (H.inMap '' {p | p.1 ≤ a + δ}) (H.outMap '' {p | b - δ ≤ p.1}) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_disjoint_add h
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_disjoint_add (H := H.flip) (a := -b) (b := -(a + δ₁)) (by
    rw [flip_inMap_le, flip_outMap_ge, neg_neg, neg_neg]
    exact h1.symm)
  rw [flip_inMap_le, flip_outMap_ge] at h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, h2.symm.mono (image_mono fun p hp => ?_)
    (image_mono fun p hp => ?_)⟩
  · have hp : p.1 ≤ a + min δ₁ δ₂ := hp
    have := min_le_left δ₁ δ₂
    exact (show p.1 ≤ - -(a + δ₁) by linarith)
  · have hp : b - min δ₁ δ₂ ≤ p.1 := hp
    have := min_le_right δ₁ δ₂
    exact (show -(-b + δ₂) ≤ p.1 by linarith)

/-- Near the height `a` of the incoming end, the points between the heights are those above `a`. -/
theorem inMap_mem_between {s : ℝ}
    (h : Disjoint (H.inMap '' {p | p.1 ≤ s}) (H.outMap '' {p | b ≤ p.1})) (y : Y.carrier) :
    H.inMap (s, y) ∈ between H a b ↔ a ≤ s := by
  refine ⟨fun h0 => le_of_not_gt fun hlt => h0 (.inl ⟨(s, y), hlt, rfl⟩), ?_⟩
  rintro h0 (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
  · rw [H.injective_inMap he] at hq
    exact absurd (show s < a from hq) (not_lt.2 h0)
  · exact disjoint_left.1 h ⟨(s, y), le_refl s, rfl⟩
      ⟨q, (show b < q.1 from hq).le, he⟩

/-- Near the height `b` of the outgoing end, the points between the heights are those below `b`. -/
theorem outMap_mem_between {s : ℝ}
    (h : Disjoint (H.inMap '' {p | p.1 ≤ a}) (H.outMap '' {p | s ≤ p.1})) (y : Y'.carrier) :
    H.outMap (s, y) ∈ between H a b ↔ s ≤ b := by
  refine ⟨fun h0 => le_of_not_gt fun hlt => h0 (.inr ⟨(s, y), hlt, rfl⟩), ?_⟩
  rintro h0 (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
  · exact disjoint_left.1 h ⟨q, (show q.1 < a from hq).le, he⟩ ⟨(s, y), le_refl s, rfl⟩
  · rw [H.injective_outMap he] at hq
    exact absurd (show b < s from hq) (not_lt.2 h0)

/-- The points between two heights are bounded by the points of these heights. -/
theorem frontier_between_subset (H : EndCobordism Y Y') (a b : ℝ) :
    frontier (between H a b) ⊆ H.inMap '' {p | p.1 = a} ∪ H.outMap '' {p | p.1 = b} := by
  have hU : IsOpen (H.inMap '' {p | p.1 < a} ∪ H.outMap '' {p | b < p.1}) :=
    (H.isOpenEmbedding_inMap.isOpenMap _ (isOpen_lt continuous_fst continuous_const)).union
      (H.isOpenEmbedding_outMap.isOpenMap _ (isOpen_lt continuous_const continuous_fst))
  have hsub : (H.inMap '' {p | p.1 ≤ a} ∪ H.outMap '' {p | b ≤ p.1})ᶜ ⊆ between H a b :=
    compl_subset_compl.2 (union_subset_union
      (image_mono fun p (hp : p.1 < a) => (hp.le : p.1 ≤ a))
      (image_mono fun p (hp : b < p.1) => (hp.le : b ≤ p.1)))
  intro z hz
  have hz0 : z ∈ between H a b := hU.isClosed_compl.frontier_subset hz
  have hC : z ∈ H.inMap '' {p | p.1 ≤ a} ∪ H.outMap '' {p | b ≤ p.1} := by
    by_contra hz'
    exact hz.2 (interior_maximal hsub
      ((H.isClosed_image_le a).union (H.isClosed_image_ge b)).isOpen_compl hz')
  rcases hC with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact .inl ⟨p, le_antisymm hp (not_lt.1 fun hlt => hz0 (.inl ⟨p, hlt, rfl⟩)), rfl⟩
  · exact .inr ⟨p, le_antisymm (not_lt.1 fun hlt => hz0 (.inr ⟨p, hlt, rfl⟩)) hp, rfl⟩

/-! ### The collars at a height -/

/-- Translations of the line, in a product with the line, are local diffeomorphisms. -/
theorem isLocalDiffeomorph_translate (c : ℝ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y.carrier => (c + p.1, p.2) :=
  (Diffeomorph.mk ⟨fun p : ℝ × Y.carrier => (c + p.1, p.2), fun p => (-c + p.1, p.2),
    fun p => by simp, fun p => by simp⟩
    ((contDiff_const.add contDiff_id).contMDiff.prodMap contMDiff_id)
    ((contDiff_const.add contDiff_id).contMDiff.prodMap contMDiff_id)).isLocalDiffeomorph

/-- Translations of the line, in a product with the line, preserve orientation. -/
theorem preserves_translate (c : ℝ) :
    (lineOrientation.prod Y.orientation).Preserves (lineOrientation.prod Y.orientation)
      fun p : ℝ × Y.carrier => (c + p.1, p.2) :=
  Orientation.Preserves.prodMap
    (fun t => Orientation.preservesAt_ofModel_of_hasDerivAt_pos ((hasDerivAt_id t).const_add c)
      one_pos _)
    (fun y => Y.orientation.preservesAt_id y)
    ((contDiff_const.add contDiff_id).differentiable (n := ∞) (by simp)).mdifferentiable
    mdifferentiable_id

/-- The collar that points from a height of the incoming end into the cobordism. -/
theorem isLocalDiffeomorph_inMap_add (H : EndCobordism Y Y') (a : ℝ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun p : ℝ × Y.carrier => H.inMap (a + p.1, p.2) := fun p =>
  (isLocalDiffeomorph_translate a p).comp (𝓡 4) H.carrier (H.isLocalDiffeomorph_inMap _)

/-- This collar preserves orientation. -/
theorem preserves_inMap_add (H : EndCobordism Y Y') (a : ℝ) :
    (lineOrientation.prod Y.orientation).Preserves H.orientation
      fun p : ℝ × Y.carrier => H.inMap (a + p.1, p.2) := fun p =>
  (H.preserves_inMap _).comp (preserves_translate a p)
    ((H.isLocalDiffeomorph_inMap _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_translate a p).mdifferentiableAt (by simp))

/-- The collar that points from a height of the outgoing end into the cobordism is the one of the
cobordism read backwards. -/
theorem outMap_sub (H : EndCobordism Y Y') (b t : ℝ) (y : Y'.carrier) :
    H.outMap (b - t, y) = H.flip.inMap (-b + t, y) :=
  congrArg (fun s => H.outMap (s, y)) (by ring)

/-- The collar that points from a height of the outgoing end into the cobordism. -/
theorem isLocalDiffeomorph_outMap_sub (H : EndCobordism Y Y') (b : ℝ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun p : ℝ × Y'.carrier => H.outMap (b - p.1, p.2) := by
  simp only [outMap_sub]
  exact isLocalDiffeomorph_inMap_add H.flip (-b)

/-- This collar reverses orientation. -/
theorem preserves_outMap_sub (H : EndCobordism Y Y') (b : ℝ) :
    (lineOrientation.prod Y'.orientation).Preserves (-H.orientation)
      fun p : ℝ × Y'.carrier => H.outMap (b - p.1, p.2) := by
  simp only [outMap_sub]
  exact preserves_inMap_add H.flip (-b)

/-- **Parts of open cobordisms.**  An open cobordism, cut off at heights from which on its ends are
disjoint, is an official bordism. -/
theorem exists_isPart (h : Disjoint (H.inMap '' {p | p.1 ≤ a}) (H.outMap '' {p | b ≤ p.1})) :
    ∃ (W : BordismB Y Y') (j : W.carrier → H.carrier), IsPart H a b W j := by
  obtain ⟨δ, hδ, hd⟩ := exists_disjoint_add_sub h
  have : IsManifold (𝓡∂ (3 + 1)) ∞ (OverHalfSpace 4 H.carrier) :=
    OverHalfSpace.instIsManifold 4 H.carrier
  have : BoundarylessManifold (𝓡∂ (3 + 1)) (OverHalfSpace 4 H.carrier) :=
    OverHalfSpace.instBoundarylessManifold 4 H.carrier
  let e := OverHalfSpace.diffeomorph 4 H.carrier ∞
  let o := OverHalfSpace.orientation 4 H.orientation
  have he : H.orientation.Preserves o e := ModelChange.preserves_equiv _ _ H.orientation
  have hj1d (p : ℝ × Y.carrier) := (isLocalDiffeomorph_inMap_add H a p).comp _ _
    (e.isLocalDiffeomorph _)
  have hj2d (p : ℝ × Y'.carrier) := (isLocalDiffeomorph_outMap_sub H b p).comp _ _
    (e.isLocalDiffeomorph _)
  have hmem (x : H.carrier) : e x ∈ e '' between H a b ↔ x ∈ between H a b :=
    e.injective.mem_set_image
  obtain ⟨W, j, hj, hji, hjr, hjl, -, ε, hε, hj1, hj2⟩ := exists_of_bicollars o Y Y'
    (fun p => e (H.inMap (a + p.1, p.2))) (fun p => e (H.outMap (b - p.1, p.2)))
    (e '' between H a b) hδ
    ((H.isCompact_compl a b).image e.continuous) (fun x _ => BoundarylessManifold.isInteriorPoint)
    (fun p _ => hj1d p) (fun p _ => hj2d p) (fun p _ q _ h => by
      have h1 := Prod.mk.inj (H.injective_inMap (e.injective h))
      exact Prod.ext (add_left_cancel h1.1) h1.2) (fun p _ q _ h => by
      have h1 := Prod.mk.inj (H.injective_outMap (e.injective h))
      exact Prod.ext (sub_right_injective h1.1) h1.2) (disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
      have hp : |p.1| < δ := hp
      have hq : |q.1| < δ := hq
      rw [abs_lt] at hp hq
      exact disjoint_left.1 hd ⟨_, (show a + p.1 ≤ a + δ by linarith), rfl⟩
        ⟨_, (show b - δ ≤ b - q.1 by linarith), e.injective he⟩))
    (fun p _ => .halfCollar (β := fun p => e (H.inMap (a + p.1, p.2)))
      ((he _).comp (preserves_inMap_add H a _) (e.mdifferentiable (by simp) _)
        ((isLocalDiffeomorph_inMap_add H a _).mdifferentiableAt (by simp)))
      ((hj1d _).mdifferentiableAt (by simp)))
    (fun p _ => .halfCollar (β := fun p => e (H.outMap (b - p.1, p.2)))
      ((Orientation.preserves_neg_neg_iff.2 he _).comp (preserves_outMap_sub H b _)
        (e.mdifferentiable (by simp) _)
        ((isLocalDiffeomorph_outMap_sub H b _).mdifferentiableAt (by simp)))
      ((hj2d _).mdifferentiableAt (by simp)))
    (fun p hp => (hmem _).trans ((inMap_mem_between (hd.mono
      (image_mono fun q (hq : q.1 ≤ a + p.1) => hq.trans (by linarith [(abs_lt.1 hp).2]))
      (image_mono fun q (hq : b ≤ q.1) => (sub_le_self b hδ.le).trans hq)) p.2).trans
        (le_add_iff_nonneg_right a)))
    (fun p hp => (hmem _).trans ((outMap_mem_between (hd.mono
      (image_mono fun q (hq : q.1 ≤ a) => hq.trans (le_add_of_nonneg_right hδ.le))
      (image_mono fun q (hq : b - p.1 ≤ q.1) => le_trans (by linarith [(abs_lt.1 hp).2]) hq))
        p.2).trans (sub_le_self_iff b))) (by
      refine (e.toHomeomorph.image_frontier _).symm.subset.trans
        ((image_mono (frontier_between_subset H a b)).trans ?_)
      rintro _ ⟨_, ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩, rfl⟩
      · exact .inl ⟨(0, p.2), rfl, congrArg (fun s => e (H.inMap (s, p.2))) (add_zero _)⟩
      · exact .inr ⟨(0, p.2), rfl, congrArg (fun s => e (H.outMap (s, p.2))) (sub_zero _)⟩)
  refine ⟨W, e.symm ∘ j, h, e.symm.injective.comp hji, ?_,
    fun w hw => (hjl w hw).1.comp _ _ (e.symm.isLocalDiffeomorph _),
    fun w hw => (he.diffeomorph_symm _).comp (hjl w hw).2 (e.symm.mdifferentiable (by simp) _)
      ((hjl w hw).1.mdifferentiableAt (by simp)),
    ⟨ε, hε, fun p hp => ?_⟩, ⟨ε, hε, fun p hp => ?_⟩⟩
  · rw [range_comp, hjr, ← image_comp]
    simp
  · rw [comp_apply, hj1 p hp, e.symm_apply_apply]
  · rw [comp_apply, hj2 p hp, e.symm_apply_apply]

/-- Every open cobordism has a part. -/
theorem exists_heights_isPart (H : EndCobordism Y Y') :
    ∃ (a b : ℝ) (W : BordismB Y Y') (j : W.carrier → H.carrier), IsPart H a b W j := by
  obtain ⟨c, hc⟩ := H.exists_disjoint
  exact ⟨-c - 1, c + 1, exists_isPart (hc.mono
    (image_mono fun p (hp : p.1 ≤ -c - 1) => hp.trans_lt (sub_one_lt _))
    (image_mono fun p (hp : c + 1 ≤ p.1) => (lt_add_one c).trans_le hp))⟩

/-! ### Uniqueness -/

variable {W' : BordismB Y Y'} {j' : W'.carrier → H.carrier}

/-- Two descriptions of one part agree near the incoming end. -/
theorem IsPart.exists_comp_inCollar (h : IsPart H a b W j) (h' : IsPart H a b W' j')
    {ψ : W.carrier → W'.carrier} (hψ : ∀ w, j' (ψ w) = j w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar p := by
  obtain ⟨ε, hε, hj⟩ := h.exists_inCollar
  obtain ⟨ε', hε', hj'⟩ := h'.exists_inCollar
  exact ⟨min ε ε', lt_min hε hε', fun p hp => h'.injective ((hψ _).trans
    ((hj p (hp.trans_le (min_le_left _ _))).trans (hj' p (hp.trans_le (min_le_right _ _))).symm))⟩

/-- A map between two descriptions of one part is an oriented local diffeomorphism at the incoming
end. -/
theorem IsPart.isLocalDiffeomorphAt_inCollar (h : IsPart H a b W j) (h' : IsPart H a b W' j')
    {ψ : W.carrier → W'.carrier} (hψ : ∀ w, j' (ψ w) = j w)
    {p : EuclideanHalfSpace 1 × Y.carrier} (hp : p.1.1 0 = 0) :
    IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ ψ (W.inCollar p) ∧
      W.orientation.PreservesAt W'.orientation ψ (W.inCollar p) := by
  obtain ⟨ε, hε, he⟩ := h.exists_comp_inCollar h' hψ
  have hev : W'.inCollar =ᶠ[𝓝 p] ψ ∘ W.inCollar := by
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord p.1 < ε from hp.trans_lt hε)] with q hq
    exact (he q hq).symm
  have h1 := isLocalDiffeomorphAt_of_comp_right (W.isLocalDiffeomorph_inCollar p)
    (isLocalDiffeomorphAt_congr_of_eventuallyEq (W'.isLocalDiffeomorph_inCollar p) hev)
  exact ⟨h1, (W.preserves_inCollar p).of_comp_right
    ((W'.preserves_inCollar p).congr_of_eventuallyEq hev) (h1.mdifferentiableAt (by simp))
    ((W.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp))⟩

/-- A point of the part lies on the boundary exactly when its image has one of the two heights. -/
theorem IsPart.mem_boundary_iff (h : IsPart H a b W j) (w : W.carrier) :
    w ∈ (𝓡∂ (3 + 1)).boundary W.carrier ↔
      j w ∈ H.inMap '' {p | p.1 = a} ∪ H.outMap '' {p | p.1 = b} := by
  obtain ⟨ε, hε, hj⟩ := h.exists_inCollar
  obtain ⟨ε', hε', hj'⟩ := h.exists_outCollar
  have h0 : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  rw [W.boundary_eq]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hp : p.1.1 0 = 0 := hp
      exact .inl ⟨(a, p.2), rfl, by rw [hj p (hp.trans_lt hε), hp, add_zero]⟩
    · have hp : p.1.1 0 = 0 := hp
      exact .inr ⟨(b, p.2), rfl, by rw [hj' p (hp.trans_lt hε'), hp, sub_zero]⟩
  · rintro (⟨⟨_, y⟩, rfl, he⟩ | ⟨⟨_, y⟩, rfl, he⟩)
    · refine .inl ⟨(halfLineMk 0, y), h0, h.injective ((hj _ (h0.trans_lt hε)).trans ?_)⟩
      exact (congrArg (fun s => H.inMap (s, y)) (by rw [h0, add_zero])).trans he
    · refine .inr ⟨(halfLineMk 0, y), h0, h.injective ((hj' _ (h0.trans_lt hε')).trans ?_)⟩
      exact (congrArg (fun s => H.outMap (s, y)) (by rw [h0, sub_zero])).trans he

/-- **Uniqueness of parts.**  The part of an open cobordism between two heights is unique up to
equivalence of official bordisms. -/
theorem IsPart.equiv_of_isPart (h : IsPart H a b W j) (h' : IsPart H a b W' j') : W.Equiv W' := by
  have hex (w : W.carrier) : ∃ w', j' w' = j w :=
    (h.range_eq.trans h'.range_eq.symm).subset (mem_range_self w)
  choose ψ hψ using hex
  have hbij : Bijective ψ := by
    refine ⟨fun v w hvw => h.injective (by rw [← hψ, hvw, hψ]), fun w' => ?_⟩
    obtain ⟨w, hw⟩ := (h'.range_eq.trans h.range_eq.symm).subset (mem_range_self w')
    exact ⟨w, h'.injective ((hψ w).trans hw)⟩
  have hloc (w : W.carrier) : IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ ψ w ∧
      W.orientation.PreservesAt W'.orientation ψ w := by
    rcases (𝓡∂ (3 + 1)).isInteriorPoint_or_isBoundaryPoint w with hw | hw
    · have hw' : ψ w ∈ (𝓡∂ (3 + 1)).interior W'.carrier := by
        refine ((𝓡∂ (3 + 1)).isInteriorPoint_or_isBoundaryPoint (ψ w)).resolve_right fun hb => ?_
        exact disjoint_left.1 (𝓡∂ (3 + 1)).disjoint_interior_boundary hw
          ((h.mem_boundary_iff w).2 (hψ w ▸ (h'.mem_boundary_iff _).1 hb))
      have hcomp : j' ∘ ψ = j := funext hψ
      have h1 : IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ ψ w :=
        isLocalDiffeomorphAt_of_comp_left h'.injective (h'.isLocalDiffeomorphAt _ hw')
          (hcomp ▸ h.isLocalDiffeomorphAt w hw)
      exact ⟨h1, (h'.preservesAt _ hw').of_comp_left (hcomp ▸ h.preservesAt w hw)
        ((h'.isLocalDiffeomorphAt _ hw').mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp))⟩
    · have hw : w ∈ (𝓡∂ (3 + 1)).boundary W.carrier := hw
      rw [W.boundary_eq] at hw
      rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact h.isLocalDiffeomorphAt_inCollar h' hψ hp
      · obtain ⟨h1, h2⟩ := h.flip.isLocalDiffeomorphAt_inCollar h'.flip hψ hp
        exact ⟨h1, Orientation.preservesAt_neg_neg_iff.1 h2⟩
  have hd : IsLocalDiffeomorph (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ ψ := fun w => (hloc w).1
  exact ⟨hd.diffeomorphOfBijective hbij, fun w => (hloc w).2, h.exists_comp_inCollar h' hψ,
    h.flip.exists_comp_inCollar h'.flip hψ⟩

end Published2.Links.OpenCobordism
