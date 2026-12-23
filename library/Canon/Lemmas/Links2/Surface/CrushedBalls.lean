import Canon.Lemmas.Surface.GenusReduction

/-!
# Balls crushed to points

A family of closed balls in open copies of a normed space, indexed by a compact space, can be
crushed to their centres by a continuous closed map that changes nothing far from the balls and is
injective off them.

## Main definitions

* `Published2.Links.CrushedBalls.crush`: the radial map of a normed space that crushes the closed
  unit ball.
* `Published2.Links.CrushedBalls.crushAt`: the map that crushes a family of balls.

## Main results

* `Published2.Links.CrushedBalls.continuous_crushAt`,
  `Published2.Links.CrushedBalls.isClosedMap_crushAt`,
  `Published2.Links.CrushedBalls.bijOn_crushAt`.
-/

open Set Metric Topology RadialCollapse

noncomputable section

namespace Published2.Links.CrushedBalls

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial map of a normed space that crushes the closed unit ball to the origin and moves no
point of norm at least two. -/
def crush (x : V) : V := (max 0 (push 1 ‖x‖) / ‖x‖) • x

/-- The closed unit ball is crushed. -/
theorem crush_of_norm_le {x : V} (hx : ‖x‖ ≤ 1) : crush x = 0 := by
  have h : push 1 ‖x‖ ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [crush, max_eq_left h, zero_div, zero_smul]

/-- Off the closed unit ball the map is a push towards the origin. -/
theorem crush_of_one_lt {x : V} (hx : 1 < ‖x‖) : crush x = pushMap 1 x := by
  rw [crush, max_eq_right (push_pos one_pos hx).le, pushMap]

/-- The points of norm at least two do not move. -/
theorem crush_of_two_le {x : V} (hx : 2 ≤ ‖x‖) : crush x = x := by
  rw [crush_of_one_lt (by linarith), pushMap_of_le one_pos (by linarith)]

/-- The map is continuous. -/
theorem continuous_crush : Continuous (crush : V → V) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (continuousAt_const (y := (0 : V))).congr ?_
    filter_upwards [ball_mem_nhds (0 : V) one_pos] with y hy
    exact (crush_of_norm_le (mem_ball_zero_iff.1 hy).le).symm
  · exact ((continuousAt_const.max ((continuous_push 1).comp continuous_norm).continuousAt).div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 hx)).smul continuousAt_id

/-- Off the closed unit ball the map is a bijection onto the complement of the origin. -/
theorem bijOn_crush : BijOn (crush : V → V) {x | 1 < ‖x‖} {0}ᶜ := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun x hx => ⟨pullMap 1 x, ?_, ?_⟩⟩
  · rw [mem_compl_singleton_iff, crush_of_one_lt hx, ← norm_pos_iff, norm_pushMap one_pos hx]
    exact push_pos one_pos hx
  · rw [crush_of_one_lt hx, crush_of_one_lt hy] at h
    rw [← pullMap_pushMap one_pos hx, h, pullMap_pushMap one_pos hy]
  · exact (one_lt_pull one_pos (norm_pos_iff.2 hx)).trans_eq (norm_pullMap one_pos hx).symm
  · rw [crush_of_one_lt, pushMap_pullMap one_pos hx]
    exact (one_lt_pull one_pos (norm_pos_iff.2 hx)).trans_eq (norm_pullMap one_pos hx).symm

variable {Z M : Type*} [TopologicalSpace Z] [Nonempty Z] [TopologicalSpace M] {D : Z × V → M}
  (hD : IsOpenEmbedding D)

/-- The map of a space with open copies of a normed space that crushes the closed unit balls in
these copies to their centres. -/
def crushAt : M → M := transport hD (Prod.map id crush)

/-- The map in the copies of the normed space. -/
theorem crushAt_apply (z : Z) (v : V) : crushAt hD (D (z, v)) = D (z, crush v) :=
  transport_apply hD _ _

/-- Nothing moves outside the balls of radius two. -/
theorem crushAt_of_notMem {y : M} (hy : y ∉ D '' (univ ×ˢ ball 0 2)) : crushAt hD y = y :=
  transport_of_notMem_image hD (f := Prod.map id crush) (K := univ ×ˢ ball 0 2)
    (fun _ hx => Prod.ext rfl (crush_of_two_le (not_lt.1 fun h =>
      hx ⟨trivial, mem_ball_zero_iff.2 h⟩))) hy

variable [CompactSpace Z] [ProperSpace V] [T2Space M]

/-- The map is continuous. -/
theorem continuous_crushAt : Continuous (crushAt hD) := by
  have h := continuousOn_transport hD isOpen_univ (isCompact_univ.prod (isCompact_closedBall 0 2))
    (continuous_id.prodMap (continuous_crush (V := V))).continuousOn
    fun x hx => Prod.ext rfl (crush_of_two_le (not_lt.1 fun h =>
      hx ⟨trivial, mem_closedBall_zero_iff.2 h.le⟩))
  rwa [compl_univ, image_empty, compl_empty, continuousOn_univ] at h

/-- The map is closed. -/
theorem isClosedMap_crushAt : IsClosedMap (crushAt hD) := fun C hC => by
  have h : crushAt hD '' C = crushAt hD '' (C ∩ D '' (univ ×ˢ closedBall 0 2)) ∪
      C \ D '' (univ ×ˢ ball 0 2) := by
    refine subset_antisymm ?_ (union_subset (image_mono inter_subset_left) fun y hy =>
      ⟨y, hy.1, crushAt_of_notMem hD hy.2⟩)
    rintro _ ⟨y, hy, rfl⟩
    by_cases h : y ∈ D '' (univ ×ˢ ball 0 2)
    · exact .inl ⟨y, ⟨hy, image_mono (prod_mono_right ball_subset_closedBall) h⟩, rfl⟩
    · exact .inr ((crushAt_of_notMem hD h).symm ▸ ⟨hy, h⟩)
  rw [h]
  have hK : IsCompact (D '' (univ ×ˢ closedBall 0 2)) :=
    (isCompact_univ.prod (isCompact_closedBall 0 2)).image hD.continuous
  exact ((hK.inter_left hC).image (continuous_crushAt hD)).isClosed.union
    (hC.sdiff (hD.isOpenMap _ (isOpen_univ.prod isOpen_ball)))

omit [CompactSpace Z] [ProperSpace V] [T2Space M] in
/-- Off the crushed balls the map is a bijection onto the complement of their centres. -/
theorem bijOn_crushAt :
    BijOn (crushAt hD) (D '' (univ ×ˢ closedBall 0 1))ᶜ (D '' (univ ×ˢ {0}))ᶜ := by
  have hr : ∀ y ∉ range D, crushAt hD y = y := fun y hy => transport_of_notMem hD _ hy
  have hc : ∀ y ∈ (D '' (univ ×ˢ closedBall 0 1))ᶜ,
      (∃ z v, 1 < ‖v‖ ∧ D (z, v) = y) ∨ y ∉ range D := fun y hy => by
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨⟨z, v⟩, rfl⟩ := not_not.1 h
    exact ⟨z, v, not_le.1 fun h => hy ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun y hy => ?_⟩
  · rcases hc y hy with ⟨z, v, hv, rfl⟩ | h
    · rw [crushAt_apply]
      rintro ⟨x, hx, h⟩
      exact bijOn_crush.mapsTo hv ((congrArg Prod.snd (hD.injective h)).symm.trans hx.2)
    · exact (hr y h).symm ▸ fun h' => h (image_subset_range _ _ h')
  · rcases hc y hy with ⟨z, v, hv, rfl⟩ | h1 <;> rcases hc y' hy' with ⟨z', v', hv', rfl⟩ | h2
    · rw [crushAt_apply, crushAt_apply] at h
      have h' := Prod.ext_iff.1 (hD.injective h)
      exact congrArg D (Prod.ext h'.1 (bijOn_crush.injOn hv hv' h'.2))
    · exact absurd ⟨_, (crushAt_apply hD z v).symm.trans (h.trans (hr y' h2))⟩ h2
    · exact absurd ⟨_, (crushAt_apply hD z' v').symm.trans (h.symm.trans (hr y h1))⟩ h1
    · rwa [hr y h1, hr y' h2] at h
  · by_cases h : y ∈ range D
    · obtain ⟨⟨z, v⟩, rfl⟩ := h
      have hv : v ∈ ({0} : Set V)ᶜ := fun h => hy ⟨_, ⟨trivial, h⟩, rfl⟩
      obtain ⟨w, hw, hwv⟩ := bijOn_crush.surjOn hv
      refine ⟨D (z, w), ?_, (crushAt_apply hD z w).trans (congrArg (fun x => D (z, x)) hwv)⟩
      rintro ⟨x, hx, h⟩
      have h' : x.2 = w := congrArg Prod.snd (hD.injective h)
      exact (mem_closedBall_zero_iff.1 hx.2).not_gt (h' ▸ hw)
    · exact ⟨y, fun h' => h (image_subset_range _ _ h'), hr y h⟩

end Published2.Links.CrushedBalls

end
