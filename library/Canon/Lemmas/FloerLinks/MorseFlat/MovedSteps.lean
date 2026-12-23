/-
Steps round polygons moved by affine maps of the plane.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Enlarge
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedMaps

/-!
# Moved steps

An orientation preserving affine map takes a step round a polygon to one round the moved polygon,
and a level map of the first to a level map of the second: a flat map whose piece is the levels of
a height is the map of its step.

## Main definitions

* `FloerLinks.MorseFlat.HasLevelStep`: a map is a level map of a step of the right degree.

## Main results

* `FloerLinks.MorseFlat.isFlatStep_diagram`: the moved step.
* `FloerLinks.MorseFlat.isLevelMap_of_height`: a flat map with such levels is a level map.
* `FloerLinks.MorseFlat.isLevelMap_chainMap`: the moved level map.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (A : OrientedAffine) {n : ℕ} [NeZero n] {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}
  {U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

/-- The flows stay. -/
theorem edgeFlow_diagram (D : DrawnDiagram) (p q : ℝ × ℝ) :
    edgeFlow (A.diagram D) (A.map p) (A.map q) = edgeFlow D p q := by
  show ∑ e : Fin D.numEdges, ((if A.map (D.tail e) = A.map p ∧ A.map (D.head e) = A.map q then
    (1 : ℤ) else 0) - if A.map (D.tail e) = A.map q ∧ A.map (D.head e) = A.map p then 1 else 0) = _
  simp only [A.map.injective.eq_iff]
  rfl

/-- The segments in the disc are moved. -/
theorem discSegments_diagram (D : DrawnDiagram) :
    discSegments (A.diagram D) (A.map '' U) = Prod.map A.map A.map '' discSegments D U := by
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, (A.inDisc_diagram (D := D) e).1 he, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, (A.inDisc_diagram (D := D) e).2 he, rfl⟩

/-- So are their points. -/
theorem discSupport_diagram (D : DrawnDiagram) :
    discSupport (A.diagram D) (A.map '' U) = A.map '' discSupport D U := by
  simp only [discSupport, discSegments_diagram, biUnion_image, image_iUnion₂, Prod.map,
    A.image_segment]

/-- So is the fan. -/
theorem fanRegion_map : fanRegion (A.map ∘ P) (A.map C) = A.map '' fanRegion P C := by
  simp only [fanRegion, image_iUnion, A.image_convexHull, ← range_comp, Function.comp_apply]
  refine iUnion_congr fun j => congrArg (convexHull ℝ) (congrArg range (funext fun k => ?_))
  fin_cases k <;> rfl

/-- **A moved step is a step.** -/
theorem isFlatStep_diagram (h : IsFlatStep D D' U P C) :
    IsFlatStep (A.diagram D) (A.diagram D') (A.map '' U) (A.map ∘ P) (A.map C) := by
  have hinj := A.map.injective
  have hpair : ∀ p q, ({A.map p, A.map q} : Set (ℝ × ℝ)) = A.map '' {p, q} := fun p q =>
    (image_pair _ p q).symm
  have hmem : ∀ {x}, x ∈ discSegments (A.diagram D) (A.map '' U) ∪
      discSegments (A.diagram D') (A.map '' U) → ∃ s ∈ discSegments D U ∪ discSegments D' U,
        Prod.map A.map A.map s = x := by
    intro x hx
    rwa [discSegments_diagram, discSegments_diagram, ← image_union] at hx
  refine
    { agree := A.agreeOutside_diagram h.agree
      card := h.card
      corner_mem := fun j => A.interior_image (U := U) ▸ mem_image_of_mem _ (h.corner_mem j)
      centre_mem := mem_image_of_mem _ h.centre_mem
      convex := ?_, step := fun p q => ?_, meet := ?_, polygon := fun x hx => ?_
      valence := fun p hp => ?_, rim := fun x hx hout => ?_
      exit_first := h.exit_first.imp fun j hj => by simpa [edgeFlow_diagram] using hj
      exit_second := h.exit_second.imp fun j hj => by simpa [edgeFlow_diagram] using hj
      exit_both := h.exit_both.imp fun j hj => by simpa [edgeFlow_diagram] using hj }
  · obtain ⟨σ, hfan, hconv⟩ := h.convex
    refine ⟨σ, ⟨fun j => ?_, fun j k => ?_, hinj.comp hfan.injective⟩, fun j => ?_⟩ <;>
      simp only [Function.comp_apply, A.det2_map_diff, mul_left_comm σ]
    exacts [mul_pos A.scale_pos (hfan.turn j), mul_nonneg A.scale_pos.le (hfan.side j k),
      mul_pos A.scale_pos (hconv j)]
  · obtain ⟨p, rfl⟩ := A.map.surjective p
    obtain ⟨q, rfl⟩ := A.map.surjective q
    rw [edgeFlow_diagram, edgeFlow_diagram, h.step]
    simp only [polygonTurns, Function.comp_apply, hinj.eq_iff]
  · rw [discSegments_diagram, discSegments_diagram]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, hpair, ← A.image_segment, ← image_inter hinj,
      image_eq_image hinj, image_subset_image_iff hinj]
    exact h.meet s hs t ht
  · obtain ⟨s, hs, rfl⟩ := hmem hx
    simp only [Prod.map_fst, Prod.map_snd, hpair, range_comp, ← A.image_convexHull,
      ← A.image_segment, ← image_inter hinj, image_eq_image hinj, image_subset_image_iff hinj,
      Function.comp_apply]
    exact h.polygon s hs
  · rw [A.interior_image] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    rw [discSegments_diagram, discSegments_diagram, ← image_union]
    refine le_of_eq_of_le ?_ (h.valence p hp)
    conv_rhs => rw [← ncard_image_of_injective _ hinj]
    congr 1
    ext y
    obtain ⟨q, rfl⟩ := A.map.surjective y
    simp only [mem_ofPred_eq, hinj.mem_set_image, ← Prod.map_apply,
      (hinj.prodMap hinj).mem_set_image]
  · obtain ⟨s, hs, rfl⟩ := hmem hx
    rw [A.interior_image, Prod.map_fst, Prod.map_snd, hinj.mem_set_image,
      hinj.mem_set_image] at hout
    rw [discSegments_diagram, discSegments_diagram]
    exact (h.rim s hs hout).imp (mem_image_of_mem _) (mem_image_of_mem _)

/-- The weights of a moved step are those of the step. -/
theorem legWeight_diagram (D : DrawnDiagram) (i : Fin n) :
    legWeight N 1 (edgeFlow (A.diagram D) ((A.map ∘ P) (i - 1)) ((A.map ∘ P) i))
        (edgeFlow (A.diagram D) ((A.map ∘ P) i) ((A.map ∘ P) (i + 1))) =
      legWeight N 1 (edgeFlow D (P (i - 1)) (P i)) (edgeFlow D (P i) (P (i + 1))) := by
  simp only [Function.comp_apply, edgeFlow_diagram]

/-- **A flat map whose piece is the levels of a height is a level map.** -/
theorem isLevelMap_of_height (h : IsFlatStep D D' U P C)
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1))))
    {T : LocalTerm N} {F : GradedChainMap N D D' d} (hF : IsFlatMap U T F) {f : ℝ × ℝ → ℝ}
    (hc : ContinuousOn f (discSupport D U ∪ discSupport D' U ∪ fanRegion P C))
    (hr : MapsTo f (discSupport D U ∪ discSupport D' U ∪ fanRegion P C) (Ioo 0 1))
    (he : ∀ q ∈ discSupport D U ∪ discSupport D' U ∪ fanRegion P C, q ∉ interior U → f q = 5 / 8)
    (hs : T.support = levelSupport (discSupport D U) (discSupport D' U) (fanRegion P C) f) :
    h.IsLevelMap T F := by
  obtain ⟨s, T', G, g, -, hG, hcomp, hrange, hseg, hfan, hsupp⟩ :=
    h.exists_isFlatMap_levels hd fun _ => 0
  obtain ⟨-, -, g', hc', hr', he', hs'⟩ :=
    h.isLevelMap_of_levels hG hcomp hrange hseg hfan hsupp
  refine ⟨hF, fun r => ?_, f, hc, hr, he, hs⟩
  rw [← hcomp r]
  refine FlatMap.component_eq_of_relHomeomorph (f := heightShift f g') (g := heightShift g' f)
    hF hG ?_ r _
  rw [hs, hs']
  refine isRelHomeomorph_levelSupport hc hc' hr hr' fun q hq => ?_
  have hout := FlatMap.rimPoints_subset hq.2
  rw [he q hq.1 hout, he' q hq.1 hout]

/-- **A moved level map is a level map.** -/
theorem isLevelMap_chainMap {h : IsFlatStep D D' U P C}
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1))))
    {T : LocalTerm N} {F : GradedChainMap N D D' d} (hF : h.IsLevelMap T F) :
    (isFlatStep_diagram A h).IsLevelMap (A.term T) (A.chainMap F) := by
  obtain ⟨hmap, -, f, hc, hr, he, hs⟩ := hF
  set K := discSupport D U ∪ discSupport D' U ∪ fanRegion P C with hK
  have hdom : discSupport (A.diagram D) (A.map '' U) ∪ discSupport (A.diagram D') (A.map '' U) ∪
      fanRegion (A.map ∘ P) (A.map C) = A.map '' K := by
    rw [discSupport_diagram, discSupport_diagram, fanRegion_map, hK, image_union, image_union]
  refine isLevelMap_of_height _ (hd.trans (by simp only [legWeight_diagram]))
    (isFlatMap_chainMap A hmap) (f := f ∘ A.map.symm) ?_ ?_ ?_ ?_
  · rw [hdom]
    refine hc.comp A.planeHomeo.symm.continuous.continuousOn ?_
    rintro _ ⟨q, hq, rfl⟩
    simpa using hq
  · rw [hdom]
    rintro _ ⟨q, hq, rfl⟩
    simpa using hr hq
  · rw [hdom]
    rintro _ ⟨q, hq, rfl⟩ hout
    rw [A.interior_image, A.map.injective.mem_set_image] at hout
    simpa using he q hq hout
  · rw [A.support_term, hs, discSupport_diagram, discSupport_diagram, fanRegion_map]
    ext ⟨y, t⟩
    obtain ⟨q, rfl⟩ := A.map.surjective y
    show planeMap A.perm (q, t) ∈ planeMap A.perm '' _ ↔ _
    rw [(planeMap A.perm).injective.mem_set_image]
    simp only [levelSupport, mem_union, mem_ofPred_eq, A.map.injective.mem_set_image,
      Function.comp_apply]
    simp only [AffineEquiv.symm_apply_apply]

/-- The map is a level map of a step round a polygon of `n` corners, of the degree of that
step. -/
def HasLevelStep (n : ℕ) [NeZero n] (U : Set (ℝ × ℝ)) (T : LocalTerm N)
    (F : GradedChainMap N D D' d) : Prop :=
  ∃ (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) (h : IsFlatStep D D' U P C),
    2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1))) ∧ h.IsLevelMap T F

/-- A moved map of a level step is one. -/
theorem HasLevelStep.chainMap {T : LocalTerm N} {F : GradedChainMap N D D' d}
    (h : HasLevelStep n U T F) :
    HasLevelStep n (A.map '' U) (A.term T) (A.chainMap F) := by
  obtain ⟨P, C, hs, hd, hF⟩ := h
  exact ⟨_, _, isFlatStep_diagram A hs, hd.trans (by simp only [legWeight_diagram]),
    isLevelMap_chainMap A hd hF⟩

end FloerLinks.MorseFlat

end
