/-
Maps of Reidemeister moves moved by affine maps.
-/
import Canon.Lemmas.FloerLinks.Moved.Foam

/-!
# Moved Reidemeister moves

An oriented affine map of the plane takes the map of a Reidemeister move in a disc to the map of
one in the moved disc, so a move with a map in standard position has one in every position that is
an affine image of it.

* `FloerLinks.OrientedAffine.isLocalMapWith_chainMap`: local maps go to local maps.
* `FloerLinks.OrientedAffine.isReidemeisterMap_chainMap`: maps of moves go to maps of moves.
-/

open GlFoam FoamCat

noncomputable section

namespace FloerLinks

namespace OrientedAffine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (A : OrientedAffine) {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- A component of the carried map. -/
theorem component_chainMap (f : GradedChainMap N D D' d) (r : D.State) (r' : D'.State)
    (x : StateSpace N ℤ (D.resolution r)) :
    (A.chainMap f).component (A.stateEquiv D r) (A.stateEquiv D' r')
        (A.stateSpaceEquiv N D r x) =
      A.stateSpaceEquiv N D' r' (f.component r r' x) := by
  classical
  have key : ∀ i, ∀ (q : {s : D.State // D.stateDegree s = i})
      (q' : {s : D'.State // D'.stateDegree s = i}) (x : StateSpace N ℤ (D.resolution q.1)),
      (A.chainMap f).toFun i (Pi.single (M := fun s : {s : (A.diagram D).State //
          (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
          (A.degreeEquiv D i q) (A.stateSpaceEquiv N D q.1 x)) (A.degreeEquiv D' i q') =
        A.stateSpaceEquiv N D' q'.1 (f.toFun i (Pi.single
          (M := fun s : {s : D.State // D.stateDegree s = i} => StateSpace N ℤ (D.resolution s.1))
          q x) q') := by
    intro i q q' x
    have hs : A.chainEquiv N D i (Pi.single
          (M := fun s : {s : D.State // D.stateDegree s = i} => StateSpace N ℤ (D.resolution s.1))
          q x) = Pi.single (M := fun s : {s : (A.diagram D).State //
          (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
          (A.degreeEquiv D i q) (A.stateSpaceEquiv N D q.1 x) := by
      funext s
      obtain ⟨p, rfl⟩ := (A.degreeEquiv D i).surjective s
      rw [chainEquiv_apply]
      by_cases h : p = q
      · subst h
        exact (congrArg (A.stateSpaceEquiv N D p.1) (Pi.single_eq_same
            (M := fun s : {s : D.State // D.stateDegree s = i} =>
            StateSpace N ℤ (D.resolution s.1)) p x)).trans
          (Pi.single_eq_same (M := fun s : {s : (A.diagram D).State //
            (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
            (A.degreeEquiv D i p) (A.stateSpaceEquiv N D p.1 x)).symm
      · exact ((congrArg (A.stateSpaceEquiv N D p.1) (Pi.single_eq_of_ne
            (M := fun s : {s : D.State // D.stateDegree s = i} =>
            StateSpace N ℤ (D.resolution s.1)) h x)).trans
          (map_zero (A.stateSpaceEquiv N D p.1))).trans
          (Pi.single_eq_of_ne (M := fun s : {s : (A.diagram D).State //
            (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
            ((A.degreeEquiv D i).injective.ne h) (A.stateSpaceEquiv N D q.1 x)).symm
    simp only [chainMap, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hs,
      LinearEquiv.symm_apply_apply, chainEquiv_apply]
    rfl
  unfold GradedChainMap.component
  by_cases h : D'.stateDegree r' = D.stateDegree r
  · rw [dif_pos h, dif_pos (by rw [A.stateDegree_stateEquiv, A.stateDegree_stateEquiv, h])]
    have h' := (A.stateDegree_stateEquiv D r).symm
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    have : ∀ (i : ℤ) (hi : (A.diagram D).stateDegree (A.stateEquiv D r) = i)
        (hr : D.stateDegree r = i) (hr' : D'.stateDegree r' = i),
        (A.chainMap f).toFun i (Pi.single (M := fun s : {s : (A.diagram D).State //
          (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
          ⟨A.stateEquiv D r, hi⟩ (A.stateSpaceEquiv N D r x))
          ⟨A.stateEquiv D' r', by rw [A.stateDegree_stateEquiv, hr']⟩ =
        A.stateSpaceEquiv N D' r' (f.toFun i (Pi.single
          (M := fun s : {s : D.State // D.stateDegree s = i} => StateSpace N ℤ (D.resolution s.1))
          ⟨r, hr⟩ x) ⟨r', hr'⟩) :=
      fun i hi hr hr' => key i ⟨r, hr⟩ ⟨r', hr'⟩ x
    have eq : ∀ {i j : ℤ} (e : i = j) (hi : (A.diagram D).stateDegree (A.stateEquiv D r) = i)
        (hi' : (A.diagram D').stateDegree (A.stateEquiv D' r') = i),
        (A.chainMap f).toFun i (Pi.single (M := fun s : {s : (A.diagram D).State //
          (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
          ⟨A.stateEquiv D r, hi⟩ (A.stateSpaceEquiv N D r x)) ⟨A.stateEquiv D' r', hi'⟩ =
        (A.chainMap f).toFun j (Pi.single (M := fun s : {s : (A.diagram D).State //
          (A.diagram D).stateDegree s = j} => StateSpace N ℤ ((A.diagram D).resolution s.1))
          ⟨A.stateEquiv D r, hi.trans e⟩ (A.stateSpaceEquiv N D r x))
          ⟨A.stateEquiv D' r', hi'.trans e⟩ := by
      rintro i j rfl hi hi'; rfl
    exact (eq h'.symm rfl _).trans (this _ (h'.symm) rfl h)
  · rw [dif_neg h, dif_neg (by rwa [A.stateDegree_stateEquiv, A.stateDegree_stateEquiv]),
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A state of a moved diagram comes from one of the diagram. -/
theorem forall_state {P : (A.diagram D).State → Prop} :
    (∀ R, P R) ↔ ∀ r, P (A.stateEquiv D r) :=
  (A.stateEquiv D).surjective.forall

/-- The choices inside stay. -/
theorem innerState_stateEquiv (r : D.State) :
    innerState (A.diagram D) m (A.stateEquiv D r) = innerState D m r := rfl

/-- Agreement outside stays. -/
theorem sameOuter_stateEquiv (r : D.State) (r' : D'.State) :
    SameOuter (A.diagram D) (A.diagram D') m (A.stateEquiv D r) (A.stateEquiv D' r') ↔
      SameOuter D D' m r r' := Iff.rfl

/-- The moved list of pieces. -/
abbrev terms (tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) :
    (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun a b => (tf a b).map A.term

/-- Linear maps that agree on the images of an isomorphism are equal. -/
theorem component_ext {r : D.State} {M : Type} [AddCommGroup M] [Module (SymPoly N ℤ) M]
    {u v : StateSpace N ℤ ((A.diagram D).resolution (A.stateEquiv D r)) →ₗ[SymPoly N ℤ] M}
    (h : ∀ x, u (A.stateSpaceEquiv N D r x) = v (A.stateSpaceEquiv N D r x)) : u = v :=
  LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := (A.stateSpaceEquiv N D r).surjective y
    exact h x

/-- **Maps made of pieces go to maps made of the moved pieces.** -/
theorem isLocalMapWith_chainMap {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N D D' d} (h : IsLocalMapWith U m tf f) :
    IsLocalMapWith (A.map '' U) m (A.terms tf) (A.chainMap f) := by
  refine A.forall_state.2 fun r => A.forall_state.2 fun r' => ⟨fun hs => ?_, fun hs => ?_⟩
  · refine A.component_ext fun x => ?_
    rw [component_chainMap, (h r r').1 hs]
    simp
  · obtain ⟨W, hW, hf⟩ := (h r r').2 hs
    let L := tf (innerState D m r) (innerState D' m r')
    refine ⟨fun k => A.foam (A.isRenaming_resolution D r) (A.isRenaming_resolution D' r')
      (W (k.cast (List.length_map _))), fun k => ?_, A.component_ext fun x => ?_⟩
    · rw [show List.get _ k = A.term (L.get (k.cast (List.length_map _))) from
        List.getElem_map A.term]
      exact A.isRealizedBy_term _ _ (hW _)
    · rw [component_chainMap, hf]
      simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
      refine Fintype.sum_equiv (finCongr (List.length_map A.term).symm) _ _ fun k => ?_
      show _ = ((L.map A.term)[(k : ℕ)]'(by simp; exact k.isLt)).coeff •
        StateSpace.foamMap N ℤ (A.foam _ _ (W k)) _
      rw [List.getElem_map, coeff_term, foamMap_foam]
      rfl

/-- The segments in the moved disc. -/
theorem inDisc_diagram (e : Fin D.numEdges) :
    InDisc (A.diagram D) (A.map '' U) e ↔ InDisc D U e :=
  and_congr A.map.injective.mem_set_image A.map.injective.mem_set_image

/-- The moved interior. -/
theorem interior_image : interior (A.map '' U) = A.map '' interior U := by
  rw [← A.coe_planeHomeo, A.planeHomeo.image_interior]

/-- The moved diagram fits the moved disc. -/
theorem fitsDisc_diagram (h : FitsDisc D U m) : FitsDisc (A.diagram D) (A.map '' U) m := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, fun e => (h₂ e).imp (A.inDisc_diagram (D := D) e).2 fun he => ?_, fun c hc => ?_,
    fun c hc => (h₄ c hc).imp (A.inDisc_diagram (D := D) _).2 (A.inDisc_diagram (D := D) _).2⟩
  · show segment ℝ (A.map _) (A.map _) ∩ _ = ∅
    rw [A.interior_image, ← A.image_segment, ← Set.image_inter A.map.injective, he,
      Set.image_empty]
  · show convexHull ℝ ({A.map _, A.map _, A.map _, A.map _} : Set (ℝ × ℝ)) ∩ _ = ∅
    rw [A.interior_image, ← A.image_four, ← A.image_convexHull,
      ← Set.image_inter A.map.injective]
    exact Set.image_eq_empty.2 (h₃ c hc)

/-- Segments outside and inside as sets. -/
theorem setOf_segments (D : DrawnDiagram) (P : Fin D.numEdges → Prop) :
    {x | ∃ e, P e ∧ x = ((A.diagram D).tail e, (A.diagram D).head e)} =
      Prod.map A.map A.map '' {x | ∃ e, P e ∧ x = (D.tail e, D.head e)} := by
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩

/-- Diagrams that agree outside the disc are moved to such diagrams. -/
theorem agreeOutside_diagram (h : AgreeOutside D D' U m) :
    AgreeOutside (A.diagram D) (A.diagram D') (A.map '' U) m := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨?_, h₂.image A.planeHomeo.continuous, ?_, h₄, h₅, A.fitsDisc_diagram h₆,
    A.fitsDisc_diagram h₇, ?_, fun c c' hc hm => ?_⟩
  · exact h₁.affine_image (f := A.map.toAffineMap) A.planeHomeo.isOpenMap
  · rw [A.interior_image]
    exact h₃.image _
  · rw [A.setOf_segments D, A.setOf_segments D']
    simp only [A.inDisc_diagram, h₈]
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := h₉ c c' hc hm
    exact ⟨congrArg A.map e₁, congrArg A.map e₂, congrArg A.map e₃, congrArg A.map e₄⟩

/-- Diagrams that are the same inside stay so. -/
theorem sameInside_diagram {E : DrawnDiagram} {m' : ℕ} (h : SameInside D E U m m') :
    SameInside (A.diagram D) (A.diagram E) (A.map '' U) m m' := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, h₂, fun c c' hc hcc => ?_⟩
  · rw [A.setOf_segments D, A.setOf_segments E]
    simp only [A.inDisc_diagram, h₁]
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := h₃ c c' hc hcc
    exact ⟨congrArg A.map e₁, congrArg A.map e₂, congrArg A.map e₃, congrArg A.map e₄⟩

/-- The arcs in the disc stay. -/
theorem sameArc_diagram : SameArc (A.diagram D) (A.map '' U) = SameArc D U := by
  unfold SameArc
  rw [show DiscNeighbours (A.diagram D) (A.map '' U) = DiscNeighbours D U from
    funext fun x => funext fun y => propext (by
      simp only [DiscNeighbours, A.inDisc_diagram, A.map.injective.eq_iff])]

/-- The shape of a move stays. -/
theorem isMoveShape_diagram {a k : ℕ} (h : IsMoveShape D U m a k) :
    IsMoveShape (A.diagram D) (A.map '' U) m a k := by
  simpa only [IsMoveShape, A.inDisc_diagram, A.sameArc_diagram, A.map.injective.eq_iff] using h

/-- Strands in layers are moved to such strands. -/
theorem liesInLayers_diagram {h : ℝ × ℝ → ℤ} (hl : LiesInLayers D U h) :
    LiesInLayers (A.diagram D) (A.map '' U) (h ∘ A.map.symm) := by
  simpa only [LiesInLayers, A.inDisc_diagram, diagram, Function.comp_apply,
    AffineEquiv.symm_apply_apply] using hl

/-- What comes after what on a strand stays. -/
theorem leadsOn_diagram : LeadsOn (A.diagram D) (A.map '' U) = LeadsOn D U := by
  unfold LeadsOn
  simp only [A.inDisc_diagram, A.map.injective.eq_iff]

/-- The signs of crossings stay. -/
theorem crossingSign_diagram (D : DrawnDiagram) (c : Fin D.numCrossings) :
    (A.diagram D).crossingSign c = D.crossingSign c := by
  classical
  exact if_congr (A.isPositive_diagram D c) rfl rfl

/-- The homeomorphism of space that moves the pieces. -/
def spaceHomeo : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := A.planeHomeo.prodCongr (Homeomorph.refl ℝ)

/-- It moves the points of a piece. -/
theorem support_term_eq (T : LocalTerm N) : (A.term T).support = A.spaceHomeo '' T.support :=
  A.support_term T

/-- A sheet beside a cup or cap is moved to one. -/
theorem isSheetBeside_term {T : LocalTerm N} {h : ℝ} {S B : Set ((ℝ × ℝ) × ℝ)}
    (hT : IsSheetBeside T h S B) :
    IsSheetBeside (A.term T) h (A.spaceHomeo '' S) (A.spaceHomeo '' B) := by
  obtain ⟨hc, hd, hs, hSB, ⟨e⟩, ⟨e'⟩, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, hB⟩ := hT
  exact ⟨hc, congrArg (List.map _) hd, by rw [A.support_term_eq, hs, Set.image_union],
    (Set.disjoint_image_iff A.spaceHomeo.injective).2 hSB, ⟨(A.spaceHomeo.image S).symm.trans e⟩,
    ⟨(A.spaceHomeo.image B).symm.trans e'⟩, ⟨_, Set.mem_image_of_mem _ hp, hp'⟩,
    ⟨_, Set.mem_image_of_mem _ hq, hq'⟩, Set.forall_mem_image.2 hB⟩

/-- A decorated piece is moved to one. -/
theorem map_decorated (c : ℕ → ℕ → SymPoly N ℤ) (T : LocalTerm N) (x y : (ℝ × ℝ) × ℝ) :
    (decorated c T x y).map A.term =
      decorated c (A.term T) (A.spaceHomeo x) (A.spaceHomeo y) := by
  rw [decorated, List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun i =>
    List.map_map.trans (List.map_congr_left fun k _ => ?_))
  refine Prod.ext rfl (Prod.ext rfl ?_)
  refine List.map_append.trans ?_
  rw [List.map_replicate, List.map_replicate]
  rfl

/-- A cup is moved to one. -/
theorem isCup_map {L : List (LocalTerm N)} : IsCup L → IsCup (L.map A.term) := by
  rintro ⟨T, S, B, hT, rfl⟩
  exact ⟨_, _, _, A.isSheetBeside_term hT, rfl⟩

/-- A cap is moved to one. -/
theorem isCap_map {L : List (LocalTerm N)} : IsCap L → IsCap (L.map A.term) := by
  rintro ⟨T, S, B, hT, rfl⟩
  exact ⟨_, _, _, A.isSheetBeside_term hT, rfl⟩

/-- A decorated cup is moved to one. -/
theorem isDecoratedCup_map {L : List (LocalTerm N)} :
    IsDecoratedCup L → IsDecoratedCup (L.map A.term) := by
  rintro ⟨c, T, S, B, hc, hT, x, hx, y, hy, rfl⟩
  exact ⟨_, _, _, _, hc, A.isSheetBeside_term hT, _, Set.mem_image_of_mem _ hx, _,
    Set.mem_image_of_mem _ hy, A.map_decorated c T x y⟩

/-- A decorated cap is moved to one. -/
theorem isDecoratedCap_map {L : List (LocalTerm N)} :
    IsDecoratedCap L → IsDecoratedCap (L.map A.term) := by
  rintro ⟨c, T, S, B, hc, hT, x, hx, y, hy, rfl⟩
  exact ⟨_, _, _, _, hc, A.isSheetBeside_term hT, _, Set.mem_image_of_mem _ hx, _,
    Set.mem_image_of_mem _ hy, A.map_decorated c T x y⟩

/-- An identity is moved to one. -/
theorem isIdentity_map {L : List (LocalTerm N)} : IsIdentity L → IsIdentity (L.map A.term) := by
  rintro ⟨T, hT, rfl⟩
  exact ⟨_, A.isDiscs_term hT, rfl⟩

/-- The piece of a digon is moved to one. -/
theorem isDigon_map {ε : ℤ} {L : List (LocalTerm N)} : IsDigon ε L → IsDigon ε (L.map A.term) := by
  rintro ⟨T, hc, hd, ⟨e⟩, rfl⟩
  refine ⟨A.term T, hc, congrArg (List.map _) hd,
    ⟨(Homeomorph.setCongr ?_).trans ((A.spaceHomeo.image _).symm.trans e)⟩, rfl⟩
  refine Eq.trans ?_ (A.support_term_eq ((1, {p ∈ T.pieces | p.2 = 2}, []) : LocalTerm N))
  refine congrArg (fun S : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) =>
    ⋃ p ∈ S, convexHull ℝ (Set.range p.1)) (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨⟨p, hp, rfl⟩, h2⟩
    exact ⟨p, ⟨hp, h2⟩, rfl⟩
  · rintro ⟨p, ⟨hp, h2⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, h2⟩

section Matrix

variable {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}

/-- The entries of a first move are moved to such entries. -/
theorem hasFirstEntries_terms (h : HasFirstEntries D' m tf tg) :
    HasFirstEntries (A.diagram D') m (A.terms tf) (A.terms tg) := by
  refine ⟨fun c hc => ?_, fun s hs => (h.2 s hs).imp (congrArg (List.map A.term))
    (congrArg (List.map A.term))⟩
  rw [A.isPositive_diagram D' c]
  exact (h.1 c hc).imp (fun h q => (h q).imp A.isCup_map A.isDecoratedCap_map)
    fun h q => (h q).imp A.isDecoratedCup_map A.isCap_map

/-- Strands in the same layers are moved to such strands. -/
theorem lieInSameLayers_diagram (h : LieInSameLayers D D' U) :
    LieInSameLayers (A.diagram D) (A.diagram D') (A.map '' U) := by
  obtain ⟨l, l', hl, hl', he⟩ := h
  refine ⟨_, _, A.liesInLayers_diagram hl, A.liesInLayers_diagram hl', fun x hx => he fun h => ?_⟩
  rw [A.interior_image] at hx
  exact hx ⟨_, h, A.map.apply_symm_apply x⟩

/-- The entries of a second move are moved to such entries. -/
theorem hasSecondEntries_terms (h : HasSecondEntries D' U m tf tg) :
    HasSecondEntries (A.diagram D') (A.map '' U) m (A.terms tf) (A.terms tg) := by
  have e : RunsParallel (A.diagram D') (A.map '' U) ↔ RunsParallel D' U := by
    simp only [RunsParallel, A.leadsOn_diagram]
  refine ⟨fun q => (h.1 (e.1 q)).imp A.isIdentity_map A.isIdentity_map,
    fun q => (h.2.1 (mt e.2 q)).imp A.isCup_map A.isCap_map, fun c hc => ?_,
    fun s hs => (h.2.2.2 s hs).imp (congrArg (List.map A.term)) (congrArg (List.map A.term))⟩
  rw [A.crossingSign_diagram]
  exact (h.2.2.1 c hc).imp A.isDigon_map A.isDigon_map

/-- The crossing passed is moved to the crossing passed. -/
theorem isInternalCrossing_diagram {c : Fin D.numCrossings} (h : IsInternalCrossing D U c) :
    IsInternalCrossing (A.diagram D) (A.map '' U) c := by
  classical
  have left : ∀ b, (A.diagram D).leftStrand b = D.leftStrand b := fun b =>
    if_congr (A.isPositive_diagram D b) rfl rfl
  refine ⟨(A.inDisc_diagram (D := D) _).2 h.1, fun b b' hb hb' hbc hbc' => ?_⟩
  obtain ⟨h₁, h₂⟩ := h.2 b b' ((A.inDisc_diagram (D := D) _).1 hb)
    ((A.inDisc_diagram (D := D) _).1 hb') hbc hbc'
  rw [A.sameArc_diagram, left, left]
  exact ⟨h₁, ((A.isPositive_diagram D b).trans h₂).trans (A.isPositive_diagram D b').symm⟩

/-- The entries of a third move are moved to such entries. -/
theorem hasThirdEntries_terms {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : HasThirdEntries m c c' tf tg) :
    HasThirdEntries (D := A.diagram D) (D' := A.diagram D') m c c' (A.terms tf) (A.terms tg) := by
  refine ⟨A.isIdentity_map h.1, A.isIdentity_map h.2.1, ?_, ?_⟩
  all_goals
    unfold IsFilteredAt
    rw [A.crossingSign_diagram, A.crossingSign_diagram]
  · exact h.2.2.1.imp (fun q x y hxy => List.map_eq_nil_iff.2 (q x y hxy))
      fun q x y hxy => List.map_eq_nil_iff.2 (q x y hxy)
  · exact h.2.2.2.imp (fun q x y hxy => List.map_eq_nil_iff.2 (q x y hxy))
      fun q x y hxy => List.map_eq_nil_iff.2 (q x y hxy)

/-- The entries of a move are moved to such entries. -/
theorem isMoveMatrix_terms (h : IsMoveMatrix D D' U m tf tg) :
    IsMoveMatrix (A.diagram D) (A.diagram D') (A.map '' U) m (A.terms tf) (A.terms tg) := by
  have shape := fun {D : DrawnDiagram} {a k : ℕ} => A.isMoveShape_diagram (D := D) (U := U) (m := m)
    (a := a) (k := k)
  rcases h with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨c, c', ⟨hs, hs', hl, hc, hc', hm⟩, he⟩
  · exact .inl ⟨h.imp shape shape, A.hasFirstEntries_terms he⟩
  · exact .inr (.inl ⟨h.imp shape shape, A.hasFirstEntries_terms he⟩)
  · exact .inr (.inr (.inl ⟨⟨shape h.1, shape h.2.1, A.lieInSameLayers_diagram h.2.2⟩,
      A.hasSecondEntries_terms he⟩))
  · exact .inr (.inr (.inr (.inl ⟨⟨shape h.1, shape h.2.1, A.lieInSameLayers_diagram h.2.2⟩,
      A.hasSecondEntries_terms he⟩)))
  · refine .inr (.inr (.inr (.inr ⟨c, c', ⟨shape hs, shape hs', A.lieInSameLayers_diagram hl,
      A.isInternalCrossing_diagram hc, A.isInternalCrossing_diagram hc', ?_⟩,
      A.hasThirdEntries_terms he⟩)))
    simpa only [MeetsLater, A.leadsOn_diagram] using hm

end Matrix

/-- Pieces natural in the outside stay so. -/
theorem isTangleEquivalence_diagram {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (h : IsTangleEquivalence D D' U m tf tg) :
    IsTangleEquivalence (A.diagram D) (A.diagram D') (A.map '' U) m (A.terms tf) (A.terms tg) := by
  intro E E' m' hag hs hs'
  obtain ⟨F, rfl⟩ : ∃ F, A.diagram F = E := ⟨A.symm.diagram E, A.diagram_diagram_symm E⟩
  obtain ⟨F', rfl⟩ : ∃ F', A.diagram F' = E' := ⟨A.symm.diagram E', A.diagram_diagram_symm E'⟩
  have hU : A.symm.map '' (A.map '' U) = U := by
    rw [Set.image_image]
    simp only [symm, AffineEquiv.symm_apply_apply, Set.image_id']
  have h₁ := A.symm.agreeOutside_diagram hag
  have h₂ := A.symm.sameInside_diagram hs
  have h₃ := A.symm.sameInside_diagram hs'
  rw [hU, A.diagram_symm_diagram, A.diagram_symm_diagram] at h₁ h₂ h₃
  obtain ⟨f, g, hf, hg, hfg⟩ := h F F' m' h₁ h₂ h₃
  exact ⟨A.chainMap f, A.chainMap g, A.isLocalMapWith_chainMap hf, A.isLocalMapWith_chainMap hg,
    A.isHomotopyInverse_chainMap hfg⟩

/-- **Maps of moves go to maps of moves in the moved disc.** -/
theorem isReidemeisterMap_chainMap {f : GradedChainMap N D D' 0}
    (h : IsReidemeisterMap U f) : IsReidemeisterMap (A.map '' U) (A.chainMap f) :=
  have ⟨m, _, _, hA, hf, ht, hm⟩ := h
  ⟨m, _, _, A.agreeOutside_diagram hA, A.isLocalMapWith_chainMap hf,
    A.isTangleEquivalence_diagram ht, A.isMoveMatrix_terms hm⟩

end OrientedAffine

end FloerLinks

end
