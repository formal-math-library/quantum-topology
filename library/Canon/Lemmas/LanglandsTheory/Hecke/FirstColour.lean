import Canon.Lemmas.LanglandsTheory.Hecke.NodeExtension

/-!
# Splitting off the first colour that acts on the module

An operation with the module as output in which some Hecke colour acts is the composite of the
map in which the first of them acts alone with the operation of the others.  The map to this part
is a node extension, and the least node of the part over the start punctures the labels of the
first colour.  Where no Hecke colour acts every bijection of labels is a node extension.

## Main definitions

* `LanglandsTheory.Hecke.later a ha`: the part of the colours after `a`.
* `LanglandsTheory.Hecke.toLater a ha hmin`: the map to it.

## Main results

* `LanglandsTheory.Hecke.exists_first_acting`, `LanglandsTheory.Hecke.actingInputs_later_ssubset`
* `LanglandsTheory.Hecke.isNodeExtension_toLater`, `LanglandsTheory.Hecke.isLeastOverStart_firstNode`
* `LanglandsTheory.Hecke.isNodeExtension_of_no_acting`
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.ModuleOperation
  LanglandsStatement.HeckeActionOperad

namespace LanglandsTheory.Hecke

variable {ρ : ModuleOperation.{u + 1}}

/-- Among Hecke colours that act one comes first. -/
theorem exists_first_acting (h : (actingInputs ρ).Nonempty) :
    ∃ a ∈ actingInputs ρ, ∀ x ∈ actingInputs ρ, x ≠ a → ρ.hom.before a x := by
  have hr : Std.Irrefl ρ.hom.before := ⟨ρ.hom.before_irrefl⟩
  have ht : IsTrans (Fin ρ.src.points.index.card) ρ.hom.before := ⟨ρ.hom.before_trans⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl ρ.hom.before
  obtain ⟨a, ha, hmin⟩ := hwf.has_min _ h
  exact ⟨a, ha, fun x hx hne =>
    (ρ.hom.before_total a x ha hx (Ne.symm hne)).resolve_right (hmin x hx)⟩

variable (a : Fin ρ.src.points.index.card)

/-- The inputs with the colour at `a` made of base kind. -/
abbrev laterColours : FactorisationOperad.{u + 1} where
  index := ρ.src.points.index
  colour x := ⟨(ρ.src.points.colour x).size, (ρ.src.points.colour x).cluster,
    (ρ.src.points.colour x).isHecke && decide (x ≠ a)⟩

/-- The colours of Hecke kind that remain are those other than `a`. -/
theorem isHecke_laterColours {x : Fin ρ.src.points.index.card} :
    ((laterColours a).colour x).isHecke = true ↔
      (ρ.src.points.colour x).isHecke = true ∧ x ≠ a := by
  simp

/-- The map of positions that forgets `a`. -/
abbrev eraseIndex : ρ.src.points.index ⟶ (laterColours a).index :=
  fun x => if x = a then none else some x

/-- It sends every other position to itself. -/
theorem eraseIndex_eq_some {x y : Fin ρ.src.points.index.card} :
    eraseIndex a x = some y ↔ x ≠ a ∧ x = y := by
  unfold eraseIndex
  split_ifs with h <;> simp [h]

/-- The map of colours that forgets `a`. -/
def eraseColour : ρ.src.points ⟶ laterColours a where
  index := eraseIndex a
  label x y h i := Fin.cast (by obtain ⟨-, rfl⟩ := (eraseIndex_eq_some a).1 h; rfl) i
  reflects x y h i i' hi := by
    obtain ⟨-, rfl⟩ := (eraseIndex_eq_some a).1 h
    exact hi
  isHecke_eq_false x y h hk := by
    obtain ⟨hne, rfl⟩ := (eraseIndex_eq_some a).1 h
    simpa [hne] using hk
  exists_eq_label y hk j :=
    ⟨y, (eraseIndex_eq_some a).2 ⟨((isHecke_laterColours a).1 hk).2, rfl⟩, j,
      ((isHecke_laterColours a).1 hk).1, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic x h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total y j x x' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    exact absurd (((eraseIndex_eq_some a).1 h).2.trans ((eraseIndex_eq_some a).1 h').2.symm) hne

variable (ha : a ∈ actingInputs ρ)

include ha in
/-- The colour `a` goes to no colour. -/
theorem ne_of_index_eq_some {x : Fin ρ.src.points.index.card}
    {y : Fin ρ.tgt.points.index.card} (h : ρ.hom.points.index x = some y) : x ≠ a := by
  rintro rfl
  exact not_isSome_act ρ.hom h ha.1

/-- The map of the other colours. -/
def laterPoints : laterColours a ⟶ ρ.tgt.points where
  index := ρ.hom.points.index
  label x y h i := ρ.hom.points.label x y h i
  reflects x y h i i' hi := ρ.hom.points.reflects x y h i i' hi
  isHecke_eq_false x y h hk := by simp [ρ.hom.points.isHecke_eq_false x y h hk]
  exists_eq_label y hk j := by
    obtain ⟨x, hx, i, hxk, e⟩ := ρ.hom.points.exists_eq_label y hk j
    exact ⟨x, hx, i, (isHecke_laterColours a).2 ⟨hxk, ne_of_index_eq_some a ha hx⟩, e⟩
  before y j := ρ.hom.points.before y j
  before_congr y j j' h := ρ.hom.points.before_congr y j j' h
  meets_of_before y j x x' h := by
    obtain ⟨⟨hk, hx, i, hi⟩, hk', hx', i', hi'⟩ := ρ.hom.points.meets_of_before y j x x' h
    exact ⟨⟨(isHecke_laterColours a).2 ⟨hk, ne_of_index_eq_some a ha hx⟩, hx, i, hi⟩,
      (isHecke_laterColours a).2 ⟨hk', ne_of_index_eq_some a ha hx'⟩, hx', i', hi'⟩
  acyclic x := ρ.hom.points.acyclic x
  before_trans y j := ρ.hom.points.before_trans y j
  before_total y j x x' h h' :=
    ρ.hom.points.before_total y j x x' ⟨((isHecke_laterColours a).1 h.1).1, h.2⟩
      ⟨((isHecke_laterColours a).1 h'.1).1, h'.2⟩

/-- The inputs left after `a` has acted: the other colours and a module with the labels of the
output. -/
abbrev laterSrc : HeckeActionOperad.{u + 1} :=
  ⟨laterColours a, ρ.src.scalars, ρ.tgt.size⟩

/-- The map in which `a` alone acts. -/
def eraseFirst : ρ.src ⟶ laterSrc a where
  points := eraseColour a
  scalars := 𝟙 ρ.src.scalars
  act x := if x = a then ρ.hom.act x else none
  index_of_act x hx := by
    by_cases h : x = a
    · exact if_pos h
    · simp [h] at hx
  cluster_of_act x hx := by
    by_cases h : x = a
    · exact ρ.hom.cluster_of_act x (by simpa [h] using hx)
    · simp [h] at hx
  label := ρ.hom.label
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total x x' hx hx' hne := by
    have h₁ : x = a := by_contra fun h => by simpa [h] using hx.1
    have h₂ : x' = a := by_contra fun h => by simpa [h] using hx'.1
    exact absurd (h₁.trans h₂.symm) hne

/-- The action of the colours other than `a`. -/
def laterHom : laterSrc a ⟶ ρ.tgt where
  points := laterPoints a ha
  scalars := ρ.hom.scalars
  act x := if x = a then none else ρ.hom.act x
  index_of_act x hx := by
    by_cases h : x = a
    · simp [h] at hx
    · exact ρ.hom.index_of_act x (by simpa [h] using hx)
  cluster_of_act x hx := by
    by_cases h : x = a
    · simp [h] at hx
    · exact ρ.hom.cluster_of_act x (by simpa [h] using hx)
  label i := i
  before x x' := ρ.hom.before x x' ∧ x ≠ a ∧ x' ≠ a
  acting_of_before x x' h := by
    obtain ⟨⟨hx, hk⟩, hx', hk'⟩ := ρ.hom.acting_of_before x x' h.1
    exact ⟨⟨by simpa [h.2.1] using hx, (isHecke_laterColours a).2 ⟨hk, h.2.1⟩⟩,
      by simpa [h.2.2] using hx', (isHecke_laterColours a).2 ⟨hk', h.2.2⟩⟩
  before_irrefl x h := ρ.hom.before_irrefl x h.1
  before_trans x y z h h' := ⟨ρ.hom.before_trans x y z h.1 h'.1, h.2.1, h'.2.2⟩
  before_total x x' hx hx' hne := by
    obtain ⟨hk, h₁⟩ := (isHecke_laterColours a).1 hx.2
    obtain ⟨hk', h₂⟩ := (isHecke_laterColours a).1 hx'.2
    refine (ρ.hom.before_total x x' ⟨?_, hk⟩ ⟨?_, hk'⟩ hne).imp (⟨·, h₁, h₂⟩) (⟨·, h₂, h₁⟩)
    · simpa [h₁] using hx.1
    · simpa [h₂] using hx'.1

/-- The part of the colours after `a`. -/
abbrev later : ModuleOperation.{u + 1} :=
  ⟨laterSrc a, ρ.tgt, laterHom a ha⟩

variable (hmin : ∀ x ∈ actingInputs ρ, x ≠ a → ρ.hom.before a x)

include hmin in
/-- When `a` comes first, it acting and then the others is the whole. -/
theorem eraseFirst_laterHom : eraseFirst a ≫ laterHom a ha = ρ.hom := by
  have hidx : ∀ x, (eraseIndex a x).bind ρ.hom.points.index = ρ.hom.points.index x := fun x => by
    by_cases h : x = a
    · subst h
      exact ((congrArg (Option.bind · _) (if_pos rfl)).trans rfl).trans
        (ρ.hom.index_of_act x ha.1).symm
    · exact congrArg (Option.bind · _) (if_neg h)
  have hact : ∀ x, compAct (eraseFirst a) (laterHom a ha) x = ρ.hom.act x := fun x => by
    by_cases h : x = a
    · subst h
      rw [compAct_of_none _ _ (show (eraseFirst x).points.index x = none from if_pos rfl)]
      change ((if x = x then ρ.hom.act x else none).map _) = _
      rw [if_pos rfl]
      exact Option.map_id'
    · have hs : (eraseFirst a).points.index x = some x := if_neg h
      rw [compAct_of_index _ _ hs]
      change ((if x = a then none else ρ.hom.act x).map _) = _
      rw [if_neg h]
      exact Option.map_id'
  have hacting : ∀ x, IsActingHecke (compAct (eraseFirst a) (laterHom a ha)) x ↔
      x ∈ actingInputs ρ := fun x => by
    rw [IsActingHecke, hact x]
    rfl
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext hidx) (fun x y e e' i => ?_)
    fun y j x x' => ⟨?_, fun h => ?_⟩) (Category.id_comp _) hact rfl fun x x' => ⟨?_, fun h => ?_⟩
  · have hne := ne_of_index_eq_some a ha e'
    exact FactorisationOperad.compLabel_eq (eraseColour a) (laterPoints a ha)
      ((eraseIndex_eq_some a).2 ⟨hne, rfl⟩) e' i
  · rintro ⟨-, -, ⟨d, -, i, -, -, -, h⟩ | ⟨d, d', hd, hd', h⟩⟩
    · exact h.elim
    · obtain ⟨-, rfl⟩ := (eraseIndex_eq_some a).1 hd
      obtain ⟨-, rfl⟩ := (eraseIndex_eq_some a).1 hd'
      exact h
  · obtain ⟨⟨hk, hx, i, hi⟩, hk', hx', i', hi'⟩ := ρ.hom.points.meets_of_before y j x x' h
    have e : ∀ {z}, ρ.hom.points.index z = some y → (eraseColour a).index z = some z := fun hz =>
      (eraseIndex_eq_some a).2 ⟨ne_of_index_eq_some a ha hz, rfl⟩
    exact ⟨(FactorisationOperad.meets_comp_iff (eraseColour a) (laterPoints a ha)).2
        ⟨hk, x, e hx, hx, i, hi⟩,
      (FactorisationOperad.meets_comp_iff (eraseColour a) (laterPoints a ha)).2
        ⟨hk', x', e hx', hx', i', hi'⟩, Or.inr ⟨x, x', e hx, e hx', h⟩⟩
  · rintro ⟨-, hx', ⟨-, -, h⟩ | ⟨hs, hn⟩ | ⟨d, d', hd, hd', h⟩⟩
    · exact h.elim
    · have h₁ : x = a := by_contra fun h => by simp [eraseFirst, h] at hs
      subst h₁
      refine hmin x' ((hacting x').1 hx') ?_
      rintro rfl
      exact hn (by simpa [eraseFirst] using ha.1)
    · obtain ⟨-, rfl⟩ := (eraseIndex_eq_some a).1 hd
      obtain ⟨-, rfl⟩ := (eraseIndex_eq_some a).1 hd'
      rcases h with h | ⟨-, j, h⟩
      · exact h.1
      · exact h.elim
  · obtain ⟨hx, hx'⟩ := ρ.hom.acting_of_before x x' h
    refine ⟨(hacting x).2 hx, (hacting x').2 hx', ?_⟩
    have hne' : x' ≠ a := by
      rintro rfl
      refine ρ.hom.before_irrefl x' (ρ.hom.before_trans _ _ _ (hmin x hx ?_) h)
      rintro rfl
      exact ρ.hom.before_irrefl x h
    by_cases hxa : x = a
    · exact Or.inr (Or.inl ⟨by subst hxa; simpa [eraseFirst] using ha.1, by simp [eraseFirst, hne']⟩)
    · exact Or.inr (Or.inr ⟨x, x', (eraseIndex_eq_some a).2 ⟨hxa, rfl⟩,
        (eraseIndex_eq_some a).2 ⟨hne', rfl⟩, Or.inl ⟨h, hxa, hne'⟩⟩)

/-- The map to the part of the colours after the first. -/
def toLater : ρ ⟶ later a ha where
  pre := eraseFirst a
  post := 𝟙 ρ.tgt
  fac := (congrArg (eraseFirst a ≫ ·) (Category.comp_id _)).trans
    (eraseFirst_laterHom a ha hmin)
  map_root := positionsMap_id ρ.tgt _

/-- The colours that act in the part are those other than `a`. -/
theorem mem_actingInputs_later {x : Fin ρ.src.points.index.card} :
    x ∈ actingInputs (later a ha) ↔ x ∈ actingInputs ρ ∧ x ≠ a := by
  show (if x = a then none else ρ.hom.act x).isSome = true ∧
    ((laterColours a).colour x).isHecke = true ↔
      ((ρ.hom.act x).isSome = true ∧ (ρ.src.points.colour x).isHecke = true) ∧ x ≠ a
  rw [isHecke_laterColours]
  by_cases h : x = a <;> simp [h]

/-- One colour fewer acts in the part. -/
theorem actingInputs_later_ssubset : actingInputs (later a ha) ⊂ actingInputs ρ :=
  (Set.ssubset_iff_of_subset fun _ hx => ((mem_actingInputs_later a ha).1 hx).1).2
    ⟨a, ha, fun h => ((mem_actingInputs_later a ha).1 h).2 rfl⟩

/-- A colour other than `a` reaches the same labels in the part. -/
theorem reaches_later {x : Fin ρ.src.points.index.card} (hx : x ≠ a) {j : Fin ρ.tgt.size} :
    Reaches (later a ha) x j ↔ Reaches ρ x j := by
  show (∃ l, (if x = a then none else ρ.hom.act x) = some l ∧ ∃ i, l i = j) ↔ _
  rw [if_neg hx]
  rfl

/-- Under the part come `a` and the colours of the node. -/
theorem mem_inputsOver_toLater {x : Fin ρ.src.points.index.card}
    {U : Set (Fin ρ.src.points.index.card)} :
    x ∈ inputsOver (toLater a ha hmin) U ↔ x ∈ actingInputs ρ ∧ (x = a ∨ x ∈ U) := by
  refine and_congr_right fun hx => ?_
  by_cases h : x = a
  · subst h
    exact iff_of_true (Or.inl (by simpa [toLater, eraseFirst] using ha.1)) (Or.inl rfl)
  · refine ⟨?_, fun h' => Or.inr ⟨x, if_neg h, h'.resolve_left h⟩⟩
    rintro (h' | ⟨y, hy, hU⟩)
    · simp [toLater, eraseFirst, h] at h'
    · exact Or.inr (((eraseIndex_eq_some a).1 hy).2.symm ▸ hU)

/-- The node of the part under one of the whole with some modification. -/
def restNode (n : GlobalNode ρ) : GlobalNode (later a ha) where
  inputs := n.inputs \ {a}
  punctured := n.punctured
  inputs_subset _ hx := (mem_actingInputs_later a ha).2 ⟨n.inputs_subset hx.1, hx.2⟩
  mem_of_before x y h hy := ⟨n.mem_of_before x y h.1 hy.1, h.2.1⟩

/-- It lies under the node when some modification has been made. -/
theorem lift_restNode {n : GlobalNode ρ} (h : n.inputs.Nonempty) :
    (restNode a ha n).lift (toLater a ha hmin) = n := by
  have hna : a ∈ n.inputs := by
    obtain ⟨x, hx⟩ := h
    by_cases hxa : x = a
    · exact hxa ▸ hx
    · exact n.mem_of_before a x (hmin x (n.inputs_subset hx) hxa) hx
  refine GlobalNode.ext (Set.ext fun x => (mem_inputsOver_toLater a ha hmin).trans ⟨?_, ?_⟩)
    (Set.image_id _)
  · rintro ⟨-, rfl | hx⟩
    exacts [hna, hx.1]
  · exact fun hx => ⟨n.inputs_subset hx, or_iff_not_imp_left.2 fun hne => ⟨hx, hne⟩⟩

/-- **Splitting off the first colour is a node extension.** -/
theorem isNodeExtension_toLater : IsNodeExtension (toLater a ha hmin) where
  label_bijective := Function.bijective_id
  lift_injective n m e := by
    refine GlobalNode.ext (Set.ext fun x => ?_) ?_
    · have e' := Set.ext_iff.1 (congrArg GlobalNode.inputs e) x
      have key : ∀ n : GlobalNode (later a ha),
          x ∈ n.inputs → x ∈ actingInputs ρ ∧ x ≠ a := fun n hx =>
        (mem_actingInputs_later a ha).1 (n.inputs_subset hx)
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · exact ((mem_inputsOver_toLater a ha hmin).1 (e'.1 ((mem_inputsOver_toLater a ha hmin).2
          ⟨(key n hx).1, Or.inr hx⟩))).2.resolve_left (key n hx).2
      · exact ((mem_inputsOver_toLater a ha hmin).1 (e'.2 ((mem_inputsOver_toLater a ha hmin).2
          ⟨(key m hx).1, Or.inr hx⟩))).2.resolve_left (key m hx).2
    · exact (Set.image_id _).symm.trans
        ((congrArg GlobalNode.punctured e).trans (Set.image_id _))
  le_of_lift_le {n m} h := by
    refine ⟨(Set.image_id n.punctured).symm ▸ (Set.image_id m.punctured) ▸ h.1, fun x hx j hj => ?_⟩
    have hxm : x ∈ actingInputs (later a ha) := by
      by_contra hx'
      exact hx (iff_of_false (fun h' => hx' (n.inputs_subset h'))
        fun h' => hx' (m.inputs_subset h'))
    obtain ⟨hxS, hne⟩ := (mem_actingInputs_later a ha).1 hxm
    have key : ∀ U : Set (Fin ρ.src.points.index.card),
        x ∈ inputsOver (toLater a ha hmin) U ↔ x ∈ U := fun U =>
      (mem_inputsOver_toLater a ha hmin).trans
        ⟨fun h' => h'.2.resolve_left hne, fun h' => ⟨hxS, Or.inr h'⟩⟩
    exact (Set.image_id m.punctured).le (h.2 x
      (fun e => hx ((key _).symm.trans (e.trans (key _)))) j ((reaches_later a ha hne).1 hj))
  exists_lift_eq n m h := by
    refine ⟨restNode a ha n, lift_restNode a ha hmin ⟨a, ?_⟩⟩
    exact h ▸ (mem_inputsOver_toLater a ha hmin).2 ⟨ha, Or.inl rfl⟩
  inputs_eq_empty n h := Set.not_nonempty_iff_eq_empty.1 fun hn =>
    h _ (lift_restNode a ha hmin hn)

/-- The node without modification whose punctured labels are those of `a`. -/
def firstNode : GlobalNode (later a ha) where
  inputs := ∅
  punctured := {j | Reaches ρ a j}
  inputs_subset := Set.empty_subset _
  mem_of_before _ _ _ h := h.elim

/-- **It is the least node of the part over the start.** -/
theorem isLeastOverStart_firstNode :
    IsLeastOverStart (toLater a ha hmin) (firstNode a ha) where
  inputs_eq_empty := rfl
  start_le := by
    refine ⟨Set.empty_subset _, fun x hx j hj => ?_⟩
    have hxa : x = a := by
      by_contra hne
      refine hx (iff_of_false (fun h => h.elim) fun h => ?_)
      exact ((mem_inputsOver_toLater a ha hmin).1 h).2.resolve_left hne
    exact ⟨j, hxa ▸ hj, rfl⟩
  le_of_start_le m h := by
    refine ⟨fun j hj => (Set.image_id m.punctured).le (h.2 a (fun e => e.2 ?_) j hj),
      fun x hx j hj => ?_⟩
    · exact (mem_inputsOver_toLater a ha hmin).2 ⟨ha, Or.inl rfl⟩
    · have hxm : x ∈ m.inputs := by_contra fun h' => hx (iff_of_false (fun h => h.elim) h')
      obtain ⟨hxS, hne⟩ := (mem_actingInputs_later a ha).1 (m.inputs_subset hxm)
      exact (Set.image_id m.punctured).le (h.2 x (fun e => e.2
        ((mem_inputsOver_toLater a ha hmin).2 ⟨hxS, Or.inr hxm⟩)) j
          ((reaches_later a ha hne).1 hj))

variable {ρ' : ModuleOperation.{u + 1}} (o : ρ ⟶ ρ')

/-- Where no Hecke colour acts, a map that matches the labels is a node extension. -/
theorem isNodeExtension_of_no_acting (h : actingInputs ρ = ∅) (h' : actingInputs ρ' = ∅)
    (hl : Function.Bijective (labelMap o)) : IsNodeExtension o where
  label_bijective := hl
  lift_injective n m e := GlobalNode.ext
    ((Set.subset_empty_iff.1 (h' ▸ n.inputs_subset)).trans
      (Set.subset_empty_iff.1 (h' ▸ m.inputs_subset)).symm)
    (hl.1.image_injective (congrArg GlobalNode.punctured e))
  le_of_lift_le {n m} hle := ⟨(Set.image_subset_image_iff hl.1).1 hle.1, fun x hx =>
    absurd (iff_of_false (fun hn => (h' ▸ n.inputs_subset hn : x ∈ (∅ : Set _)).elim)
      fun hm => (h' ▸ m.inputs_subset hm : x ∈ (∅ : Set _)).elim) hx⟩
  exists_lift_eq n m _ := by
    refine ⟨⟨∅, labelMap o ⁻¹' n.punctured, Set.empty_subset _, fun _ _ _ hb => hb.elim⟩, ?_⟩
    exact GlobalNode.ext
      ((Set.subset_empty_iff.1 (h ▸ (GlobalNode.lift o _).inputs_subset)).trans
        (Set.subset_empty_iff.1 (h ▸ n.inputs_subset)).symm)
      (Set.image_preimage_eq _ hl.2)
  inputs_eq_empty n _ := Set.subset_empty_iff.1 (h ▸ n.inputs_subset)

/-- Its least node over the start is the start. -/
theorem isLeastOverStart_of_no_acting (h : actingInputs ρ = ∅) (h' : actingInputs ρ' = ∅) :
    IsLeastOverStart o (GlobalCut.start ρ').1 where
  inputs_eq_empty := rfl
  start_le := start_le_of_inputs_eq_empty
    (Set.subset_empty_iff.1 (h ▸ (GlobalNode.lift o _).inputs_subset))
  le_of_start_le m _ :=
    start_le_of_inputs_eq_empty (Set.subset_empty_iff.1 (h' ▸ m.inputs_subset))

end LanglandsTheory.Hecke

end
