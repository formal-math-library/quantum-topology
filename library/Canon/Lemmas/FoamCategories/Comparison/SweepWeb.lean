/-
A swept web against the web of its word.
-/
import Canon.Lemmas.FoamCategories.Comparison.Sweep

/-!
# A swept web and the web of its word

If a sweep passes all vertices of a web on the two ends of a word, from all the sources to all the
targets, its maps are an equivalence of the web of the word with the swept web up to marks.

* `FoamCat.MarkedWeb.SweepMaps.segmentEquiv`: **the equivalence**.
-/

noncomputable section

namespace FoamCat

open PresentedBicategory

variable {n : ℕ} {w : List WebStep} {l l' : List ℕ}

/-- A vertex on coordinates lies in one layer. -/
theorem exists_layer_of_mem_placeGroups : ∀ (w : List WebStep),
    ∀ g ∈ placeGroups n w l, ∃ (i : ℕ) (hi : i < w.length),
      g ∈ (stepOuts w[i] (placeRow n w l i)).zip (stepIns w[i] (placeRow n w l (i + 1)))
  | [], g, hg => by simp [placeGroups] at hg
  | s :: w, g, hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact ⟨0, Nat.succ_pos _, hg⟩
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, hi, hgi⟩ := exists_layer_of_mem_placeGroups w g' hg'
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      simp only [List.getElem_cons_succ, placeRow_succ, ← map_stepOuts, ← map_stepIns,
        List.zip_map]
      exact List.mem_map_of_mem hgi

/-- The segment of the web of a word at a place, or the first source if there is none. -/
def decodePlace (i₀ : Fin l.length) (x : ℕ × ℕ) : WordSegment n w l l' :=
  if hx : x.1 < w.length + 1 ∧ x.2 < (regionLabels n w l x.1).length then
    Sum.inr ⟨⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩⟩
  else Sum.inl (Sum.inl i₀)

/-- The place of a segment of a region is decoded to it. -/
theorem decodePlace_coord (i₀ : Fin l.length) (x : RegionPlace n w l) :
    decodePlace (l' := l') i₀ ((x.1 : ℕ), (x.2 : ℕ)) = Sum.inr x :=
  dif_pos ⟨x.1.isLt, x.2.isLt⟩

/-- The places of a region are those of its segments. -/
theorem map_regionSegments_coord (r : Fin (w.length + 1)) (i₀ : Fin l.length) :
    regionSegments n w l l' r = (placeRow n w l r).map (decodePlace i₀) := by
  rw [placeRow, List.map_map, regionSegments]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_map, List.length_finRange] at h₁
  simpa using (decodePlace_coord (l' := l') i₀ ⟨r, ⟨i, h₁⟩⟩).symm

/-- The vertices of a layer of the web of a word are among those on places. -/
theorem exists_placeGroup (i₀ : Fin l.length) {i : Fin w.length}
    {p : List (WordSegment n w l l') × List (WordSegment n w l l')}
    (hp : p ∈ (stepOuts w[i] (regionSegments n w l l' i.castSucc)).zip
      (stepIns w[i] (regionSegments n w l l' i.succ))) :
    ∃ g ∈ (stepOuts w[i] (placeRow n w l i)).zip (stepIns w[i] (placeRow n w l (i + 1))),
      p = (g.1.map (decodePlace i₀), g.2.map (decodePlace i₀)) := by
  rw [map_regionSegments_coord _ i₀, map_regionSegments_coord _ i₀, ← map_stepOuts,
    ← map_stepIns, List.zip_map] at hp
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
  exact ⟨g, hg, rfl⟩

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {G : MarkedWeb B col}

/-- Elementwise joined lists compose. -/
theorem forall₂_eqvGen_trans {α : Type*} {r : α → α → Prop} :
    ∀ {a b c : List α}, List.Forall₂ (Relation.EqvGen r) a b →
      List.Forall₂ (Relation.EqvGen r) b c → List.Forall₂ (Relation.EqvGen r) a c
  | _, _, _, .nil, h => h
  | _, _, _, .cons h hs, .cons h' hs' => .cons (.trans _ _ _ h h') (forall₂_eqvGen_trans hs hs')

/-- Lists joined elementwise to joined lists are joined. -/
theorem JoinedLists.of_forall₂ {a b c : List (B ⊕ G.Inner)}
    (h : List.Forall₂ (Relation.EqvGen G.Straight) a b) (h' : G.JoinedLists b c) :
    G.JoinedLists a c := by
  obtain ⟨m, hp, hm⟩ := h'
  obtain ⟨m', hp', hm'⟩ := (congrFun (congrFun List.forall₂_comp_perm_eq_perm_comp_forall₂ a) m).mp
    ⟨b, h, hp⟩
  exact ⟨m', hp', forall₂_eqvGen_trans hm' hm⟩

/-- Joined lists stay joined along lists joined elementwise. -/
theorem JoinedLists.trans_forall₂ {a b c : List (B ⊕ G.Inner)}
    (h : G.JoinedLists a b) (h' : List.Forall₂ (Relation.EqvGen G.Straight) b c) :
    G.JoinedLists a c := by
  obtain ⟨m, hp, hm⟩ := h
  exact ⟨m, hp, forall₂_eqvGen_trans hm h'⟩

end MarkedWeb

variable (h : wordAct (webAct n) w (some l) = some l')

/-- A vertex of the web of a word. -/
theorem exists_vertex_wordWeb {p : List (WordSegment n w l l') × List (WordSegment n w l l')}
    (hp : p ∈ wordVertices n w l l') :
    ∃ v, (wordWeb h).outs v = p.1 ∧ (wordWeb h).ins v = p.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  exact ⟨⟨i, hi⟩, rfl, rfl⟩

/-- The vertex between a place of the last region and its source. -/
theorem exists_vertex_source (a : Fin l.length) :
    ∃ (b : Fin (regionLabels n w l w.length).length) (v : Fin (wordWeb h).numVertices),
      (b : ℕ) = a ∧ (wordWeb h).outs v = [Sum.inr ⟨Fin.last _, b⟩] ∧
        (wordWeb h).ins v = [Sum.inl (Sum.inl a)] := by
  have e : (regionLabels n w l w.length).length = l.length :=
    congrArg List.length regionLabels_length
  obtain ⟨v, ho, hi⟩ := exists_vertex_wordWeb h
    (p := ([Sum.inr ⟨Fin.last _, Fin.cast e.symm a⟩], [Sum.inl (Sum.inl a)])) (by
      simp only [wordVertices, List.mem_append]
      refine Or.inr (List.mem_iff_getElem.2 ⟨a, by simp [singletons, regionSegments, sourceSegments,
        e], by simp [singletons, regionSegments, sourceSegments]; rfl⟩))
  exact ⟨_, v, rfl, ho, hi⟩

/-- The vertex between a target and its place of the first region. -/
theorem exists_vertex_target (a : Fin l'.length) :
    ∃ (b : Fin (regionLabels n w l 0).length) (v : Fin (wordWeb h).numVertices),
      (b : ℕ) = a ∧ (wordWeb h).outs v = [Sum.inl (Sum.inr a)] ∧
        (wordWeb h).ins v = [Sum.inr ⟨⟨0, Nat.succ_pos _⟩, b⟩] := by
  have e : (regionLabels n w l 0).length = l'.length :=
    congrArg List.length (regionLabels_zero h)
  obtain ⟨v, ho, hi⟩ := exists_vertex_wordWeb h
    (p := ([Sum.inl (Sum.inr a)], [Sum.inr ⟨⟨0, Nat.succ_pos _⟩, Fin.cast e.symm a⟩])) (by
      simp only [wordVertices, List.mem_append]
      refine Or.inl (Or.inl (List.mem_iff_getElem.2 ⟨a, by simp [singletons, regionSegments,
        targetSegments, e], by simp [singletons, regionSegments, targetSegments]; rfl⟩)))
  exact ⟨_, v, rfl, ho, hi⟩

namespace MarkedWeb.SweepMaps

variable {G : MarkedWeb (Fin l.length ⊕ Fin l'.length) (endColour l l')} {i₀ : Fin l.length}
  {vs : List (Fin G.numVertices)}
  {levels : List (List ((Fin l.length ⊕ Fin l'.length) ⊕ G.Inner))}
  {R : (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner → ℕ × ℕ}
  (hm : SweepMaps n l (Sum.inl (Sum.inl i₀))
    ((List.finRange l.length).map fun i => Sum.inl (Sum.inl i)) vs w
    ((List.finRange l'.length).map fun i => Sum.inl (Sum.inr i)) levels R)
  (hvs : ∀ v, v ∈ vs)

include hm in
/-- The ends have positive colours and were met. -/
theorem reached_inl : ∀ b : Fin l.length ⊕ Fin l'.length, G.colour (Sum.inl b) ≠ 0 ∧
    Reached ((List.finRange l.length).map fun i => Sum.inl (Sum.inl i)) vs (Sum.inl b)
  | .inl a => hm.mem_level w.length _ (by rw [hm.bottom]; simp)
  | .inr a => hm.mem_top _ (by simp)

include hm hvs in
/-- Every segment of positive colour was met. -/
theorem reached : ∀ s, G.colour s ≠ 0 →
    Reached ((List.finRange l.length).map fun i => Sum.inl (Sum.inl i)) vs s
  | .inl b, _ => (reached_inl hm b).2
  | .inr s, hs => by
    obtain ⟨L, hL, hsL⟩ := List.mem_flatten.1 (G.inner_mem s).1
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hL
    exact Or.inr ⟨v, hvs v, List.mem_filter.2 ⟨hsL, by simpa using hs⟩⟩

include hm in
/-- The segment at a place of the word has the colour of the place. -/
theorem colour_levelSegment (x : RegionPlace n w l) :
    G.colour (levelSegment (Sum.inl (Sum.inl i₀)) levels ((x.1 : ℕ), (x.2 : ℕ))) =
      (regionLabels n w l x.1)[x.2] := by
  have e := hm.labels x.1 (Nat.le_of_lt_succ x.1.isLt)
  have hx : (x.2 : ℕ) < (levels.getD x.1 []).length := by
    have := congrArg List.length e
    rw [List.length_map] at this
    exact this ▸ x.2.isLt
  simp only [levelSegment, List.getD_eq_getElem _ _ hx, Fin.getElem_fin, e, List.getElem_map]

include hm in
/-- All segments of the web of the word have positive colours. -/
theorem colour_wordWeb_ne_zero : ∀ s, (wordWeb h).colour s ≠ 0
  | .inl b => (reached_inl hm b).1
  | .inr x => by
    have hx : (x.2 : ℕ) < (levels.getD x.1 []).length := by
      have := congrArg List.length (hm.labels x.1 (Nat.le_of_lt_succ x.1.isLt))
      rw [List.length_map] at this
      exact this ▸ x.2.isLt
    show (regionLabels n w l x.1)[x.2] ≠ 0
    rw [← colour_levelSegment hm x]
    refine (hm.mem_level x.1 _ ?_).1
    simp only [levelSegment, List.getD_eq_getElem _ _ hx]
    exact List.getElem_mem hx

include hm in
/-- In the web of the word every list is live. -/
theorem live_wordWeb (L : List (WordSegment n w l l')) : (wordWeb h).live L = L :=
  List.filter_eq_self.2 fun s _ => by simpa using colour_wordWeb_ne_zero h hm s

/-- The segment in the swept web of a segment of the web of the word. -/
def sweptSegment (z : (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner)
    (levels : List (List ((Fin l.length ⊕ Fin l'.length) ⊕ G.Inner))) :
    WordSegment n w l l' → (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner :=
  Sum.elim Sum.inl fun x => levelSegment z levels ((x.1 : ℕ), (x.2 : ℕ))

/-- The segment in the web of the word of a segment of the swept web. -/
def unsweptSegment (i₀ : Fin l.length)
    (R : (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner → ℕ × ℕ) :
    (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner → WordSegment n w l l' :=
  Sum.elim Sum.inl fun s => decodePlace i₀ (R (Sum.inr s))

include hm in
/-- A segment met has a segment at its place. -/
theorem exists_place {s : (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner}
    (hs : Reached ((List.finRange l.length).map fun i => Sum.inl (Sum.inl i)) vs s) :
    ∃ x : RegionPlace n w l, R s = ((x.1 : ℕ), (x.2 : ℕ)) ∧
      decodePlace (l' := l') i₀ (R s) = Sum.inr x ∧ (regionLabels n w l x.1)[x.2] = G.colour s := by
  obtain ⟨h₁, h₂⟩ := hm.place s hs
  obtain ⟨h₃, h₄⟩ := List.getElem?_eq_some_iff.1 h₂
  exact ⟨⟨⟨_, Nat.lt_succ_of_le h₁⟩, ⟨_, h₃⟩⟩, rfl, dif_pos ⟨Nat.lt_succ_of_le h₁, h₃⟩, h₄⟩

include hm in
/-- Joined places give segments joined by marks. -/
theorem eqvGen_decodePlace {x y : ℕ × ℕ} (hxy : PlaceJoined n w l x y) :
    Relation.EqvGen (wordWeb h).Straight (decodePlace (l' := l') i₀ x) (decodePlace i₀ y) := by
  induction hxy with
  | rel x y hg =>
    obtain ⟨i, hi, hg⟩ := exists_layer_of_mem_placeGroups w _ hg
    have hmem : ([decodePlace (l' := l') i₀ x], [decodePlace (l' := l') i₀ y]) ∈
        wordVertices n w l l' := by
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩))
      rw [map_regionSegments_coord _ i₀, map_regionSegments_coord _ i₀, ← map_stepOuts,
        ← map_stepIns, List.zip_map]
      exact List.mem_map.2 ⟨_, hg, rfl⟩
    obtain ⟨v, ho, hi'⟩ := exists_vertex_wordWeb h hmem
    exact .rel _ _ ⟨v, (live_wordWeb h hm _).trans ho, (live_wordWeb h hm _).trans hi'⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

include hm in
/-- The segment of the web of the word of a segment met is at its place. -/
theorem unsweptSegment_joined : ∀ {s : (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner},
    Reached ((List.finRange l.length).map fun i => Sum.inl (Sum.inl i)) vs s →
    Relation.EqvGen (wordWeb h).Straight (unsweptSegment (w := w) i₀ R s)
      (decodePlace i₀ (R s))
  | .inr s, _ => .refl _
  | .inl (.inl a), _ => by
    obtain ⟨b, v, hb, ho, hi⟩ := exists_vertex_source h a
    have ha : (a : ℕ) < (levels.getD w.length []).length := by rw [hm.bottom]; simp
    have e := eqvGen_decodePlace h hm (hm.left_joined w.length le_rfl a ha)
    rw [show levelSegment (Sum.inl (Sum.inl i₀)) levels (w.length, (a : ℕ)) =
      Sum.inl (Sum.inl a) by rw [levelSegment, hm.bottom]; simp] at e
    refine .symm _ _ (.trans _ _ _ e (.rel _ _ ⟨v, ?_, ?_⟩))
    · refine (live_wordWeb h hm _).trans (ho.trans ?_)
      rw [← hb]
      exact congrArg (fun s => [s]) (decodePlace_coord i₀ ⟨Fin.last _, b⟩).symm
    · exact (live_wordWeb h hm _).trans hi
  | .inl (.inr a), _ => by
    obtain ⟨b, v, hb, ho, hi⟩ := exists_vertex_target h a
    have e := eqvGen_decodePlace h hm (hm.left_joined_top a (by simp))
    rw [show ((List.finRange l'.length).map fun i => Sum.inl (Sum.inr i)).getD (a : ℕ)
      (Sum.inl (Sum.inl i₀)) = (Sum.inl (Sum.inr a) :
        (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner) by simp] at e
    refine .symm _ _ (.trans _ _ _ e (.symm _ _ (.rel _ _ ⟨v, ?_, ?_⟩)))
    · exact (live_wordWeb h hm _).trans ho
    · refine (live_wordWeb h hm _).trans (hi.trans ?_)
      rw [← hb]
      exact congrArg (fun s => [s]) (decodePlace_coord i₀ ⟨⟨0, Nat.succ_pos _⟩, b⟩).symm

include hm in
/-- A vertex of the web of the word goes to a vertex or to nothing. -/
theorem vertex_sweptSegment (v : Fin (wordWeb h).numVertices) :
    G.JoinedLists (((wordWeb h).live ((wordWeb h).outs v)).map
        (sweptSegment (Sum.inl (Sum.inl i₀)) levels))
      (((wordWeb h).live ((wordWeb h).ins v)).map
        (sweptSegment (Sum.inl (Sum.inl i₀)) levels)) ∨
    ∃ v', G.JoinedLists (((wordWeb h).live ((wordWeb h).outs v)).map
        (sweptSegment (Sum.inl (Sum.inl i₀)) levels)) (G.live (G.outs v')) ∧
      G.JoinedLists (((wordWeb h).live ((wordWeb h).ins v)).map
        (sweptSegment (Sum.inl (Sum.inl i₀)) levels)) (G.live (G.ins v')) := by
  rw [show (wordWeb h).live ((wordWeb h).outs v) = (wordWeb h).outs v from live_wordWeb h hm _,
    show (wordWeb h).live ((wordWeb h).ins v) = (wordWeb h).ins v from live_wordWeb h hm _]
  suffices key : ∀ p ∈ wordVertices n w l l',
      G.JoinedLists (p.1.map (sweptSegment (Sum.inl (Sum.inl i₀)) levels))
          (p.2.map (sweptSegment (Sum.inl (Sum.inl i₀)) levels)) ∨
        ∃ v', G.JoinedLists (p.1.map (sweptSegment (Sum.inl (Sum.inl i₀)) levels))
            (G.live (G.outs v')) ∧
          G.JoinedLists (p.2.map (sweptSegment (Sum.inl (Sum.inl i₀)) levels))
            (G.live (G.ins v')) from
    key _ (List.getElem_mem v.isLt)
  rintro ⟨O, I⟩ hmem
  unfold wordVertices at hmem
  rcases List.mem_append.1 hmem with hp | hp
  rcases List.mem_append.1 hp with hp | hp
  rotate_left
  obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
  rotate_right
  · obtain ⟨a, ha, e⟩ := List.mem_iff_getElem.1 hp
    simp only [List.getElem_zip, singletons, List.getElem_map, regionSegments, targetSegments,
      List.getElem_finRange, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [List.length_zip, singletons, List.length_map, regionSegments, targetSegments,
      List.length_finRange, lt_min_iff] at ha
    refine Or.inl ⟨_, List.Perm.refl _, .cons (.symm _ _ ?_) .nil⟩
    have e := hm.top a (by simpa using ha.1)
    rw [List.getD_eq_getElem _ _ (by simpa using ha.1), List.getElem_map,
      List.getElem_finRange] at e
    exact e
  · obtain ⟨g, hg, e⟩ := exists_placeGroup i₀ hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hmap : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x ∈ placeRow n w l i ∨ x ∈ placeRow n w l (i + 1)) →
        (L.map (decodePlace (l' := l') i₀)).map (sweptSegment (Sum.inl (Sum.inl i₀)) levels) =
          L.map (levelSegment (G := G) (Sum.inl (Sum.inl i₀)) levels) := fun L hL => by
      rw [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have hplace : ∀ r : Fin (w.length + 1), x ∈ placeRow n w l r →
          sweptSegment (Sum.inl (Sum.inl i₀)) levels (decodePlace (l' := l') i₀ x) =
            levelSegment (G := G) (Sum.inl (Sum.inl i₀)) levels x := fun r hr => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
        simp only [List.mem_range'_1, Nat.zero_add, Nat.zero_le, true_and] at ha
        rw [decodePlace_coord i₀ ⟨r, ⟨a, ha⟩⟩]
        rfl
      exact (hL x hx).elim (hplace ⟨i, by omega⟩) (hplace ⟨i + 1, by omega⟩)
    obtain ⟨hg₁, hg₂⟩ := List.of_mem_zip hg
    rw [hmap _ fun x hx => Or.inl (flatten_stepOuts w[i] (placeRow n w l i) ▸
        List.mem_flatten.2 ⟨_, hg₁, hx⟩),
      hmap _ fun x hx => Or.inr (flatten_stepIns w[i] (placeRow n w l (i + 1)) ▸
        List.mem_flatten.2 ⟨_, hg₂, hx⟩)]
    exact hm.groups g (layer_mem_placeGroups w i i.isLt g hg)
  · obtain ⟨a, ha, e⟩ := List.mem_iff_getElem.1 hp
    simp only [List.getElem_zip, singletons, List.getElem_map, regionSegments, sourceSegments,
      List.getElem_finRange, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine Or.inl ⟨_, List.Perm.refl _, .cons ?_ .nil⟩
    simp only [List.length_zip, singletons, List.length_map, regionSegments, sourceSegments,
      List.length_finRange, lt_min_iff] at ha
    simp only [sweptSegment, Sum.elim_inr, Sum.elim_inl, levelSegment, Fin.val_last, hm.bottom]
    rw [List.getD_eq_getElem _ _ (by simpa using ha.2), List.getElem_map, List.getElem_finRange]
    exact .refl _

include hm hvs in
/-- A vertex of the swept web goes to a vertex or to nothing. -/
theorem vertex_unsweptSegment (v : Fin G.numVertices) :
    (wordWeb h).JoinedLists ((G.live (G.outs v)).map (unsweptSegment (w := w) i₀ R))
      ((G.live (G.ins v)).map (unsweptSegment i₀ R)) ∨
    ∃ v', (wordWeb h).JoinedLists ((G.live (G.outs v)).map (unsweptSegment (w := w) i₀ R))
        ((wordWeb h).live ((wordWeb h).outs v')) ∧
      (wordWeb h).JoinedLists ((G.live (G.ins v)).map (unsweptSegment (w := w) i₀ R))
        ((wordWeb h).live ((wordWeb h).ins v')) := by
  have hjoin : ∀ (L : List ((Fin l.length ⊕ Fin l'.length) ⊕ G.Inner)),
      List.Forall₂ (Relation.EqvGen (wordWeb h).Straight)
        ((G.live L).map (unsweptSegment (w := w) i₀ R))
        (((G.live L).map R).map (decodePlace i₀)) := fun L =>
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun s hs =>
        unsweptSegment_joined h hm (reached hm hvs s (colour_ne_zero_of_mem_live hs)))))
  have hdec : ∀ {a b : List (ℕ × ℕ)}, PlaceJoinedLists n w l a b →
      (wordWeb h).JoinedLists (a.map (decodePlace i₀)) (b.map (decodePlace i₀)) := by
    rintro a b ⟨m, hp, hm'⟩
    exact ⟨m.map _, hp.map _, List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (hm'.imp fun _ _ hxy => eqvGen_decodePlace h hm hxy))⟩
  have hflip : ∀ {a b : List (WordSegment n w l l')},
      List.Forall₂ (Relation.EqvGen (wordWeb h).Straight) a b →
      List.Forall₂ (Relation.EqvGen (wordWeb h).Straight) b a := fun hab =>
    hab.flip.imp fun _ _ hxy => .symm _ _ hxy
  rcases hm.vertices v (hvs v) with hj | ⟨g, hg, ho, hi⟩
  · refine Or.inl ?_
    exact (JoinedLists.of_forall₂ (hjoin (G.outs v)) (hdec hj)).trans_forall₂
      (hflip (hjoin (G.ins v)))
  · obtain ⟨i, hi', hgi⟩ := exists_layer_of_mem_placeGroups w g hg
    have hmem : (g.1.map (decodePlace (l' := l') i₀), g.2.map (decodePlace (l' := l') i₀)) ∈
        wordVertices n w l l' := by
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨⟨i, hi'⟩, List.mem_finRange _, ?_⟩))
      rw [map_regionSegments_coord _ i₀, map_regionSegments_coord _ i₀, ← map_stepOuts,
        ← map_stepIns, List.zip_map]
      exact List.mem_map.2 ⟨g, hgi, rfl⟩
    obtain ⟨v', ho', hi''⟩ := exists_vertex_wordWeb h hmem
    refine Or.inr ⟨v', ?_, ?_⟩
    · rw [show (wordWeb h).live ((wordWeb h).outs v') = _ from (live_wordWeb h hm _).trans ho']
      exact JoinedLists.of_forall₂ (hjoin _) (hdec ho)
    · rw [show (wordWeb h).live ((wordWeb h).ins v') = _ from (live_wordWeb h hm _).trans hi'']
      exact JoinedLists.of_forall₂ (hjoin _) (hdec hi)

/-- **A swept web is the web of its word up to marks.** -/
def segmentEquiv : SegmentEquiv (wordWeb h) G where
  toMap :=
    { seg := sweptSegment (Sum.inl (Sum.inl i₀)) levels
      seg_inl := fun _ => rfl
      colour_seg := fun s _ => by
        rcases s with b | x
        · rfl
        · exact colour_levelSegment hm x
      vertex := vertex_sweptSegment h hm }
  invMap :=
    { seg := unsweptSegment i₀ R
      seg_inl := fun _ => rfl
      colour_seg := fun s hs => by
        rcases s with b | s
        · rfl
        · obtain ⟨x, -, hx, hc⟩ := exists_place hm (reached hm hvs _ hs)
          simp only [unsweptSegment, Sum.elim_inr, hx]
          exact hc
      vertex := vertex_unsweptSegment h hm hvs }
  left_joined s _ := by
    rcases s with b | x
    · exact .refl _
    · have hx : (x.2 : ℕ) < (levels.getD x.1 []).length := by
        have := congrArg List.length (hm.labels x.1 (Nat.le_of_lt_succ x.1.isLt))
        rw [List.length_map] at this
        exact this ▸ x.2.isLt
      have hr := (hm.mem_level x.1 _ (List.getElem_mem hx)).2
      rw [← List.getD_eq_getElem _ (Sum.inl (Sum.inl i₀)) hx] at hr
      refine .symm _ _ (.trans _ _ _ (unsweptSegment_joined h hm hr) ?_)
      have e := eqvGen_decodePlace h hm (hm.left_joined x.1 (Nat.le_of_lt_succ x.1.isLt) x.2 hx)
      rw [decodePlace_coord i₀ x] at e
      exact e
  right_joined s hs := by
    rcases s with b | s
    · exact .refl _
    · obtain ⟨x, hR, hx, -⟩ := exists_place hm (reached hm hvs _ hs)
      simp only [unsweptSegment, sweptSegment, Sum.elim_inr, hx, ← hR]
      exact .symm _ _ (hm.right_joined _ (reached hm hvs _ hs))

end MarkedWeb.SweepMaps

end FoamCat

end
