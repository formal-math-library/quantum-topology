/-
The web of a word made from the webs of parts of the word.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageSweep
import Canon.Lemmas.FoamCategories.Comparison.WhiskerBimodules

/-!
# Equivalences of webs along the parts of a word

A word is covered by parts, a web by webs, and the web of each part is the web it corresponds to
up to marks.  If these equivalences agree where parts meet, they make one equivalence of the web
of the word with the covered web, and its map back is on each part that of that part.

* `FoamCat.WebParts`: the data.
* `FoamCat.WebParts.segmentEquiv`: **the equivalence**.
* `FoamCat.WebParts.invMap_piece`: its map back on a part.
-/

noncomputable section

namespace FoamCat

open PresentedBicategory SymModel

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {G : MarkedWeb B col}

/-- Joined lists are joined backwards. -/
theorem JoinedLists.symm {a b : List (B ⊕ G.Inner)} (h : G.JoinedLists a b) :
    G.JoinedLists b a := by
  obtain ⟨m, hp, hm⟩ := h
  exact JoinedLists.of_forall₂ (hm.flip.imp fun _ _ h => .symm _ _ h)
    ⟨a, hp.symm, List.forall₂_same.2 fun _ _ => .refl _⟩

/-- Joined lists compose. -/
theorem JoinedLists.trans {a b c : List (B ⊕ G.Inner)} (h : G.JoinedLists a b)
    (h' : G.JoinedLists b c) : G.JoinedLists a c := by
  obtain ⟨m, hp, hm⟩ := h
  obtain ⟨m', hp', hm'⟩ := JoinedLists.of_forall₂ hm h'
  exact ⟨m', hp.trans hp', hm'⟩

variable {B' : Type} {col' : B' → ℕ} {G' : MarkedWeb B' col'} {f : B ⊕ G.Inner → B' ⊕ G'.Inner}

/-- A map that keeps marks keeps the joins of segments. -/
theorem eqvGen_map (hf : ∀ s t, G.Straight s t → Relation.EqvGen G'.Straight (f s) (f t))
    {s t : B ⊕ G.Inner} (h : Relation.EqvGen G.Straight s t) :
    Relation.EqvGen G'.Straight (f s) (f t) := by
  induction h with
  | rel s t h => exact hf s t h
  | refl s => exact .refl _
  | symm s t _ ih => exact .symm _ _ ih
  | trans s t u _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A map that keeps marks keeps the joins of lists. -/
theorem JoinedLists.map (hf : ∀ s t, G.Straight s t → Relation.EqvGen G'.Straight (f s) (f t))
    {a b : List (B ⊕ G.Inner)} (h : G.JoinedLists a b) :
    G'.JoinedLists (a.map f) (b.map f) := by
  obtain ⟨m, hp, hm⟩ := h
  exact ⟨m.map f, hp.map f, List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (hm.imp fun _ _ hst => eqvGen_map hf hst))⟩

/-- A map that keeps colours keeps the live segments. -/
theorem live_map (hf : ∀ s, G'.colour (f s) = G.colour s) (L : List (B ⊕ G.Inner)) :
    G'.live (L.map f) = (G.live L).map f := by
  rw [live, live, List.filter_map]
  exact congrArg (List.map f) (List.filter_congr fun s _ => by simp [hf])

end MarkedWeb

variable {n o : ℕ} {x w : List WebStep} {a a' l l' : List ℕ}

/-- The segments of a region of a part are those of the region of the word. -/
theorem map_regionSegments_subwordSegment (hs : IsSubwordAt n o x w a l)
    (hx : wordAct (webAct n) x (some a) = some a') {r : Fin (x.length + 1)}
    {r' : Fin (w.length + 1)} (he : (r' : ℕ) = o + r) :
    (regionSegments n x a a' r).map (subwordSegment (l₁ := l') hs hx) =
      regionSegments n w l l' r' := by
  obtain ⟨r', hr'⟩ := r'
  obtain rfl : r' = o + (r : ℕ) := he
  rw [regionSegments, regionSegments, List.map_map]
  refine List.ext_getElem (by simp [hs.labels r (Nat.le_of_lt_succ r.isLt)]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, subwordSegment]
  rfl

/-- The vertices of a part are vertices of the word or join a place with itself. -/
theorem vertex_subwordSegment (hs : IsSubwordAt n o x w a l)
    (hx : wordAct (webAct n) x (some a) = some a')
    (h : wordAct (webAct n) w (some l) = some l')
    (hstep : ∀ (r : ℕ) (hr : r < x.length), w[o + r]'(by have := hs.le; omega) = x[r])
    (v : Fin (wordWeb hx).numVertices) :
    ((wordWeb hx).outs v).map (subwordSegment (l₁ := l') hs hx) =
        ((wordWeb hx).ins v).map (subwordSegment (l₁ := l') hs hx) ∨
      ∃ v', (wordWeb h).outs v' = ((wordWeb hx).outs v).map (subwordSegment (l₁ := l') hs hx) ∧
        (wordWeb h).ins v' = ((wordWeb hx).ins v).map (subwordSegment (l₁ := l') hs hx) := by
  suffices key : ∀ p ∈ wordVertices n x a a', p.1.map (subwordSegment (l₁ := l') hs hx) =
      p.2.map (subwordSegment (l₁ := l') hs hx) ∨
    ∃ v', (wordWeb h).outs v' = p.1.map (subwordSegment (l₁ := l') hs hx) ∧
      (wordWeb h).ins v' = p.2.map (subwordSegment (l₁ := l') hs hx) from
    key _ (List.getElem_mem v.isLt)
  intro p hp
  unfold wordVertices at hp
  rcases List.mem_append.1 hp with hp | hp
  rcases List.mem_append.1 hp with hp | hp
  rotate_left
  obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
  rotate_right
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hp
    simp only [List.getElem_zip, singletons, List.getElem_map, regionSegments, targetSegments,
      List.getElem_finRange] at e
    subst e
    exact Or.inl rfl
  · refine Or.inr (exists_vertex_wordWeb h
      (p := (p.1.map (subwordSegment (l₁ := l') hs hx), p.2.map (subwordSegment hs hx))) ?_)
    have hi : o + (i : ℕ) < w.length := by have := hs.le; have := i.isLt; omega
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⟨o + i, hi⟩, List.mem_finRange _, ?_⟩))
    rw [show w[(⟨o + i, hi⟩ : Fin w.length)] = x[(i : ℕ)] from hstep i i.isLt,
      ← map_regionSegments_subwordSegment hs hx (r := i.castSucc) (r' := Fin.castSucc ⟨o + i, hi⟩)
        rfl,
      ← map_regionSegments_subwordSegment hs hx (r := i.succ) (r' := Fin.succ ⟨o + i, hi⟩)
        (by simp [Nat.add_assoc]),
      ← map_stepOuts, ← map_stepIns, List.zip_map]
    exact List.mem_map_of_mem hp
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hp
    simp only [List.getElem_zip, singletons, List.getElem_map, regionSegments, sourceSegments,
      List.getElem_finRange] at e
    subst e
    exact Or.inl rfl

/-- A part keeps the marks of its web. -/
theorem straight_subwordSegment (hs : IsSubwordAt n o x w a l)
    (hx : wordAct (webAct n) x (some a) = some a')
    (h : wordAct (webAct n) w (some l) = some l')
    (hstep : ∀ (r : ℕ) (hr : r < x.length), w[o + r]'(by have := hs.le; omega) = x[r])
    {s t : WordSegment n x a a'} (hst : (wordWeb hx).Straight s t) :
    Relation.EqvGen (wordWeb h).Straight (subwordSegment (l₁ := l') hs hx s)
      (subwordSegment (l₁ := l') hs hx t) := by
  obtain ⟨v, ho, hi⟩ := hst
  have hlive : ∀ L : List (WordSegment n x a a'),
      (wordWeb h).live (L.map (subwordSegment (l₁ := l') hs hx)) =
        ((wordWeb hx).live L).map (subwordSegment (l₁ := l') hs hx) := fun L =>
    MarkedWeb.live_map (G := wordWeb hx) (G' := wordWeb h)
      (f := subwordSegment (l₁ := l') hs hx)
      (fun g => segmentLabel_subwordSegment (l₁ := l') hs hx g) L
  rcases vertex_subwordSegment hs hx h hstep v with e | ⟨v', eo, ei⟩
  · have e' := ((hlive _).symm.trans (congrArg (wordWeb h).live e)).trans (hlive _)
    rw [show (wordWeb hx).live ((wordWeb hx).outs v) = [s] from ho,
      show (wordWeb hx).live ((wordWeb hx).ins v) = [t] from hi] at e'
    simp only [List.map_cons, List.map_nil] at e'
    exact (List.cons.inj e').1 ▸ Relation.EqvGen.refl _
  · refine .rel _ _ ⟨v', ?_, ?_⟩
    · exact (congrArg (wordWeb h).live eo).trans ((hlive _).trans (congrArg (List.map _) ho))
    · exact (congrArg (wordWeb h).live ei).trans ((hlive _).trans (congrArg (List.map _) hi))

/-- A vertex with one segment on each side, of positive colour, is a mark. -/
theorem straight_of_singletons {B : Type} {col : B → ℕ} {G : MarkedWeb B col}
    {v : Fin G.numVertices} {s t : B ⊕ G.Inner} (ho : G.outs v = [s]) (hi : G.ins v = [t])
    (hc : G.colour s ≠ 0 ∨ G.colour t ≠ 0) : G.Straight s t := by
  have e : G.colour s = G.colour t := by
    have b : ((G.outs v).map G.colour).sum = ((G.ins v).map G.colour).sum := G.balanced v
    rw [ho, hi] at b
    simpa using b
  refine ⟨v, ?_, ?_⟩
  · rw [ho]
    simp [MarkedWeb.live, show G.colour s ≠ 0 from hc.elim id fun h => e ▸ h]
  · rw [hi]
    simp [MarkedWeb.live, show G.colour t ≠ 0 from hc.elim (fun h => e ▸ h) id]

/-- The segment of a place of a region is determined by the place. -/
theorem regionPlace_ext {x y : RegionPlace n w l} (h₁ : (x.1 : ℕ) = y.1) (h₂ : (x.2 : ℕ) = y.2) :
    x = y := by
  obtain ⟨r, p⟩ := x
  obtain ⟨r', p'⟩ := y
  obtain rfl : r = r' := Fin.ext h₁
  obtain rfl : p = p' := Fin.ext h₂
  rfl

/-- An end is joined to its place. -/
theorem eqvGen_end (h : wordAct (webAct n) w (some l) = some l')
    (b : Fin l.length ⊕ Fin l'.length) (hb : endColour l l' b ≠ 0) (y : RegionPlace n w l)
    (hy : ((y.1 : ℕ), (y.2 : ℕ)) = segmentPlace (n := n) (w := w) (Sum.inl b)) :
    Relation.EqvGen (wordWeb h).Straight (Sum.inl b) (Sum.inr y) := by
  rcases b with c | c
  · obtain ⟨b', v, hb', ho, hi⟩ := exists_vertex_source h c
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hy
    obtain rfl : y = ⟨Fin.last _, b'⟩ := regionPlace_ext h₁ (h₂.trans hb'.symm)
    exact .symm _ _ (.rel _ _ (straight_of_singletons ho hi (Or.inr hb)))
  · obtain ⟨b', v, hb', ho, hi⟩ := exists_vertex_target h c
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hy
    obtain rfl : y = ⟨⟨0, Nat.succ_pos _⟩, b'⟩ := regionPlace_ext h₁ (h₂.trans hb'.symm)
    exact .rel _ _ (straight_of_singletons ho hi (Or.inl hb))

/-- A web covered by webs that are, up to marks, the webs of the parts of a word. -/
structure WebParts (h : wordAct (webAct n) w (some l) = some l')
    (G : MarkedWeb (Fin l.length ⊕ Fin l'.length) (endColour l l')) {m : ℕ}
    {part : Fin m → List WebStep} {src tgt : Fin m → List ℕ}
    (hpart : ∀ i, wordAct (webAct n) (part i) (some (src i)) = some (tgt i))
    (off : Fin m → ℕ) (hsub : ∀ i, IsSubwordAt n (off i) (part i) w (src i) l)
    {piece : ∀ i, MarkedWeb (Fin (src i).length ⊕ Fin (tgt i).length) (endColour (src i) (tgt i))}
    (e : ∀ i, MarkedWeb.SegmentEquiv (wordWeb (hpart i)) (piece i))
    (emb : ∀ i, (Fin (src i).length ⊕ Fin (tgt i).length) ⊕ (piece i).Inner →
      (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner) : Prop where
  /-- The parts have the vertices of the word. -/
  step : ∀ i (r : ℕ) (hr : r < (part i).length),
    w[off i + r]'(by have := (hsub i).le; omega) = (part i)[r]
  /-- Every place of the word is in a part. -/
  region : ∀ x : RegionPlace n w l, ∃ i g,
    subwordSegment (l₁ := l') (hsub i) (hpart i) g = Sum.inr x
  /-- Every vertex of the word is in a part. -/
  step_cover : ∀ r < w.length, ∃ i, off i ≤ r ∧ r < off i + (part i).length
  /-- The segments keep their colours. -/
  colour_emb : ∀ i s, G.colour (emb i s) = (piece i).colour s
  /-- The vertices of the webs are vertices of the covered web. -/
  vertex : ∀ i v, ∃ v', G.outs v' = ((piece i).outs v).map (emb i) ∧
    G.ins v' = ((piece i).ins v).map (emb i)
  /-- Every vertex of the covered web is one of theirs. -/
  vertex_cover : ∀ v', ∃ i v, G.outs v' = ((piece i).outs v).map (emb i) ∧
    G.ins v' = ((piece i).ins v).map (emb i)
  /-- Every segment inside is one of theirs. -/
  inner : ∀ s, ∃ i t, emb i t = Sum.inr s
  /-- An end is the end of a part at its place. -/
  ends : ∀ b, ∃ i c, emb i (Sum.inl c) = Sum.inl b ∧
    segmentPlace (subwordSegment (l₁ := l') (hsub i) (hpart i) (Sum.inl c)) =
      segmentPlace (n := n) (w := w) (Sum.inl b)
  /-- The ends have positive colours. -/
  colour_end : ∀ b, endColour l l' b ≠ 0
  /-- Where parts meet their segments go to joined segments. -/
  agree : ∀ i j g g', subwordSegment (l₁ := l') (hsub i) (hpart i) g =
    subwordSegment (l₁ := l') (hsub j) (hpart j) g' →
      Relation.EqvGen G.Straight (emb i ((e i).toMap.seg g)) (emb j ((e j).toMap.seg g'))
  /-- Where webs meet their segments go to joined places. -/
  agree' : ∀ i j s t, emb i s = emb j t →
    Relation.EqvGen (wordWeb h).Straight
      (subwordSegment (l₁ := l') (hsub i) (hpart i) ((e i).invMap.seg s))
      (subwordSegment (l₁ := l') (hsub j) (hpart j) ((e j).invMap.seg t))

namespace WebParts

variable {h : wordAct (webAct n) w (some l) = some l'}
  {G : MarkedWeb (Fin l.length ⊕ Fin l'.length) (endColour l l')} {m : ℕ}
  {part : Fin m → List WebStep} {src tgt : Fin m → List ℕ}
  {hpart : ∀ i, wordAct (webAct n) (part i) (some (src i)) = some (tgt i)}
  {off : Fin m → ℕ} {hsub : ∀ i, IsSubwordAt n (off i) (part i) w (src i) l}
  {piece : ∀ i, MarkedWeb (Fin (src i).length ⊕ Fin (tgt i).length) (endColour (src i) (tgt i))}
  {e : ∀ i, MarkedWeb.SegmentEquiv (wordWeb (hpart i)) (piece i)}
  {emb : ∀ i, (Fin (src i).length ⊕ Fin (tgt i).length) ⊕ (piece i).Inner →
    (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner}
  (P : WebParts h G hpart off hsub e emb)

/-- The segment in the covered web of a segment of the word. -/
def forth : WordSegment n w l l' → (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner :=
  Sum.elim Sum.inl fun x =>
    emb (P.region x).choose ((e (P.region x).choose).toMap.seg (P.region x).choose_spec.choose)

/-- The place in the word of a segment of the covered web. -/
def back : (Fin l.length ⊕ Fin l'.length) ⊕ G.Inner → WordSegment n w l l' :=
  Sum.elim Sum.inl fun s => subwordSegment (l₁ := l') (hsub (P.inner s).choose)
    (hpart (P.inner s).choose) ((e (P.inner s).choose).invMap.seg (P.inner s).choose_spec.choose)

include P in
/-- A web keeps its marks. -/
theorem straight_emb (i : Fin m) {s t : (Fin (src i).length ⊕ Fin (tgt i).length) ⊕ (piece i).Inner}
    (hst : (piece i).Straight s t) : Relation.EqvGen G.Straight (emb i s) (emb i t) := by
  obtain ⟨v, ho, hi⟩ := hst
  obtain ⟨v', eo, ei⟩ := P.vertex i v
  refine .rel _ _ ⟨v', ?_, ?_⟩
  · rw [eo, MarkedWeb.live_map (P.colour_emb i), ho]
    rfl
  · rw [ei, MarkedWeb.live_map (P.colour_emb i), hi]
    rfl

/-- A place of a part goes where its part takes it. -/
theorem forth_subwordSegment (i : Fin m) (g : WordSegment n (part i) (src i) (tgt i)) :
    Relation.EqvGen G.Straight (P.forth (subwordSegment (l₁ := l') (hsub i) (hpart i) g))
      (emb i ((e i).toMap.seg g)) := by
  have hx : ∀ x (hx : subwordSegment (l₁ := l') (hsub i) (hpart i) g = Sum.inr x),
      Relation.EqvGen G.Straight (P.forth (Sum.inr x)) (emb i ((e i).toMap.seg g)) := fun x hx =>
    P.agree _ i _ g ((P.region x).choose_spec.choose_spec.trans hx.symm)
  exact hx _ rfl

/-- A segment of a web goes where its web takes it. -/
theorem back_emb (i : Fin m) (s : (Fin (src i).length ⊕ Fin (tgt i).length) ⊕ (piece i).Inner) :
    Relation.EqvGen (wordWeb h).Straight (P.back (emb i s))
      (subwordSegment (l₁ := l') (hsub i) (hpart i) ((e i).invMap.seg s)) := by
  rcases hs : emb i s with b | t
  · obtain ⟨j, c, hc, hy⟩ := P.ends b
    have ha := P.agree' j i (Sum.inl c) s (hc.trans hs.symm)
    have hby : Relation.EqvGen (wordWeb h).Straight (Sum.inl b)
        (subwordSegment (l₁ := l') (hsub j) (hpart j) (Sum.inl c)) :=
      eqvGen_end h b (P.colour_end b) _ hy
    refine .trans _ _ _ hby ?_
    rw [(e j).invMap.seg_inl] at ha
    exact ha
  · exact P.agree' _ i _ s ((P.inner t).choose_spec.choose_spec.trans hs.symm)

/-- The forward map has the colours. -/
theorem colour_forth (x : RegionPlace n w l) (hx : (wordWeb h).colour (Sum.inr x) ≠ 0) :
    G.colour (P.forth (Sum.inr x)) = (wordWeb h).colour (Sum.inr x) := by
  have hl := segmentLabel_subwordSegment (l₁ := l') (hsub (P.region x).choose)
    (hpart (P.region x).choose) (P.region x).choose_spec.choose
  rw [(P.region x).choose_spec.choose_spec] at hl
  exact (P.colour_emb _ _).trans (((e _).toMap.colour_seg _
    (ne_of_eq_of_ne hl.symm hx)).trans hl.symm)

/-- The backward map has the colours. -/
theorem colour_back (s : G.Inner) (hs : G.colour (Sum.inr s) ≠ 0) :
    (wordWeb h).colour (P.back (Sum.inr s)) = G.colour (Sum.inr s) := by
  have hc := P.colour_emb (P.inner s).choose (P.inner s).choose_spec.choose
  rw [(P.inner s).choose_spec.choose_spec] at hc
  exact (segmentLabel_subwordSegment (l₁ := l') (hsub _) (hpart _) _).trans
    (((e _).invMap.colour_seg _ (hc ▸ hs)).trans hc.symm)

/-- The vertices of the word go to vertices or to nothing. -/
theorem vertex_forth (v : Fin (wordWeb h).numVertices) :
    G.JoinedLists (((wordWeb h).live ((wordWeb h).outs v)).map P.forth)
      (((wordWeb h).live ((wordWeb h).ins v)).map P.forth) ∨
    ∃ v', G.JoinedLists (((wordWeb h).live ((wordWeb h).outs v)).map P.forth)
        (G.live (G.outs v')) ∧
      G.JoinedLists (((wordWeb h).live ((wordWeb h).ins v)).map P.forth)
        (G.live (G.ins v')) := by
  suffices key : ∀ p ∈ wordVertices n w l l',
      G.JoinedLists (((wordWeb h).live p.1).map P.forth) (((wordWeb h).live p.2).map P.forth) ∨
        ∃ v', G.JoinedLists (((wordWeb h).live p.1).map P.forth) (G.live (G.outs v')) ∧
          G.JoinedLists (((wordWeb h).live p.2).map P.forth) (G.live (G.ins v')) from
    key _ (List.getElem_mem v.isLt)
  have hend : ∀ b (y : RegionPlace n w l),
      ((y.1 : ℕ), (y.2 : ℕ)) = segmentPlace (n := n) (w := w) (Sum.inl b) →
      Relation.EqvGen G.Straight (P.forth (Sum.inr y)) (Sum.inl b) := by
    intro b y hy
    obtain ⟨i, c, hc, hy'⟩ := P.ends b
    have ey : subwordSegment (l₁ := l') (hsub i) (hpart i) (Sum.inl c) = Sum.inr y := by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hy'.trans hy.symm)
      exact congrArg Sum.inr (regionPlace_ext h₁ h₂)
    have hf := P.forth_subwordSegment i (Sum.inl c)
    rw [ey] at hf
    have e₂ : emb i ((e i).toMap.seg (Sum.inl c)) = Sum.inl b :=
      (congrArg (emb i) ((e i).toMap.seg_inl c)).trans hc
    exact e₂ ▸ hf
  have hpos : ∀ (s : WordSegment n w l l') (b : Fin l.length ⊕ Fin l'.length),
      (wordWeb h).Straight s (Sum.inl b) ∨ (wordWeb h).Straight (Sum.inl b) s →
      (wordWeb h).colour s ≠ 0 := fun s b hst =>
    hst.elim (fun hst => hst.colour_eq ▸ P.colour_end b) fun hst => hst.colour_eq ▸ P.colour_end b
  intro p hp
  unfold wordVertices at hp
  rcases List.mem_append.1 hp with hp | hp
  rcases List.mem_append.1 hp with hp | hp
  rotate_left
  obtain ⟨r, -, hp⟩ := List.mem_flatMap.1 hp
  rotate_right
  · obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hp
    simp only [List.getElem_zip, singletons, List.getElem_map, regionSegments, targetSegments,
      List.getElem_finRange] at ej
    subst ej
    simp only [List.length_zip, singletons, List.length_map, regionSegments, targetSegments,
      List.length_finRange, lt_min_iff] at hj
    obtain ⟨b', v, hb', ho, hi⟩ := exists_vertex_target h ⟨j, hj.1⟩
    have hst := straight_of_singletons ho hi (Or.inl (P.colour_end (Sum.inr ⟨j, hj.1⟩)))
    refine Or.inl ?_
    have hb'' : b' = ⟨j, hj.2⟩ := Fin.ext hb'
    subst hb''
    have h₁ : (wordWeb h).live [Sum.inl (Sum.inr ⟨j, hj.1⟩)] = [Sum.inl (Sum.inr ⟨j, hj.1⟩)] :=
      MarkedWeb.live_singleton (P.colour_end (Sum.inr ⟨j, hj.1⟩))
    have h₂ := MarkedWeb.live_singleton (hpos _ _ (Or.inr hst))
    exact (congrArg₂ (fun A A' => G.JoinedLists (A.map P.forth) (A'.map P.forth)) h₁ h₂).mpr
      ⟨_, List.Perm.refl _, .cons (.symm _ _ (hend (Sum.inr ⟨j, hj.1⟩) _ rfl)) .nil⟩
  · obtain ⟨i, hi₁, hi₂⟩ := P.step_cover r r.isLt
    obtain ⟨r', hr'⟩ : ∃ r' : Fin (part i).length, (r : ℕ) = off i + r' :=
      ⟨⟨r - off i, by omega⟩, by simp; omega⟩
    rw [show w[r] = (part i)[(r' : ℕ)] from
        (by simp only [Fin.getElem_fin, hr'] : w[r] = w[off i + (r' : ℕ)]).trans
          (P.step i r' r'.isLt),
      ← map_regionSegments_subwordSegment (hsub i) (hpart i) (r := r'.castSucc) (r' := r.castSucc)
        hr',
      ← map_regionSegments_subwordSegment (hsub i) (hpart i) (r := r'.succ) (r' := r.succ)
        (by simp [hr', Nat.add_assoc]),
      ← map_stepOuts, ← map_stepIns, List.zip_map] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨v, ho, hi⟩ := exists_vertex_wordWeb (hpart i) (p := q) (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨r', List.mem_finRange _, hq⟩)))
    have hlive : ∀ L : List (WordSegment n (part i) (src i) (tgt i)),
        ((wordWeb h).live (L.map (subwordSegment (l₁ := l') (hsub i) (hpart i)))).map P.forth =
          (((wordWeb (hpart i)).live L).map
            fun g => P.forth (subwordSegment (l₁ := l') (hsub i) (hpart i) g)) := fun L =>
      (congrArg (List.map P.forth) (MarkedWeb.live_map (G := wordWeb (hpart i)) (G' := wordWeb h)
        (f := subwordSegment (l₁ := l') (hsub i) (hpart i))
        (fun g => segmentLabel_subwordSegment (l₁ := l') (hsub i) (hpart i) g) L)).trans
        List.map_map
    have hjoin : ∀ L : List (WordSegment n (part i) (src i) (tgt i)),
        G.JoinedLists (((wordWeb h).live
            (L.map (subwordSegment (l₁ := l') (hsub i) (hpart i)))).map P.forth)
          ((((wordWeb (hpart i)).live L).map (e i).toMap.seg).map (emb i)) := fun L => by
      refine (hlive L).symm ▸ ?_
      exact ⟨_, List.Perm.refl _, List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun g _ =>
          P.forth_subwordSegment i g)))⟩
    have hmap : ∀ {A A'}, (piece i).JoinedLists A A' → G.JoinedLists (A.map (emb i))
        (A'.map (emb i)) := fun hA =>
      MarkedWeb.JoinedLists.map (fun s t hst => P.straight_emb i hst) hA
    have hev := (e i).toMap.vertex v
    rw [ho, hi] at hev
    rcases hev with hev | ⟨v', ho', hi'⟩
    · exact Or.inl (((hjoin q.1).trans (hmap hev)).trans (hjoin q.2).symm)
    · obtain ⟨v'', eo, ei⟩ := P.vertex i v'
      refine Or.inr ⟨v'', ?_, ?_⟩
      · rw [eo, MarkedWeb.live_map (P.colour_emb i)]
        exact (hjoin q.1).trans (hmap ho')
      · rw [ei, MarkedWeb.live_map (P.colour_emb i)]
        exact (hjoin q.2).trans (hmap hi')
  · obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hp
    simp only [List.getElem_zip, singletons, List.getElem_map, regionSegments, sourceSegments,
      List.getElem_finRange] at ej
    subst ej
    simp only [List.length_zip, singletons, List.length_map, regionSegments, sourceSegments,
      List.length_finRange, lt_min_iff] at hj
    obtain ⟨b', v, hb', ho, hi⟩ := exists_vertex_source h ⟨j, hj.2⟩
    have hst := straight_of_singletons ho hi (Or.inr (P.colour_end (Sum.inl ⟨j, hj.2⟩)))
    have hb'' : b' = ⟨j, hj.1⟩ := Fin.ext hb'
    subst hb''
    refine Or.inl ?_
    have h₁ : (wordWeb h).live [Sum.inl (Sum.inl ⟨j, hj.2⟩)] = [Sum.inl (Sum.inl ⟨j, hj.2⟩)] :=
      MarkedWeb.live_singleton (P.colour_end (Sum.inl ⟨j, hj.2⟩))
    have h₂ := MarkedWeb.live_singleton (hpos _ _ (Or.inl hst))
    exact (congrArg₂ (fun A A' => G.JoinedLists (A.map P.forth) (A'.map P.forth)) h₂ h₁).mpr
      ⟨_, List.Perm.refl _, .cons (hend (Sum.inl ⟨j, hj.2⟩) _ rfl) .nil⟩

/-- The vertices of the covered web go to vertices or to nothing. -/
theorem vertex_back (v : Fin G.numVertices) :
    (wordWeb h).JoinedLists ((G.live (G.outs v)).map P.back) ((G.live (G.ins v)).map P.back) ∨
    ∃ v', (wordWeb h).JoinedLists ((G.live (G.outs v)).map P.back)
        ((wordWeb h).live ((wordWeb h).outs v')) ∧
      (wordWeb h).JoinedLists ((G.live (G.ins v)).map P.back)
        ((wordWeb h).live ((wordWeb h).ins v')) := by
  obtain ⟨i, v₀, eo, ei⟩ := P.vertex_cover v
  rw [eo, ei, MarkedWeb.live_map (P.colour_emb i), MarkedWeb.live_map (P.colour_emb i)]
  have hjoin : ∀ L : List ((Fin (src i).length ⊕ Fin (tgt i).length) ⊕ (piece i).Inner),
      (wordWeb h).JoinedLists ((L.map (emb i)).map P.back)
        ((L.map (e i).invMap.seg).map (subwordSegment (l₁ := l') (hsub i) (hpart i))) := fun L =>
    ⟨_, List.Perm.refl _, List.forall₂_map_left_iff.2 (List.forall₂_map_left_iff.2
      (List.forall₂_map_right_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun s _ =>
        P.back_emb i s))))⟩
  have hmap : ∀ {A A'}, (wordWeb (hpart i)).JoinedLists A A' →
      (wordWeb h).JoinedLists (A.map (subwordSegment (l₁ := l') (hsub i) (hpart i)))
        (A'.map (subwordSegment (l₁ := l') (hsub i) (hpart i))) := fun hA =>
    MarkedWeb.JoinedLists.map (G := wordWeb (hpart i)) (G' := wordWeb h)
      (fun s t hst => straight_subwordSegment (hsub i) (hpart i) h (P.step i) hst) hA
  rcases (e i).invMap.vertex v₀ with hev | ⟨v', ho', hi'⟩
  · exact Or.inl (((hjoin _).trans (hmap hev)).trans (hjoin _).symm)
  · have hlive : ∀ L : List (WordSegment n (part i) (src i) (tgt i)),
        (wordWeb h).live (L.map (subwordSegment (l₁ := l') (hsub i) (hpart i))) =
          ((wordWeb (hpart i)).live L).map (subwordSegment (l₁ := l') (hsub i) (hpart i)) :=
      fun L => MarkedWeb.live_map (G := wordWeb (hpart i)) (G' := wordWeb h)
        (f := subwordSegment (l₁ := l') (hsub i) (hpart i))
        (fun g => segmentLabel_subwordSegment (l₁ := l') (hsub i) (hpart i) g) L
    have hO := (hlive ((wordWeb (hpart i)).outs v')).symm ▸ (hjoin _).trans (hmap ho')
    have hI := (hlive ((wordWeb (hpart i)).ins v')).symm ▸ (hjoin _).trans (hmap hi')
    rcases vertex_subwordSegment (hsub i) (hpart i) h (P.step i) v' with eq | ⟨v'', eo', ei'⟩
    · exact Or.inl (hO.trans ((congrArg (wordWeb h).live eq).symm ▸ hI.symm))
    · exact Or.inr ⟨v'', by rw [eo']; exact hO, by rw [ei']; exact hI⟩

include P in
/-- A segment of the word is where it was. -/
theorem back_forth (x : RegionPlace n w l) (hx : (wordWeb h).colour (Sum.inr x) ≠ 0) :
    Relation.EqvGen (wordWeb h).Straight (Sum.inr x) (P.back (P.forth (Sum.inr x))) := by
  obtain ⟨i, g, hg, hgx⟩ : ∃ i g, subwordSegment (l₁ := l') (hsub i) (hpart i) g = Sum.inr x ∧
      P.forth (Sum.inr x) = emb i ((e i).toMap.seg g) :=
    ⟨_, _, (P.region x).choose_spec.choose_spec, rfl⟩
  have hc : (wordWeb (hpart i)).colour g ≠ 0 :=
    ne_of_eq_of_ne ((segmentLabel_subwordSegment (l₁ := l') (hsub i) (hpart i) g).symm.trans
      (congrArg (segmentLabel n w l l') hg)) hx
  refine .symm _ _ (.trans _ _ _ (hgx ▸ P.back_emb i _) ?_)
  have := MarkedWeb.eqvGen_map (G := wordWeb (hpart i)) (G' := wordWeb h)
    (f := subwordSegment (l₁ := l') (hsub i) (hpart i))
    (fun s t hst => straight_subwordSegment (hsub i) (hpart i) h (P.step i) hst)
    ((e i).left_joined g hc)
  rw [show subwordSegment (l₁ := l') (hsub i) (hpart i) g = Sum.inr x from hg] at this
  exact .symm _ _ this

include P in
/-- A segment of the covered web is where it was. -/
theorem forth_back (s : G.Inner) (hs : G.colour (Sum.inr s) ≠ 0) :
    Relation.EqvGen G.Straight (Sum.inr s) (P.forth (P.back (Sum.inr s))) := by
  obtain ⟨i, t, ht, hts⟩ : ∃ i t, emb i t = Sum.inr s ∧ P.back (Sum.inr s) =
      subwordSegment (l₁ := l') (hsub i) (hpart i) ((e i).invMap.seg t) :=
    ⟨_, _, (P.inner s).choose_spec.choose_spec, rfl⟩
  refine .symm _ _ (.trans _ _ _ (hts ▸ P.forth_subwordSegment i _) ?_)
  have := MarkedWeb.eqvGen_map (fun a b hst => P.straight_emb i hst)
    ((e i).right_joined t ((P.colour_emb i t) ▸ ht ▸ hs))
  rw [ht] at this
  exact .symm _ _ this

/-- **The equivalence along the parts.** -/
def segmentEquiv : MarkedWeb.SegmentEquiv (wordWeb h) G where
  toMap :=
    { seg := P.forth
      seg_inl := fun _ => rfl
      colour_seg := fun s hs => by
        rcases s with b | x
        · rfl
        · exact P.colour_forth x hs
      vertex := P.vertex_forth }
  invMap :=
    { seg := P.back
      seg_inl := fun _ => rfl
      colour_seg := fun s hs => by
        rcases s with b | s
        · rfl
        · exact P.colour_back s hs
      vertex := P.vertex_back }
  left_joined s hs := by
    rcases s with b | x
    · exact .refl _
    · exact P.back_forth x hs
  right_joined s hs := by
    rcases s with b | s
    · exact .refl _
    · exact P.forth_back s hs

/-- On a web its inverse is that of the web. -/
theorem invMap_piece (i : Fin m)
    (s : (Fin (src i).length ⊕ Fin (tgt i).length) ⊕ (piece i).Inner) :
    Relation.EqvGen (wordWeb h).Straight (P.segmentEquiv.invMap.seg (emb i s))
      (subwordSegment (l₁ := l') (hsub i) (hpart i) ((e i).invMap.seg s)) :=
  P.back_emb i s

end WebParts

end FoamCat

end
