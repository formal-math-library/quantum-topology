/-
Blocks of layers lifted to strands told apart.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CabledBlocks
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LaneRuns

/-!
# Lifts of blocks

The segments of a layer and the parallels that replace them get names of their own, so any
multiplicities on them are functions of names.  The block of the layer cabled by them is then a
region.

## Main results

* `FoamCat.map_mapLayer_cableLayer`: cabling commutes with maps of strands.
* `FoamCat.exists_segmentLift`: **names of their own**.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r r' : ℕ}

/-- Passages commute with maps of strands. -/
theorem map_mapLayer_pass (f : TangleStrand r' → TangleStrand r) (z : TangleStrand r') (o : Bool) :
    ∀ p ws : List (TangleStrand r'),
    (Layer.pass (N := PEmpty.{1}) z o p ws).map (mapLayer f) =
      Layer.pass (f z) o (p.map f) (ws.map f)
  | _, [] => rfl
  | p, x :: ws => by
    simp [Layer.pass, map_mapLayer_pass f z o (p ++ [x]) ws, mapLayer, mapPiece, Piece.cross]

/-- **Cabling commutes with maps of strands** that respect reversal. -/
theorem map_mapLayer_cableLayer {f : TangleStrand r' → TangleStrand r}
    (hf : ∀ x, f (TangleStrand.reverse x) = TangleStrand.reverse (f x))
    {e' : ℕ → List (TangleStrand r')} {e : ℕ → List (TangleStrand r)} {l : TangleLayer r'}
    (h : ∀ s < segmentCount l, (e' s).map f = e s) :
    (cableLayer e' l).map (mapLayer f) = cableLayer e (mapLayer f l) := by
  have hr : f ∘ TangleStrand.reverse = TangleStrand.reverse ∘ f :=
    funext hf
  have hw : ∀ A B : List (TangleStrand r'), mapLayer f ∘ Layer.whisker A B =
      Layer.whisker (A.map f) (B.map f) ∘ mapLayer f :=
    fun A B => funext fun L => by simp [mapLayer, Layer.whisker]
  obtain ⟨p, g | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact g.elim
  all_goals
    simp only [segmentCount, layerSegments, List.length_append, List.length_mapIdx,
      List.length_cons, List.length_nil] at h
    have hP : ((List.range p.length).flatMap e').map f =
        (List.range p.length).flatMap e := by
      rw [List.map_flatMap]
      exact List.flatMap_congr fun i hi => h i (by have := List.mem_range.1 hi; omega)
    have hX := h p.length (by omega)
  · have hQ : ((List.range q.length).flatMap fun i => e' (p.length + 1 + i)).map f =
        (List.range q.length).flatMap fun i => e (p.length + 1 + i) := by
      rw [List.map_flatMap]
      exact List.flatMap_congr fun i hi => h _ (by have := List.mem_range.1 hi; omega)
    simp only [cableLayer, mapLayer, mapPiece, Piece.cap, List.length_map, ← hP, ← hQ, ← hX,
      map_mapIdx]
    simp [mapIdx_map_eq, List.map_reverse, List.map_drop, List.map_map, hr, Function.comp_def]
  · have hQ : ((List.range q.length).flatMap fun i => e' (p.length + 1 + i)).map f =
        (List.range q.length).flatMap fun i => e (p.length + 1 + i) := by
      rw [List.map_flatMap]
      exact List.flatMap_congr fun i hi => h _ (by have := List.mem_range.1 hi; omega)
    simp only [cableLayer, mapLayer, mapPiece, Piece.cup, List.length_map, ← hP, ← hQ, ← hX,
      map_mapIdx]
    simp [mapIdx_map_eq, List.map_reverse, List.map_take, List.map_map, hr, Function.comp_def]
  · have hQ : ((List.range q.length).flatMap fun i => e' (p.length + 2 + i)).map f =
        (List.range q.length).flatMap fun i => e (p.length + 2 + i) := by
      rw [List.map_flatMap]
      exact List.flatMap_congr fun i hi => h _ (by have := List.mem_range.1 hi; omega)
    have hY := h (p.length + 1) (by omega)
    simp only [cableLayer, mapLayer, mapPiece, Piece.cross, List.length_map, ← hP, ← hQ, ← hX,
      ← hY]
    rw [List.map_flatten, List.map_reverse, map_mapIdx]
    have hpass : ∀ a : TangleStrand r', Layer.pass (f a) o [] ((e' (p.length + 1)).map f) =
        (Layer.pass (N := PEmpty.{1}) a o [] (e' (p.length + 1))).map (mapLayer f) :=
      fun a => (map_mapLayer_pass f a o [] _).symm
    simp [mapIdx_map_eq, List.map_drop, List.map_take, List.map_map, hw, hpass, Function.comp_def]

/-- **Names of their own**: for any multiplicities `ν` of the segments of a layer and `f` of the
parallels that replace them there is a lift on which they are functions of names, a name for each
segment, with the parities of `base` and `base'`. -/
theorem exists_segmentLift (l : TangleLayer r) (e : ℕ → List (TangleStrand r)) (ν : ℕ → ℕ)
    (f : ℕ → ℕ → ℕ) (base base' : Option (Fin r) → ℕ)
    (hsum : ∀ s < segmentCount l, ((List.range (e s).length).map (f s)).sum = ν s)
    (hν : ∀ s σ, (layerSegments l 0)[s]? = some σ → (Odd (base σ.strand.1) ↔ Odd (ν s)))
    (hf : ∀ s < segmentCount l, ∀ a x, (e s)[a]? = some x → (Odd (base' x.1) ↔ Odd (f s a))) :
    ∃ (r' : ℕ) (ρ : Option (Fin r') → Option (Fin r)) (l' : TangleLayer r')
      (e' : ℕ → List (TangleStrand r')) (w W : Option (Fin r') → ℕ),
      renameLayer ρ l' = l ∧ (∀ s < segmentCount l, (e' s).map (renameStrand ρ) = e s) ∧
        (∀ j s σ, (layerSegments l' j)[s]? = some σ →
          ν s = W σ.strand.1 ∧ cabledWidth w (e' s) = W σ.strand.1) ∧
        (∀ s < segmentCount l, ∀ a y, (e' s)[a]? = some y → w y.1 = f s a) ∧
        (∀ x, Odd (W x) ↔ Odd (base (ρ x))) ∧ (∀ x, Odd (w x) ↔ Odd (base' (ρ x))) ∧
        ∀ (j s t : ℕ) (σ τ : Segment r'), (layerSegments l' j)[s]? = some σ →
          (layerSegments l' j)[t]? = some τ →
          σ.strand.1 = τ.strand.1 → s = t := by
  classical
  let c := segmentCount l
  let S := (layerSegments l 0).map Segment.strand
  have hS : ∀ s, s < c → s < S.length := fun s hs => by
    simpa [S, ← segmentCount_eq l 0] using hs
  let K := (Σ s : Fin c, Fin ((e s).length + 1))
  let g : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let key : Fin (Fintype.card K) → ℕ × ℕ := fun i => ((g.symm i).1, (g.symm i).2)
  have hkey : ∀ x : K, key (g x) = ((x.1 : ℕ), (x.2 : ℕ)) := fun x => by
    simp only [key]
    rw [g.symm_apply_apply]
  let name : ℕ → ℕ → Option (Fin (Fintype.card K)) := fun s a =>
    if hs : s < c then if ha : a < (e s).length + 1 then some (g ⟨⟨s, hs⟩, ⟨a, ha⟩⟩) else none
    else none
  let ρ : Option (Fin (Fintype.card K)) → Option (Fin r) := fun x => x.elim none fun i =>
    ((e (key i).1)[(key i).2]?).elim ((S[(key i).1]?).elim none Prod.fst) Prod.fst
  let w : Option (Fin (Fintype.card K)) → ℕ := fun x => x.elim (base' none) fun i =>
    if (key i).2 < (e (key i).1).length then f (key i).1 (key i).2 else base' (ρ x)
  let W : Option (Fin (Fintype.card K)) → ℕ := fun x => x.elim (base none) fun i =>
    if (key i).2 < (e (key i).1).length then base (ρ x) else ν (key i).1
  let nm : ℕ → Option (Fin (Fintype.card K)) := fun s => name s (e s).length
  let p' := l.1.mapIdx fun i (x : TangleStrand r) => (nm i, x.2)
  let piece' : Piece (TangleStrand (Fintype.card K)) PEmpty.{1} := match l.2.1 with
    | .inl f => f.elim
    | .inr (.inl x) => .cap (nm l.1.length, x.2)
    | .inr (.inr (.inl x)) => .cup (nm l.1.length, x.2)
    | .inr (.inr (.inr (x, y, o))) => .cross (nm l.1.length, x.2) (nm (l.1.length + 1), y.2) o
  let off := match l.2.1 with
    | .inr (.inr (.inr _)) => 2
    | _ => 1
  let q' := l.2.2.mapIdx fun i (x : TangleStrand r) => (nm (l.1.length + off + i), x.2)
  let e' : ℕ → List (TangleStrand (Fintype.card K)) := fun s =>
    (e s).mapIdx fun a x => (name s a, x.2)
  have hseg : ∀ j, (layerSegments (p', piece', q') j).map Segment.strand =
      S.mapIdx fun s x => (nm s, x.2) := by
    intro j
    simp only [S, map_strand_layerSegments, p', q', piece', off]
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals simp [List.mapIdx_append, Piece.cap, Piece.cup, Piece.cross, Nat.add_comm,
      Nat.add_left_comm]
  have hρn : ∀ s, s < c → ∀ b : Bool, S[s]?.map Prod.fst = some (ρ (nm s)) := by
    intro s hs b
    simp [ρ, nm, name, hs, hkey, List.getElem?_eq_getElem (hS s hs)]
  have hρe : ∀ s, s < c → ∀ a x, (e s)[a]? = some x → ρ (name s a) = x.1 := by
    intro s hs a x hx
    have ha : a < (e s).length := (List.getElem?_eq_some_iff.1 hx).1
    simp [ρ, name, hs, Nat.le_of_lt ha, hkey, hx]
  have hlift : renameLayer ρ (p', piece', q') = l := by
    have hp : ∀ s x, S[s]? = some x → s < c → renameStrand ρ (nm s, x.2) = x := by
      intro s x hx hs
      have h := hρn s hs true
      rw [hx, Option.map_some] at h
      exact Prod.ext (Option.some.inj h).symm rfl
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals
      simp only [renameLayer, mapLayer, mapPiece, p', piece', q', off, Piece.cap, Piece.cup,
        Piece.cross,
        S, map_strand_layerSegments, map_mapIdx, c, segmentCount, layerSegments,
        List.length_append, List.length_mapIdx, List.length_cons, List.length_nil] at hp ⊢
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · refine List.ext_getElem (by simp) fun i h h' => ?_
        have hi : i < p.length := h'
        simpa using hp i p[i] (by simp [List.getElem?_append, hi]) (by omega)
      rotate_left
      · refine List.ext_getElem (by simp) fun i h h' => ?_
        have hi : i < q.length := h'
        simpa using hp _ q[i] (by
          rw [List.getElem?_append_right (by simp)]
          simp [hi]) (by omega)
    · simp [hp p.length x (by simp) (by omega)]
    · simp [hp p.length x (by simp) (by omega)]
    · simp [hp p.length x (by simp) (by omega), hp (p.length + 1) y (by simp) (by omega)]
  have hc : segmentCount (p', piece', q') = c := by
    rw [segmentCount_eq _ 0, ← List.length_map (f := Segment.strand), hseg, List.length_mapIdx]
    simp [c, S, segmentCount_eq l 0]
  have hsn : ∀ j s σ, (layerSegments (p', piece', q') j)[s]? = some σ →
      s < c ∧ σ.strand.1 = nm s := by
    intro j s σ hσ
    have hs : s < c := by
      rw [← hc, segmentCount_eq _ j]
      exact (List.getElem?_eq_some_iff.1 hσ).1
    refine ⟨hs, ?_⟩
    have := congrArg (·[s]?) (hseg j)
    simp only [List.getElem?_map, hσ, Option.map_some, List.getElem?_mapIdx,
      List.getElem?_eq_getElem (hS s hs)] at this
    rw [Option.some.inj this]
  refine ⟨_, ρ, (p', piece', q'), e', w, W, hlift, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine List.ext_getElem (by simp [e']) fun a h h' => ?_
    simp [e', renameStrand, hρe s hs a (e s)[a] (List.getElem?_eq_getElem h')]
  · intro j s σ hσ
    obtain ⟨hs, hn⟩ := hsn j s σ hσ
    have hW : W (nm s) = ν s := by simp [W, nm, name, hs, hkey]
    rw [hn, hW]
    refine ⟨rfl, ?_⟩
    rw [← hsum s hs, cabledWidth]
    refine congrArg List.sum (List.ext_getElem (by simp [e']) fun a h h' => ?_)
    have ha : a < (e s).length := by simpa [e'] using h
    simp [e', w, name, hs, Nat.le_of_lt ha, hkey, ha]
  · intro s hs a y hy
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    have ha' : a < (e s).length := by simpa [e'] using ha
    simp [e', w, name, show s < c from hs, Nat.le_of_lt ha', hkey, ha']
  pick_goal 3
  · intro j s t σ τ hσ hτ e
    obtain ⟨hs, es⟩ := hsn j s σ hσ
    obtain ⟨ht, et⟩ := hsn j t τ hτ
    have := congrArg (Option.map key) (es.symm.trans (e.trans et))
    simp only [nm, name, hs, ht, dite_true, Nat.lt_succ_self, Option.map_some, Option.some.injEq,
      hkey, Prod.mk.injEq] at this
    exact this.1
  all_goals
    intro x
    rcases x with _ | i
    · rfl
  · obtain ⟨⟨s, a⟩, rfl⟩ := g.surjective i
    by_cases ha : (a : ℕ) < (e s).length
    · simp [W, hkey, ha]
    · have hσ := List.getElem?_eq_getElem
        (l := layerSegments l 0) (i := (s : ℕ)) (by rw [← segmentCount_eq]; exact s.2)
      simp [W, ρ, hkey, ha, S, hσ, ← hν s _ hσ]
  · obtain ⟨⟨s, a⟩, rfl⟩ := g.surjective i
    by_cases ha : (a : ℕ) < (e s).length
    · simp [w, ρ, hkey, ha, ← hf s s.2 a _ (List.getElem?_eq_getElem ha)]
    · simp [w, hkey, ha]

end FoamCat

end
