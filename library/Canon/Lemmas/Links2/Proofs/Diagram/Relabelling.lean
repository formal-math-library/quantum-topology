import Canon.Lemmas.Links2.Proofs.Diagram.Triangle
import Canon.Lemmas.Khovanov.Transverse.Renumber
import Canon.Lemmas.Tangle.BigonStrands

/-!
# Reidemeister moves between relabelled codes

The second and third Reidemeister moves relate two codes `Diagram.PD` whatever the names of their
crossings and darts: a move between two codes is one between any relabellings of them. The point is
that strands may be pulled straight through a crossing starting from any of its four darts.

## Main results

* `Published2.Links.Diagram.straightened_dartEquiv`, `closedStrands_map`: strands pulled straight in
  a relabelled code.
* `Published2.Links.Diagram.IsOmega1.of_iso`, `IsOmega2.of_iso`, `IsOmega3.of_iso`: the moves do not
  depend on the labels.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

variable {P P₁ Q Q₁ : PD}

/-- The two strands at a crossing may be pulled straight from any dart `(c, r)` on. -/
private theorem straighten_rotate {s : P.Dart → P.Dart} (hs : Function.Involutive s)
    (hne : ∀ x, s x ≠ x) (c : P.Crossing) (r : ZMod 4) :
    detach (detach s (c, 0 + r) (c, 2 + r)) (c, 1 + r) (c, 3 + r) =
        detach (detach s (c, 0) (c, 2)) (c, 1) (c, 3) ∧
      (if s (c, 0 + r) = (c, 2 + r) then 1 else 0) +
          (if detach s (c, 0 + r) (c, 2 + r) (c, 1 + r) = (c, 3 + r) then 1 else 0) =
        (if s (c, 0) = (c, 2) then 1 else 0) +
          (if detach s (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0) := by
  have key : ∀ i : ZMod 4, [((c, i) : P.Dart), (c, i + 1), (c, i + 2), (c, i + 3)].Nodup :=
    fun i => List.Nodup.map (f := fun i => ((c, i) : P.Dart)) (l := [i, i + 1, i + 2, i + 3])
      (fun _ _ h => congrArg Prod.snd h) (by revert i; decide)
  have h1 := fun i => detach_detach_rotate hs hne (key i)
  have h2 := fun i => detach_closed_rotate hs hne (key i)
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r; decide
  · exact ⟨rfl, rfl⟩
  · exact ⟨(h1 0).symm, (h2 0).symm⟩
  · exact ⟨((h1 0).trans (h1 1)).symm, ((h2 0).trans (h2 1)).symm⟩
  · exact ⟨(((h1 0).trans (h1 1)).trans (h1 2)).symm, (((h2 0).trans (h2 1)).trans (h2 2)).symm⟩

section Relabel

variable {e : P.Crossing ≃ P₁.Crossing} {q : P.Crossing → ZMod 4} (h : P.IsIsoVia P₁ e q)

include h

/-- The arcs pulled straight in a relabelled code. -/
theorem straightened_dartEquiv (cs : List P.Crossing) (d : P.Dart) :
    P₁.straightened (cs.map e) (h.dartEquiv d) = h.dartEquiv (P.straightened cs d) := by
  induction cs generalizing d with
  | nil => exact h.edge_dartEquiv d
  | cons c cs ih =>
    have h1 := straighten_rotate (P := P₁) (P₁.straightened_straightened (cs.map e))
      (P₁.straightened_ne _) (e c) (q c)
    refine (congrFun h1.1.symm _).trans ?_
    exact detach_map_injective h.dartEquiv.injective
      (detach_map_injective h.dartEquiv.injective ih (c, 0) (c, 2)) (c, 1) (c, 3) d

/-- The number of strands that close up in a relabelled code. -/
theorem closedStrands_map (cs : List P.Crossing) :
    P₁.closedStrands (cs.map e) = P.closedStrands cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h1 := straighten_rotate (P := P₁) (P₁.straightened_straightened (cs.map e))
      (P₁.straightened_ne _) (e c) (q c)
    have h2 := straightened_dartEquiv h cs
    have h3 := detach_map_injective h.dartEquiv.injective h2 (c, 0) (c, 2)
    show P₁.closedStrands (cs.map e) + _ + _ = P.closedStrands cs + _ + _
    rw [ih, add_assoc, add_assoc, ← h1.2]
    refine congrArg _ (congrArg₂ _ (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl))
    · exact (Eq.congr_left (h2 (c, 0))).trans (h.dartEquiv.injective.eq_iff (b := (c, 2)))
    · exact (Eq.congr_left (h3 (c, 1))).trans (h.dartEquiv.injective.eq_iff (b := (c, 3)))

omit h in
/-- Crossings may be erased in a relabelled code. -/
theorem ErasesVia.of_isIsoVia {cs : List P.Crossing} {f : Q.Crossing → P.Crossing}
    {r : Q.Crossing → ZMod 4} (hc : P.ErasesVia cs Q f r) (h : P.IsIsoVia P₁ e q) :
    P₁.ErasesVia (cs.map e) Q (e ∘ f) fun x => r x + q (f x) := by
  obtain ⟨hl, hf, hm, hedge, hover⟩ := hc
  have h1 : ∀ x i, ((e (f x), i + (r x + q (f x))) : P₁.Dart) = h.dartEquiv (f x, i + r x) :=
    fun x i => Prod.ext rfl (add_assoc _ _ _).symm
  refine ⟨?_, e.injective.comp hf, fun b => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [closedStrands_map h, ← h.loops_eq, hl]
  · obtain ⟨b, rfl⟩ := e.surjective b
    simp [hm b]
  · exact (congrArg _ (h1 x i)).trans ((straightened_dartEquiv h cs _).trans
      ((congrArg h.dartEquiv (hedge x i)).trans (Prod.ext rfl (add_assoc _ _ _))))
  · exact (congrArg _ (h1 x i)).trans ((h.isOver_dartEquiv _).trans (hover x i))

omit h in
/-- Crossings may be erased in a relabelled code, and the result may be relabelled. -/
theorem Erases.of_iso {cs : List P.Crossing} (hc : P.Erases cs Q) (h : P.IsIsoVia P₁ e q)
    (h' : Q.Iso Q₁) : P₁.Erases (cs.map e) Q₁ := by
  obtain ⟨f, r, hc⟩ := hc
  obtain ⟨e', q', h'⟩ := (iso_iff _ _).1 h'
  exact ⟨_, _, ErasesVia.comp_isIsoVia (ErasesVia.of_isIsoVia hc h) h'⟩

end Relabel

variable (h : P.Iso P₁) (h' : Q.Iso Q₁)

include h h'

/-- Curls are added to codes whatever their labels. -/
theorem AddsCurl.of_iso {positive : Bool} (hc : AddsCurl positive P Q) :
    AddsCurl positive P₁ Q₁ := by
  obtain ⟨d, hd, ho, he⟩ := hc
  obtain ⟨e, q, hq⟩ := (iso_iff _ _).1 h'
  refine ⟨hq.dartEquiv d, ?_, ?_, Erases.of_iso he hq h⟩
  · rw [hq.edge_dartEquiv, hd, hq.rot_dartEquiv]
  · rw [hq.isOver_dartEquiv, ho]

/-- Pairs of opposite curls are added to codes whatever their labels. -/
theorem AddsTwoCurls.of_iso (hc : AddsTwoCurls P Q) : AddsTwoCurls P₁ Q₁ := by
  obtain ⟨a, b, hab, ha, hb, hd, ho, he⟩ := hc
  obtain ⟨e, q, hq⟩ := (iso_iff _ _).1 h'
  refine ⟨hq.dartEquiv a, hq.dartEquiv b, e.injective.ne hab, ?_, ?_, ?_, ?_, Erases.of_iso he hq h⟩
  · rw [hq.edge_dartEquiv, ha, hq.rot_dartEquiv]
  · rw [hq.edge_dartEquiv, hb, hq.rot_dartEquiv]
  · rw [hq.rot_dartEquiv, hq.opp_dartEquiv, hq.edge_dartEquiv, hd, hq.opp_dartEquiv]
  · rwa [hq.isOver_dartEquiv, hq.isOver_dartEquiv]

/-- Bigons are added to codes whatever their labels. -/
theorem AddsBigon.of_iso (hc : AddsBigon P Q) : AddsBigon P₁ Q₁ := by
  obtain ⟨a, b, hab, ha, hb, ho, he⟩ := hc
  obtain ⟨e, q, hq⟩ := (iso_iff _ _).1 h'
  refine ⟨hq.dartEquiv a, hq.dartEquiv b, e.injective.ne hab, ?_, ?_, ?_, Erases.of_iso he hq h⟩
  · rw [hq.rot_dartEquiv, hq.edge_dartEquiv, ha]
  · rw [hq.rot_dartEquiv, hq.edge_dartEquiv, hb]
  · rwa [hq.isOver_dartEquiv, hq.isOver_dartEquiv]

/-- The first Reidemeister move relates codes whatever their labels. -/
theorem IsOmega1.of_iso (hc : P.IsOmega1 Q) : P₁.IsOmega1 Q₁ :=
  hc.imp (fun ⟨b, hc⟩ => ⟨b, AddsCurl.of_iso h h' hc⟩) fun ⟨b, hc⟩ => ⟨b, AddsCurl.of_iso h' h hc⟩

/-- The framed first move relates codes whatever their labels. -/
theorem IsFOmega1.of_iso (hc : P.IsFOmega1 Q) : P₁.IsFOmega1 Q₁ :=
  hc.imp (AddsTwoCurls.of_iso h h') (AddsTwoCurls.of_iso h' h)

/-- The second Reidemeister move relates codes whatever their labels. -/
theorem IsOmega2.of_iso (hc : P.IsOmega2 Q) : P₁.IsOmega2 Q₁ :=
  ⟨hc.1.imp (AddsBigon.of_iso h h') (AddsBigon.of_iso h' h), sameGenus _ _⟩

/-- The third Reidemeister move relates codes whatever their labels. -/
theorem IsOmega3.of_iso (hc : P.IsOmega3 Q) : P₁.IsOmega3 Q₁ := by
  obtain ⟨e, q, hq⟩ := (iso_iff _ _).1 h
  obtain ⟨e', q', hq'⟩ := (iso_iff _ _).1 h'
  exact hc.imp (fun hc => FlipsTriangle.comp_isIsoVia hc hq hq')
    fun hc => FlipsTriangle.comp_isIsoVia hc hq' hq

end Published2.Links.Diagram
