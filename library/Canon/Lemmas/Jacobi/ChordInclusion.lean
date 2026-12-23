/-
Chord diagrams are the closed diagrams without trivalent vertices.
-/
import Canon.Lemmas.Jacobi.OfChordDiagram

/-!
# Chord diagrams among the closed diagrams

The closed diagram of a chord diagram on one circle is built from one of its Gauss codes, and every
other code gives the same closed diagram.  So the chord diagrams are the closed diagrams without
trivalent vertices.

## Main results

* `Jacobi.iso_ofChordDiagram_mk`: any Gauss code gives the closed diagram.
* `Jacobi.existsUnique_iso_ofChordDiagram`: a closed diagram without trivalent vertices is the
  closed diagram of exactly one chord diagram.
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleDiagram

/-- **Every Gauss code of a chord diagram** gives its closed diagram. -/
theorem iso_ofChordDiagram_mk {w : Fin 1 → List ℕ} (hw : IsCode w) :
    Iso (fun _ : Unit => SiteKind.circle) (chordTangle (w 0) (count_eq_two_of_isCode hw))
      (ofChordDiagram (OnCircles.mk w hw)) := by
  obtain ⟨w', hw', hmk, h0⟩ := exists_mk_leastCode (OnCircles.mk w hw)
  obtain ⟨r, f, -, h⟩ := (OnCircles.mk_eq_mk_iff hw hw').1 hmk
  have hu := count_eq_two_of_isCode hw
  have h1 : leastCode (OnCircles.mk w hw) =
      ((List.finRange (w 0).length).rotate (r 0)).map (f ∘ (w 0).get) := by
    rw [← h0, h]
    simp only [← List.map_map, List.map_rotate, List.map_get_finRange]
  have h2 := h1 ▸ count_eq_two_leastCode (OnCircles.mk w hw)
  rw [ofChordDiagram, chordTangle_eq_of_eq h1 _ h2]
  have hτ := chordPartner_involutive hu
  have hτ' := chordPartner_ne hu
  have hnd : ((List.finRange (w 0).length).rotate (r 0)).Nodup :=
    List.nodup_rotate.2 (List.nodup_finRange _)
  have hmem (x : Fin (w 0).length) : x ∈ (List.finRange (w 0).length).rotate (r 0) :=
    List.mem_rotate.2 (List.mem_finRange x)
  exact (chordTangle_iso_pairingTangle hu).trans
    ((pairingTangle_iso_of_isRotated hτ hτ' (.symm ⟨r 0, rfl⟩) _ _ hnd hmem).trans
      (pairingTangle_iso_chordTangle hτ hτ' _ hnd hmem _
        (fun x => congrArg f ((chordPartner_spec hu x _).1 rfl).2) h2))

/-- Gauss codes with the same closed diagram present the same chord diagram. -/
private theorem mk_eq_mk_of_iso {w w' : Fin 1 → List ℕ} (hw : IsCode w) (hw' : IsCode w')
    (h : Iso (fun _ : Unit => SiteKind.circle) (chordTangle (w 0) (count_eq_two_of_isCode hw))
      (chordTangle (w' 0) (count_eq_two_of_isCode hw'))) :
    OnCircles.mk w' hw' = OnCircles.mk w hw := by
  have hu := count_eq_two_of_isCode hw
  have hu' := count_eq_two_of_isCode hw'
  obtain ⟨_, g₀, hg₀, hl⟩ := h
  obtain ⟨g, rfl⟩ : ∃ g : Fin (w 0).length ≃ Fin (w' 0).length, g = g₀ := ⟨g₀, rfl⟩
  have h1 (i : Fin (w 0).length) : chordPartner (w' 0) (g i) = g (chordPartner (w 0) i) :=
    Sum.inr_injective (Iso.pair_eq hg₀ (.inr i))
  have h2 (i j : Fin (w 0).length) :
      (w' 0).get (g j) = (w' 0).get (g i) ↔ (w 0).get j = (w 0).get i := by
    rcases eq_or_ne j i with rfl | hj
    · simp
    · have h3 := chordPartner_spec hu' (g i) (g j)
      rw [h1, g.injective.eq_iff, chordPartner_spec hu, and_iff_right hj,
        and_iff_right (g.injective.ne hj)] at h3
      exact h3.symm
  let f (a : ℕ) : ℕ := if ha : a ∈ w 0 then
    (w' 0).get (g ⟨(w 0).idxOf a, List.idxOf_lt_length_of_mem ha⟩) else 0
  have h3 (i : Fin (w 0).length) : f ((w 0).get i) = (w' 0).get (g i) :=
    (dif_pos ((w 0).get_mem i)).trans ((h2 _ _).2 (by simp))
  obtain ⟨m, hm⟩ := (hl ()).symm
  refine (OnCircles.mk_eq_mk_iff hw hw').2 ⟨fun _ => m, f, fun a ha b hb hab => ?_, fun c => ?_⟩
  · obtain ⟨c, hc⟩ := mem_flat.1 ha
    obtain ⟨d, hd⟩ := mem_flat.1 hb
    rw [Subsingleton.elim c 0] at hc
    rw [Subsingleton.elim d 0] at hd
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
    rwa [h3, h3, h2] at hab
  · rw [Subsingleton.elim c 0, ← List.map_get_finRange (w' 0)]
    have h4 : (w 0).map f = (List.finRange (w 0).length).map ((w' 0).get ∘ g) := by
      conv_lhs => rw [← List.map_get_finRange (w 0), List.map_map]
      exact List.map_congr_left fun i _ => h3 i
    rw [List.map_rotate, h4, ← List.map_map, ← List.map_rotate]
    exact congrArg _ hm.symm

/-- A closed diagram without trivalent vertices is that of a Gauss code: the legs are the ends of
the chords and the edges are the chords. -/
theorem exists_iso_chordTangle (E : TangleDiagram Unit) [IsEmpty E.V] :
    ∃ (w : Fin 1 → List ℕ) (hw : IsCode w),
      Iso (fun _ : Unit => SiteKind.circle) E (chordTangle (w 0) (count_eq_two_of_isCode hw)) := by
  have hex (l : E.L) : ∃ m : E.L, E.graph.pair (Sum.inr l) = Sum.inr m := by
    rcases h : E.graph.pair (Sum.inr l) with ⟨v, _⟩ | m
    exacts [isEmptyElim v, ⟨m, rfl⟩]
  choose τ hτ using hex
  have hinv : Function.Involutive τ := fun l => by
    have h := E.graph.pair_pair (Sum.inr l)
    rw [hτ, hτ] at h
    exact Sum.inr_injective h
  have hne (x : E.L) : τ x ≠ x := fun hx => E.graph.pair_ne _ ((hτ x).trans (congrArg Sum.inr hx))
  have hnd := E.legs_nodup ()
  have hmem (x : E.L) : x ∈ E.legs () := (E.legs_cover x).elim fun _ h => h
  have h1 : Iso (fun _ : Unit => SiteKind.circle) E
      (pairingTangle τ hinv hne (E.legs ()) hnd hmem) := by
    refine Iso.of_pair (E := pairingTangle τ hinv hne (E.legs ()) hnd hmem)
      (Equiv.equivOfIsEmpty E.V (Fin 0)) (Equiv.refl E.L) ?_ fun s =>
        SiteKind.SameLegs.of_eq _ (List.map_id _).symm
    rintro (⟨v, _⟩ | l)
    exacts [isEmptyElim v, (hτ l).symm ▸ rfl]
  have hidx (a b : E.L) : (E.legs ()).idxOf a = (E.legs ()).idxOf b ↔ a = b :=
    List.idxOf_inj (hmem a)
  let c (x : E.L) : ℕ := min ((E.legs ()).idxOf x) ((E.legs ()).idxOf (τ x))
  have hcτ (x : E.L) : c (τ x) = c x := by
    simp only [c, hinv x]
    exact min_comm _ _
  have hceq (x y : E.L) : c x = c y ↔ x = y ∨ x = τ y := by
    refine ⟨fun h => ?_, ?_⟩
    · simp only [c] at h
      rcases min_choice ((E.legs ()).idxOf x) ((E.legs ()).idxOf (τ x)) with h1 | h1 <;>
        rcases min_choice ((E.legs ()).idxOf y) ((E.legs ()).idxOf (τ y)) with h2 | h2 <;>
        rw [h1, h2, hidx] at h
      exacts [.inl h, .inr h, .inr (h ▸ (hinv x).symm), .inl (hinv.injective h)]
    · rintro (rfl | rfl)
      exacts [rfl, hcτ y]
  have hv : ∀ a ∈ (E.legs ()).map c, ((E.legs ()).map c).count a = 2 := by
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hnd.filter _)]
    have h2 : ((E.legs ()).filter ((fun y => y == c x) ∘ c)).toFinset = {x, τ x} := by
      ext y
      simp [hmem, hceq]
    rw [h2, Finset.card_pair (hne x).symm]
  exact ⟨fun _ => (E.legs ()).map c, fun _ a ha => by rw [Fin.sum_univ_one, hv a ha],
    h1.trans (pairingTangle_iso_chordTangle hinv hne (E.legs ()) hnd hmem c hcτ hv)⟩

/-- **Chord diagrams are the closed diagrams without trivalent vertices**: each of these is the
closed diagram of exactly one chord diagram. -/
theorem existsUnique_iso_ofChordDiagram (E : TangleDiagram Unit) [IsEmpty E.V] :
    ∃! D : OnCircles 1, Iso (fun _ : Unit => SiteKind.circle) E (ofChordDiagram D) := by
  obtain ⟨w, hw, h⟩ := exists_iso_chordTangle E
  refine ⟨OnCircles.mk w hw, h.trans (iso_ofChordDiagram_mk hw), fun D hD => ?_⟩
  obtain ⟨w', hw', rfl⟩ := D.exists_mk
  exact mk_eq_mk_of_iso hw hw' (h.symm.trans (hD.trans (iso_ofChordDiagram_mk hw').symm))

end Jacobi
