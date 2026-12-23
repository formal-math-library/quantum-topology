import Canon.Lemmas.Links3.Proofs.Diagram.AbstractLinkKinds
import Canon.Lemmas.Links3.Proofs.Diagram.FacesOfSlots
import Canon.Lemmas.Links3.Proofs.Khovanov.CodeDegree

/-!
# The faces of an encoded diagram, and its planarity

Some proofs about Khovanov homology compute with numbers: a number holds the table of the edges of a
link diagram, and from it they compute a table of the faces and a test for planarity.  For a diagram
with at most four crossings, planar or not, the test is right, and for a planar one the table gives
the regions.

## Main results

* `Published3.Links.CodeTables.testBit_faces_iff`: the table of the faces gives the regions.
* `Published3.Links.CodeTables.isNotPlanar_iff`: the test for planarity.
-/

open Canon.LinkHomology.SquareModel Diagram
open Published3.Links.CodeDegree (bits mem_bits)

namespace Published3.Links.CodeTables

section Tables

variable {m : ℕ} {f g : Fin m × Fin 4 → Fin m × Fin 4} {f' g' : ℕ → ℕ}

/-- A set that an injective map of a finite type sends to itself contains every point that the map
sends into it. -/
theorem mem_of_map_mem (hf : f.Injective) {S : Finset (Fin m × Fin 4)} (h : ∀ z ∈ S, f z ∈ S)
    {z : Fin m × Fin 4} (hz : f z ∈ S) : z ∈ S := by
  have he : S.image f = S := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 h)
    (Finset.card_image_of_injective S hf).ge
  rw [← he, Finset.mem_image] at hz
  obtain ⟨y, hy, hyz⟩ := hz
  exact hf hyz ▸ hy

/-- A table is the table of the classes if the set of every slot contains the slot, only slots
related to it, and with each slot its images. -/
theorem isClassTable_of_closed (hf : f.Injective) (hg : g.Injective) {M : ℕ → ℕ}
    (hr : ∀ x, RelatedBits f g x (M (slotIndex x)))
    (hM : ∀ x : Fin m × Fin 4, x ∈ bits (M (slotIndex x)) ∧ ∀ z ∈ bits (M (slotIndex x)),
      f z ∈ bits (M (slotIndex x)) ∧ g z ∈ bits (M (slotIndex x))) : IsClassTable f g M := by
  have key : ∀ x y, y ∈ bits (M (slotIndex x)) ↔ Canon.generatedSetoid f g x y := fun x y => by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨z, hz, hxz⟩ := hr x _ (mem_bits.1 hy)
      exact slotIndex_injective hz ▸ hxz
    · suffices ∀ a b, Canon.generatedSetoid f g a b →
          (a ∈ bits (M (slotIndex x)) ↔ b ∈ bits (M (slotIndex x))) from (this x y hy).1 (hM x).1
      intro a b hab
      induction hab with
      | rel a b r =>
        rcases r with rfl | rfl
        · exact ⟨fun h => ((hM x).2 a h).1, mem_of_map_mem hf fun z hz => ((hM x).2 z hz).1⟩
        · exact ⟨fun h => ((hM x).2 a h).2, mem_of_map_mem hg fun z hz => ((hM x).2 z hz).2⟩
      | refl a => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h1 : ∀ x j, (M (slotIndex x)).testBit j = true ↔
      ∃ y, slotIndex y = j ∧ Canon.generatedSetoid f g x y := fun x j => by
    refine ⟨hr x j, ?_⟩
    rintro ⟨y, rfl, hy⟩
    exact mem_bits.1 ((key x y).2 hy)
  refine ⟨h1, fun x y => ⟨fun h => ?_, fun h => Nat.eq_of_testBit_eq fun j => ?_⟩⟩
  · rw [← key, h]
    exact (hM y).1
  · rw [Bool.eq_iff_iff, h1, h1]
    exact exists_congr fun z => and_congr_right fun _ =>
      ⟨fun hz => .trans _ _ _ (.symm _ _ h) hz, fun hz => .trans _ _ _ h hz⟩

/-- A table of classes stays one when it is packed into one number. -/
theorem isClassTable_pack {M : ℕ → ℕ} (h : IsClassTable f g M) (hm : m ≤ 4) :
    IsClassTable f g (entry (pack M (4 * m))) := by
  have hM : ∀ x : Fin m × Fin 4, entry (pack M (4 * m)) (slotIndex x) = M (slotIndex x) := fun x =>
    (entry_pack (fun j hj => by
      obtain ⟨y, rfl⟩ := exists_slot hj
      have hy : RelatedBits f g y (M (slotIndex y)) := fun j => (h.testBit_iff y j).1
      exact hy.lt.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans
        (le_of_eq (by norm_num : 2 ^ 16 = 65536)))) (slotIndex_lt x)).2
  exact ⟨fun x j => hM x ▸ h.testBit_iff x j, fun x y => hM x ▸ hM y ▸ h.eq_iff x y⟩

/-- A table of classes passes the test of the computable model. -/
theorem isClosed_of_isClassTable (hf : ∀ x, slotIndex (f x) = f' (slotIndex x))
    (hg : ∀ x, slotIndex (g x) = g' (slotIndex x)) {M : ℕ → ℕ} (h : IsClassTable f g M) :
    isClosed f' g' (4 * m) M = true := by
  simp only [isClosed, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, hasBit_eq]
  intro i hi
  obtain ⟨x, rfl⟩ := exists_slot hi
  rw [← hf, ← hg, h.eq_iff, h.eq_iff, h.testBit_iff]
  exact ⟨⟨⟨x, rfl, .refl _⟩, .symm _ _ (.rel _ _ (Or.inl rfl))⟩, .symm _ _ (.rel _ _ (Or.inr rfl))⟩

/-- A walk from `x` along one map ends with a set that contains `x` and is closed under the map.
The walk has come to `y` and has met the slots in `bits w`. -/
theorem closed_walk (hf : ∀ x, slotIndex (f x) = f' (slotIndex x)) (x : Fin m × Fin 4) :
    ∀ (k : ℕ) (y : Fin m × Fin 4) (w : ℕ), (∀ z ∈ bits w, f z ∈ bits w ∨ f z = y) →
      (x = y ∨ x ∈ bits w) → 4 * m < k + (bits (m := m) w).card →
      x ∈ bits (walk f' id k (slotIndex y) w) ∧ ∀ z ∈ bits (walk f' id k (slotIndex y) w),
        f z ∈ bits (walk f' id k (slotIndex y) w)
  | 0, _, w, _, _, h3 => by
    have := (bits (m := m) w).card_le_univ
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    omega
  | k + 1, y, w, h1, h2, h3 => by
    by_cases hy : y ∈ bits w
    · rw [walk, hasBit_eq, mem_bits.1 hy, cond_true]
      exact ⟨h2.elim (fun h => h ▸ hy) id, fun z hz => (h1 z hz).elim id fun h => h ▸ hy⟩
    · have hw : bits (w ||| 2 ^ slotIndex y ||| 2 ^ slotIndex y) = insert y (bits w) := by
        ext z
        simp only [mem_bits, Nat.testBit_or, Bool.or_eq_true, testBit_two_pow_iff,
          Finset.mem_insert, slotIndex_injective.eq_iff, eq_comm (b := z)]
        tauto
      rw [walk, hasBit_eq, Bool.eq_false_iff.2 (mem_bits.not.1 hy), cond_false, id, ← hf]
      refine closed_walk hf x k _ _ ?_ ?_ ?_ <;> rw [hw]
      · simp only [Finset.mem_insert]
        rintro z (rfl | hz)
        exacts [.inr rfl, .inl ((h1 z hz).elim .inr .inl)]
      · exact .inr (Finset.mem_insert.2 h2)
      · rw [Finset.card_insert_of_notMem hy]
        omega

/-- A round of the search keeps what is found and adds the images of the slots in a list. -/
theorem testBit_foldl (f' g' : ℕ → ℕ) : ∀ (l : List ℕ) (w : ℕ),
    (∀ j, w.testBit j = true → (l.foldl (fun m i =>
      bif hasBit m i then m ||| 2 ^ f' i ||| 2 ^ g' i else m) w).testBit j = true) ∧
    ∀ i ∈ l, w.testBit i = true → (l.foldl (fun m i =>
        bif hasBit m i then m ||| 2 ^ f' i ||| 2 ^ g' i else m) w).testBit (f' i) = true ∧
      (l.foldl (fun m i =>
        bif hasBit m i then m ||| 2 ^ f' i ||| 2 ^ g' i else m) w).testBit (g' i) = true
  | [], w => by simp
  | a :: l, w => by
    have ih := testBit_foldl f' g' l (bif hasBit w a then w ||| 2 ^ f' a ||| 2 ^ g' a else w)
    have hw : ∀ j, w.testBit j = true →
        (bif hasBit w a then w ||| 2 ^ f' a ||| 2 ^ g' a else w).testBit j = true := fun j hj => by
      cases hasBit w a <;> simp [hj]
    rw [List.foldl_cons]
    refine ⟨fun j hj => ih.1 j (hw j hj), fun i hi hwi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · refine ⟨ih.1 _ ?_, ih.1 _ ?_⟩ <;> rw [hasBit_eq, hwi] <;> simp [Nat.testBit_two_pow]
    · exact ih.2 i hi (hw i hwi)

/-- The search ends with a set that contains what it starts with and is closed under both maps. -/
theorem closed_search (hf : ∀ x, slotIndex (f x) = f' (slotIndex x))
    (hg : ∀ x, slotIndex (g x) = g' (slotIndex x)) (x : Fin m × Fin 4) :
    ∀ (k w : ℕ), RelatedBits f g x w → x ∈ bits w → 4 * m < k + (bits (m := m) w).card →
      x ∈ bits (search f' g' (4 * m) k w) ∧ ∀ z ∈ bits (search f' g' (4 * m) k w),
        f z ∈ bits (search f' g' (4 * m) k w) ∧ g z ∈ bits (search f' g' (4 * m) k w)
  | 0, w, _, _, h3 => by
    have := (bits (m := m) w).card_le_univ
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    omega
  | k + 1, w, h1, h2, h3 => by
    have hgrow := testBit_foldl f' g' (List.range (4 * m)) w
    rw [search]
    by_cases he : grow f' g' (4 * m) w = w
    · rw [he, Nat.beq_refl, cond_true]
      refine ⟨h2, fun z hz => ?_⟩
      have := hgrow.2 _ (List.mem_range.2 (slotIndex_lt z)) (mem_bits.1 hz)
      rw [← hf, ← hg] at this
      exact ⟨mem_bits.2 (he ▸ this.1), mem_bits.2 (he ▸ this.2)⟩
    · have hb : Nat.beq (grow f' g' (4 * m) w) w = false :=
        Bool.eq_false_iff.2 fun h => he (Nat.eq_of_beq_eq_true h)
      have hr : RelatedBits f g x (grow f' g' (4 * m) w) := by
        simpa only [search, hb, cond_false] using relatedBits_search hf hg x (4 * m) 1 w h1
      have hlt : bits (m := m) w ⊂ bits (grow f' g' (4 * m) w) := by
        refine Finset.ssubset_iff_subset_ne.2
          ⟨fun z hz => mem_bits.2 (hgrow.1 _ (mem_bits.1 hz)), fun h => he ?_⟩
        refine Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ⟨fun hj => ?_, hgrow.1 j⟩
        obtain ⟨z, rfl, -⟩ := hr j hj
        exact mem_bits.1 (h ▸ mem_bits.2 hj)
      rw [hb, cond_false]
      refine closed_search hf hg x k _ hr (hlt.1 h2) ?_
      have := Finset.card_lt_card hlt
      omega

end Tables

variable {E : Canon.UnorientedDiagram}

/-- Turning at a crossing is an injective map of the slots. -/
theorem turn_injective : Function.Injective E.turn := fun _ _ he =>
  Prod.ext (congrArg Prod.fst he :) (add_right_cancel (congrArg Prod.snd he :))

/-- The number of the slot after a given one. -/
theorem slotIndex_turn (z : Fin E.numCrossings × Fin 4) :
    slotIndex (E.turn z) = turned (slotIndex z) := by
  obtain ⟨c, s⟩ := z
  simp only [Canon.UnorientedDiagram.turn, turned, slotIndex]
  fin_cases s <;> simp <;> omega

/-- The walks round the faces give the table of the faces. -/
theorem isClassTable_faces (hE : E.numCrossings ≤ 4) :
    IsClassTable (fun z => E.turn (E.edge z)) id
      (entry (faces (edgeCode E) E.numCrossings)) := by
  have hf : ∀ z, slotIndex (E.turn (E.edge z)) = turned (entry (edgeCode E) (slotIndex z)) :=
    fun z => by rw [slotIndex_turn, entry_edgeCode (by omega)]
  refine isClassTable_pack (isClassTable_of_closed (turn_injective.comp E.edge.injective)
    Function.injective_id (fun x => ?_) fun x => ?_) hE
  · exact relatedBits_walk (f := fun z => E.turn (E.edge z)) (g := id) hf (fun _ => rfl) x _ x 0
      (.refl _) fun j hj => by simp at hj
  · have h := closed_walk (f := fun z => E.turn (E.edge z))
      (f' := fun j => turned (entry (edgeCode E) j)) hf x (4 * E.numCrossings + 1) x 0
      (by simp [bits]) (.inl rfl) (by omega)
    exact ⟨h.1, fun z hz => ⟨h.2 z hz, hz⟩⟩

/-- The searches give the table of the pieces. -/
theorem isClassTable_pieces (hE : E.numCrossings ≤ 4) :
    IsClassTable E.edge E.turn (entry (pieces (edgeCode E) E.numCrossings)) := by
  have hedge := fun z : Fin E.numCrossings × Fin 4 => (entry_edgeCode (by omega) z).symm
  have h1 : ∀ x : Fin E.numCrossings × Fin 4, RelatedBits E.edge E.turn x (2 ^ slotIndex x) :=
    fun x j hj => ⟨x, testBit_two_pow_iff.1 hj, .refl _⟩
  have h2 : ∀ x : Fin E.numCrossings × Fin 4, x ∈ bits (2 ^ slotIndex x) :=
    fun x => mem_bits.2 (testBit_two_pow_iff.2 rfl)
  refine isClassTable_pack (isClassTable_of_closed E.edge.injective turn_injective
    (fun x => relatedBits_search hedge slotIndex_turn x _ _ _ (h1 x)) fun x =>
      closed_search hedge slotIndex_turn x _ _ (h1 x) (h2 x) ?_) hE
  have := Finset.card_pos.2 ⟨x, h2 x⟩
  omega

/-- **The table of the faces gives the regions.**  For a planar diagram with at most four crossings,
the set of the slot `x` in the table contains the slot `y` exactly when the corners with these names
lie in one region of the diagram. -/
theorem testBit_faces_iff (h : E.IsPlanar) (hE : E.numCrossings ≤ 4)
    (x y : Fin E.numCrossings × Fin 4) :
    (entry (faces (edgeCode E) E.numCrossings) (slotIndex x)).testBit (slotIndex y) = true ↔
      LinkDiagram.regionAt (PD.ofUnoriented E h) x = LinkDiagram.regionAt (PD.ofUnoriented E h) y :=
  ((isClassTable_faces hE).testBit_iff x _).trans <|
    (show _ ↔ E.faceSetoid x y from ⟨fun ⟨_, hz, hxz⟩ => slotIndex_injective hz ▸ hxz,
      fun hxy => ⟨y, rfl, hxy⟩⟩).trans (faceSetoid_iff_regionAt_eq h x y)

/-- **The test for planarity.**  For a diagram with at most four crossings, planar or not, the test
says exactly that its surface does not embed in the sphere. -/
theorem isNotPlanar_iff (hE : E.numCrossings ≤ 4) :
    isNotPlanar (edgeCode E) E.numCrossings = true ↔
      ¬ (AbstractDiagram.ofCode E).IsPlanar := by
  have hF := isClassTable_faces hE
  have hK := isClassTable_pieces hE
  have hedge := fun z : Fin E.numCrossings × Fin 4 => (entry_edgeCode (by omega) z).symm
  rw [AbstractDiagram.isPlanar_ofCode_iff, Canon.UnorientedDiagram.IsPlanar,
    Canon.UnorientedDiagram.numFaces,
    hF.numClassesUnder_eq (turn_injective.comp E.edge.injective) Function.injective_id,
    hK.numClassesUnder_eq E.edge.injective turn_injective]
  simp only [isNotPlanar, forced_eq, Bool.and_eq_true, bne_iff_ne]
  refine and_iff_right ⟨isClosed_of_isClassTable (f := fun z => E.turn (E.edge z)) (g := id)
    (fun z => ?_) (fun _ => rfl) hF, isClosed_of_isClassTable hedge slotIndex_turn hK⟩
  rw [slotIndex_turn, hedge]

end Published3.Links.CodeTables
