import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode
import Canon.Lemmas.Links3.Proofs.Diagram.Erasure

/-!
# Reidemeister moves in the two codes of unoriented link diagrams

The official codes `Diagram.PD` count the four ends of the strands at a crossing from an arbitrary
one and carry labels over and under; the codes `Canon.UnorientedDiagram` count them from an end of
the lower strand.  Curls, bigons and triangles, and the Reidemeister moves at them, are the same in
the two codes.  The moves are compared for every choice of the slots (`Diagram.PD.slotCode`), and
for the two translations `Diagram.PD.toUnoriented` and `Diagram.PD.ofUnoriented`.

## Main results

* `Published3.Links.UnorientedMoves.exists_isKink_toUnoriented`, `addsCurl_ofUnoriented`: curls.
* `Published3.Links.UnorientedMoves.exists_isReidemeisterTwo_toUnoriented`,
  `addsBigon_ofUnoriented`: the second move.
* `Published3.Links.UnorientedMoves.exists_isReidemeisterThree_toUnoriented`,
  `flipsTriangle_ofUnoriented`: the third move.
-/

namespace Published3.Links.UnorientedMoves

open Diagram Diagram.PD
open Equiv (swap)

/-! ### The small faces -/

section Faces

variable {P : PD} (ρ : P.Crossing → ZMod 4)

/-- The next slot round a crossing is the next dart. -/
theorem slotAt_add_one (c : P.Crossing) (s : Fin 4) :
    P.slotAt ρ (c, s + 1) = P.rot (P.slotAt ρ (c, s)) :=
  Prod.ext rfl (by simp [slotAt, rot, add_assoc])

/-- The opposite slot is the opposite dart. -/
theorem slotAt_add_two (c : P.Crossing) (s : Fin 4) :
    P.slotAt ρ (c, s + 2) = P.opp (P.slotAt ρ (c, s)) := P.slotAt_opposite ρ (c, s)

/-- Two slots are joined by an edge when their darts are joined by an arc. -/
theorem edge_slotCode_iff (x y : Fin P.numCrossings × Fin 4) :
    (P.slotCode ρ).edge x = y ↔ P.edge (P.slotAt ρ x) = P.slotAt ρ y :=
  (P.slotAt ρ).injective.eq_iff.symm.trans (iff_of_eq (congrArg (· = _) (P.slotAt_edge ρ x)))

/-- A kink is an arc from a dart to the next one. -/
theorem isKink_slotCode_iff (c : P.Crossing) (s : Fin 4) :
    (P.slotCode ρ).IsKink c s ↔ P.edge (P.slotAt ρ (c, s)) = P.rot (P.slotAt ρ (c, s)) := by
  rw [← slotAt_add_one]
  exact edge_slotCode_iff ρ _ _

/-- The exchanges on one strand at two different crossings commute. -/
theorem swap_mul_swap_comm {A B : P.Dart} (h : A.1 ≠ B.1) :
    swap (P.opp A) B * swap A (P.opp B) = swap A (P.opp B) * swap (P.opp A) B := by
  refine (Equiv.Perm.disjoint_swap_swap ?_).commute.eq
  have h₁ : ∀ A B : P.Dart, A.1 ≠ B.1 → A ≠ B := fun A B h h' => h (congrArg Prod.fst h')
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨h₁ _ _ h, P.opp_ne A, h₁ _ _ h⟩, ⟨h₁ _ _ h.symm, (P.opp_ne B).symm⟩, h₁ _ _ h⟩

/-- The exchange of passages at a triangle is the same for slots and for darts. -/
theorem slotAt_triangleSlide {a b c : P.Crossing} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (s t u : Fin 4) (x : Fin P.numCrossings × Fin 4) :
    P.slotAt ρ ((P.slotCode ρ).triangleSlide a b c (s + 1) t u x) =
      P.trianglePerm (P.slotAt ρ (a, s)) (P.slotAt ρ (b, t)) (P.slotAt ρ (c, u))
        (P.slotAt ρ x) := by
  have hk : ∀ s : Fin 4, s + 1 + 3 = s ∧ s + 1 + 1 = s + 2 ∧ s + 3 = s + 1 + 2 := by decide
  have hmap : ∀ p q z, P.slotAt ρ (swap p q z) =
      swap (P.slotAt ρ p) (P.slotAt ρ q) (P.slotAt ρ z) :=
    fun p q z => (P.slotAt ρ).injective.map_swap p q z
  have hc : ∀ (A B z : P.Dart), A.1 ≠ B.1 → swap (P.opp A) B (swap A (P.opp B) z) =
      swap A (P.opp B) (swap (P.opp A) B z) := fun A B z h =>
    congrFun (congrArg DFunLike.coe (swap_mul_swap_comm h)) z
  have h : (P.slotCode ρ).triangleSlide a b c (s + 1) t u x = (swap (a, s + 1 + 2) (b, t) *
    swap (a, s + 1) (b, t + 2) * (swap (b, t + 3) (c, u) * swap (b, t + 1) (c, u + 2)) *
      (swap (c, u + 3) (a, s + 1 + 3) * swap (c, u + 1) (a, s + 1 + 1) :
        Equiv.Perm (Fin P.numCrossings × Fin 4))) x := rfl
  rw [h, (hk s).1, (hk s).2.1, (hk t).2.2, (hk u).2.2]
  simp only [Equiv.Perm.mul_apply, hmap, slotAt_add_two, slotAt_add_one]
  rw [hc (P.rot (P.slotAt ρ (a, s))) (P.slotAt ρ (b, t)) _ hab,
    hc (P.rot (P.slotAt ρ (b, t))) (P.slotAt ρ (c, u)) _ hbc,
    hc (P.rot (P.slotAt ρ (c, u))) (P.slotAt ρ (a, s)) _ hac.symm]
  simp only [trianglePerm, Equiv.Perm.mul_apply]

variable {ρ} (hρ : ∀ c, P.isOver (c, 1 + ρ c) = true)

include hρ

/-- A curl is positive when it starts at an even slot. -/
theorem isOver_slotAt_eq_not_even (c : P.Crossing) (s : Fin 4) :
    P.isOver (P.slotAt ρ (c, s)) = !decide (Even (s : ℕ)) := by
  have key : ∀ s : Fin 4, decide (s = 1 ∨ s = 3) = !decide (Even (s : ℕ)) := by decide
  exact (Erasure.isOver_slotAt hρ _).trans (key s)

/-- A removable bigon is a face with two sides whose corners have different strands above. -/
theorem isBigon_slotCode_iff (c d : P.Crossing) (s t : Fin 4) :
    (P.slotCode ρ).IsBigon c d (s + 1) t ↔ c ≠ d ∧
      P.edge (P.rot (P.slotAt ρ (c, s))) = P.slotAt ρ (d, t) ∧
      P.edge (P.rot (P.slotAt ρ (d, t))) = P.slotAt ρ (c, s) ∧
      P.isOver (P.slotAt ρ (c, s)) ≠ P.isOver (P.slotAt ρ (d, t)) := by
  have key : ∀ s t : Fin 4, s + 1 + 3 = s ∧ (((s + 1 : Fin 4) : ℕ) % 2 = (t : ℕ) % 2 ↔
      decide (s = 1 ∨ s = 3) ≠ decide (t = 1 ∨ t = 3)) := by decide
  rw [Erasure.isOver_slotAt hρ, Erasure.isOver_slotAt hρ, ← slotAt_add_one, ← slotAt_add_one]
  refine and_congr Iff.rfl (and_congr (edge_slotCode_iff ρ _ _) (and_congr ?_ (key s t).2))
  rw [(key s t).1, eq_comm, ← (P.slotCode ρ).edge.symm_apply_eq]
  exact edge_slotCode_iff ρ _ _

/-- A triangle that can be slid is a face with three sides, of which the one from the first to the
second corner is over at both ends. -/
theorem isTriangle_slotCode_iff (a b c : P.Crossing) (s t u : Fin 4) :
    (P.slotCode ρ).IsTriangle a b c (s + 1) t u ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      P.edge (P.rot (P.slotAt ρ (a, s))) = P.slotAt ρ (b, t) ∧
      P.edge (P.rot (P.slotAt ρ (b, t))) = P.slotAt ρ (c, u) ∧
      P.edge (P.rot (P.slotAt ρ (c, u))) = P.slotAt ρ (a, s) ∧
      P.isOver (P.slotAt ρ (a, s)) = false ∧ P.isOver (P.slotAt ρ (b, t)) = true := by
  have key : ∀ s t : Fin 4, s + 1 + 3 = s ∧ (((s + 1 : Fin 4) : ℕ) % 2 = 1 ↔
      decide (s = 1 ∨ s = 3) = false) ∧ ((t : ℕ) % 2 = 1 ↔ decide (t = 1 ∨ t = 3) = true) := by
    decide
  rw [Erasure.isOver_slotAt hρ, Erasure.isOver_slotAt hρ, ← slotAt_add_one, ← slotAt_add_one,
    ← slotAt_add_one]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ne_comm (and_congr
    (edge_slotCode_iff ρ _ _) (and_congr (edge_slotCode_iff ρ _ _) (and_congr ?_
      (and_congr (key s t).2.1 (key s t).2.2))))))
  rw [(key s t).1]
  exact edge_slotCode_iff ρ _ _

end Faces

/-! ### From official codes to the others -/

section Slots

variable {P P' : PD}

/-- **Curls**: an official code with a curl added has a kink in the other code, which is even
exactly when the curl is positive, and erasing it gives the first code back. -/
theorem exists_isKink_slotCode {ρ' : P'.Crossing → ZMod 4}
    (hρ' : ∀ c, P'.isOver (c, 1 + ρ' c) = true) {positive : Bool} (h : P.AddsCurl positive P') :
    ∃ ρ : P.Crossing → ZMod 4, (∀ c, P.isOver (c, 1 + ρ c) = true) ∧
      ∃ c s e, (P'.slotCode ρ').IsKink c s ∧ decide (Even (s : ℕ)) = positive ∧
        (P'.slotCode ρ').IsErasure {c} (P.slotCode ρ) e := by
  obtain ⟨d, hd, hover, f, r, hf⟩ := h
  obtain ⟨⟨c, s⟩, rfl⟩ := (P'.slotAt ρ').surjective d
  refine ⟨_, isOver_slot_pullback hf.2.2.2.2 hρ', c, s, f, (isKink_slotCode_iff ρ' c s).2 hd,
    ?_, ?_⟩
  · rw [isOver_slotAt_eq_not_even hρ'] at hover
    exact Bool.not_inj hover
  · exact Erasure.isErasure_slotCode (List.nodup_singleton _) hf ρ'

/-- **The second move**: an official code with a bigon added differs from the first by a second move
of the other codes. -/
theorem exists_isReidemeisterTwo_slotCode {ρ' : P'.Crossing → ZMod 4}
    (hρ' : ∀ c, P'.isOver (c, 1 + ρ' c) = true) (h : P.AddsBigon P') :
    ∃ ρ : P.Crossing → ZMod 4, (∀ c, P.isOver (c, 1 + ρ c) = true) ∧
      (P'.slotCode ρ').IsReidemeisterTwo (P.slotCode ρ) := by
  obtain ⟨a, b, hab, h₁, h₂, hover, f, r, hf⟩ := h
  obtain ⟨⟨c, s⟩, rfl⟩ := (P'.slotAt ρ').surjective a
  obtain ⟨⟨d, t⟩, rfl⟩ := (P'.slotAt ρ').surjective b
  refine ⟨_, isOver_slot_pullback hf.2.2.2.2 hρ', c, d, s + 1, t, f,
    (isBigon_slotCode_iff hρ' c d s t).2 ⟨hab, h₁, h₂, hover⟩, ?_⟩
  have h := Erasure.isErasure_slotCode (by simpa using hab) hf ρ'
  have hS : ([(P'.slotAt ρ' (c, s)).1, (P'.slotAt ρ' (d, t)).1] : List P'.Crossing).toFinset =
      {c, d} := by simp
  rwa [hS] at h

/-- A triangle whose strands lie in three layers can be named so that its first corner lies below
and its second corner above. -/
theorem exists_corners (h : P.FlipsTriangle P') : ∃ a b c : P.Dart, a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧
    a.1 ≠ c.1 ∧ P.edge (P.rot a) = b ∧ P.edge (P.rot b) = c ∧ P.edge (P.rot c) = a ∧
      P.isOver a = false ∧ P.isOver b = true ∧ P.FlipsAt a b c P' := by
  have hrot : ∀ a b c : P.Dart, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 → P.FlipsAt a b c P' →
      P.FlipsAt b c a P' := fun a b c h₁ h₂ h₃ hf => by
    simpa only [FlipsAt, flipEdge, GlFoam.DrawnDiagram.trianglePerm_rotate P h₁ h₂ h₃] using hf
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hover, hf⟩ := h
  by_cases ha : P.isOver a = false ∧ P.isOver b = true
  · exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha.1, ha.2, hf⟩
  by_cases hb : P.isOver b = false ∧ P.isOver c = true
  · exact ⟨b, c, a, hbc, hac.symm, hab.symm, h₂, h₃, h₁, hb.1, hb.2, hrot _ _ _ hab hbc hac hf⟩
  · refine ⟨c, a, b, hac.symm, hab, hbc.symm, h₃, h₁, h₂, ?_, ?_,
      hrot _ _ _ hbc hac.symm hab.symm (hrot _ _ _ hab hbc hac hf)⟩ <;>
    · revert ha hb hover
      cases P.isOver a <;> cases P.isOver b <;> cases P.isOver c <;> decide

/-- **The third move**: an official code with a triangle flipped differs from the first by a third
move of the other codes. -/
theorem exists_isReidemeisterThree_slotCode {ρ : P.Crossing → ZMod 4}
    (hρ : ∀ c, P.isOver (c, 1 + ρ c) = true) (h : P.FlipsTriangle P') :
    ∃ ρ' : P'.Crossing → ZMod 4, (∀ c, P'.isOver (c, 1 + ρ' c) = true) ∧
      (P.slotCode ρ).IsReidemeisterThree (P'.slotCode ρ') := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hb, hl, e, r, he, ho⟩ := exists_corners h
  obtain ⟨⟨a, s⟩, rfl⟩ := (P.slotAt ρ).surjective a
  obtain ⟨⟨b, t⟩, rfl⟩ := (P.slotAt ρ).surjective b
  obtain ⟨⟨c, u⟩, rfl⟩ := (P.slotAt ρ).surjective c
  set ρ' : P'.Crossing → ZMod 4 := fun c => ρ (e.symm c) + r (e.symm c) with hρ'
  have hm : ∀ x : Fin P.numCrossings × Fin 4, P'.slotAt ρ' (Prod.map e id x) =
      (e (P.slotAt ρ x).1, (P.slotAt ρ x).2 + r (P.slotAt ρ x).1) :=
    fun x => Prod.ext rfl (by simp [slotAt, hρ']; ring)
  refine ⟨ρ', fun c => ?_, hl.symm, a, b, c, s + 1, t, u, e,
    (isTriangle_slotCode_iff hρ a b c s t u).2 ⟨hab, hbc, hac, h₁, h₂, h₃, ha, hb⟩, fun x => ?_⟩
  · have := ho (e.symm c) (1 + ρ (e.symm c))
    rw [hρ, e.apply_symm_apply, add_assoc] at this
    exact this
  · apply (P'.slotAt ρ').injective
    refine (hm _).trans (Eq.trans ?_ (P'.slotAt_edge ρ' _).symm)
    refine Eq.trans ?_ (congrArg P'.edge (hm _)).symm
    refine Eq.trans ?_ (he _ _).symm
    have hτ : ∀ x, P.slotAt ρ ((P.slotCode ρ).triangleSlide a b c (s + 1) t u x) =
        P.trianglePerm (P.slotAt ρ (a, s)) (P.slotAt ρ (b, t)) (P.slotAt ρ (c, u))
          (P.slotAt ρ x) := slotAt_triangleSlide ρ hab hbc hac s t u
    refine congrArg (fun d : P.Dart => ((e d.1, d.2 + r d.1) : P'.Dart)) ?_
    refine (hτ _).trans ?_
    rw [Prod.mk.eta, hτ, flipEdge, Equiv.symm_apply_apply]
    exact congrArg _ (P.slotAt_edge ρ x)

/-! ### From the other codes to official codes -/

variable {ρ : P.Crossing → ZMod 4} {ρ' : P'.Crossing → ZMod 4}
  (hρ : ∀ c, P.isOver (c, 1 + ρ c) = true) (hρ' : ∀ c, P'.isOver (c, 1 + ρ' c) = true)

include hρ hρ'

/-- **Curls**: erasing a kink of the other code takes a curl out of the official one, which is
positive exactly when the kink is even. -/
theorem addsCurl_of_isKink {c : P'.Crossing} {s : Fin 4} {e : P.Crossing → P'.Crossing}
    (hc : (P'.slotCode ρ').IsKink c s) (he : (P'.slotCode ρ').IsErasure {c} (P.slotCode ρ) e) :
    P.AddsCurl (decide (Even (s : ℕ))) P' :=
  ⟨P'.slotAt ρ' (c, s), (isKink_slotCode_iff ρ' c s).1 hc, isOver_slotAt_eq_not_even hρ' c s, e, _,
    Erasure.erasesVia_of_isErasure (List.nodup_singleton _) hρ hρ' he⟩

/-- **The second move**: a second move of the other codes takes a bigon out of the official one. -/
theorem addsBigon_of_isReidemeisterTwo
    (h : (P'.slotCode ρ').IsReidemeisterTwo (P.slotCode ρ)) : P.AddsBigon P' := by
  obtain ⟨c, d, s, t, e, hb, he⟩ := h
  obtain ⟨s, rfl⟩ : ∃ s', s' + 1 = s := ⟨s - 1, sub_add_cancel s 1⟩
  obtain ⟨hcd, h₁, h₂, hover⟩ := (isBigon_slotCode_iff hρ' c d s t).1 hb
  have hS : ([c, d] : List P'.Crossing).toFinset = {c, d} := by simp
  exact ⟨P'.slotAt ρ' (c, s), P'.slotAt ρ' (d, t), hcd, h₁, h₂, hover, e, _,
    Erasure.erasesVia_of_isErasure (cs := [c, d]) (by simpa using hcd) hρ hρ' (hS ▸ he)⟩

/-- **The third move**: a third move of the other codes flips a triangle of the official one. -/
theorem flipsTriangle_of_isReidemeisterThree
    (h : (P.slotCode ρ).IsReidemeisterThree (P'.slotCode ρ')) : P.FlipsTriangle P' := by
  obtain ⟨hl, a, b, c, s, t, u, e, ht, he⟩ := h
  obtain ⟨s, rfl⟩ : ∃ s', s' + 1 = s := ⟨s - 1, sub_add_cancel s 1⟩
  obtain ⟨hab, hbc, hac, h₁, h₂, h₃, ha, hb⟩ := (isTriangle_slotCode_iff hρ a b c s t u).1 ht
  have hm : ∀ x : Fin P.numCrossings × Fin 4, P'.slotAt ρ' (Prod.map e id x) =
      (e (P.slotAt ρ x).1,
        (P.slotAt ρ x).2 + (ρ' (e (P.slotAt ρ x).1) - ρ (P.slotAt ρ x).1)) :=
    fun x => Prod.ext rfl (by simp [slotAt]; ring)
  refine ⟨P.slotAt ρ (a, s), P.slotAt ρ (b, t), P.slotAt ρ (c, u), hab, hbc, hac, h₁, h₂, h₃,
    fun h => by rw [ha, hb] at h; exact Bool.false_ne_true h.1, hl.symm, e,
    fun x => ρ' (e x) - ρ x, fun x i => ?_, fun x i => ?_⟩
  · have hτ : ∀ x, P.slotAt ρ ((P.slotCode ρ).triangleSlide a b c (s + 1) t u x) =
        P.trianglePerm (P.slotAt ρ (a, s)) (P.slotAt ρ (b, t)) (P.slotAt ρ (c, u))
          (P.slotAt ρ x) := slotAt_triangleSlide ρ hab hbc hac s t u
    obtain ⟨z, hz⟩ := (P.slotAt ρ).surjective (x, i)
    obtain ⟨w, rfl⟩ := ((P.slotCode ρ).triangleSlide a b c (s + 1) t u).surjective z
    have hz' := hm ((P.slotCode ρ).triangleSlide a b c (s + 1) t u w)
    rw [hz] at hz'
    refine (congrArg P'.edge hz').symm.trans ((P'.slotAt_edge ρ' _).symm.trans ?_)
    refine (congrArg (P'.slotAt ρ') (he w)).symm.trans ((hm _).trans ?_)
    refine congrArg (fun d : P.Dart => ((e d.1, d.2 + (ρ' (e d.1) - ρ d.1)) : P'.Dart)) ?_
    rw [← hz, hτ, hτ, flipEdge, Equiv.symm_apply_apply]
    exact congrArg _ (P.slotAt_edge ρ w)
  · obtain ⟨z, hz⟩ := (P.slotAt ρ).surjective (x, i)
    have hz' := hm z
    rw [hz] at hz'
    exact (congrArg P'.isOver hz').symm.trans ((Erasure.isOver_slotAt hρ' _).trans
      ((Erasure.isOver_slotAt hρ z).symm.trans (congrArg P.isOver hz)))

end Slots

/-! ### Reading official codes with the over strands on the odd slots -/

section ToUnoriented

variable {P P' : PD}

/-- A curl added to an official code is a kink of the other code, and erasing it gives the other
code of the first diagram, up to isomorphism. -/
theorem exists_isKink_toUnoriented {positive : Bool} (h : P.AddsCurl positive P') :
    ∃ E, P.toUnoriented.IsIso E ∧ ∃ c s e, P'.toUnoriented.IsKink c s ∧
      decide (Even (s : ℕ)) = positive ∧ P'.toUnoriented.IsErasure {c} E e := by
  rw [← slotCode_slotShift P']
  obtain ⟨ρ, hρ, h⟩ := exists_isKink_slotCode isOver_one_add_slotShift h
  exact ⟨_, isIso_slotCode P hρ, h⟩

/-- A bigon added to an official code is a second move of the other codes, up to isomorphism. -/
theorem exists_isReidemeisterTwo_toUnoriented (h : P.AddsBigon P') :
    ∃ E, P.toUnoriented.IsIso E ∧ P'.toUnoriented.IsReidemeisterTwo E := by
  rw [← slotCode_slotShift P']
  obtain ⟨ρ, hρ, h⟩ := exists_isReidemeisterTwo_slotCode isOver_one_add_slotShift h
  exact ⟨_, isIso_slotCode P hρ, h⟩

/-- A triangle flipped in an official code is a third move of the other codes, up to isomorphism. -/
theorem exists_isReidemeisterThree_toUnoriented (h : P.FlipsTriangle P') :
    ∃ E, P'.toUnoriented.IsIso E ∧ P.toUnoriented.IsReidemeisterThree E := by
  rw [← slotCode_slotShift P]
  obtain ⟨ρ, hρ, h⟩ := exists_isReidemeisterThree_slotCode isOver_one_add_slotShift h
  exact ⟨_, isIso_slotCode P' hρ, h⟩

end ToUnoriented

/-! ### Reading planar codes as official ones -/

section OfUnoriented

variable {D D' : Canon.UnorientedDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- Erasing a kink of a planar code takes a curl out of the official code. -/
theorem addsCurl_ofUnoriented {c : Fin D'.numCrossings} {s : Fin 4}
    {e : Fin D.numCrossings → Fin D'.numCrossings} (hc : D'.IsKink c s)
    (he : D'.IsErasure {c} D e) :
    (ofUnoriented D hD).AddsCurl (decide (Even (s : ℕ))) (ofUnoriented D' hD') := by
  have key : ∀ s : Fin 4, (decide (s = 1 ∨ s = 3) == true) = !decide (Even (s : ℕ)) := by decide
  exact ⟨(c, s), hc, key s, e, _, (Erasure.erasesVia_ofUnoriented_iff (cs := [c])
    (List.nodup_singleton _)).2 he⟩

/-- A second move of planar codes takes a bigon out of the official code. -/
theorem addsBigon_ofUnoriented (h : D'.IsReidemeisterTwo D) :
    (ofUnoriented D hD).AddsBigon (ofUnoriented D' hD') :=
  addsBigon_of_isReidemeisterTwo (ρ := fun _ => 0) (ρ' := fun _ => 0) Erasure.isOver_ofUnoriented
    Erasure.isOver_ofUnoriented (by rwa [slotCode_zero_ofUnoriented, slotCode_zero_ofUnoriented])

/-- A third move of planar codes flips a triangle of the official code. -/
theorem flipsTriangle_ofUnoriented (h : D.IsReidemeisterThree D') :
    (ofUnoriented D hD).FlipsTriangle (ofUnoriented D' hD') :=
  flipsTriangle_of_isReidemeisterThree (ρ := fun _ => 0) (ρ' := fun _ => 0)
    Erasure.isOver_ofUnoriented Erasure.isOver_ofUnoriented
    (by rwa [slotCode_zero_ofUnoriented, slotCode_zero_ofUnoriented])

end OfUnoriented

end Published3.Links.UnorientedMoves
