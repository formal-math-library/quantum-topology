import Canon.Bridge.Proofs.Montesinos.TangleDrawing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso

/-!
# The code that a tangle word draws

A word of slices from no ends to four ends draws a code with four ends when the labellings of the
code are the threadings of the word (`Canon.UnorientedWord.DrawsTangle`). This determines the code
up to the order of its crossings and half turns of them.

## Main results

* `Published2.Links.TangleWord.drawsTangle_iff_isIso`: the codes drawn by a word are those that are
  isomorphic to one of them.
-/

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram

namespace Published2.Links.TangleWord

variable {b : ℕ}

open scoped Classical in
/-- The number of labellings of a code with given labels at all its places. -/
noncomputable def pinCount (D : UnorientedVirtualTangleDiagram b) (f : D.Place → ZMod 2) : ℕ :=
  if ∀ x, f (D.edge x) = f x then 2 ^ D.numFreeCircles else 0

/-- Labellings with given labels at the slots and at the ends. -/
theorem labellingCount_eq_pinCount (D : UnorientedVirtualTangleDiagram b)
    (F : Fin D.numCrossings → Fin 4 → ZMod 2) (e : Fin b → ZMod 2) :
    D.labellingCount 0 (fun c v => v = F c) e = pinCount D (Sum.elim (fun x => F x.1 x.2) e) := by
  classical
  have key : D.labellings 0 (fun c v => v = F c) e =
      {f | f = Sum.elim (fun x => F x.1 x.2) e ∧ ∀ x, f (D.edge x) = f x} := by
    ext f
    simp only [labellings, add_zero, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨funext ?_, h₁⟩
      rintro (⟨c, s⟩ | i)
      exacts [congrFun (h₂ c) s, h₃ i]
    · rintro ⟨rfl, h⟩
      exact ⟨h, fun _ => rfl, fun _ => rfl⟩
  rw [labellingCount, key, pinCount]
  split_ifs with h
  · refine (congrArg (2 ^ D.numFreeCircles * ·) (Set.ncard_eq_one.2
      ⟨Sum.elim (fun x => F x.1 x.2) e, Set.ext fun f => ⟨fun hf => hf.1, ?_⟩⟩)).trans (mul_one _)
    rintro rfl
    exact ⟨rfl, h⟩
  · rw [(Set.ncard_eq_zero (Set.toFinite _)).2, mul_zero]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro f ⟨rfl, hf⟩
    exact h hf

variable {D D' : UnorientedVirtualTangleDiagram b}

/-- Codes with the same labellings under a renaming of places are isomorphic by it. -/
theorem edge_eq_of_pinCount (φ : D.Place ≃ D'.Place)
    (h : ∀ f, pinCount D (f ∘ φ) = pinCount D' f) :
    D.numFreeCircles = D'.numFreeCircles ∧ ∀ x, φ (D.edge x) = D'.edge (φ x) := by
  classical
  have hfree : D.numFreeCircles = D'.numFreeCircles :=
    Nat.pow_right_injective le_rfl (by simpa [pinCount] using h fun _ => 0)
  refine ⟨hfree, fun x => ?_⟩
  let f : D'.Place → ZMod 2 := fun z => if z = φ x ∨ z = φ (D.edge x) then 1 else 0
  have hf : ∀ y, f (φ y) = if y = x ∨ y = D.edge x then 1 else 0 := fun y => by
    simp only [f, φ.apply_eq_iff_eq]
  have hkeep : ∀ y, (f ∘ φ) (D.edge y) = (f ∘ φ) y := fun y => by
    simp only [Function.comp_apply, hf]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro (h₁ | h₁)
      · exact Or.inr (by rw [← h₁, D.edge_edge])
      · exact Or.inl (D.edge.injective h₁)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (D.edge_edge x)
  have hkeep' : ∀ z, f (D'.edge z) = f z := by
    by_contra hn
    have := h f
    simp only [pinCount, hkeep, implies_true, if_true, hn, if_false] at this
    exact pow_ne_zero _ two_ne_zero this
  have := hkeep' (φ x)
  simp only [f, true_or, if_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at this
  rcases this with h₁ | h₁
  · exact absurd h₁ (D'.edge_ne _)
  · exact h₁.symm

/-- An isomorphism of codes carries labellings to labellings. -/
theorem pinCount_comp (φ : D.Place ≃ D'.Place) (hfree : D.numFreeCircles = D'.numFreeCircles)
    (hφ : ∀ x, φ (D.edge x) = D'.edge (φ x)) (f : D'.Place → ZMod 2) :
    pinCount D (f ∘ φ) = pinCount D' f := by
  classical
  rw [pinCount, pinCount, hfree]
  refine if_congr ⟨fun h y => ?_, fun h x => ?_⟩ rfl rfl
  · obtain ⟨x, rfl⟩ := φ.surjective y
    exact (congrArg f (hφ x)).symm.trans (h x)
  · exact (congrArg f (hφ x)).trans (h (φ x))

/-- Two lists that name every crossing once with a slot of the same parity differ by a renaming of
crossings and half turns. -/
theorem exists_match {K : Type*} {n n' : ℕ} {J : List (Fin n × Fin 4)} {J' : List (Fin n' × Fin 4)}
    (hJ : (J.map Prod.fst).Perm (List.finRange n)) (hJ' : (J'.map Prod.fst).Perm (List.finRange n'))
    (hf : J.map (fun x => decide (x.2 = 0 ∨ x.2 = 2)) =
      J'.map fun x => decide (x.2 = 0 ∨ x.2 = 2)) :
    ∃ (e : Fin n ≃ Fin n') (r : Fin n → Bool), ∀ F : Fin n' → Fin 4 → K,
      J'.map (fun x q => F x.1 (q + x.2)) =
        J.map fun x q => F (e x.1) (q + x.2 + if r x.1 then 2 else 0) := by
  obtain ⟨m, j, rfl⟩ : ∃ (m : ℕ) (j : Fin m → Fin n × Fin 4), J = List.ofFn j :=
    ⟨_, J.get, (List.ofFn_get J).symm⟩
  obtain ⟨m', j', rfl⟩ : ∃ (m : ℕ) (j : Fin m → Fin n' × Fin 4), J' = List.ofFn j :=
    ⟨_, J'.get, (List.ofFn_get J').symm⟩
  obtain rfl : m = n := by simpa using hJ.length_eq
  obtain rfl : m' = n' := by simpa using hJ'.length_eq
  obtain rfl : m = m' := by simpa using congrArg List.length hf
  have bij : ∀ {j : Fin m → Fin m × Fin 4}, ((List.ofFn j).map Prod.fst).Perm (List.finRange m) →
      Function.Bijective (Prod.fst ∘ j) := fun {j} h => by
    refine Finite.injective_iff_bijective.1 (List.nodup_ofFn.1 ?_)
    rw [← List.map_ofFn]
    exact h.nodup_iff.2 (List.nodup_finRange _)
  let g := Equiv.ofBijective _ (bij hJ)
  let g' := Equiv.ofBijective _ (bij hJ')
  refine ⟨g.symm.trans g', fun c => decide ((j' (g.symm c)).2 - (j (g.symm c)).2 = 2), fun F => ?_⟩
  rw [List.map_ofFn, List.map_ofFn] at hf ⊢
  refine congrArg List.ofFn (funext fun i => funext fun q => ?_)
  have hi : g.symm (j i).1 = i := g.symm_apply_apply i
  have hp := congrFun (List.ofFn_injective hf) i
  simp only [Function.comp_apply, Equiv.trans_apply, hi] at hp ⊢
  refine congrArg (F (j' i).1) ?_
  revert hp
  generalize (j i).2 = a
  generalize (j' i).2 = a'
  revert a a' q
  decide

/-- **The code that a word draws is unique**: the codes drawn by a word are those that are
isomorphic to one of them. -/
theorem drawsTangle_iff_isIso {T T' : UnorientedVirtualTangleDiagram 4} {A : List UnorientedSlice}
    (h : DrawsTangle T A) : DrawsTangle T' A ↔ T.IsIso T' := by
  obtain ⟨hp, J, hJ, hf, hc⟩ := h
  have elim : ∀ {D : UnorientedVirtualTangleDiagram 4} (f : D.Place → ZMod 2),
      D.labellingCount 0 (fun c v => v = fun s => f (.inl (c, s))) (fun i => f (.inr i)) =
        pinCount D f := fun f => (labellingCount_eq_pinCount _ _ _).trans
    (congrArg _ (funext fun x => by rcases x with x | i <;> rfl))
  constructor
  · rintro ⟨-, J', hJ', hf', hc'⟩
    obtain ⟨e, r, hm⟩ := exists_match (K := ZMod 2) hJ hJ' (hf.symm.trans hf')
    refine isIso_iff.2 ?_
    have := edge_eq_of_pinCount (D := T) (D' := T') (placeEquiv e r) fun f => ?_
    · exact ⟨this.1, e, r, this.2⟩
    rw [← elim, ← elim]
    refine (hc (fun c s => (f ∘ placeEquiv (D' := T') e r) (.inl (c, s))) _).trans
      (Eq.trans ?_ (hc' (fun c s => f (.inl (c, s))) _).symm)
    rw [hm fun c s => f (.inl (c, s))]
    rfl
  · intro hi
    obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 hi
    refine ⟨hp, J.map fun x => (e x.1, x.2 + if r x.1 then 2 else 0), ?_, ?_, fun F E => ?_⟩
    · have he : ((List.finRange T.numCrossings).map e).Perm (List.finRange T'.numCrossings) :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
          (List.nodup_finRange _)).2 fun c => by simpa using ⟨e.symm c, e.apply_symm_apply c⟩
      have h := (hJ.map e).trans he
      rwa [List.map_map] at h ⊢
    · rw [hf, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      exact (by decide : ∀ (a : Fin 4) (u : Bool), decide (a = 0 ∨ a = 2) =
        decide (a + (if u then 2 else 0) = 0 ∨ a + (if u then 2 else 0) = 2)) x.2 (r x.1)
    · rw [labellingCount_eq_pinCount,
        ← pinCount_comp (placeEquiv (D := T) (D' := T') e r) hfree hedge, ← elim]
      refine (hc _ _).trans ?_
      rw [List.map_map]
      refine congrArg (fun C => Multiset.count _ (threads A C []))
        (List.map_congr_left fun x _ => ?_)
      funext q
      simp [placeEquiv, add_assoc]

end Published2.Links.TangleWord
