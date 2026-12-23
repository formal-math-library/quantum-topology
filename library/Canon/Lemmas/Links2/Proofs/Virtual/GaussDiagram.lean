import Canon.Lemmas.Links2.Proofs.Virtual.VirtualLink

/-!
# Gauss diagrams on numbered circles

The official Gauss diagrams `GaussDiagramB n` store, for each of `n` numbered circles, the cyclic
word of the arrow ends on it.  A `Canon.GaussDiagram` does not number its circles: it stores the
step from each arrow end to the next one and the number of circles without ends.

## Main results

* `Published2.Links.Virtual.numberedGaussDiagramEquiv`: up to the numbering of the circles, the
  diagrams in `GaussDiagramB n` are those in `Canon.GaussDiagram` that have `n` circles.
* `Published2.Links.Virtual.isIso_toSuccessor_iff`: so are their isomorphisms.
* `Published2.Links.Virtual.isErasure_iff_isDeletion`: to rub out arrows is to delete them.
* `Published2.Links.Virtual.isVirtuallyEquivalent_toSuccessor_iff` and
  `Published2.Links.Virtual.isVirtuallyEquivalent_iff`: virtual equivalence is the same relation.
-/

open Function SharedLemmasB GaussDiagramB

namespace Published2.Links.Virtual

variable {n : ℕ}

/-! ### The diagrams -/

/-- The Gauss diagram `G` with its circles numbered in another way: the circle `i` of the new
diagram is the circle `ρ i` of `G`. -/
def renumberCircles (ρ : Equiv.Perm (Fin n)) (G : GaussDiagramB n) : GaussDiagramB n where
  arrows := G.arrows
  circle i := G.circle (ρ i)
  nodup i := G.nodup (ρ i)
  mem_iff e := by
    obtain ⟨i, hi⟩ := G.mem_iff e
    exact ⟨ρ.symm i, fun j => (hi (ρ j)).trans ρ.eq_symm_apply.symm⟩
  sign := G.sign

/-- The step from an arrow end to the next one does not depend on the numbers of the circles. -/
theorem next_renumberCircles (ρ : Equiv.Perm (Fin n)) (G : GaussDiagramB n) :
    (renumberCircles ρ G).next = G.next := by
  refine Equiv.ext fun x => ?_
  obtain ⟨i, hi⟩ := G.mem_iff x
  obtain ⟨l, hl, hnd⟩ := G.exists_circle_eq_cons_nodup ((hi i).2 rfl)
  have hl' : (renumberCircles ρ G).circle (ρ.symm i) = ((x :: l : List _) : Cycle _) := by
    simpa [renumberCircles] using hl
  exact ((renumberCircles ρ G).next_apply_eq_formPerm hl' hnd List.mem_cons_self).trans
    (G.next_apply_eq_formPerm hl hnd List.mem_cons_self).symm

/-- A diagram with its circles numbered in another way has the same successor form. -/
theorem toSuccessor_renumberCircles (ρ : Equiv.Perm (Fin n)) (G : GaussDiagramB n) :
    (renumberCircles ρ G).toSuccessor = G.toSuccessor := by
  have h : (Finset.univ.filter fun i => (G.circle (ρ i)).length = 0).card =
      (Finset.univ.filter fun i => (G.circle i).length = 0).card :=
    Finset.card_equiv ρ fun i => by simp
  simp only [toSuccessor, next_renumberCircles]
  exact congrArg (fun k => Canon.GaussDiagram.mk G.arrows k _ _) h

/-- A cyclic word does not change when no letter does. -/
theorem cycle_map_id {α : Type*} (w : Cycle α) : w.map id = w := by
  induction w using Quotient.inductionOn' with | _ l => exact congrArg _ l.map_id

/-- Two diagrams with the same successor form differ only in the numbers of their circles. -/
theorem exists_renumberCircles_eq {G G' : GaussDiagramB n} (h : G.toSuccessor = G'.toSuccessor) :
    ∃ ρ, renumberCircles ρ G' = G := by
  classical
  obtain ⟨m, c, hnd, hmem, s⟩ := G
  obtain ⟨m', c', hnd', hmem', s'⟩ := G'
  obtain rfl : m = m' := congrArg Canon.GaussDiagram.numArrows h
  set G : GaussDiagramB n := ⟨m, c, hnd, hmem, s⟩
  set G' : GaussDiagramB n := ⟨m, c', hnd', hmem', s'⟩
  simp only [toSuccessor, Canon.GaussDiagram.mk.injEq, heq_eq_eq] at h
  obtain ⟨-, hempty, hnext, hsign⟩ := h
  have hnext' : G.next = G'.next := (endFlip m).permCongr.injective hnext
  have hs : s = s' := funext fun a => by
    have := congrFun hsign a
    rcases Int.units_eq_one_or (s a) with ha | ha <;>
      rcases Int.units_eq_one_or (s' a) with hb | hb <;> simp [G, G', ha, hb] at this ⊢
  have key : ∀ w : Cycle (Fin m × Bool), Nonempty ({i // c i = w} ≃ {i // c' i = w}) := by
    intro w
    by_cases hw : w.length = 0
    · obtain rfl := eq_nil_of_length_eq_zero hw
      have hnil : ∀ v : Cycle (Fin m × Bool), v = Cycle.nil ↔ v.length = 0 := fun v =>
        ⟨fun h => by rw [h]; rfl, eq_nil_of_length_eq_zero⟩
      refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simpa only [hnil] using hempty
    · obtain ⟨y, hy⟩ := exists_mem_of_length_ne_zero hw
      obtain ⟨i, hi⟩ := hmem y
      obtain ⟨j, hj⟩ := hmem' y
      have hij : c' j = c i := (circle_eq_map_of_next (G := G) (G' := G') (Equiv.refl _)
        (fun x => by rw [hnext']; rfl) ((hi i).2 rfl) ((hj j).2 rfl)).trans (cycle_map_id (c i))
      have h1 : ∀ k, c k = w ↔ k = i ∧ c i = w := fun k =>
        ⟨fun h => by obtain rfl := (hi k).1 (h ▸ hy); exact ⟨rfl, h⟩, fun h => h.1 ▸ h.2⟩
      have h2 : ∀ k, c' k = w ↔ k = j ∧ c i = w := fun k =>
        ⟨fun h => by obtain rfl := (hj k).1 (h ▸ hy); exact ⟨rfl, hij ▸ h⟩,
          fun h => h.1 ▸ hij.trans h.2⟩
      exact ⟨⟨fun k => ⟨j, (h2 j).2 ⟨rfl, ((h1 _).1 k.2).2⟩⟩,
        fun k => ⟨i, (h1 i).2 ⟨rfl, ((h2 _).1 k.2).2⟩⟩,
        fun k => Subtype.ext ((h1 _).1 k.2).1.symm, fun k => Subtype.ext ((h2 _).1 k.2).1.symm⟩⟩
  refine ⟨Equiv.ofFiberEquiv fun w => (key w).some, ?_⟩
  have hc : ∀ i, c' (Equiv.ofFiberEquiv (fun w => (key w).some) i) = c i :=
    Equiv.ofFiberEquiv_map _
  simp only [renumberCircles, G, G', hc, hs]

/-- Two Gauss diagrams on `n` numbered circles are the same up to the numbers of the circles. -/
def circleNumbering (n : ℕ) : Setoid (GaussDiagramB n) where
  r G G' := ∃ ρ, renumberCircles ρ G' = G
  iseqv :=
    ⟨fun G => exists_renumberCircles_eq rfl,
      fun ⟨_, h⟩ => exists_renumberCircles_eq (by rw [← h, toSuccessor_renumberCircles]),
      fun ⟨_, h⟩ ⟨_, h'⟩ => exists_renumberCircles_eq (by
        rw [← h, toSuccessor_renumberCircles, ← h', toSuccessor_renumberCircles])⟩

/-- **Gauss diagrams agree.**  The official Gauss diagrams on `n` numbered circles, taken up to the
numbering of the circles, are the diagrams of `Canon.GaussDiagram` with `n` circles.  A diagram is
sent to its successor form `GaussDiagramB.toSuccessor`, which has the same arrows with the same
signs, the same step from each arrow end to the next one, and as many circles without ends. -/
noncomputable def numberedGaussDiagramEquiv (n : ℕ) :
    Quotient (circleNumbering n) ≃ {H : Canon.GaussDiagram // H.numCircles = n} :=
  Equiv.ofBijective
    (Quotient.lift (fun G => ⟨G.toSuccessor, G.numCircles_toSuccessor⟩) fun _ G' ⟨ρ, h⟩ =>
      Subtype.ext (h ▸ toSuccessor_renumberCircles ρ G'))
    ⟨by
      rintro ⟨G⟩ ⟨G'⟩ h
      exact Quotient.sound (exists_renumberCircles_eq (congrArg Subtype.val h)), by
      rintro ⟨H, hH⟩
      obtain ⟨G, rfl⟩ := exists_toSuccessor_eq H hH
      exact ⟨Quotient.mk _ G, rfl⟩⟩

@[simp]
theorem numberedGaussDiagramEquiv_mk (G : GaussDiagramB n) :
    (numberedGaussDiagramEquiv n (Quotient.mk _ G) : Canon.GaussDiagram) = G.toSuccessor :=
  rfl

/-- **Isomorphisms of Gauss diagrams agree.**  Two official Gauss diagrams differ by a renumbering
of their circles and arrows exactly when the corresponding diagrams are isomorphic in the sense of
`Canon.GaussDiagram.IsIso`. -/
theorem isIso_toSuccessor_iff {G G' : GaussDiagramB n} :
    G.toSuccessor.IsIso G'.toSuccessor ↔ G.Iso G' :=
  ⟨iso_of_isIso_toSuccessor, isIso_toSuccessor⟩

/-- The successor form is the other form of the official diagram without numbers on its circles. -/
theorem gaussDiagramEquiv_toLinkGauss (G : GaussDiagramB n) :
    gaussDiagramEquiv G.toLinkGauss = G.toSuccessor :=
  rfl

/-! ### Rubbing out arrows -/

/-- If the arrows in `S` are rubbed out in the other form, they are deleted in the diagram. -/
theorem isDeletion_of_isErasure {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : (successorForm A).IsErasure (successorForm B) S) : A.IsDeletion S B := by
  obtain ⟨hc, e, hr, hs, hn⟩ := h
  have hmap : Injective (Prod.map e (id : Bool → Bool)) := e.injective.prodMap injective_id
  have hout : ∀ p, (Prod.map e (id : Bool → Bool) p).1 ∉ S := fun p => (hr _).1 ⟨p.1, rfl⟩
  have hstep : ∀ p, ∃ k > 0, (A.next ^ k) (Prod.map e id p) = Prod.map e id (B.next p) ∧
      ∀ j, 0 < j → j < k → ((A.next ^ j) (Prod.map e id p)).1 ∈ S := by
    intro p
    have hit := fun k => successorForm_iterate A k (Prod.map e id p)
    obtain ⟨k, hk, hk', hj⟩ := hn (endFlip B.m p)
    refine ⟨k, hk, (endFlip A.m).injective ((hit k).symm.trans (hk'.trans ?_)), fun j h0 h1 => ?_⟩
    · exact congrArg (Prod.map e id) (successorForm_next B rfl)
    · exact (congrArg Prod.fst (hit j)) ▸ hj j h0 h1
  refine ⟨e, Set.ext fun a => (hr a).trans (by simp), fun a => ?_, fun p q => ?_, ?_⟩
  · have h := hs a
    rcases Int.units_eq_one_or (B.sign a) with ha | ha <;>
      rcases Int.units_eq_one_or (A.sign (e a)) with hb | hb <;> simp [ha, hb] at h ⊢
  · obtain ⟨k, hk, hk', hj⟩ := hstep p
    refine ⟨fun h => h ▸ ⟨k, hk, hk', hj⟩, ?_⟩
    rintro ⟨i, hi, hi', hj'⟩
    obtain h | rfl | h := lt_trichotomy i k
    · exact absurd (hi' ▸ hj i hi h) (hout q)
    · exact hmap (hk'.symm.trans hi')
    · exact absurd (hk' ▸ hj' k hk h) (hout _)
  · rw [← numCircles_successorForm, ← numCircles_successorForm, hc]

/-- **Erasures agree.**  For every official Gauss diagram `A`, every set `S` of its arrows and every
official Gauss diagram `B`: rubbing out `S` leaves `B`, in the sense of
`Canon.GaussDiagram.IsErasure`, exactly when deleting `S` does. -/
theorem isErasure_iff_isDeletion {A B : LinkGaussDiagram} {S : Finset (Fin A.m)} :
    (gaussDiagramEquiv A).IsErasure (gaussDiagramEquiv B) S ↔ A.IsDeletion S B :=
  ⟨isDeletion_of_isErasure, isErasure_successorForm⟩

/-! ### Virtual equivalence -/

/-- **Virtual equivalence agrees.**  Two official Gauss diagrams on `n` numbered circles are joined
by renumberings and Reidemeister moves exactly when the corresponding diagrams are virtually
equivalent in the sense of `Canon.GaussDiagram.IsVirtuallyEquivalent`. -/
theorem isVirtuallyEquivalent_toSuccessor_iff {G G' : GaussDiagramB n} :
    G.toSuccessor.IsVirtuallyEquivalent G'.toSuccessor ↔ G.VirtualEquiv G' :=
  ⟨virtualEquiv_of_toSuccessor, VirtualEquiv.toSuccessor⟩

/-- Two diagrams are virtually equivalent in the sense of `Canon.GaussDiagram` exactly when both
come from official Gauss diagrams, on one number of circles, that are virtually equivalent. -/
theorem isVirtuallyEquivalent_iff {H H' : Canon.GaussDiagram} :
    H.IsVirtuallyEquivalent H' ↔ ∃ (n : ℕ) (G G' : GaussDiagramB n),
      G.toSuccessor = H ∧ G'.toSuccessor = H' ∧ G.VirtualEquiv G' := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, H.numCircles = n := ⟨_, rfl⟩
    obtain ⟨G', rfl⟩ := exists_toSuccessor_eq H' (h.numCircles_eq.symm.trans hn)
    obtain ⟨G, rfl⟩ := exists_toSuccessor_eq H hn
    exact ⟨n, G, G', rfl, rfl, virtualEquiv_of_toSuccessor h⟩
  · rintro ⟨n, G, G', rfl, rfl, h⟩
    exact h.toSuccessor

end Published2.Links.Virtual
