import Canon.Lemmas.CombinatorialMap.Cycles
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Even edge sets of a connected planar map are face boundaries

In the link of a vertex of a foam the cyclic orders at the bindings make a connected map of genus
zero. On such a map every set of edges that meets each node an even number of times is the set of
edges separating two classes of faces.

* `LinkPoly.FoamEvaluation.exists_side_function`: the function that tells the two classes apart.
-/

namespace LinkPoly.FoamEvaluation

open Equiv Equiv.Perm CombinatorialMapB

/-- On a connected map of genus zero, given by the flip of the darts, the turn around the nodes and
the node of each dart, a function `S` modulo two on the edges with even sum at every node is the
difference of a function on the faces: some `f` changes by `S` across a flip and by `S` along a
turn. -/
theorem exists_side_function {D W : Type*} [Fintype D] [Fintype W] [DecidableEq W]
    (flip turn : Perm D) (node : D → W) (hflip : ∀ d, flip (flip d) = d)
    (hflip' : ∀ d, flip d ≠ d) (hsurj : Function.Surjective node)
    (hnode : ∀ d d', node d = node d' ↔ turn.SameCycle d d')
    (hconn : ∀ d d', (SameCycle.setoid flip ⊔ SameCycle.setoid turn) d d')
    (heuler : Nat.card (Quot fun d d' => d' = turn (flip d)) + Fintype.card W =
      Fintype.card D / 2 + 2)
    (S : D → ZMod 2) (hS : ∀ d, S (flip d) = S d)
    (heven : ∀ w, ∑ d ∈ Finset.univ.filter (fun d => node d = w), S d = 0) :
    ∃ f : D → ZMod 2, (∀ d, f (flip d) = f d + S d) ∧ ∀ d, f (turn d) = f d + S d := by
  classical
  have : Nonempty D := by
    by_contra hD
    rw [not_nonempty_iff] at hD
    have : IsEmpty W := ⟨fun w => hD.false (hsurj w).choose⟩
    have : IsEmpty (Quot fun d d' : D => d' = turn (flip d)) := Quot.instIsEmpty
    simp at heuler
  have hturn : ∀ d, node (turn d) = node d := fun d =>
    (hnode _ _).2 (SameCycle.symm ⟨1, by rw [zpow_one]⟩)
  have hV : numOrbits ({turn} : Set (Perm D)) = Fintype.card W := by
    rw [numOrbits_singleton_eq_card_of_classifier turn node hturn hsurj
      (fun d d' h => (hnode d d').1 h), Nat.card_eq_fintype_card]
  have hF : numOrbits ({turn * flip} : Set (Perm D)) =
      Nat.card (Quot fun d d' => d' = turn (flip d)) := by
    refine numOrbits_singleton_eq_card_of_classifier (turn * flip) (Quot.mk _)
      (fun d => (Quot.sound (by rw [Perm.mul_apply])).symm) Quot.exists_rep fun d d' h => ?_
    have hg := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel a b hab => exact ⟨1, by rw [zpow_one, hab, Perm.mul_apply]⟩
    | refl a => exact SameCycle.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hC : numOrbits ({turn, flip} : Set (Perm D)) = 1 := by
    rw [numOrbits_pair, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Quotient.inductionOn₂ a b fun d d' => Quotient.sound ?_⟩,
      ⟨Quotient.mk _ (Classical.arbitrary D)⟩⟩
    rw [sup_comm]
    exact hconn d d'
  have hE := card_eq_two_mul_numOrbits hflip hflip'
  obtain ⟨g, hg1, hg2⟩ := exists_face_potential turn flip hflip hflip' (by omega) S
    (fun d => by rw [hS, ZMod.neg_eq_self_mod_two]) (fun u hu => by
      have hconst : ∀ d d', node d = node d' → u d = u d' := by
        intro d d' h
        obtain ⟨i, rfl⟩ := (hnode d d').1 h
        exact (apply_closure_eq (S := {turn}) (by rintro p rfl x; exact hu x)
          (zpow_mem (Subgroup.subset_closure (Set.mem_singleton turn)) i) d).symm
      rw [← Finset.sum_fiberwise Finset.univ node]
      refine Finset.sum_eq_zero fun w _ => ?_
      obtain ⟨d₀, rfl⟩ := hsurj w
      rw [Finset.sum_congr rfl fun d hd => by
        rw [hconst d d₀ (Finset.mem_filter.1 hd).2], ← Finset.mul_sum, heven, mul_zero])
  have hflipg : ∀ d, g (flip d) = g d + S d := fun d => by
    rw [hg2 d, CharTwo.sub_eq_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine ⟨g, hflipg, fun d => ?_⟩
  rw [← hflipg, ← hg1 (flip d), hflip]

end LinkPoly.FoamEvaluation
