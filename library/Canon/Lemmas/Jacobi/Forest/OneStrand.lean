import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.Jacobi.Forest.VertexCycle
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Chord diagrams on one strand modulo diagrams with a cycle

On one strand the Jacobi diagrams of two chord diagrams with equally many chords differ by a
combination of diagrams with a cycle.

## Main results

* `FiniteTypeFoundations.chordsToJacobi_sub_mem_cyclePart`.
-/

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleSpace StrandChord StrandChord.Diagram

/-- Two pairings of finite sets with equally many elements are isomorphic. -/
theorem exists_equiv_comm_involutive {L L' : Type*} [Fintype L] [Fintype L'] {τ : L → L}
    (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x) {σ : L' → L'} (hσ : Function.Involutive σ)
    (hσ' : ∀ x, σ x ≠ x) (h : Fintype.card L = Fintype.card L') :
    ∃ e : L ≃ L', ∀ x, e (τ x) = σ (e x) := by
  classical
  let f := Fintype.equivOfCardEq h
  have key : ∀ g : Equiv.Perm L, (∀ x, g (g x) = x) → (∀ x, g x ≠ x) →
      g.cycleType = Multiset.replicate (Fintype.card L / 2) 2 := by
    intro g hg hg'
    have h2 : ∀ c ∈ g.cycleType, c = 2 :=
      Equiv.Perm.pow_prime_eq_one_iff.mp (Equiv.ext fun x => by simp [pow_two, hg])
    have hs : g.support = Finset.univ := by ext x; simp [hg']
    have hc := g.sum_cycleType
    rw [Multiset.eq_replicate_card.mpr h2, hs, Finset.card_univ] at hc
    rw [Multiset.eq_replicate_card.mpr h2]
    simp at hc
    congr 1
    omega
  have hconj := Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((key hτ.toPerm hτ hτ').trans (key (f.symm.permCongr hσ.toPerm) (fun x => by simp [hσ _])
      fun x => by simp [Equiv.symm_apply_eq, hσ']).symm)
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  refine ⟨c.trans f, fun x => ?_⟩
  have := congrArg f (Equiv.congr_fun hc (c x))
  simpa using this

/-- On one strand, chord diagrams with equally many chords agree modulo diagrams with a cycle. -/
theorem chordsToJacobi_sub_mem_cyclePart {k : Type*} [Field k] [CharZero k]
    {D E : StrandChord.Diagram Unit} (h : D.degree = E.degree) :
    chordsToJacobi k (fun _ => false) (ChordAlgebra.of k _ D) -
        chordsToJacobi k (fun _ => false) (ChordAlgebra.of k _ E) ∈
      cyclePart k (skeletonKinds fun _ : Unit => false) := by
  obtain ⟨e, he⟩ := exists_equiv_comm_involutive (partner_involutive D.isValid_chords)
    (partner_ne D.isValid_chords) (partner_involutive E.isValid_chords)
    (partner_ne E.isValid_chords) (by
      rw [Fintype.card_coe, Fintype.card_coe, card_points_eq_two_mul_degree,
        card_points_eq_two_mul_degree, h])
  let T := chordTangle D
  let l : List T.L := ((chordTangle E).legs ()).map e.symm
  have hl : (T.legs ()).Perm l := by
    refine (List.perm_ext_iff_of_nodup (T.legs_nodup ())
      (((chordTangle E).legs_nodup ()).map e.symm.injective)).mpr fun x => ?_
    obtain ⟨_, hx⟩ := T.legs_cover x
    obtain ⟨_, hx'⟩ := (chordTangle E).legs_cover (e x)
    exact ⟨fun _ => List.mem_map.mpr ⟨e x, hx', e.symm_apply_apply x⟩, fun _ => hx⟩
  have key := of_setLegs_sub_mem_of_fuse (k := k) (κ := skeletonKinds fun _ : Unit => false)
    (Or.inl rfl) T (cyclePart k _) (fun a m x y hxy _ =>
      of_mem_cyclePart_of_nonempty (Or.inl rfl) _ ⟨none⟩) hl [] (List.Perm.refl _)
  rw [List.nil_append, List.nil_append, TangleDiagram.setLegs_self] at key
  rw [chordsToJacobi_of, chordsToJacobi_of]
  have hiso : TangleDiagram.Iso (skeletonKinds fun _ : Unit => false) (T.setLegs () l)
      (chordTangle E) := by
    refine TangleDiagram.Iso.of_pair (D := T.setLegs () l) (E := chordTangle E)
      (Equiv.refl (Fin 0)) e ?_ ?_
    · rintro (⟨v, -⟩ | a)
      · exact Fin.elim0 v
      · exact congrArg Sum.inr (he a).symm
    · intro s
      refine SiteKind.SameLegs.of_eq _ ?_
      have hm : ∀ ls : List {z // z ∈ Raw.points E.chords}, ls = (ls.map e.symm).map e :=
        fun ls => by rw [List.map_map, Equiv.self_comp_symm, List.map_id]
      rw [TangleDiagram.setLegs_legs_self T hl.symm]
      exact hm _
  rwa [← TangleSpace.of_iso hiso] at key

end FiniteTypeFoundations
