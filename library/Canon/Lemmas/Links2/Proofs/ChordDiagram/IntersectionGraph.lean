import Canon.Other.Proofs.Lemmas.FiniteType.ConwayWeight.Interlacement
import Canon.Published2.ChordDiagram.IntersectionGraph
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Bool

/-!
# Interlaced chords and the intersection graph

The proofs describe chords by the places of their ends on a line, an injective map `pos : α × Bool →
β`. Numbering the ends in their order gives the official chord diagram
`Published2.Links.IntersectionGraph.pairing`. Two chords interlace in the sense of the proofs
exactly when they intersect in this diagram, and the weight of a set of chords is the determinant of
the adjacency matrix of the intersection graph of these chords.

## Main results

* `Published2.Links.IntersectionGraph.chordEquiv`: the chords of the official diagram.
* `Published2.Links.IntersectionGraph.interlaced_iff`: chords interlace when they intersect.
* `Published2.Links.IntersectionGraph.interlacementWeight_eq`: the weight is the determinant.
-/

noncomputable section

namespace Published2.Links.IntersectionGraph

open Published2.IntersectionGraph CircularChordDiagram
open Canon.FiniteType (Interlaced interlacementWeight IsBalanced)

variable {α β : Type*} [Fintype α] [LinearOrder β] {pos : α × Bool → β}
  (hpos : Function.Injective pos)

include hpos in
private theorem card_range : Fintype.card (Set.range pos) = 2 * Fintype.card α := by
  rw [Set.card_range_of_injective hpos, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- The ends of the chords, numbered in their order on the line. -/
def number : α × Bool ≃ Fin (2 * Fintype.card α) :=
  (Equiv.ofInjective pos hpos).trans
    (Fintype.orderIsoFinOfCardEq (Set.range pos) (card_range hpos)).symm

theorem number_lt_iff (x y : α × Bool) : number hpos x < number hpos y ↔ pos x < pos y :=
  OrderIso.lt_iff_lt (Fintype.orderIsoFinOfCardEq (Set.range pos) (card_range hpos)).symm

/-- The official chord diagram of chords with given places of their ends on a line. -/
def pairing : Pairing (Fintype.card α) :=
  ⟨(number hpos).permCongr ((Equiv.refl α).prodCongr Equiv.boolNot), by
    ext x
    obtain ⟨⟨a, i⟩, rfl⟩ := (number hpos).surjective x
    simp [Equiv.permCongr_apply], fun x h => by
    have h1 := (Equiv.eq_symm_apply (number hpos)).2 h
    simpa using congrArg Prod.snd h1⟩

theorem toPerm_pairing (a : α) (i : Bool) :
    (pairing hpos).toPerm (number hpos (a, i)) = number hpos (a, !i) := by
  simp [pairing, Pairing.toPerm, Equiv.permCongr_apply]

/-- The chord with the given name in the official diagram. -/
def chord (a : α) : Chord (pairing hpos) :=
  ⟨s(number hpos (a, false), number hpos (a, true)), number hpos (a, false), by
    rw [toPerm_pairing]
    rfl⟩

theorem chord_bijective : Function.Bijective (chord hpos) := by
  constructor
  · intro a b h
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact congrArg Prod.fst ((number hpos).injective h)
  · rintro ⟨_, x, rfl⟩
    obtain ⟨⟨a, i⟩, rfl⟩ := (number hpos).surjective x
    refine ⟨a, Subtype.ext ?_⟩
    simp only [toPerm_pairing]
    cases i
    · rfl
    · exact Sym2.eq_swap

/-- The chords of the official diagram are the given ones. -/
def chordEquiv : α ≃ Chord (pairing hpos) :=
  Equiv.ofBijective _ (chord_bijective hpos)

/-- **Interlaced chords.** Two chords interlace in the sense of the proofs exactly when they
intersect in the official chord diagram. -/
theorem interlaced_iff (a b : α) :
    Interlaced pos a b ↔ (chordEquiv hpos a).Intersect (chordEquiv hpos b) := by
  by_cases hab : a = b
  · subst hab
    exact iff_of_false (Canon.FiniteType.not_interlaced_self pos a) (Chord.not_intersect_self _)
  have hne : ∀ i j, (number hpos (a, i)).val ≠ number hpos (b, j) := fun i j h =>
    hab (congrArg Prod.fst ((number hpos).injective (Fin.ext h)))
  have h00 := hne false false
  have h01 := hne false true
  have h10 := hne true false
  have h11 := hne true true
  rw [Chord.intersect_iff_crosses]
  simp only [Interlaced, ← number_lt_iff hpos, Fin.lt_def]
  constructor
  · intro h
    by_cases hb : sbtw (number hpos (a, false)) (number hpos (b, false)) (number hpos (a, true))
    · refine ⟨_, _, _, _, rfl, rfl, hb, ?_⟩
      rw [Fin.sbtw_iff] at hb ⊢
      simp only [Fin.lt_def] at hb ⊢
      omega
    · refine ⟨_, _, _, _, rfl, Sym2.eq_swap, ?_, ?_⟩ <;>
        rw [Fin.sbtw_iff] at hb ⊢ <;> simp only [Fin.lt_def] at hb ⊢ <;> omega
  · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h1, h2⟩
    rw [Fin.sbtw_iff] at h1 h2
    simp only [Fin.lt_def] at h1 h2
    rcases Sym2.eq_iff.1 ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

open scoped Classical in
/-- The adjacency matrix of the intersection graph kills exactly the balanced markings of the
chords. -/
theorem mulVec_eq_zero_iff (v : Chord (pairing hpos) → ZMod 2) :
    ((intersectionGraph (pairing hpos)).adjMatrix (ZMod 2)).mulVec v = 0 ↔
      IsBalanced pos Finset.univ (v ∘ chordEquiv hpos) := by
  have h : ∀ a,
      ((intersectionGraph (pairing hpos)).adjMatrix (ZMod 2)).mulVec v (chordEquiv hpos a) =
      ∑ b with Interlaced pos a b, (v ∘ chordEquiv hpos) b := fun a => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_filter, ← (chordEquiv hpos).sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
    exact if_congr (interlaced_iff hpos a b).symm rfl rfl
  refine ⟨fun hv => ⟨fun a ha => absurd (Finset.mem_univ a) ha, fun a _ => (h a).symm.trans ?_⟩,
    fun hv => funext fun c => ?_⟩
  · rw [hv, Pi.zero_apply]
  · obtain ⟨a, rfl⟩ := (chordEquiv hpos).surjective c
    exact (h a).trans (hv.2 a (Finset.mem_univ a))

/-- The weight of all chords is the determinant, modulo `2`, of the official chord diagram. -/
theorem interlacementWeight_univ : interlacementWeight pos Finset.univ =
    (determinant (Quot.mk _ (pairing hpos))).val := by
  classical
  set d := determinant (Quot.mk _ (pairing hpos)) with hd
  have hdet : d = ((intersectionGraph (pairing hpos)).adjMatrix (ZMod 2)).det := by
    rw [hd]
    congr!
  have h01 : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
  rcases h01 d with h | h
  · obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (hdet.symm.trans h)
    rw [h, ZMod.val_zero, Nat.cast_zero]
    refine Canon.FiniteType.interlacementWeight_eq_zero ((mulVec_eq_zero_iff hpos v).1 (by
      convert h0)) fun h => hv ?_
    exact funext fun c => by simpa using congrFun h ((chordEquiv hpos).symm c)
  · rw [h, show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one]
    refine if_pos fun p hp => ?_
    by_contra hne
    refine one_ne_zero (h.symm.trans (hdet.trans (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨p ∘ (chordEquiv hpos).symm, fun h => hne ?_, ?_⟩)))
    · exact funext fun a => by simpa using congrFun h (chordEquiv hpos a)
    · convert (mulVec_eq_zero_iff hpos (p ∘ (chordEquiv hpos).symm)).2 (by
        convert hp using 1
        exact funext fun a => congrArg p ((chordEquiv hpos).symm_apply_apply a))

/-- The places of the ends of the chords in a set. -/
theorem injective_restrict {α β : Type*} {pos : α × Bool → β} (hpos : Function.Injective pos)
    (J : Finset α) : Function.Injective fun x : J × Bool => pos (x.1, x.2) :=
  hpos.comp (Subtype.val_injective.prodMap Function.injective_id)

/-- **The weight of a set of chords** in the sense of the proofs is the determinant, modulo `2`, of
the adjacency matrix of the intersection graph of the official chord diagram of these chords. -/
theorem interlacementWeight_eq (J : Finset α) : interlacementWeight pos J =
    (determinant (Quot.mk _ (pairing (injective_restrict hpos J)))).val := by
  rw [← interlacementWeight_univ, ← Canon.FiniteType.interlacementWeight_map
    (Function.Embedding.subtype (· ∈ J)) fun _ _ => Iff.rfl]
  congr 1
  ext a
  simp

end Published2.Links.IntersectionGraph
