/-
The weight system of a Lie algebra on chord diagrams on strands, for diagrams given by words.
-/
import Canon.Lemmas.Links2.ChordWord.FourTerm
import Canon.Lemmas.Links2.ChordWord.LieValue
import Canon.Lemmas.StrandChord.TurnLine
import Canon.Published3.StrandChord.LieWeight

/-!
# Words of chord diagrams and the weight system of a Lie algebra

For an orthonormal basis `b` of a Lie algebra the value of a chord diagram at `∑ b s ⊗ b s` is its
value in the library's weight system on strands. There the elements on a strand are multiplied from
the end of the strand to its start, so the diagram is turned upside down.

## Main results

* `Published2.ChordWord.glue_strand`: turning a diagram upside down is reading its words backwards.
* `Published2.ChordWord.lieValue_eq_strandLieWeight`: the two values of a diagram.
-/

open scoped TensorProduct

namespace Published2.ChordWord

open StrandChord Published3

section Count

variable {L C α : Type*} [Fintype L] [Fintype C] [IsEmpty C] [DecidableEq L] [DecidableEq α]
  [Fintype α]

/-- The number of ends on a strand is the length of its word. -/
theorem count_strand (w : ChordWord L C α) (l : L) : w.strand.count l = (w.word (.inl l)).length :=
  eq_of_forall_lt_iff fun i => by
    rw [← Diagram.mem_points_iff, ← w.mem_points_chordSet (x := (l, i))]
    rfl

/-- The words read in the other direction. -/
def flip (w : ChordWord L C α) : ChordWord L C α where
  word c := (w.word c).reverse
  count_eq_two a := by simp only [List.count_reverse, w.count_eq_two a]

/-- Reading the words in the other direction turns the diagram upside down. -/
theorem glue_strand (w : ChordWord L C α) :
    w.strand.glue (fun s => (s, 0)) (fun _ => true) = w.flip.strand := by
  rw [Diagram.glue_self_eq_ofRaw]
  simp only [if_true]
  rw [← Diagram.ofRaw_chords w.flip.strand]
  congr 1
  ext ⟨x, y⟩
  rw [mk_mem_image_map, mk_mem_chords_strand]
  have hl : ∀ {x : L × ℕ} {a}, letter (w.flip.word ∘ .inl) x = some a ↔
      ∃ u, (u.1, w.strand.count u.1 - 1 - u.2) = x ∧ letter (w.word ∘ .inl) u = some a :=
    fun {x a} => by
      simp only [count_strand]
      constructor
      · intro h
        have h1 := lt_length_iff.2 ⟨a, h⟩
        rw [Function.comp_apply, flip, List.length_reverse] at h1
        refine ⟨(x.1, (w.word (.inl x.1)).length - 1 - x.2), Prod.ext rfl (by simp only; omega), ?_⟩
        exact (List.getElem?_reverse h1).symm.trans h
      · rintro ⟨u, rfl, h⟩
        have h1 : u.2 < (w.word (.inl u.1)).length := lt_length_iff.2 ⟨a, h⟩
        refine (List.getElem?_reverse (l := w.word (.inl u.1))
          (i := (w.word (.inl u.1)).length - 1 - u.2) (by omega)).trans (Eq.trans (congrArg _ ?_) h)
        omega
  have hne : ∀ {u v a}, letter (w.word ∘ .inl) u = some a → letter (w.word ∘ .inl) v = some a →
      u ≠ v → ((u.1, w.strand.count u.1 - 1 - u.2) : L × ℕ) ≠ (v.1, w.strand.count v.1 - 1 - v.2) :=
    fun {u v a} hu hv h e => h (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      have h3 : u.2 < (w.word (.inl u.1)).length := lt_length_iff.2 ⟨a, hu⟩
      have h4 : v.2 < (w.word (.inl v.1)).length := lt_length_iff.2 ⟨a, hv⟩
      simp only [count_strand, h1] at h2 h3
      exact Prod.ext h1 (by omega))
  simp only [mk_mem_chords_strand, hl]
  constructor
  · rintro ⟨u, v, ⟨h, a, hu, hv⟩, rfl, rfl⟩
    exact ⟨hne hu hv h, a, ⟨u, rfl, hu⟩, v, rfl, hv⟩
  · rintro ⟨h, a, ⟨u, rfl, hu⟩, v, rfl, hv⟩
    exact ⟨u, v, ⟨fun e => h (e ▸ rfl), a, hu, hv⟩, rfl, rfl⟩

end Count

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {g : Type*} [LieRing g] [LieAlgebra K g] {n m : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ K g)

/-- The value of the diagram with given words in the library's weight system. -/
theorem value_strand (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    strandLieWeight.value b w.strand = ∑ σ : Fin m → κ, PiTensorProduct.tprod K fun l =>
      ((w.word (.inl l)).map fun a => UniversalEnvelopingAlgebra.ι K (b (σ a))).reverse.prod := by
  have hlen : ∀ (l : Fin n) (h : Fin (w.strand.count l)), h.1 < (w.word (.inl l)).length :=
    fun l h => h.2.trans_eq (w.count_strand l)
  have hx : ∀ a, ∃ (l : Fin n) (h : Fin (w.strand.count l)),
      (w.word (.inl l))[h.1]'(hlen l h) = a := fun a => by
    obtain ⟨⟨l, h⟩, hx⟩ := Finset.card_pos.1 ((w.card_places_inl a).symm ▸ Nat.two_pos)
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 (mem_places.1 hx)
    exact ⟨l, ⟨h, (w.count_strand l).symm ▸ h1⟩, h2⟩
  have hchord : ∀ {i j : Fin n} {h : Fin (w.strand.count i)} {k : Fin (w.strand.count j)},
      s((i, h.1), (j, k.1)) ∈ w.strand.chords ↔ ((i, h.1) : Fin n × ℕ) ≠ (j, k.1) ∧
        (w.word (.inl i))[h.1]'(hlen i h) = (w.word (.inl j))[k.1]'(hlen j k) :=
    fun {i j h k} => by
      refine mk_mem_chords_strand.trans (and_congr_right fun _ => ?_)
      simp [letter, List.getElem?_eq_getElem (hlen i h), List.getElem?_eq_getElem (hlen j k),
        eq_comm]
  symm
  refine Finset.sum_bij (fun σ _ l h => σ ((w.word (.inl l))[h.1]'(hlen l h))) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [strandLieWeight.states, Finset.mem_filter_univ]
    exact fun i h j k hc => congrArg σ (hchord.1 hc).2
  · intro σ _ τ _ h
    funext a
    obtain ⟨l, i, rfl⟩ := hx a
    exact congrFun (congrFun h l) i
  · intro s hs
    simp only [strandLieWeight.states, Finset.mem_filter_univ] at hs
    have hs' : ∀ {i j : Fin n} {h : Fin (w.strand.count i)} {k : Fin (w.strand.count j)},
        ((i, h.1) : Fin n × ℕ) = (j, k.1) → s i h = s j k := fun e => by
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      exact congrArg _ (Fin.ext e)
    choose l h hlh using hx
    refine ⟨fun a => s (l a) (h a), Finset.mem_univ _, funext fun i => funext fun j => ?_⟩
    exact (eq_or_ne _ _).elim hs' fun he => hs _ _ _ _ (hchord.2 ⟨he, hlh _⟩)
  · intro σ _
    refine congrArg _ (funext fun l => congrArg List.prod (congrArg List.reverse ?_))
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp [w.count_strand l]
    · simp

variable (B : LinearMap.BilinForm K g) (hB : B.lieInvariant g)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

/-- The value of a diagram for an orthonormal basis is the value of the diagram upside down in the
library's weight system. -/
theorem lieValue_eq_strandLieWeight (w : ChordWord (Fin n) (Fin 0) (Fin m)) :
    w.lieValue (∑ s, b s ⊗ₜ[K] b s) = strandLieWeight B hB b hb (Fin n)
      (ChordAlgebra.glue K (fun s => (s, 0)) (fun _ => true) (.of K (Fin n) w.strand)) := by
  have h2 : w.strand.glueSign (fun _ => true) = 1 := by
    rw [Diagram.glueSign, Finset.filter_true_of_mem fun _ _ => rfl,
      w.strand.card_points_eq_two_mul_degree, pow_mul, neg_one_sq, one_pow]
  rw [ChordAlgebra.glue_of K (fun _ _ h => (Prod.mk.inj h).1), h2, one_smul, glue_strand,
    lieValue_sum_self]
  refine Eq.trans ?_ (ChordAlgebra.lift_of _ _ _ _).symm
  refine Eq.trans ?_ (value_strand b w.flip).symm
  simp [flip]

end Published2.ChordWord
