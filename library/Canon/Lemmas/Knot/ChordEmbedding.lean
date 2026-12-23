/-
Embeddings of chord diagrams and singular knots with numbered double points.
-/
import Canon.Knot.ChordEmbedding
import Canon.Lemmas.Knot.SingularKnotCircle
import Canon.Lemmas.Knot.SingularKnotExamples

/-!
# Embeddings of chord diagrams as singular links

A singular link with one component numbers its double points and names their preimages; forgetting
the numbering and the names leaves the chord diagram of which the curve is an embedding.

## Main results

* `Knot.MarkedSingularLink.isEmbeddingOfChords_chordSet`: the curve of a singular knot embeds the
  chords joining the preimages of its double points.
* `Knot.isEmbeddingOfChords_iff`: every embedding of a chord diagram arises in this way, and the
  number of double points is the number of chords.
* `Knot.IsEmbeddingOfChords.ext`: a map of the circle embeds at most one chord diagram.
-/

open scoped Manifold ContDiff Classical

namespace Knot

/-- Two parameters of the first circle are the same point exactly when they have the same image
under `t ↦ exp (i t)`. -/
theorem sameParam_zero_iff_circleExp_eq (p q : Fin 1 × ℝ) :
    SameParam p q ↔ Circle.exp p.2 = Circle.exp q.2 := by
  rw [Manifold.circleExp_eq_iff_sub]
  exact ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩

namespace MarkedSingularLink

variable {k : ℕ}
  (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)

/-- The chord of the `j`-th double point of a singular knot: the unordered pair of its two
preimages on the circle. -/
noncomputable def circleChord (j : Fin k) : Sym2 Circle :=
  s(Circle.exp (K.branch j true).2, Circle.exp (K.branch j false).2)

/-- The chords of a singular knot. -/
noncomputable def chordSet : Finset (Sym2 Circle) :=
  Finset.univ.image K.circleChord

theorem mem_chordSet {c : Sym2 Circle} : c ∈ K.chordSet ↔ ∃ j, c = K.circleChord j := by
  simp [chordSet, eq_comm]

/-- A point of the circle is an end of the `j`-th chord exactly when it is one of the two
preimages of the `j`-th double point. -/
theorem mem_circleChord {j : Fin k} {z : Circle} :
    z ∈ K.circleChord j ↔ ∃ b, z = Circle.exp (K.branch j b).2 := by
  rw [circleChord, Sym2.mem_iff, Bool.exists_bool]
  exact or_comm

theorem not_isDiag_circleChord (j : Fin k) : ¬ (K.circleChord j).IsDiag := by
  rw [circleChord, Sym2.mk_isDiag_iff]
  exact fun h => K.not_sameParam_branch j ((sameParam_zero_iff_circleExp_eq _ _).2 h)

theorem eq_of_mem_circleChord {j j' : Fin k} {z : Circle} (h : z ∈ K.circleChord j)
    (h' : z ∈ K.circleChord j') : j = j' := by
  obtain ⟨b, hb⟩ := (K.mem_circleChord).1 h
  obtain ⟨b', hb'⟩ := (K.mem_circleChord).1 h'
  exact (K.branch_injective j b j' b'
    ((sameParam_zero_iff_circleExp_eq _ _).2 (hb.symm.trans hb'))).1

theorem injective_circleChord : Function.Injective K.circleChord := fun j _ h =>
  K.eq_of_mem_circleChord (z := Circle.exp (K.branch j true).2)
    ((K.mem_circleChord).2 ⟨true, rfl⟩) (h ▸ (K.mem_circleChord).2 ⟨true, rfl⟩)

/-- A singular knot has as many chords as double points. -/
theorem card_chordSet : K.chordSet.card = k := by
  rw [chordSet, Finset.card_image_of_injective _ K.injective_circleChord, Finset.card_univ,
    Fintype.card_fin]

theorem circleExp_eq_iff_or_chord (s t : ℝ) :
    K 0 s = K 0 t ↔
      Circle.exp s = Circle.exp t ∨ s(Circle.exp s, Circle.exp t) ∈ K.chordSet := by
  rw [K.eq_iff (0, s) (0, t), sameParam_zero_iff_circleExp_eq]
  refine or_congr Iff.rfl ?_
  rw [mem_chordSet]
  refine exists_congr fun j => ?_
  constructor
  · rintro ⟨b, h1, h2⟩
    rw [sameParam_zero_iff_circleExp_eq] at h1 h2
    cases b
    · rw [circleChord, h1, h2]; exact Sym2.eq_swap
    · rw [circleChord, h1, h2]; rfl
  · intro h
    rw [circleChord, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨true, (sameParam_zero_iff_circleExp_eq _ _).2 h1,
        (sameParam_zero_iff_circleExp_eq _ _).2 h2⟩
    · exact ⟨false, (sameParam_zero_iff_circleExp_eq _ _).2 h1,
        (sameParam_zero_iff_circleExp_eq _ _).2 h2⟩

/-- The map of the circle given by a singular knot is an embedding of its chords. -/
theorem isEmbeddingOfChords_of_forall_eq {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f)
    (hK : ∀ t, K 0 t = f (Circle.exp t)) : IsEmbeddingOfChords K.chordSet f := by
  refine ⟨?_, ?_, hf, (hasOnlyDoublePoints_iff_exists_singularLink hf).2 ⟨k, K, hK⟩, ?_⟩
  · intro c hc
    obtain ⟨j, rfl⟩ := (K.mem_chordSet).1 hc
    exact K.not_isDiag_circleChord j
  · intro c hc c' hc' z hz hz'
    obtain ⟨j, rfl⟩ := (K.mem_chordSet).1 hc
    obtain ⟨j', rfl⟩ := (K.mem_chordSet).1 hc'
    rw [K.eq_of_mem_circleChord hz hz']
  · intro z w
    rw [← Circle.exp_arg z, ← Circle.exp_arg w, ← hK, ← hK]
    exact K.circleExp_eq_iff_or_chord _ _

/-- The map of the circle that a singular knot descends to is an embedding of its chords. -/
theorem isEmbeddingOfChords_chordSet :
    IsEmbeddingOfChords K.chordSet (Manifold.circleDescent (K 0)) :=
  K.isEmbeddingOfChords_of_forall_eq
    (Manifold.contMDiff_circleDescent_of_contDiff (K.contDiff 0) (K.periodic 0))
    fun t => (Manifold.circleDescent_exp (K.periodic 0) t).symm

end MarkedSingularLink

/-- A map of the circle is an embedding of at most one chord diagram. -/
theorem IsEmbeddingOfChords.ext {D D' : Finset (Sym2 Circle)}
    {f : Circle → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddingOfChords D f)
    (h' : IsEmbeddingOfChords D' f) : D = D' := by
  ext c
  induction c using Sym2.ind with
  | h z w =>
    constructor
    · intro hc
      have hne : z ≠ w := fun e => h.1 _ hc (Sym2.mk_isDiag_iff.2 e)
      exact ((h'.2.2.2.2 z w).1 ((h.2.2.2.2 z w).2 (Or.inr hc))).resolve_left hne
    · intro hc
      have hne : z ≠ w := fun e => h'.1 _ hc (Sym2.mk_isDiag_iff.2 e)
      exact ((h.2.2.2.2 z w).1 ((h'.2.2.2.2 z w).2 (Or.inr hc))).resolve_left hne

/-- **Embeddings of chord diagrams are singular knots.**  A map of the circle is an embedding of
the chord diagram `D` exactly when it is smooth and its periodic curve is a singular knot whose
chords are those of `D`; the number of double points is then the degree of `D`. -/
theorem isEmbeddingOfChords_iff {D : Finset (Sym2 Circle)}
    {f : Circle → EuclideanSpace ℝ (Fin 3)} :
    IsEmbeddingOfChords D f ↔ ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 D.card,
        (∀ t, K 0 t = f (Circle.exp t)) ∧ K.chordSet = D := by
  constructor
  · intro h
    obtain ⟨k, K, hK⟩ := (hasOnlyDoublePoints_iff_exists_singularLink h.2.2.1).1 h.2.2.2.1
    obtain rfl := h.ext (K.isEmbeddingOfChords_of_forall_eq h.2.2.1 hK)
    refine ⟨h.2.2.1, ?_⟩
    rw [K.card_chordSet]
    exact ⟨K, hK, rfl⟩
  · rintro ⟨hf, K, hK, hD⟩
    rw [← hD]
    exact K.isEmbeddingOfChords_of_forall_eq hf hK

end Knot
