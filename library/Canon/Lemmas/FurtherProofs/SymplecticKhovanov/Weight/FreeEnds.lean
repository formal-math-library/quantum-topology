/-
Discs over the bigon that have no pole at the ends of a segment.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotTurns

/-!
# Segments with free ends

The discs over the bigon with one pole on a segment are counted for structures for which no pole is
at an end of the segment.  Along the discs without pole a function may have no zeros at the ends.
With a dot the same holds for the discs over translates of the bigon.

## Main definitions

* `SeidelSmith.HasFreeEnds`: the ends of a segment are free.

## Main results

* `SeidelSmith.HasFreeEnds.mem_bigonSections`: no pole at the ends.
* `SeidelSmith.HasFreeEnds.re_pos`: the signs at the ends.
-/

open FloerAnalysis HeegaardFloer Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Consider the discs over the bigon along which the degree falls by at most two, or by at most
three if they have a value in `D` on the middle line.  None of them has its pole, with a positive
residue, at one of the points `s b + i τ`.  If there is no pole, then the values there lie in the
sets `W b`. -/
structure HasFreeEnds (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))
    (Tα Tβ : Set (X × PlanePair)) (deg : X × PlanePair → ℤ) (D : Set (X × PlanePair)) (O : Set X)
    (f : X → ℂ) (W : Bool → Set X) (s : Bool → ℝ) (τ : ℝ) : Prop where
  ne : ∀ {x y u a} {r : ℝ}, IsDiscBetween Tα Tβ A x y u → IsOverBigon 0 u →
    (deg x - deg y ≤ 2 ∨ deg x - deg y ≤ 3 ∧ ∃ t, stripForm u (1 / 2, t) ∈ D) → 0 < r →
    HasResidue (Prod.fst ⁻¹' O) (f ∘ Prod.fst) (stripForm u) a r → ∀ b, a ≠ s b + τ * Complex.I
  mem : ∀ {x y u}, IsDiscBetween Tα Tβ A x y u → u ∈ plainSections O f →
    (deg x - deg y ≤ 2 ∨ deg x - deg y ≤ 3 ∧ ∃ t, stripForm u (1 / 2, t) ∈ D) →
    ∀ b, (stripForm u (s b, τ)).1 ∈ W b

namespace HasFreeEnds

variable {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {Tα Tβ D : Set (X × PlanePair)} {deg : X × PlanePair → ℤ} {O : Set X} {f : X → ℂ}
  {W : Bool → Set X} {s : Bool → ℝ} {τ δ : ℝ} {E : X × PlanePair → ℂ} {β : Bool → ℂ}
  {x y : X × PlanePair} {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}
  (h : HasFreeEnds A Tα Tβ deg D O f W s τ) (hu : IsDiscBetween Tα Tβ A x y u)

include h hu

/-- **No pole at the ends of the segment**, for positive residues. -/
theorem mem_bigonSections (hδ : 0 < δ)
    (hd : deg x - deg y ≤ 2 ∨ deg x - deg y ≤ 3 ∧ ∃ t, stripForm u (1 / 2, t) ∈ D)
    (huS : u ∈ bigonSections O f τ (Icc (s false) (s true) ×ˢ Ici δ)) :
    u ∈ bigonSections O f τ (Ioo (s false) (s true) ×ˢ Ici δ) := by
  obtain ⟨⟨⟨a, q, r, ⟨hq, hr⟩, ha, hg⟩, h0⟩, hu0⟩ := huS
  have h1 (b : Bool) : q ≠ s b := by
    rintro rfl
    refine h.ne hu hu0 hd (hδ.trans_le hr) ha b (Eq.trans ?_ hg)
    rw [(hu0.bigonPlace_eq ⟨Ioo_subset_Icc_self ha.re_mem, mem_univ _⟩).2]
    simp
  exact ⟨⟨⟨a, q, r, ⟨⟨hq.1.lt_of_ne' (h1 false), hq.2.lt_of_ne (h1 true)⟩, hr⟩, ha, hg⟩, h0⟩, hu0⟩

/-- **The signs at the ends of the segment**, for discs without pole. -/
theorem re_pos (hW : ∀ b, ∀ p : X × PlanePair, p.1 ∈ W b → 0 < (E p / β b).re)
    (hd : deg x - deg y ≤ 2 ∨ deg x - deg y ≤ 3 ∧ ∃ t, stripForm u (1 / 2, t) ∈ D)
    (huS : u ∈ plainSections O f) (b : Bool) :
    0 < (SymplecticKhovanov.planeForm E (stripForm u) ⟨s b, τ⟩ / β b).re :=
  hW b _ (h.mem hu huS hd b)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}
  (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (hH : H.fibre c ⊆ D)
  (hd : deg x - deg y ≤ 3) (huH : u ∈ H.discs c)

include hA hH hd huH

/-- No pole at the ends, for discs over translates of the bigon with a dot. -/
theorem mem_movedSections (hδ : 0 < δ)
    (huS : u ∈ movedSections O f τ (Icc (s false) (s true) ×ˢ Ici δ)) :
    u ∈ movedSections O f τ (Ioo (s false) (s true) ×ˢ Ici δ) := by
  obtain ⟨t, ht⟩ := exists_translate_mem_bigonSections huS
  have h1 := h.mem_bigonSections (hu.translate hA t) hδ (.inr ⟨hd, -t, hH ?_⟩) ht
  · exact (translate_mem_movedSections_iff t u).1 ⟨h1.1.1, 0, h1.2⟩
  · rw [Continuation.stripForm_translate _ _ ⟨by norm_num, mem_univ _⟩, neg_add_cancel]
    exact huH

/-- The signs at the ends, for discs over translates of the bigon without pole and with a dot. -/
theorem re_pos_moved (hs : ∀ b, s b ∈ Icc (0 : ℝ) 1)
    (hW : ∀ b, ∀ p : X × PlanePair, p.1 ∈ W b → 0 < (E p / β b).re)
    (huS : u ∈ movedPlainSections O f) (b : Bool) :
    0 < (SymplecticKhovanov.planeForm E (stripForm u) ⟨s b, τ - bigonTime u⟩ / β b).re := by
  refine hW b _ ?_
  have h1 := h.mem (hu.translate hA (-bigonTime u)) (translate_mem_plainSections huS)
    (.inr ⟨hd, bigonTime u, hH ?_⟩) b
  · rwa [Continuation.stripForm_translate _ _ ⟨hs b, mem_univ _⟩] at h1
  · rw [Continuation.stripForm_translate _ _ ⟨by norm_num, mem_univ _⟩, add_neg_cancel]
    exact huH

end HasFreeEnds

end SeidelSmith
