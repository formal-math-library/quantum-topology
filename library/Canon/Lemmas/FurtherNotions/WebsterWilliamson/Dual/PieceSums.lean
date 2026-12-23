import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.FlagSums
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelLifts

/-!
# The pieces of the weight filtration and flags

The pieces of the weight filtration of a coloured diagram are direct images from the quotient stack
of a web in which the first columns of square blocks are split off. If all strands are divided, then
the direct image is a direct sum of copies of the piece, with twists and shifts.

## Main results

* `FurtherNotions.WebsterWilliamson.isShiftedSum_kernelOver`: the direct sum.
* `FurtherNotions.WebsterWilliamson.natCard_strandPairs_kernelWeb_add_le`: the largest shift.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Objects

variable {k : Type} [CommRing k] {S T : QuotientStack k} {Q : ClosedOver S} {f : Map T Q.source}
  {U V : OpenPart T}

/-- A quotient stack over `S` whose open parts are inverse images. -/
theorem ClosedOver.IsOver.pullback_eq (h : Q.IsOver f U V)
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A),
      f.onPoints x ∈ Q.support.1 A → x ∈ U.1 A)
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A),
      x ∈ V.1 A → f.onPoints x ∈ Q.closed.1 A) {π : Map T S} (hπ : π.IsSmooth)
    (e : Q.map.comp f = π) : Q.pullback h.isSmooth = partsOver hπ U V := by
  obtain rfl : U = openPreimage f Q.support := Subtype.ext (funext fun A ↦ funext fun _ ↦
    funext fun _ ↦ SetLike.ext fun x ↦ ⟨h.mem_support A x, hU A x⟩)
  obtain rfl : V = openPreimage f Q.closed := Subtype.ext (funext fun A ↦ funext fun _ ↦
    funext fun _ ↦ SetLike.ext fun x ↦ ⟨hV A x, h.mem_closed A x⟩)
  subst e
  rfl

end Objects

variable {N : ℕ} {W : Web N} {ι : Type} {m A : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {σ : ι → ℤˣ}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) [Finite W.Edge]

include hκ in
/-- The pairs of indices in the strands after the first columns are split off. -/
theorem natCard_strandPairs_kernelWeb_add_le [Fintype ι] (hA : ∀ t, A t ≤ m t)
    (hcol : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) :
    Nat.card (kernelWeb κ A).StrandPairs + ∑ t, A t * (m t - A t) ≤ Nat.card W.StrandPairs := by
  have : Finite (kernelWeb κ A).Edge := ‹Finite W.Edge›
  let a (t) (i : Fin (A t)) : Fin (m t) := i.castLE (hA t)
  let b (t) (j : Fin (m t - A t)) : Fin (m t) := ⟨A t + j, by lia⟩
  have hab (t i j) : (κ t).col (a t i) ≠ (κ t).col (b t j) := fun h ↦ by
    have := congrArg Fin.val ((κ t).col.injective h)
    simp only [a, b, Fin.val_castLE] at this
    lia
  let f : (kernelWeb κ A).StrandPairs ⊕ (Σ t, Fin (A t) × Fin (m t - A t)) → W.StrandPairs :=
    Sum.elim (fun s ↦ ⟨s.1, s.2.1, (kernelWeb_edge_eq_iff.1 s.2.2).1⟩)
      fun p ↦ strandPair (hab p.1 p.2.1 p.2.2) (hcol _ _ _)
  have hf (s p) : f (.inl s) ≠ f (.inr p) := by
    obtain ⟨⟨y, i, j⟩, hij, hs⟩ := s
    obtain ⟨t, i', j'⟩ := p
    intro hf
    obtain ⟨rfl, rfl, rfl⟩ : y = W.right (κ t).vertex ∧
        i = max ((κ t).col (a t i')) ((κ t).col (b t j')) ∧
          j = min ((κ t).col (a t i')) ((κ t).col (b t j')) :=
      ⟨congr(($hf).1.1), congr(($hf).1.2.1), congr(($hf).1.2.2)⟩
    have h₁ := (kernelWeb_edge_eq_iff.1 hs).2
    have h₂ : (κ t).col (a t i') ∈ kernelColumns κ A (W.right (κ t).vertex) :=
      ⟨t, rfl, a t i', i'.2, rfl⟩
    have h₃ : (κ t).col (b t j') ∉ kernelColumns κ A (W.right (κ t).vertex) := fun h ↦ by
      obtain ⟨j, hj, h⟩ := (mem_kernelColumns_iff hκ).1 h
      have := congrArg Fin.val ((κ t).col.injective h)
      simp only [b] at this
      lia
    grind
  rw [show ∑ t, A t * (m t - A t) = Nat.card (Σ t, Fin (A t) × Fin (m t - A t)) by simp,
    ← Nat.card_sum]
  refine Nat.card_le_card_of_injective f ?_
  rintro (s | p) (s' | p') h
  · exact congrArg _ (Subtype.ext congr(($h).1))
  · exact (hf s p' h).elim
  · exact (hf s' p h.symm).elim
  · obtain ⟨t, i, j⟩ := p
    obtain ⟨t', i', j'⟩ := p'
    obtain rfl : t = t' := hκ congr(($h).1.1)
    have h₁ : max ((κ t).col (a t i)) ((κ t).col (b t j)) =
      max ((κ t).col (a t i')) ((κ t).col (b t j')) := congr(($h).1.2.1)
    have h₂ : min ((κ t).col (a t i)) ((κ t).col (b t j)) =
      min ((κ t).col (a t i')) ((κ t).col (b t j')) := congr(($h).1.2.2)
    have h₃ := hab t i j'
    obtain ⟨h₄, h₅⟩ : (κ t).col (a t i) = (κ t).col (a t i') ∧
      (κ t).col (b t j) = (κ t).col (b t j') := by grind
    have h₆ := congrArg Fin.val ((κ t).col.injective h₄)
    have h₇ := congrArg Fin.val ((κ t).col.injective h₅)
    simp only [a, b, Fin.val_castLE] at h₆ h₇
    obtain rfl : i = i' := Fin.ext h₆
    obtain rfl : j = j' := Fin.ext (by lia)
    rfl

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [Finite W.Vertex]

include c in
/-- If all strands are divided, then the direct image is a direct sum of copies of the piece. -/
theorem isShiftedSum_kernelOver (hN : ClosedBaseChange N k F ℓ)
    (hπ : (W.fromFlags.map k).IsSmooth) :
    IsShiftedSum (Nat.card (kernelWeb κ A).StrandPairs) ((kernelOver k hκ σ A).image F ℓ)
      ((partsOver hπ (entryOpen (W := W) (signEntries κ A σ (-1)) k)
        (entryOpen (W := W) (signEntries κ A σ 1) k)).image F ℓ) := by
  have : Finite (kernelWeb κ A).Vertex := ‹Finite W.Vertex›
  have : Finite (kernelWeb κ A).Edge := ‹Finite W.Edge›
  have h := isOver_flagsToKernel A σ hκ k
  rw [← h.pullback_eq (fun R _ _ x ↦ (mem_levelOpen_iff A σ hκ (-1) R x).2)
    (fun R _ _ x ↦ (mem_levelOpen_iff A σ hκ 1 R x).1) hπ
      (Web.Hom.map_comp (W.fromRefined (kernelColumns κ A)) (flagsToKernel κ A))]
  exact isFlagSum_fromFlags c hN (V := kernelWeb κ A) (W.stack k) (kernelOver k hκ σ A).map
    (kernelOver k hκ σ A).isSmooth (kernelOver k hκ σ A).support (kernelOver k hκ σ A).closed
      h.isSmooth

end FurtherNotions.WebsterWilliamson
