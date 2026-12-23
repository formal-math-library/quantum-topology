/-
The fibres of a twisted curve with little ramification.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Ramification.Basic

/-!
# Little ramification

Where the ramification of a twisted curve is zero all fibres are full; where it is one, exactly one
of them misses one point.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.ncard_eq_of_ramification_eq_zero`.
* `BorderedFloer.Isotopy.IsSimpleCurve.exists_of_ramification_eq_one`.
-/

open scoped Manifold
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.IsSimpleCurve

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {S : Set ℂ}

/-- The ramification over a set of the closed strip is a finite sum over the deficient points. -/
theorem exists_ramification_eq_sum (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) :
    ∃ F : Finset ℂ, (∀ z, z ∈ F ↔ z ∈ S ∧ {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard ≠ H.genus) ∧
      ramification H.1 Pm Pp v S = ∑ z ∈ F, (H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard) := by
  have hF : {z | z ∈ S ∧ {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard ≠ H.genus}.Finite :=
    h.fibre_bounds.2.2.subset fun z hz => ⟨hS z hz.1, hz.2⟩
  refine ⟨hF.toFinset, fun z => hF.mem_toFinset, finsum_mem_eq_sum_of_subset _ ?_ fun z hz =>
    (hF.mem_toFinset.1 hz).1⟩
  rintro z ⟨hz, hne⟩
  exact hF.mem_toFinset.2 ⟨hz, fun e => hne (show H.genus - _ = 0 by rw [e, Nat.sub_self])⟩

/-- **No ramification: full fibres.** -/
theorem ncard_eq_of_ramification_eq_zero (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) (h0 : ramification H.1 Pm Pp v S = 0) {z : ℂ}
    (hz : z ∈ S) : {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard = H.genus := by
  obtain ⟨F, hF, he⟩ := h.exists_ramification_eq_sum hS
  by_contra hne
  have := (h.fibre_bounds.1 z (hS z hz)).2
  have := Finset.sum_eq_zero_iff.1 (he.symm.trans h0) z ((hF z).2 ⟨hz, hne⟩)
  omega

/-- **Ramification one: one point missing once.** -/
theorem exists_of_ramification_eq_one (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) (h1 : ramification H.1 Pm Pp v S = 1) :
    ∃ z₀ ∈ S, {q | q ∉ Pm ∪ Pp ∧ v q = z₀}.ncard + 1 = H.genus ∧
      ∀ z ∈ S, z ≠ z₀ → {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard = H.genus := by
  obtain ⟨F, hF, he⟩ := h.exists_ramification_eq_sum hS
  have hpos : ∀ z ∈ F, 1 ≤ H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard := fun z hz => by
    have := (h.fibre_bounds.1 z (hS z ((hF z).1 hz).1)).2
    have := ((hF z).1 hz).2
    omega
  have hcard : F.card = 1 := by
    refine le_antisymm ?_ (Finset.card_pos.2 (Finset.nonempty_of_sum_ne_zero (f := fun z =>
      H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard) (by omega)))
    calc F.card = ∑ _z ∈ F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hpos
      _ = 1 := he.symm.trans h1
  obtain ⟨z₀, rfl⟩ := Finset.card_eq_one.1 hcard
  have hz₀ := (hF z₀).1 (Finset.mem_singleton_self _)
  rw [h1, Finset.sum_singleton] at he
  refine ⟨z₀, hz₀.1, ?_, fun z hz hne => by_contra fun hd =>
    hne (Finset.mem_singleton.1 ((hF z).2 ⟨hz, hd⟩))⟩
  have := (h.fibre_bounds.1 z₀ (hS z₀ hz₀.1)).2
  omega

end BorderedFloer.Isotopy.IsSimpleCurve
