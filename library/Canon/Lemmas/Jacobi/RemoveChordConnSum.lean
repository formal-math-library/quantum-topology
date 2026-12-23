import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Jacobi.SplitSumUnion
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Removing a chord from a connected sum

Removing a chord component is a derivation for the connected sum with a closed diagram along a
strand: a chord of the closed diagram becomes a chord with both feet on that strand.

## Main results

* `Jacobi.TangleSpace.removeChord_connSum`: the derivation rule.
* `Jacobi.map_sum_antidiagonal_of_derivation`: a derivation on the Cauchy product of two
  sequences on which it lowers the index and multiplies by a scalar.
-/

noncomputable section

namespace Jacobi

/-- If derivations lower the index of two sequences and multiply by scalars, they lower the index
of the Cauchy product of the sequences and multiply by the sum of the scalars. -/
theorem map_sum_antidiagonal_of_derivation {k A B C : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (β : A →ₗ[k] B →ₗ[k] C) (DA : A →ₗ[k] A) (DB : B →ₗ[k] B) (DC : C →ₗ[k] C)
    (hD : ∀ x y, DC (β x y) = β (DA x) y + β x (DB y)) {x : ℕ → A} {y : ℕ → B} {γ δ : k}
    (hx0 : DA (x 0) = 0) (hy0 : DB (y 0) = 0) (hx : ∀ e, DA (x (e + 1)) = γ • x e)
    (hy : ∀ e, DB (y (e + 1)) = δ • y e) (d : ℕ) :
    DC (∑ p ∈ Finset.antidiagonal (d + 1), β (x p.1) (y p.2)) =
      (γ + δ) • ∑ p ∈ Finset.antidiagonal d, β (x p.1) (y p.2) := by
  simp only [map_sum, hD, Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [hx0, hy0, hx, hy, map_zero, LinearMap.zero_apply, zero_add, map_smul,
    LinearMap.smul_apply, ← Finset.smul_sum, add_smul]

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [Fintype S] [DecidableEq S] {κ : S → SiteKind}

/-- The chord functional on a product of a closed diagram with a diagram. -/
theorem chordCount_unionAt (κ' : Unit → SiteKind) (s a b : S) (D : TangleDiagram Unit)
    (E : TangleDiagram S) :
    chordCount k κ a b (of k κ (unionAt s D E)) =
      (if a = s ∧ b = s then 1 else 0) * chordCount k κ' () () (of k κ' D) *
          vertexFree k κ 0 (of k κ E) +
        vertexFree k κ' 0 (of k κ' D) * chordCount k κ a b (of k κ E) := by
  have hV : Fintype.card (unionAt s D E).V = Fintype.card D.V + Fintype.card E.V :=
    Fintype.card_sum
  have hn : (unionAt s D E).numLegs =
      fun t => (if t = s then D.numLegs () else 0) + E.numLegs t := funext fun t => by
    change ((if t = s then (D.legs ()).map Sum.inl else []) ++ (E.legs t).map Sum.inr).length = _
    rw [List.length_append, List.length_map]
    split_ifs
    · rw [List.length_map]; rfl
    · rfl
  have hD1 : D.numLegs () = Fintype.card D.L := by
    rw [← sum_numLegs_eq_card D, Finset.univ_unique, Finset.sum_singleton]
  simp only [chordCount_of, vertexFree_of, hV, hn]
  by_cases hDE : Fintype.card D.V = 0 ∧ Fintype.card E.V = 0
  swap
  · rw [not_and_or] at hDE
    rcases hDE with h | h <;> simp [h]
  obtain ⟨hD, hE⟩ := hDE
  by_cases hD0 : Fintype.card D.L = 0
  · have hne : D.numLegs ≠ chordFeet () () := fun e => by
      have := congrFun e ()
      rw [hD1, hD0] at this
      simp [chordFeet] at this
    simp [hD, hE, hD0, hne, hD1]
  by_cases hE0 : Fintype.card E.L = 0
  · have hEne : E.numLegs ≠ chordFeet a b := fun e => by
      have := sum_numLegs_eq_card E
      rw [e, sum_chordFeet, hE0] at this
      exact absurd this (by decide)
    have hiff : (fun t => (if t = s then D.numLegs () else 0) + E.numLegs t) = chordFeet a b ↔
        (a = s ∧ b = s) ∧ D.numLegs = chordFeet () () := by
      simp only [numLegs_eq_zero_of_card E hE0, add_zero]
      constructor
      · intro h
        have ha := congrFun h a
        have hb := congrFun h b
        have has : a = s := by
          by_contra hne
          simp only [hne, chordFeet, if_true, if_false] at ha
          omega
        have hbs : b = s := by
          by_contra hne
          simp only [hne, chordFeet, if_true, if_false] at hb
          omega
        subst has hbs
        refine ⟨⟨rfl, rfl⟩, funext fun u => ?_⟩
        cases u
        simpa [chordFeet] using congrFun h b
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        funext t
        rw [h]
        by_cases ht : t = b <;> simp [chordFeet, ht]
    simp [hD, hE, hD0, hE0, hEne, hiff, ite_and]
    split_ifs <;> rfl
  · have hne : (fun t => (if t = s then D.numLegs () else 0) + E.numLegs t) ≠ chordFeet a b :=
      fun e => by
      have h2 := sum_chordFeet a b
      rw [← e, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s,
        if_pos (Finset.mem_univ s), sum_numLegs_eq_card, hD1] at h2
      have := two_dvd_card_legs D hD
      have := two_dvd_card_legs E hE
      omega
    simp [hD, hE, hD0, hE0, hne]

/-- **Removing a chord is a derivation for the connected sum with a closed diagram.** -/
theorem removeChord_connSum [Invertible (2 : k)] (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (hc : ∀ _ : Unit, SiteKind.circle ≠ SiteKind.circledAsterisk) (s : S)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (a b : S) (x : ClosedSpace k)
    (y : TangleSpace k κ) :
    removeChord hκ a b (connSum k κ s hs x y) =
      (if a = s ∧ b = s then (1 : k) else 0) •
          connSum k κ s hs (removeChord hc () () x) y +
        connSum k κ s hs x (removeChord hκ a b y) := by
  induction x using induction_on with
  | h0 => simp
  | hadd x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
    abel
  | hsmul r x hx =>
    simp only [map_smul, LinearMap.smul_apply, hx, smul_add, smul_comm r]
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hadd y y' hy hy' =>
      simp only [map_add, smul_add, hy, hy']
      abel
    | hsmul r y hy => simp only [map_smul, hy, smul_add, smul_comm r]
    | hof E =>
      rw [connSum_of_of, removeChord_of, splitSum_unionAt, ← sum_splitTerm_removeChord hc () () D,
        ← sum_splitTerm_removeChord hκ a b E]
      conv_rhs => arg 1; rw [← sum_splitTerm_counit (k := k) (κ := κ) E]
      conv_rhs =>
        arg 2; rw [← sum_splitTerm_counit (k := k) (κ := fun _ : Unit => SiteKind.circle) D]
      simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hD : D.IsNodeColoring c
      · by_cases hE : E.IsNodeColoring e
        · rw [dif_pos ⟨hD, hE⟩, dif_pos hD, dif_pos hE, dif_pos hD, dif_pos hE,
            LinearMap.comp_apply, LinearMap.lsmul_apply,
            chordCount_unionAt (fun _ => SiteKind.circle), ← connSum_of_of k κ s hs]
          simp only [map_smul, LinearMap.smul_apply, smul_smul]
          rw [← add_smul]
          congr 1
          ring
        · rw [dif_neg fun h => hE h.2]
          simp [hE]
      · rw [dif_neg fun h => hD h.1]
        simp [hD]

end TangleSpace

end Jacobi
