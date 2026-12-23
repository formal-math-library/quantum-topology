import Canon.Lemmas.Jacobi.LowDegree
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.TreeCount
import Canon.Lemmas.Jacobi.TreeMapValues

/-!
# The tree map in degree one

A tree of degree one is a chord. So on the part of degree one of the space of Jacobi diagrams with
legs of two colours the tree map is read off from the functionals that count the legs of the
diagrams without trivalent vertices: the coefficient of the chord between the two colours and
those of the chords with both legs of one colour.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open SmallDiagram

/-- The numbers of legs of a chord at the sites. -/
theorem SmallDiagram.strandChord_numLegs {S : Type} [DecidableEq S] (s t : S) :
    (strandChord s t).numLegs = fun u => (if u = s then 1 else 0) + if u = t then 1 else 0 := by
  funext u
  change ((if u = s then [(0 : Fin 2)] else []) ++ (if u = t then [(1 : Fin 2)] else [])).length
    = _
  split_ifs <;> rfl

/-- On the part of degree one of the space of diagrams with legs of two colours, the tree map is
the combination of `a₀ ⊗ a₁ + a₁ ⊗ a₀`, `2 a₀ ⊗ a₀` and `2 a₁ ⊗ a₁` whose coefficients are
the coefficients of the chords with one leg of each colour, with both legs of the colour `0` and
with both legs of the colour `1`. -/
theorem treeMap_of_mem_degreePart_one (k : Type*) [CommRing k]
    {x : TangleSpace k (fun _ : Fin 2 => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Fin 2 => SiteKind.asterisk) 1) :
    treeMap k 2 x =
      TangleSpace.legCount k _ (fun c => if c = fun _ => 1 then 1 else 0) x •
          (Finsupp.single (0 : Fin 2) (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k (1 : Fin 2) +
            Finsupp.single (1 : Fin 2) (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k (0 : Fin 2)) +
        TangleSpace.legCount k _ (fun c => if c = ![2, 0] then 1 else 0) x •
          (Finsupp.single (0 : Fin 2) (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k (0 : Fin 2) +
            Finsupp.single (0 : Fin 2) (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k (0 : Fin 2)) +
        TangleSpace.legCount k _ (fun c => if c = ![0, 2] then 1 else 0) x •
          (Finsupp.single (1 : Fin 2) (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k (1 : Fin 2) +
            Finsupp.single (1 : Fin 2) (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k (1 : Fin 2)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    by_cases hT : D.IsTree
    · have hL : Fintype.card D.L = 2 := by rw [hT.card_eq_degree_add_one, hD]
      have hV : Fintype.card D.V = 0 := by
        have := hT.card_add_two_eq_card
        omega
      obtain ⟨s, t, hi⟩ := D.exists_iso_strandChord
        (κ := fun _ : Fin 2 => SiteKind.asterisk) (fun _ => rfl) hV hL
      rw [TangleSpace.of_iso hi, treeMap_strandChord, TangleSpace.legCount_of,
        TangleSpace.legCount_of, TangleSpace.legCount_of, strandChord_numLegs]
      have hc : Fintype.card (strandChord s t).V = 0 := rfl
      rw [if_pos hc, if_pos hc, if_pos hc]
      have h2 : ∀ s t : Fin 2, s = 0 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 ∨ s = 1 ∧ t = 1 := by
        decide
      rcases h2 s t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), zero_smul, zero_smul,
          one_smul, zero_add, add_zero]
      · rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), zero_smul, zero_smul,
          one_smul, add_zero, add_zero]
      · rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), zero_smul, zero_smul,
          one_smul, add_zero, add_zero, add_comm]
      · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), zero_smul, zero_smul,
          one_smul, zero_add, zero_add]
    · rw [treeMap_of_not_isTree k 2 hT, TangleSpace.legCount_of, TangleSpace.legCount_of,
        TangleSpace.legCount_of]
      by_cases hV : Fintype.card D.V = 0
      · have hL : Fintype.card D.L ≠ 2 := by
          intro hL
          obtain ⟨s, t, hi⟩ := D.exists_iso_strandChord
            (κ := fun _ : Fin 2 => SiteKind.asterisk) (fun _ => rfl) hV hL
          exact hT (hi.isTree_iff.mpr (strandChord_isTree s t))
        have hne : ∀ c : Fin 2 → ℕ, c 0 + c 1 = 2 → D.numLegs ≠ c := by
          rintro c hc rfl
          apply hL
          rw [← D.sum_numLegs, Fin.sum_univ_two, hc]
        have h11 : D.numLegs ≠ fun _ => 1 := hne _ rfl
        have h20 : D.numLegs ≠ ![2, 0] := hne _ rfl
        have h02 : D.numLegs ≠ ![0, 2] := hne _ rfl
        simp only [if_neg h11, if_neg h20, if_neg h02, ite_self, zero_smul, add_zero]
      · simp only [if_neg hV, zero_smul, add_zero]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, map_add, map_add, map_add]
    module
  · intro r a _ ha
    rw [map_smul, ha, map_smul, map_smul, map_smul]
    module

end Jacobi

end
