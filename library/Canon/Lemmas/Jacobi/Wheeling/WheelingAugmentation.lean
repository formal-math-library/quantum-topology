import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Jacobi.Wheeling.LegSpan
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.LowDegree

/-!
# The map of the Wheeling theorem and the coefficient of the empty diagram

The map `χ ∘ ∂_Ω` of the Wheeling theorem, from open Jacobi diagrams to diagrams on a circle,
keeps the degree and fixes the unit, so it keeps the coefficient of the empty diagram, which is
read by a leg-counting functional on both sides. An open diagram series without this coefficient
is a combination of diagrams with at least one leg. Hence an element whose image under
`χ ∘ ∂_Ω` has positive degree is a combination of diagrams with at least one leg.

## Main statements

* `Jacobi.sub_legCount_smul_one_mem_legSpan`: an element of the algebra of open diagrams is the
  multiple of the unit by its coefficient at the empty diagram, up to diagrams with a leg.
* `Jacobi.legCount_symmetrizationAt_wheelingMap`: the map `χ ∘ ∂_Ω` keeps the coefficient of
  the empty diagram.
* `Jacobi.mem_legSpan_of_symmetrizationAt_wheelingMap_mem_degreePart`: an element whose image
  under `χ ∘ ∂_Ω` has positive degree is a combination of diagrams with at least one leg.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- An element of the algebra of open diagrams differs from the multiple of the unit by its
coefficient at the empty diagram by a combination of diagrams with at least one leg. -/
theorem sub_legCount_smul_one_mem_legSpan (u : OpenSpace k) :
    u - legCount k (fun _ : Unit => SiteKind.asterisk) (fun c => if c () = 0 then 1 else 0) u •
        (1 : OpenSpace k)
      ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => 1 ≤ n () := by
  induction u using TangleSpace.induction_on with
  | h0 =>
    rw [map_zero, zero_smul, sub_zero]
    exact Submodule.zero_mem _
  | hof D =>
    rw [legCount_of]
    by_cases hL : D.numLegs () = 0
    · have hLe : IsEmpty D.L := ⟨fun l => by
        obtain ⟨s, hs⟩ := D.legs_cover l
        have h0 : D.legs () = [] := List.length_eq_zero_iff.mp hL
        rw [h0] at hs
        exact List.not_mem_nil hs⟩
      have hVe : IsEmpty D.V := ⟨fun v => by
        obtain ⟨l, -⟩ := D.linked_leg v
        exact hLe.elim l⟩
      have h1 : of k (fun _ : Unit => SiteKind.asterisk) D = (1 : OpenSpace k) :=
        of_iso (iso_empty_of_isEmpty D)
      rw [if_pos (Fintype.card_eq_zero_iff.mpr hVe), if_pos hL, one_smul, h1, sub_self]
      exact Submodule.zero_mem _
    · rw [if_neg hL, ite_self, zero_smul, sub_zero]
      exact of_mem_legSpan D (Nat.one_le_iff_ne_zero.mpr hL)
  | hadd x y hx hy =>
    have h := Submodule.add_mem _ hx hy
    rwa [map_add, add_smul, add_sub_add_comm]
  | hsmul r x hx =>
    have h := Submodule.smul_mem _ r hx
    rw [map_smul, smul_eq_mul, mul_smul, ← smul_sub]
    exact h

omit [CharZero k] in
/-- The functional that reads the coefficient of the empty diagram vanishes on the parts of
positive degree. -/
theorem legCount_eq_zero_of_mem_degreePart_pos (κ : Unit → SiteKind) {d : ℕ} (hd : d ≠ 0)
    {x : TangleSpace k κ} (hx : x ∈ degreePart k κ d) :
    legCount k κ (fun c => if c () = 0 then 1 else 0) x = 0 := by
  refine legCount_eq_zero_of_mem_degreePart k κ _ d (fun c hc => if_neg fun h0 => hd ?_) hx
  rw [← hc, Fintype.sum_unique, show (default : Unit) = () from rfl, h0]

/-- The map `χ ∘ ∂_Ω` of the Wheeling theorem keeps the coefficient of the empty diagram. -/
theorem legCount_symmetrizationAt_wheelingMap (u : OpenSpace k) :
    legCount k (fun _ : Unit => SiteKind.circle) (fun c => if c () = 0 then 1 else 0)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (wheelingMap k () (Or.inl rfl) u)) =
      legCount k (fun _ : Unit => SiteKind.asterisk) (fun c => if c () = 0 then 1 else 0) u := by
  induction u using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | hof D =>
    by_cases hdeg : D.degree = 0
    · have h1 : of k (fun _ : Unit => SiteKind.asterisk) D = (1 : OpenSpace k) :=
        of_iso (D.iso_empty_of_degree_eq_zero hdeg)
      rw [h1, wheelingMap_one, symmetrizationAt_one, ClosedSpace.one_def, OpenSpace.one_def,
        legCount_of, legCount_of]
    · have hx := of_mem_degreePart k (fun _ : Unit => SiteKind.asterisk) D
      rw [legCount_eq_zero_of_mem_degreePart_pos k _ hdeg hx,
        legCount_eq_zero_of_mem_degreePart_pos k _ hdeg
          (symmetrizationAt_mem_degreePart_of_mem _ _ _ _
            (wheelingMap_mem_degreePart k () (Or.inl rfl) hx))]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

/-- An element of the algebra of open diagrams whose image under the map `χ ∘ ∂_Ω` of the
Wheeling theorem has positive degree is a combination of diagrams with at least one leg. -/
theorem mem_legSpan_of_symmetrizationAt_wheelingMap_mem_degreePart {d : ℕ} (hd : 1 ≤ d)
    {u : OpenSpace k}
    (hu : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap k () (Or.inl rfl) u)
      ∈ degreePart k (fun _ : Unit => SiteKind.circle) d) :
    u ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) (fun n => 1 ≤ n ()) := by
  have h1 := legCount_symmetrizationAt_wheelingMap k u
  rw [legCount_eq_zero_of_mem_degreePart_pos k _ (Nat.one_le_iff_ne_zero.mp hd) hu] at h1
  have h2 := sub_legCount_smul_one_mem_legSpan k u
  rwa [← h1, zero_smul, sub_zero] at h2

end Jacobi

end
