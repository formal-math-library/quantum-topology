import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TreeIso

/-!
# Diagrams of low degree

A Jacobi diagram of degree zero is the empty diagram, and a diagram without trivalent vertices
that has two legs is a chord between the sites of its legs. So the part of degree zero of a space
of diagrams is spanned by the class of the empty diagram.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind}

/-- A diagram of degree zero has neither trivalent vertices nor legs. -/
theorem isEmpty_of_degree_eq_zero (D : TangleDiagram S) (h : D.degree = 0) :
    IsEmpty D.V ∧ IsEmpty D.L := by
  unfold degree at h
  have hL : IsEmpty D.L := by
    rw [← Fintype.card_eq_zero_iff]
    by_contra hne
    have hL1 : Fintype.card D.L = 1 := by omega
    have hV : IsEmpty D.V := Fintype.card_eq_zero_iff.mp (by omega)
    obtain ⟨l, hl⟩ := Fintype.card_eq_one_iff.mp hL1
    rcases hp : D.graph.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact hV.elim v
    · exact D.graph.pair_ne (Sum.inr l) (by rw [hp, hl l'])
  refine ⟨?_, hL⟩
  rw [← not_nonempty_iff]
  rintro ⟨v⟩
  obtain ⟨l, -⟩ := D.linked_leg v
  exact hL.elim l

/-- A diagram of degree zero is the empty diagram. -/
theorem iso_empty_of_degree_eq_zero (D : TangleDiagram S) (h : D.degree = 0) :
    Iso κ (empty S) D := by
  obtain ⟨hV, hL⟩ := D.isEmpty_of_degree_eq_zero h
  refine Iso.of_pair (D := empty S) (E := D) (Equiv.equivOfIsEmpty Empty D.V)
    (Equiv.equivOfIsEmpty Empty D.L) (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · have hs : D.legs s = [] := by
      rcases h' : D.legs s with _ | ⟨x, _⟩
      · rfl
      · exact hL.elim x
    rw [hs]
    exact SiteKind.SameLegs.of_eq _ rfl

/-- A diagram without trivalent vertices that has two legs, at sites where the legs are free, is
the chord between the sites of its legs. -/
theorem exists_iso_strandChord [DecidableEq S] (hκ : ∀ u, κ u = SiteKind.asterisk)
    (D : TangleDiagram S) (hV : Fintype.card D.V = 0) (hL : Fintype.card D.L = 2) :
    ∃ s t, Iso κ (SmallDiagram.strandChord s t) D := by
  have hVe : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hL)
  have hall : ∀ l : D.L, l = x ∨ l = y := fun l => by
    have := Finset.mem_univ l
    rw [hu] at this
    simpa using this
  have hpx : D.graph.pair (Sum.inr x) = Sum.inr y := by
    rcases hp : D.graph.pair (Sum.inr x) with ⟨v, _⟩ | l'
    · exact hVe.elim v
    · rcases hall l' with rfl | rfl
      · exact absurd hp (D.graph.pair_ne _)
      · rfl
  have hpy : D.graph.pair (Sum.inr y) = Sum.inr x := by rw [← hpx, D.graph.pair_pair]
  let g : Fin 2 ≃ D.L :=
    { toFun := fun i => if i = 0 then x else y
      invFun := fun l => if l = x then 0 else 1
      left_inv := fun i => by
        fin_cases i
        · simp
        · simp [hxy.symm]
      right_inv := fun l => by
        rcases hall l with rfl | rfl
        · simp
        · simp [hxy.symm] }
  have hg0 : g 0 = x := rfl
  have hg1 : g 1 = y := rfl
  refine ⟨D.site x, D.site y, Iso.of_pair (D := SmallDiagram.strandChord (D.site x) (D.site y))
    (E := D) (Equiv.equivOfIsEmpty Empty D.V) g (fun z => ?_) (fun u => ?_)⟩
  · rcases z with ⟨v, _⟩ | l
    · exact v.elim
    · fin_cases l
      · exact hpx
      · exact hpy
  · rw [hκ u]
    have hmem : ∀ l : D.L, l ∈ D.legs u ↔ D.site l = u :=
      fun l => ⟨fun hl => D.site_eq_of_mem hl, fun hl => hl ▸ D.mem_legs_site l⟩
    change (D.legs u).Perm
      (((if u = D.site x then [(0 : Fin 2)] else []) ++
        (if u = D.site y then [(1 : Fin 2)] else [])).map g)
    by_cases hs : u = D.site x <;> by_cases ht : u = D.site y
    · rw [if_pos hs, if_pos ht]
      refine (List.perm_ext_iff_of_nodup (D.legs_nodup u) (by simp [hg0, hg1, hxy])).mpr fun l => ?_
      rw [hmem]
      rcases hall l with rfl | rfl
      · simp [hg0, hg1, hs]
      · simp [hg0, hg1, ht]
    · rw [if_pos hs, if_neg ht]
      refine (List.perm_ext_iff_of_nodup (D.legs_nodup u) (by simp)).mpr fun l => ?_
      rw [hmem]
      rcases hall l with rfl | rfl
      · simp [hg0, hs]
      · simp [hg0, hxy.symm, Ne.symm ht]
    · rw [if_neg hs, if_pos ht]
      refine (List.perm_ext_iff_of_nodup (D.legs_nodup u) (by simp)).mpr fun l => ?_
      rw [hmem]
      rcases hall l with rfl | rfl
      · simp [hg1, hxy, Ne.symm hs]
      · simp [hg1, ht]
    · rw [if_neg hs, if_neg ht]
      refine (List.perm_ext_iff_of_nodup (D.legs_nodup u) (by simp)).mpr fun l => ?_
      rw [hmem]
      rcases hall l with rfl | rfl
      · simp [Ne.symm hs]
      · simp [Ne.symm ht]

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The part of degree zero is spanned by the class of the empty diagram: an element of degree
zero is the multiple of that class by its value under the functional that is `1` on every diagram
without trivalent vertices. -/
theorem eq_smul_of_empty_of_mem_degreePart_zero {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ 0) :
    x = legCount k κ (fun _ => 1) x • of k κ (TangleDiagram.empty S) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨hV, -⟩ := D.isEmpty_of_degree_eq_zero hD
    rw [legCount_of, if_pos (Fintype.card_eq_zero_iff.mpr hV), one_smul]
    exact of_iso (D.iso_empty_of_degree_eq_zero hD)
  · rw [map_zero, zero_smul]
  · intro a b _ _ ha hb
    rw [map_add, add_smul, ← ha, ← hb]
  · intro r a _ ha
    rw [map_smul, smul_assoc, ← ha]

end TangleSpace

end Jacobi

end
