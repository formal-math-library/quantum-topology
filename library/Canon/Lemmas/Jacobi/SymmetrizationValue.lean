import Canon.Lemmas.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.VertexFree

/-!
# The total coefficient of a sum over orderings, and its leading term

For a diagram without trivalent vertices, the functional that counts such diagrams with the same
number of legs takes on the sum over the orderings of the legs at a site the value: coefficient
times number of orderings.

On a component of the skeleton, two orderings of the legs of a diagram differ by diagrams with
fewer legs on that component (STU), so the average over the orderings is the diagram itself up to
such diagrams.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ' : S → SiteKind} {s : S}

theorem vertexFree_orderingSum (c : ℕ → k) (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    vertexFree k κ' (Fintype.card D.L) (orderingSum κ' s c D) =
      c (D.numLegs s) * ((D.numLegs s).factorial : k) := by
  have h1 : ∀ l : List D.L,
      vertexFree k κ' (Fintype.card D.L) (of k κ' (D.setLegs s l)) = 1 := by
    intro l
    rw [vertexFree_of]
    exact if_pos ⟨hD, rfl⟩
  unfold orderingSum
  have h2 : ((D.legs s).permutations.map
      (⇑(vertexFree k κ' (Fintype.card D.L)) ∘ fun l => of k κ' (D.setLegs s l))) =
        (D.legs s).permutations.map fun _ => (1 : k) :=
    List.map_congr_left fun l _ => h1 l
  rw [map_smul, map_list_sum, List.map_map, h2, List.map_const', List.sum_replicate,
    List.length_permutations, smul_eq_mul, nsmul_eq_mul, mul_one]
  rfl

omit [DecidableEq S] in
/-- Merging a leg at the site `s` into another leg leaves one leg less at `s`. -/
theorem numLegs_fuse_add_one (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q)
    (hq : q ∈ D.legs s) : (D.fuse p q hpq).numLegs s + 1 = D.numLegs s := by
  have h := (cons_filterMap_keepLeg_perm D hq (D.legs_nodup s)).length_eq
  rw [List.length_cons, List.length_map] at h
  exact h

/-- On a component of the skeleton, two orderings of the legs of a diagram give classes that
differ by a combination of diagrams with fewer legs on that component. -/
theorem of_setLegs_sub_mem (hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle)
    (D : TangleDiagram S) {l l' : List D.L} (h : l.Perm l') :
    ∀ a : List D.L, (a ++ l).Perm (D.legs s) →
      of k κ' (D.setLegs s (a ++ l)) - of k κ' (D.setLegs s (a ++ l')) ∈
        Submodule.span k
          {x | ∃ E : TangleDiagram S, E.numLegs s < D.numLegs s ∧ x = of k κ' E} := by
  induction h with
  | nil =>
    intro a _
    rw [sub_self]
    exact Submodule.zero_mem _
  | cons x _ ih =>
    intro a ha
    have h := ih (a ++ [x]) (by simpa using ha)
    simpa using h
  | swap x y m =>
    intro a ha
    have hnd : (a ++ y :: x :: m).Nodup := ha.nodup_iff.mpr (D.legs_nodup s)
    have hyx : y ≠ x := by
      have h1 := (List.nodup_append.mp hnd).2.1
      rw [List.nodup_cons] at h1
      exact fun e => h1.1 (e ▸ List.mem_cons_self)
    have hT := setLegs_legs_self D ha
    have key := of_stu (k := k) (κ := κ') (D.setLegs s (a ++ y :: x :: m)) hyx hs' hT
    rw [setLegs_permLegs_swap D s ha] at key
    rw [← key]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have hx : x ∈ (D.setLegs s (a ++ y :: x :: m)).legs s := by
      rw [hT]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1 := numLegs_fuse_add_one (D.setLegs s (a ++ y :: x :: m)) y x hyx hx
    have h2 : (D.setLegs s (a ++ y :: x :: m)).numLegs s = D.numLegs s := by
      change ((D.setLegs s (a ++ y :: x :: m)).legs s).length = (D.legs s).length
      rw [hT]
      exact ha.length_eq
    omega
  | trans h₁ _ ih₁ ih₂ =>
    intro a ha
    have := Submodule.add_mem _ (ih₁ a ha) (ih₂ a ((h₁.symm.append_left a).trans ha))
    rwa [sub_add_sub_cancel] at this

/-- On a component of the skeleton, the sum over the orderings of the legs of a diagram, with a
coefficient that makes it an average, is the class of the diagram up to a combination of diagrams
with fewer legs on that component. -/
theorem orderingSum_sub_of_mem (c : ℕ → k)
    (hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle) (D : TangleDiagram S)
    (hc : c (D.numLegs s) * ((D.numLegs s).factorial : k) = 1) :
    orderingSum κ' s c D - of k κ' D ∈
      Submodule.span k
        {x | ∃ E : TangleDiagram S, E.numLegs s < D.numLegs s ∧ x = of k κ' E} := by
  have h2 : of k κ' D = c (D.numLegs s) •
      ((D.legs s).permutations.map fun _ => of k κ' D).sum := by
    rw [List.map_const', List.sum_replicate, List.length_permutations,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
    change of k κ' D = (c (D.numLegs s) * ((D.numLegs s).factorial : k)) • _
    rw [hc, one_smul]
  have h3 : orderingSum κ' s c D - of k κ' D =
      c (D.numLegs s) •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l) - of k κ' D).sum := by
    rw [list_sum_map_sub, smul_sub, ← h2]
    rfl
  rw [h3]
  refine Submodule.smul_mem _ _ (list_sum_mem fun x hx => ?_)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  have hl' : l.Perm (D.legs s) := List.mem_permutations.mp hl
  have key := of_setLegs_sub_mem (k := k) hs' D hl' [] (by simpa using hl')
  rw [List.nil_append, List.nil_append, setLegs_self] at key
  exact key

end TangleSpace

end Jacobi

end
