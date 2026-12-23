import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.TreeValues

/-!
# Leg counts under the symmetrization map

The symmetrization map along a list of colours replaces a diagram by the average of its
reorderings on the strands of these colours. A reordering has the trivalent vertices of the
diagram and as many legs at every site, so a functional that counts the legs of the diagrams
without trivalent vertices takes the same value before and after the symmetrization; and a
diagram with at most one leg of every colour is its only reordering. Such a functional vanishes
on the diagrams that have a cycle, because a cycle passes through a trivalent vertex, and it
sees the degree, because the degree of a diagram without trivalent vertices is half the number
of its legs.
-/

noncomputable section

namespace Jacobi

/-- The numbers of legs at the sites add up to the number of legs: every leg is placed at exactly
one site. -/
theorem TangleDiagram.sum_numLegs {S : Type} [Fintype S] (D : TangleDiagram S) :
    ∑ s, D.numLegs s = Fintype.card D.L := by
  classical
  have h : (Finset.univ : Finset S).biUnion (fun s => (D.legs s).toFinset) = Finset.univ := by
    ext l
    simpa using D.legs_cover l
  rw [← Finset.card_univ, ← h, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun s _ => (List.toFinset_card_of_nodup (D.legs_nodup s)).symm
  · intro s _ t _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro l hs ht
    exact D.legs_disjoint s t hst (List.mem_toFinset.mp hs) (List.mem_toFinset.mp ht)

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- A functional that counts the legs of the diagrams without trivalent vertices and only sees
numbers of legs whose half sum is not `n` vanishes on the part of degree `n`: a diagram of degree
`n` without trivalent vertices has `2 n` or `2 n + 1` legs. -/
theorem legCount_eq_zero_of_mem_degreePart [Fintype S] (g : (S → ℕ) → k) (n : ℕ)
    (hg : ∀ c : S → ℕ, (∑ s, c s) / 2 = n → g c = 0) {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ n) : legCount k κ g x = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hx
  rintro _ ⟨D, hD, rfl⟩
  rw [legCount_of]
  split_ifs with hV
  · refine hg _ ?_
    rw [D.sum_numLegs, ← hD]
    unfold TangleDiagram.degree
    rw [hV, zero_add]
  · rfl

/-- A functional that counts the legs of the diagrams without trivalent vertices vanishes on the
combinations of diagrams that have a cycle. -/
theorem legCount_eq_zero_of_mem_cyclePart (g : (S → ℕ) → k) {x : TangleSpace k κ}
    (hx : x ∈ cyclePart k κ) : legCount k κ g x = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hx
  rintro _ ⟨D, hD, rfl⟩
  rw [legCount_of, if_neg fun h0 => ?_]
  have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp h0
  exact D.graph.not_hasCycle_of_isEmpty hD

/-- The functional that reads the coefficient of the diagrams without trivalent vertices that
have one leg at each of two sites takes the value `1` on the chord between the two sites. -/
theorem legCount_strandChord (κ : Fin 2 → SiteKind) :
    legCount k κ (fun c => if c = fun _ => 1 then 1 else 0)
      (of k κ (SmallDiagram.strandChord (0 : Fin 2) 1)) = 1 := by
  have h : (SmallDiagram.strandChord (0 : Fin 2) 1).numLegs = fun _ => 1 := by
    funext s
    fin_cases s <;> rfl
  rw [legCount_of, if_pos (by rfl), if_pos h]

end TangleSpace

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (l : List S)
  (κ κ' : S → SiteKind) (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) (hκ : ∀ t, t ∉ l → κ' t = κ t)

/-- The value of the symmetrization map along a list of colours on a diagram: the average of the
reorderings. -/
theorem symmetrization_of (D : TangleDiagram S) :
    symmetrization k l κ κ' hl h hκ (TangleSpace.of k κ D) =
      (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings l).map fun E => TangleSpace.of k κ' E).sum :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- A diagram with at most one leg of every colour of the list is carried by the symmetrization
map to the same diagram, with these legs on the strands. -/
theorem symmetrization_of_of_numLegs_le_one (D : TangleDiagram S)
    (h1 : ∀ s ∈ l, D.numLegs s ≤ 1) :
    symmetrization k l κ κ' hl h hκ (TangleSpace.of k κ D) = TangleSpace.of k κ' D := by
  have h2 : (l.map fun s => ((D.numLegs s).factorial : k)⁻¹) = l.map fun _ => (1 : k) :=
    List.map_congr_left fun s hs => by
      rw [Nat.factorial_eq_one.mpr (h1 s hs), Nat.cast_one, inv_one]
  rw [symmetrization_of, D.reorderings_of_numLegs_le_one l h1, List.map_singleton,
    List.sum_singleton, h2, List.map_const', List.prod_replicate, one_pow, one_smul]

/-- A functional that counts the legs of the diagrams without trivalent vertices takes the same
value on an element of a space of diagrams and on its image under the symmetrization map along
a list of colours. -/
theorem legCount_symmetrization (g : (S → ℕ) → k) (x : TangleSpace k κ) :
    TangleSpace.legCount k κ' g (symmetrization k l κ κ' hl h hκ x) =
      TangleSpace.legCount k κ g x := by
  have hc : (TangleSpace.legCount k κ' g).comp (symmetrization k l κ κ' hl h hκ) =
      TangleSpace.legCount k κ g := by
    refine TangleSpace.hom_ext fun D => ?_
    have hE : ∀ E ∈ D.reorderings l,
        (⇑(TangleSpace.legCount k κ' g) ∘ fun E => TangleSpace.of k κ' E) E =
          if Fintype.card D.V = 0 then g D.numLegs else 0 := by
      intro E hE
      rw [Function.comp_apply, TangleSpace.legCount_of,
        (TangleDiagram.card_of_mem_reorderings hE).1,
        (funext fun s => TangleDiagram.numLegs_of_mem_reorderings hE s : E.numLegs = D.numLegs)]
    have hne : ((l.map fun s => (D.numLegs s).factorial).prod : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (List.prod_ne_zero fun h0 => by
        obtain ⟨s, -, hs⟩ := List.mem_map.mp h0
        exact Nat.factorial_ne_zero _ hs)
    have hinv : (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod =
        ((l.map fun s => (D.numLegs s).factorial).prod : k)⁻¹ := by
      rw [Nat.cast_list_prod, List.map_map, List.prod_inv, List.map_map]
      rfl
    rw [LinearMap.comp_apply, symmetrization_of, map_smul, map_list_sum, List.map_map,
      List.map_congr_left hE, List.map_const', List.sum_replicate, D.length_reorderings,
      TangleSpace.legCount_of, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hinv,
      inv_mul_cancel₀ hne, one_mul]
  exact LinearMap.congr_fun hc x

end Jacobi

end
