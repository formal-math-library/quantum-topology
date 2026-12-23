/-
The count of the rectangles that avoid some `O`s on monomial generators.
-/
import Canon.Lemmas.Grid.Concordance.PlacementDegree
import Canon.Lemmas.Grid.Torsion.Collapse
import Canon.Lemmas.GridConcordance.Hat.Basis

/-!
# Counts of rectangles on monomial generators

For a set `Z` of columns of a grid diagram the count of the empty rectangles that avoid the `O`s
of `Z` acts on the monomial generators `U^m x`; on the generators free of the variables of `Z` it
is the differential of `C⁻(G)` with these variables set to zero.

## Main definitions

* `GridConcordance.avoidOp`: the count.

## Main results

* `GridConcordance.avoidOp_single`: its value on a generator.
* `GridConcordance.hatDegree_hatLevel_add_single`, `GridConcordance.hatDegree_hatLevel_tgt`: grading
  and level along a variable and along a rectangle.
* `GridConcordance.hatDegree_hatLevel_of_rectOp_ne_zero`, `GridConcordance.mulVar_comp_rectOp`:
  the count of all empty rectangles against the gradings and the variables.
-/

open MonomialGenerators

namespace GridConcordance

open Grid Grid.Diagram

variable {n : ℕ} (G : Diagram n)

/-- The count of the empty rectangles that avoid the `O`s of the columns in `Z`. -/
noncomputable def avoidOp (Z : Finset (Fin n)) : Gens n →ₗ[ZMod 2] Gens n :=
  G.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => ∀ i ∈ Z, r.chain (i, G.O i) = 0)
    RectB.chain

variable {G} {Z : Finset (Fin n)}

/-- The value of the count on a generator. -/
theorem avoidOp_single (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    avoidOp G Z (Finsupp.single (x, m) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if ∀ i ∈ Z, r.rect.chain (i, G.O i) = 0 then
          Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain) (1 : ZMod 2) else 0 := by
  rw [avoidOp, weightedChainOp_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [chainTermOn]

/-- Multiplication by the variable of a column shifts the degrees. -/
theorem hatDegree_hatLevel_add_single (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (j : Fin n) :
    hatDegree G (g.1, g.2 + Pi.single j 1) = hatDegree G g - 2 ∧
      hatLevel G (g.1, g.2 + Pi.single j 1) = hatLevel G g - 1 := by
  simp only [hatDegree, hatLevel, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib,
    Pi.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  constructor <;> ring

/-- **The degrees along a rectangle**, some of whose multiplicities at the `O`s are not
recorded. -/
theorem hatDegree_hatLevel_tgt (r : EmptyRectB n) (m e : Fin n → ℕ) (o : ℤ)
    (he : ∑ i, (e i : ℤ) = ∑ i, r.rect.chain (i, G.O i) - o) :
    hatDegree G (r.tgt, m + e) = hatDegree G (r.src, m) + 2 * o - 1 ∧
      hatLevel G (r.tgt, m + e) =
        hatLevel G (r.src, m) + o - ∑ i, r.rect.chain (i, G.X i) := by
  have h1 := G.maslov_src r
  have h2 := maslovSum_src_sub_tgt G.O r
  have h3 := maslovSum_src_sub_tgt G.X r
  have h4 := G.two_mul_totalAlexander_add r.src
  have h5 := G.two_mul_totalAlexander_add r.tgt
  simp only [hatDegree, hatLevel, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he]
  constructor <;> linarith

/-- The count of all empty rectangles lowers the degree by one and does not raise the level. -/
theorem hatDegree_hatLevel_of_rectOp_ne_zero {p q : Equiv.Perm (Fin n) × (Fin n → ℕ)}
    (h : G.rectOp (ZMod 2) (fun _ => 1) ∅ (Finsupp.single p 1) q ≠ 0) :
    hatDegree G q = hatDegree G p - 1 ∧ hatLevel G q ≤ hatLevel G p := by
  obtain ⟨x, m⟩ := p
  rw [rectOp_empty_single, Finsupp.finsetSum_apply] at h
  obtain ⟨r, hr, hrq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain rfl : r.src = x := (Finset.mem_filter.1 hr).2
  obtain rfl : (r.tgt, m + G.chainExponent r.rect.chain) = q :=
    not_not.1 fun h' => hrq (Finsupp.single_eq_of_ne (Ne.symm h'))
  obtain ⟨e1, e2⟩ := hatDegree_hatLevel_tgt (G := G) r m (G.chainExponent r.rect.chain) 0
    (by simp only [coe_chainExponent_chain, sub_zero])
  have hX : 0 ≤ ∑ i, r.rect.chain (i, G.X i) :=
    Finset.sum_nonneg fun i _ => r.rect.chain_nonneg _
  omega

variable (G) in
/-- The count of all empty rectangles commutes with the variables. -/
theorem mulVar_comp_rectOp (l : Fin n) :
    mulVar (ZMod 2) (Equiv.Perm (Fin n)) l ∘ₗ G.rectOp (ZMod 2) (fun _ => 1) ∅ =
      G.rectOp (ZMod 2) (fun _ => 1) ∅ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) l :=
  G.mulVar_comp_weightedChainOp ∅ _ _ _ l

end GridConcordance
