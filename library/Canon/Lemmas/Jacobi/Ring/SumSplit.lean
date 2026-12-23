/-
The form of a disjoint union of diagrams.
-/
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.Sum

/-!
# The form of a disjoint union

The value of the direction forms makes sense for diagrams with any finite types of vertices and
legs.  On vectors that each move the vertices of one part only, the value of a disjoint union is
the product of the values of the parts: the permutations that move a half-edge to the other part
contribute nothing.

## Main definitions

* `Jacobi.ThinRing.edgeForm`: the value for any types of vertices and legs.

## Main results

* `Jacobi.ThinRing.edgeForm_eq_directionFormValue`
* `Jacobi.ThinRing.edgeForm_map`
* `Jacobi.ThinRing.edgeForm_sum`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold

noncomputable section

namespace Jacobi.ThinRing

open Diagram

variable {V L W M : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]

/-- The value of the product of the direction forms at given positions and vectors. -/
def edgeForm (D : Diagram V L) (T : Finset (HalfEdge V L)) (q : V ⊕ L → Convergence.Space)
    (w : HalfEdge V L → V ⊕ L → Convergence.Space) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ * ∑ σ : Equiv.Perm (HalfEdge V L),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ T,
      solidAngleForm (q (vertexOf (D.pair h)) - q (vertexOf h))
        ![w (σ h) (vertexOf (D.pair h)) - w (σ h) (vertexOf h),
          w (σ (D.pair h)) (vertexOf (D.pair h)) - w (σ (D.pair h)) (vertexOf h)]

/-- For named vertices and legs it is the value of the direction forms. -/
theorem edgeForm_eq_directionFormValue {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s))) (q : Fin t ⊕ Fin s → Convergence.Space)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Convergence.Space) :
    edgeForm D T q w = D.directionFormValue T q w :=
  rfl

/-- The value of renamed vertices and legs. -/
theorem edgeForm_map {e : HalfEdge V L ≃ HalfEdge W M} {φ : V ⊕ L → W ⊕ M}
    (hφ : ∀ h, vertexOf (e h) = φ (vertexOf h)) (D : Diagram V L) (T : Finset (HalfEdge V L))
    (q : W ⊕ M → Convergence.Space) (w : HalfEdge W M → W ⊕ M → Convergence.Space) :
    edgeForm (D.map e) (T.map e.toEmbedding) q w =
      edgeForm D T (q ∘ φ) fun h => w (e h) ∘ φ := by
  simp only [edgeForm, Finset.card_map]
  congr 1
  refine Fintype.sum_equiv e.symm.permCongr _ _ fun σ => ?_
  rw [Finset.prod_map]
  refine congrArg₂ (· * ·) (by simp [Equiv.Perm.sign_permCongr])
    (Finset.prod_congr rfl fun h _ => ?_)
  simp [hφ, Equiv.permCongr_def]

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype W] [DecidableEq W]
  [Fintype M] [DecidableEq M] in
/-- A choice of one half of every edge of each part gives one for the union. -/
theorem isEdgeDirection_sum {D : Diagram V L} {E : Diagram W M} {T : Finset (HalfEdge V L)}
    {T' : Finset (HalfEdge W M)} (hT : D.IsEdgeDirection T) (hT' : E.IsEdgeDirection T') :
    (D.sum E).IsEdgeDirection ((T.disjSum T').map (sumEquiv V W L M).toEmbedding) := by
  intro h
  obtain ⟨h | h, rfl⟩ := (sumEquiv V W L M).surjective h
  · simpa [sum_pair_inl] using hT h
  · simpa [sum_pair_inr] using hT' h

/-- **The value of a union is the product**, when every vector moves the vertices of its own part
only. -/
theorem edgeForm_sum {D : Diagram V L} {E : Diagram W M} {T : Finset (HalfEdge V L)}
    {T' : Finset (HalfEdge W M)} (hT : D.IsEdgeDirection T)
    (q : (V ⊕ W) ⊕ (L ⊕ M) → Convergence.Space)
    (w : HalfEdge (V ⊕ W) (L ⊕ M) → (V ⊕ W) ⊕ (L ⊕ M) → Convergence.Space)
    (hw : ∀ h a, w (sumEquiv V W L M (Sum.inr h)) (Sum.map Sum.inl Sum.inl a) = 0) :
    edgeForm (D.sum E) ((T.disjSum T').map (sumEquiv V W L M).toEmbedding) q w =
      edgeForm D T (q ∘ Sum.map Sum.inl Sum.inl)
          (fun h => w (sumEquiv V W L M (Sum.inl h)) ∘ Sum.map Sum.inl Sum.inl) *
        edgeForm E T' (q ∘ Sum.map Sum.inr Sum.inr)
          (fun h => w (sumEquiv V W L M (Sum.inr h)) ∘ Sum.map Sum.inr Sum.inr) := by
  classical
  set Φ := sumEquiv V W L M
  let F : Equiv.Perm (HalfEdge (V ⊕ W) (L ⊕ M)) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ (T.disjSum T').map Φ.toEmbedding,
      solidAngleForm (q (vertexOf ((D.sum E).pair h)) - q (vertexOf h))
        ![w (σ h) (vertexOf ((D.sum E).pair h)) - w (σ h) (vertexOf h),
          w (σ ((D.sum E).pair h)) (vertexOf ((D.sum E).pair h)) -
            w (σ ((D.sum E).pair h)) (vertexOf h)]
  let ι : Equiv.Perm (HalfEdge V L) × Equiv.Perm (HalfEdge W M) →
      Equiv.Perm (HalfEdge (V ⊕ W) (L ⊕ M)) :=
    fun p => Φ.permCongr (Equiv.Perm.sumCongrHom _ _ p)
  have hι : Function.Injective ι :=
    Φ.permCongr.injective.comp Equiv.Perm.sumCongrHom_injective
  have hzero : ∀ σ, σ ∉ Finset.univ.image ι → F σ = 0 := by
    intro σ hσ
    have hmap : ¬ Set.MapsTo (Φ.permCongr.symm σ) (Set.range Sum.inl) (Set.range Sum.inl) := by
      intro hm
      obtain ⟨p, hp⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      exact hσ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, by simp only [ι, hp, Equiv.apply_symm_apply]⟩)
    simp only [Set.MapsTo, Set.forall_mem_range, not_forall] at hmap
    obtain ⟨h, hh⟩ := hmap
    obtain ⟨k, hk⟩ : ∃ k, σ (Φ (Sum.inl h)) = Φ (Sum.inr k) := by
      rcases hy : Φ.symm (σ (Φ (Sum.inl h))) with k | k
      · exact absurd ⟨k, by simp [Equiv.permCongr_def, hy]⟩ hh
      · exact ⟨k, by rw [← hy, Equiv.apply_symm_apply]⟩
    refine mul_eq_zero_of_right _ ?_
    have hD : ∀ g, (D.sum E).pair (Φ (Sum.inl g)) = Φ (Sum.inl (D.pair g)) := sum_pair_inl D E
    have hv : ∀ g, vertexOf (Φ (Sum.inl g)) = Sum.map Sum.inl Sum.inl (vertexOf g) :=
      vertexOf_sumEquiv_inl
    by_cases hmem : h ∈ T
    · refine Finset.prod_eq_zero (Finset.mem_map_of_mem _ (Finset.inl_mem_disjSum.mpr hmem))
        ((solidAngleForm _).map_coord_zero 0 ?_)
      simp only [Equiv.coe_toEmbedding, Matrix.cons_val_zero, hD, hv, hk, hw, sub_zero]
    · refine Finset.prod_eq_zero (Finset.mem_map_of_mem _ (Finset.inl_mem_disjSum.mpr
        ((hT (D.pair h)).mpr (by rwa [D.pair_pair]))))
        ((solidAngleForm _).map_coord_zero 1 ?_)
      simp only [Equiv.coe_toEmbedding, Matrix.cons_val_one, Matrix.cons_val_fin_one, hD, hv,
        D.pair_pair, hk, hw, sub_zero]
  change ((2 : ℝ) ^ _)⁻¹ * ∑ σ, F σ = _
  rw [← Finset.sum_subset (Finset.subset_univ _) fun σ _ => hzero σ, Finset.sum_image hι.injOn,
    Finset.card_map, Finset.card_disjSum, pow_add, mul_inv, edgeForm, edgeForm,
    Fintype.sum_prod_type, mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
  have happ : ∀ p, ι (σ₁, σ₂) (Φ p) = Φ (Sum.map σ₁ σ₂ p) := fun p => by
    simp [ι, Equiv.permCongr_def]
  simp only [F]
  rw [mul_mul_mul_comm, Finset.prod_map, Finset.prod_disjSum]
  congr 1
  · simp [ι, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  congr 1
  · refine Finset.prod_congr rfl fun h _ => ?_
    have e1 : ∀ g, (D.sum E).pair (Φ (Sum.inl g)) = Φ (Sum.inl (D.pair g)) := sum_pair_inl D E
    have e2 : ∀ g, vertexOf (Φ (Sum.inl g)) = Sum.map Sum.inl Sum.inl (vertexOf g) :=
      vertexOf_sumEquiv_inl
    simp only [Equiv.coe_toEmbedding, e1, e2, happ, Sum.map_inl, Function.comp_apply]
  · refine Finset.prod_congr rfl fun h _ => ?_
    have e1 : ∀ g, (D.sum E).pair (Φ (Sum.inr g)) = Φ (Sum.inr (E.pair g)) := sum_pair_inr D E
    have e2 : ∀ g, vertexOf (Φ (Sum.inr g)) = Sum.map Sum.inr Sum.inr (vertexOf g) :=
      vertexOf_sumEquiv_inr
    simp only [Equiv.coe_toEmbedding, e1, e2, happ, Sum.map_inr, Function.comp_apply]

end Jacobi.ThinRing

end
