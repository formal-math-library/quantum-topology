/-
The determinant of the frames on the discs of the spine.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.ProductRatio
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.FrameCoords

/-!
# Chains on the discs of the spine

On the disc across an edge a chain is given by weights on the two nilpotent vectors of the ends
and on the semisimple vector.  The fundamental classes of the cusps, the vertices that are not
chosen and the edges give a basis of these chains, whose squared determinant is the product of
the fourth powers of the areas of the edges.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.sqDet_disc`: this determinant.
-/

noncomputable section

open Finset Equiv Matrix Hyperbolic Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace CuspFrame

variable (F : T.CuspFrame)

open Classical in
/-- The weights on the ends and the edges of the fundamental classes of the cusps, the free
vertices and the edges. -/
def discWeights : T.Cusp ⊕ (F.FreeVertex ⊕ T.Edge) → T.CuspVertex ⊕ T.Edge → ℂ
  | .inl h => Sum.elim (fun v => if CuspVertex.cusp T v = h then 1 else 0) 0
  | .inr (.inl v) => Sum.elim (Pi.single v.1 1) 0
  | .inr (.inr e) => Sum.elim 0 (Pi.single e 1)

open Classical in
/-- These weights are a unimodular change of coordinates. -/
theorem sqDet_discWeights :
    (Matrix.of fun x c => F.discWeights c x).sqDet = 1 := by
  let g : T.Cusp ⊕ F.FreeVertex → T.CuspVertex := Sum.elim F.point Subtype.val
  have hg : Function.Bijective g := by
    constructor
    · rintro (h | v) (h' | v') e <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at e
      · rw [← F.cusp_point h, e, F.cusp_point]
      · exact absurd e (fun c => v'.2 (by rw [← c, F.cusp_point]))
      · exact absurd e (fun c => v.2 (by rw [c, F.cusp_point]))
      · exact congrArg Sum.inr (Subtype.ext e)
    · intro v
      by_cases hv : v = F.point (CuspVertex.cusp T v)
      · exact ⟨.inl _, hv.symm⟩
      · exact ⟨.inr ⟨v, hv⟩, rfl⟩
  let σ : (T.Cusp ⊕ F.FreeVertex) ⊕ T.Edge ≃ T.CuspVertex ⊕ T.Edge :=
    (Equiv.ofBijective g hg).sumCongr (Equiv.refl _)
  let τ : (T.Cusp ⊕ F.FreeVertex) ⊕ T.Edge ≃ T.Cusp ⊕ (F.FreeVertex ⊕ T.Edge) :=
    Equiv.sumAssoc _ _ _
  rw [← sqDet_submatrix _ σ τ, sqDet_eq_sq]
  let low : Matrix F.FreeVertex T.Cusp ℂ :=
    Matrix.of fun v h => if CuspVertex.cusp T v.1 = h then 1 else 0
  have e : (Matrix.of fun x c => F.discWeights c x).submatrix σ τ =
      fromBlocks (fromBlocks 1 0 low 1) 0 0 1 := by
    ext (( h | v) | x) (( h' | v') | y) <;>
      simp [σ, τ, g, low, discWeights, Matrix.one_apply, F.cusp_point, Pi.single_apply,
        Subtype.ext_iff]
    intro c
    exact v'.2 (by rw [← c, F.cusp_point])
  rw [e, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]
  simp

end CuspFrame

namespace Decoration

variable (D : T.Decoration)

/-- The coordinates of the chain of weights on the discs, in the frames of chosen wedges. -/
def discChain (x : T.CuspVertex ⊕ T.Edge → ℂ) (p : T.Edge × Fin 3) : ℂ :=
  D.edgeSection (x ∘ Sum.inl) (x ∘ Sum.inr) (repWedge p.1) p.2

open Classical in
/-- **The determinant of the chains on the discs.** -/
theorem sqDet_disc (hT : T.IsOrientedIdeal) (F : T.CuspFrame) :
    (Matrix.of fun p c => D.discChain (F.discWeights c) p).sqDet =
      (∏ e, D.edgeAreaSq e) ^ 2 := by
  let head : T.Edge → T.CuspVertex := fun e => T.vertexAt (Wedge.corner T (repWedge e))
  let g : T.Edge × Fin 3 → T.CuspVertex ⊕ T.Edge := fun p =>
    ![.inl (head p.1), .inl (CuspVertex.opposite T (head p.1)), .inr p.1] p.2
  have hedge : ∀ e, CuspVertex.edge T (head e) = e := fun e =>
    (Wedge.edgeClass_eq _).symm.trans (edgeClass_repWedge e)
  have hcard : Fintype.card (T.Edge × Fin 3) = Fintype.card (T.CuspVertex ⊕ T.Edge) := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_cuspVertex hT]
    ring
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, hcard⟩
    rintro ⟨e, i⟩ ⟨e', i'⟩ he
    have hne := CuspVertex.opposite_ne hT
    fin_cases i <;> fin_cases i' <;> simp [g] at he ⊢
    · rw [← hedge e, he, hedge]
    · obtain rfl : e = e' := by rw [← hedge e, he, CuspVertex.edge_opposite, hedge]
      exact hne _ he.symm
    · obtain rfl : e = e' := by rw [← hedge e', ← he, CuspVertex.edge_opposite, hedge]
      exact hne _ he
    · rw [← hedge e, ← CuspVertex.edge_opposite, he, CuspVertex.edge_opposite, hedge]
    · exact he
  let A : Matrix (T.Edge × Fin 3) (T.CuspVertex ⊕ T.Edge) ℂ :=
    Matrix.of fun p x => D.discChain (Pi.single x 1) p
  have hexp : ∀ (x : T.CuspVertex ⊕ T.Edge → ℂ) (e : T.Edge), D.edgeSection (x ∘ Sum.inl)
      (x ∘ Sum.inr) (repWedge e) = x (.inl (head e)) •
          sqVec (D.v (repWedge e).1 ((repWedge e).2.1 0)) -
        x (.inl (CuspVertex.opposite T (head e))) •
          sqVec (D.v (repWedge e).1 ((repWedge e).2.1 1)) +
        x (.inr e) • hVec (D.v (repWedge e).1 ((repWedge e).2.1 0))
          (D.v (repWedge e).1 ((repWedge e).2.1 1)) := by
    intro x e
    have h01 : (repWedge e).2.1 0 ≠ (repWedge e).2.1 1 :=
      (repWedge e).2.1.injective.ne (by decide)
    rw [edgeSection, edgeClass_repWedge, cornerWeight, cornerWeight, dif_pos h01,
      dif_pos h01.symm]
    rfl
  have hmul : (Matrix.of fun p c => D.discChain (F.discWeights c) p) =
      A * Matrix.of fun x c => F.discWeights c x := by
    ext ⟨e, i⟩ c
    simp only [Matrix.mul_apply, Matrix.of_apply, A, discChain, hexp, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp [mul_sub, sum_sub_distrib, Pi.single_apply, mul_comm]
  have hA : A.sqDet = (∏ e, D.edgeAreaSq e) ^ 2 := by
    rw [← sqDet_submatrix A (Equiv.refl _) (Equiv.ofBijective g hg), sqDet_eq_sq]
    let M : T.Edge → Matrix (Fin 3) (Fin 3) ℂ := fun e =>
      (Matrix.of ![sqVec (D.v (repWedge e).1 ((repWedge e).2.1 0)),
        -sqVec (D.v (repWedge e).1 ((repWedge e).2.1 1)),
        hVec (D.v (repWedge e).1 ((repWedge e).2.1 0))
          (D.v (repWedge e).1 ((repWedge e).2.1 1))])ᵀ
    have e1 : A.submatrix (Equiv.refl _) (Equiv.ofBijective g hg) =
        (blockDiagonal M).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
      ext ⟨e, i⟩ ⟨e', j⟩
      have hinj : ∀ x y : T.Edge × Fin 3, (g x = g y) ↔ x = y := fun x y => hg.1.eq_iff
      simp only [A, submatrix_apply, Equiv.refl_apply, Equiv.ofBijective_apply, Matrix.of_apply,
        discChain, hexp, Equiv.prodComm_apply, Prod.swap_prod_mk, blockDiagonal_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        show Sum.inl (head e) = g (e, 0) from rfl,
        show Sum.inl (CuspVertex.opposite T (head e)) = g (e, 1) from rfl,
        show Sum.inr e = g (e, 2) from rfl, hinj, Prod.mk.injEq, M, transpose_apply]
      by_cases hee : e = e'
      · subst hee
        fin_cases j <;> simp
      · simp [hee]
    rw [e1, det_submatrix_equiv_self, det_blockDiagonal, ← prod_pow, ← prod_pow]
    refine prod_congr rfl fun e _ => ?_
    have h01 : (repWedge e).2.1 0 ≠ (repWedge e).2.1 1 :=
      (repWedge e).2.1.injective.ne (by decide)
    have he : D.edgeAreaSq e =
        D.w (repWedge e).1 ((repWedge e).2.1 0) ((repWedge e).2.1 1) ^ 2 := by
      conv_lhs => rw [← edgeClass_repWedge e]
      exact D.edgeAreaSq_joinEdge _ h01
    have key : ∀ P Q H : Fin 3 → ℂ, (Matrix.of ![P, -Q, H]).det =
        -(Matrix.of ![P, Q, H]).det := fun P Q H => by
      simp [Matrix.det_fin_three]; ring
    rw [det_transpose, key, det_sqVec_hVec (D.omega_ne _ _ _ h01), he, neg_sq]
    rfl
  rw [hmul, sqDet_mul _ _ hcard ?_, hA, F.sqDet_discWeights, mul_one]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, ← F.card_freeVertex]
  ring

end Decoration

end TuraevViro.GluedTetrahedra

end
