/-
The tensor of a Jacobi diagram in a metrised Lie superalgebra.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.UniversalWeight
import Canon.LieSuper.TensorCoeff
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Evaluation
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Contraction

/-!
# The tensor of a Jacobi diagram

The proofs on the Lie weight systems contract a Jacobi diagram with a multilinear form on a
metrised Lie superalgebra.  The result is the official tensor of the diagram paired with the form.

## Main statements

* `Published2.Links.JacobiTensor.lieValue_eq_sum`
-/

open Canon.FiniteType

noncomputable section

namespace Published2.Links.JacobiTensor

variable {X : Skeleton} {C : Type*} (D : Canon.FiniteType.JacobiDiagram X C) {k : ℕ}
  (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)

/-- The official diagram of a Jacobi diagram of the proofs whose univalent vertices are numbered by
`o`. -/
def numbered : Jacobi.Diagram (Fin D.numVertices) (Fin k) where
  pair := (((Equiv.refl _).sumCongr o).trans (D.mate_involutive.toPerm D.mate)).trans
    ((Equiv.refl _).sumCongr o).symm
  pair_pair x := by simp
  pair_ne x h := D.mate_ne (((Equiv.refl _).sumCongr o) x) ((Equiv.symm_apply_eq _).1 h)

/-- The places of the half-edges in a row. -/
def place (n k : ℕ) : Jacobi.HalfEdge (Fin n) (Fin k) ≃ Fin (n * 3 + k) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- The place is the official rank. -/
theorem val_place {n k : ℕ} (x : Jacobi.HalfEdge (Fin n) (Fin k)) :
    (place n k x : ℕ) = Jacobi.Diagram.rank x := by
  rcases x with ⟨v, i⟩ | l
  · simp [place, Jacobi.Diagram.rank, finProdFinEquiv, add_comm]
  · simp [place, Jacobi.Diagram.rank, mul_comm]

/-- The row of the proofs is the official one. -/
theorem rowEquiv_eq : D.rowEquiv o =
    (place D.numVertices k).symm.trans ((Equiv.refl _).sumCongr o) := by
  refine Equiv.ext fun x => ?_
  obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective x <;>
    simp [Canon.FiniteType.JacobiDiagram.rowEquiv, place]

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : Canon.FiniteType.LieSuperalgebra K L} {B : LinearMap.BilinForm K L} {I : Type*} [Fintype I]
  [DecidableEq I]

omit [FiniteDimensional K L] in
/-- The product form at a labelling of the places. -/
theorem blockForm_comp_place_symm (f : MultilinearMap K (fun _ : Fin 3 => L) K) {n : ℕ}
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) (s : Fin n × Fin 3 → L) (a : Fin k → L) :
    blockForm f n Ψ (Sum.elim s a ∘ (place n k).symm) =
      (∏ v, f fun i => s (v, i)) * Ψ a := by
  have h : ∀ v, Sigma.curry (γ := fun _ _ => L) (fun x : Σ _ : Fin n, Fin 3 => s (x.1, x.2)) v =
      fun i => s (v, i) := fun _ => rfl
  simp [blockForm, place, Function.comp_def, h]

/-- **The contractions agree**: the value of a Jacobi diagram at a multilinear form in the proofs is
the sum of the official coefficients of the tensor of the diagram times the values of the form, in
every homogeneous basis. -/
theorem lieValue_eq_sum (hB : g.IsMetric B) (b : (SuperLie.toOfficial g).HomogeneousBasis I)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    D.lieValue g B o Ψ = ∑ a : Fin k → I,
      (SuperLie.toOfficial g).tensorCoeff B b (numbered D o) a * Ψ (b.basis ∘ a) := by
  have h := SuperLie.isMetric_iff.1 hB
  have hG := h.isUnit_det_toMatrix b.basis
  let e := place D.numVertices k
  let π : Equiv.Perm (Fin (D.numVertices * 3 + k)) := (e.symm.trans (numbered D o).pair).trans e
  have hπ : ∀ x, π (π x) = x := fun x => by simp [π]
  have hπ' : ∀ x, π x ≠ x := fun x hx =>
    (numbered D o).pair_ne (e.symm x) (e.eq_symm_apply.2 hx)
  have hw : ∀ i j, π i = j ↔ j ≠ i ∧ s(j, π j) = s(i, π i) := fun i j => by
    rw [Sym2.eq_iff]
    constructor
    · rintro rfl
      exact ⟨hπ' i, Or.inr ⟨rfl, hπ i⟩⟩
    · rintro ⟨h1, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · exact absurd rfl h1
      · rfl
  have hc : IsChordWord fun p => s(p, π p) := fun i =>
    ⟨π i, (hw i _).1 rfl, fun j hj => ((hw i j).2 hj).symm⟩
  have hl : D.lieValue g B o Ψ = contract g.toSuperGrading B (fun p => s(p, π p))
      (blockForm (g.vertexForm B) D.numVertices Ψ) := by
    rw [Canon.FiniteType.JacobiDiagram.lieValue, rowEquiv_eq]
    rfl
  rw [hl, ← contractInBasis_eq_contract (b := b.basis) (p := b.degree) (fun i => b.mem_part i)
    hB.nondegenerate hc, contractInBasis]
  have hi : ∀ i : Fin (D.numVertices * 3 + k) → I, crossingSign K (fun p => s(p, π p))
      (b.degree ∘ i) * ∏ q ∈ chordEnds (fun p => s(p, π p)),
        (LinearMap.BilinForm.toMatrix b.basis B)⁻¹ (i q.1) (i q.2) =
      Jacobi.Diagram.edgeWeight b.degree
        (fun i j => LieSuperalgebraB.casimirMatrix B b.basis i j)
        Jacobi.Diagram.rank (numbered D o).pair (i ∘ e) := fun i => by
    rw [SuperLie.crossingSign_eq_crossSign K hw, SuperLie.prod_chordEnds hw fun x y =>
      (LinearMap.BilinForm.toMatrix b.basis B)⁻¹ (i x) (i y)]
    refine (Jacobi.Diagram.edgeWeight_eq_crossSign_mul Fin.val_injective π hπ hπ' b.degree
      (fun i j => LieSuperalgebraB.casimirMatrix B b.basis i j)
      (fun i j hij => LieSuperalgebraB.casimirMatrix_eq_zero h b.mem_part hG hij) i).symm.trans
      ((Jacobi.Diagram.edgeWeight_comp e _ _ _ _ _).symm.trans ?_)
    congr 1
    · exact funext val_place
    · funext x
      simp [π]
  simp only [hi]
  rw [← ((Equiv.sumArrowEquivProdArrow (Fin D.numVertices × Fin 3) (Fin k) I).symm.trans
    (e.arrowCongr (Equiv.refl I))).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold LieSuperalgebraB.tensorCoeff Jacobi.Diagram.superStateSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (Equiv.sumArrowEquivProdArrow (Fin D.numVertices × Fin 3) (Fin k) I).symm.trans
      (e.arrowCongr (Equiv.refl I)) (s, a) = Sum.elim s a ∘ e.symm := rfl
  rw [h1, Function.comp_assoc, e.symm_comp_self, Function.comp_id, ← Function.comp_assoc,
    Sum.comp_elim, blockForm_comp_place_symm, ← mul_assoc]
  rfl

end Published2.Links.JacobiTensor
