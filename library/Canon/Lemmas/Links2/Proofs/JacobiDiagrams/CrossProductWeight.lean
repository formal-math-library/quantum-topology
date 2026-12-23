/-
The weight of the cross product on trivalent graphs in the two forms.
-/
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.LieSuper.BasisChange
import Canon.Lemmas.LieSuper.RotationEnveloping
import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Lemmas.Links2.Proofs.Jacobi.Trivalent
import Canon.LieSuper.GraphWeightSystem
import Canon.Other.Proofs.FiniteType.Jacobi.BaseChange
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.Weight

/-!
# The weight of the cross product

`Canon.FiniteType.trivalentWeight R` is the linear form on trivalent graphs modulo AS and IHX that
puts the structure constants of the cross product at the vertices and sums over the labellings of
the edges.  It is the weight system `LieSuperalgebraB.graphWeightSystem` of the three-dimensional
Lie algebra with the cross product and the dot product, over every field; the weight system of any
other metrized Lie algebra is a different form.  Over a commutative ring that is in no field the
form is the image of the one over the integers.

## Main statements

* `Published2.Links.JacobiDiagrams.graphWeightSystem_eq_trivalentWeight`: over any field.
* `Published2.Links.JacobiDiagrams.graphWeightSystem_rotation_eq_trivalentWeight`: the rotation
  algebra.
* `Published2.Links.JacobiDiagrams.trivalentWeight_mapCoeff`: the extension of the coefficients.
-/

noncomputable section

open Canon.FiniteType (JacobiDiagram JacobiModule LeggedGraph Skeleton TrivalentSpace cycSign
  trivalentWeight)
open Jacobi (Diagram Space HalfEdge epsilon epsilonInt)

namespace Published2.Links.JacobiDiagrams

/-- The structure constants of the cross product are the alternating tensor on three colours. -/
theorem cycSign_eq_epsilonInt : ∀ a b c : Fin 3, cycSign a b c = epsilonInt a b c := by
  decide

/-- The half-edges of a graph without legs and the ends of the edges of its diagram. -/
def toDiagramEnds {n : ℕ} (D : Diagram (Fin n) Empty) :
    HalfEdge (Fin n) Empty ≃ D.toLegged.toDiagram.Ends :=
  ((Fintype.equivFin (Fin n)).prodCongr (Equiv.refl (Fin 3))).sumCongr
    ((Fintype.equivFin Empty).trans
      (Equiv.emptySum (Σ _ : (Skeleton.circles 0).Component, Fin 0) _).symm)

/-- The two halves of an edge of the graph are the two ends of an edge of its diagram. -/
theorem mate_toDiagramEnds {n : ℕ} (D : Diagram (Fin n) Empty) (x : HalfEdge (Fin n) Empty) :
    D.toLegged.toDiagram.mate (toDiagramEnds D x) = toDiagramEnds D (D.pair x) := by
  show toDiagramEnds D (D.pair ((toDiagramEnds D).symm (toDiagramEnds D x))) = _
  rw [Equiv.symm_apply_apply]

/-- The weight of the diagram of a graph is the state sum of the graph for the alternating
tensor. -/
theorem crossProductWeight_toDiagram {n : ℕ} (D : Diagram (Fin n) Empty) :
    D.toLegged.toDiagram.crossProductWeight = D.stateSum epsilonInt Empty.elim := by
  refine (Fintype.sum_equiv ((toDiagramEnds D).arrowCongr (Equiv.refl (Fin 3))) _ _
    fun σ => ?_).symm
  have h : ∀ x, (toDiagramEnds D).arrowCongr (Equiv.refl (Fin 3)) σ (toDiagramEnds D x) = σ x :=
    fun x => congrArg σ ((toDiagramEnds D).symm_apply_apply x)
  generalize (toDiagramEnds D).arrowCongr (Equiv.refl (Fin 3)) σ = τ at h
  rw [JacobiDiagram.labelWeight]
  refine if_congr (and_congr ?_ ?_) ?_ rfl
  · refine ⟨fun hσ a => ?_, fun hτ x => ?_⟩
    · obtain ⟨x, rfl⟩ := (toDiagramEnds D).surjective a
      rw [mate_toDiagramEnds, h, h, hσ]
    · rw [← h, ← h, ← mate_toDiagramEnds, hτ]
  · refine ⟨fun _ b => ?_, fun _ l => l.elim⟩
    rcases b with ⟨_, i⟩ | i
    · exact i.elim0
    · exact i.elim0
  · refine Fintype.prod_equiv (Fintype.equivFin (Fin n)) _ _ fun v => ?_
    rw [← cycSign_eq_epsilonInt, ← h, ← h, ← h]
    rfl

/-- The state sum of a graph without legs for the negative of a tensor is the same, as the graph has
an even number of vertices. -/
theorem stateSum_neg {R : Type*} [CommRing R] (f : Fin 3 → Fin 3 → Fin 3 → R) {n : ℕ}
    (D : Diagram (Fin n) Empty) :
    D.stateSum (fun a b c => -f a b c) Empty.elim = D.stateSum f Empty.elim := by
  have hn : Even n := ⟨n / 2, by
    have := Canon.FiniteType.TrivalentSpace.two_mul_degree_toDiagram D.toLegged
    rw [Fintype.card_fin] at this
    omega⟩
  refine Finset.sum_congr rfl fun σ _ => if_congr Iff.rfl ?_ rfl
  rw [Diagram.vertexProd, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow,
    one_mul]
  rfl

/-- The state sum does not depend on the name of the empty set of legs. -/
theorem stateSum_relabelLegs {R : Type*} [CommRing R] (f : Fin 3 → Fin 3 → Fin 3 → R) {n : ℕ}
    (D : Diagram (Fin n) Empty) (e : Empty ≃ Fin 0) (c : Fin 0 → Fin 3) :
    (D.relabelLegs e).stateSum f c = D.stateSum f Empty.elim := by
  rw [Diagram.relabelLegs, Diagram.stateSum_map]
  refine Finset.sum_congr rfl fun σ _ => if_congr (and_congr Iff.rfl ?_) rfl rfl
  exact ⟨fun _ l => l.elim, fun _ l => l.elim0⟩

variable (k : Type) [CommRing k] {K : Type*} [Field K] [Algebra k K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L]

/-- The weight of the cross product on trivalent graphs is the weight system of every metrized Lie
algebra over a field with an orthonormal basis of three vectors in which the bracket is the cross
product. -/
theorem graphWeightSystem_eq_trivalentWeight {g : LieSuperalgebraB K L}
    {B : LinearMap.BilinForm K L} (h : g.IsMetrized B) (b : g.HomogeneousBasis (Fin 3))
    (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    (hb : ∀ i j l, B (g.bracket (b.basis i) (b.basis j)) (b.basis l) = epsilon K i j l)
    (x : TrivalentSpace k) :
    g.graphWeightSystem k B (Space.relabelLegs k (Equiv.equivOfIsEmpty Empty (Fin 0))
        (Jacobi.trivalentSpaceEquiv k x)) = algebraMap k K (trivalentWeight k x) := by
  obtain ⟨y, rfl⟩ := (Jacobi.trivalentSpaceEquiv k).symm.surjective x
  rw [AlgEquiv.apply_symm_apply]
  refine LinearMap.congr_fun
    (f := g.graphWeightSystem k B ∘ₗ Space.relabelLegs k (Equiv.equivOfIsEmpty Empty (Fin 0)))
    (g := Algebra.linearMap k K ∘ₗ trivalentWeight k ∘ₗ (Space.trivalentEquiv k).toLinearMap)
    (Space.hom_ext fun n D => ?_) y
  simp only [LinearMap.comp_apply]
  rw [Space.relabelLegs_of]
  have h1 : g.graphWeightSystem k B
      (Space.of k n (D.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0)))) =
        g.tensorCoeff B b (D.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))) Fin.elim0 := by
    unfold LieSuperalgebraB.graphWeightSystem
    rw [LinearMap.comp_apply, LinearMap.proj_apply,
      LieSuperalgebraB.diagramTensor_of_isMetrized k h,
      ← LieSuperalgebraB.sum_tensorCoeff_mul_prod_repr b g.finiteHomogeneousBasis _ Fin.elim0,
      Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [h1, LieSuperalgebraB.tensorCoeff_eq_stateSum g B b hp hB]
  simp only [hb]
  rw [stateSum_relabelLegs, stateSum_neg, AlgEquiv.toLinearMap_apply, ← Diagram.cls_fin,
    Space.trivalentEquiv_cls_eq_mk, Canon.FiniteType.trivalentWeight_mk,
    crossProductWeight_toDiagram, Algebra.linearMap_apply, map_intCast]
  exact Diagram.stateSum_ringHom (Int.castRingHom K) epsilonInt D _

open LieSuperalgebraB.Witness in
/-- Over the integers the weight of the cross product is the weight system of the rotation algebra,
`ℚ³` with the cross product and the dot product. -/
theorem graphWeightSystem_rotation_eq_trivalentWeight (x : TrivalentSpace ℤ) :
    rotation.graphWeightSystem ℤ dotForm (Space.relabelLegs ℤ (Equiv.equivOfIsEmpty Empty (Fin 0))
      (Jacobi.trivalentSpaceEquiv ℤ x)) = trivalentWeight ℤ x := by
  refine (graphWeightSystem_eq_trivalentWeight ℤ isMetrized_rotation_dotForm rotationBasis
    rotationBasis_degree (fun i j => ?_) (fun i j l => ?_) x).trans (by simp)
  · rw [rotationBasis_basis, dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      single_dotProduct, one_mul, Pi.single_apply]
  · rw [rotationBasis_basis, dotForm_apply, rotation_bracket]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [cross_apply, epsilon, epsilonInt]

/-- The weight of the cross product commutes with the extension of the coefficients, so that the one
over the integers determines it over every commutative ring. -/
theorem trivalentWeight_mapCoeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : TrivalentSpace R) :
    trivalentWeight S (JacobiModule.mapCoeff φ x) = φ (trivalentWeight R x) := by
  obtain ⟨r, rfl⟩ : ∃ r, JacobiModule.ofCombination r = x := Submodule.Quotient.mk_surjective _ x
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs => simp [hr, hs]
  | single D c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smulₛₗ, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    refine (congrArg _ (JacobiModule.mapCoeff_mk (P := fun _ => True) φ D.1 D.2)).trans ?_
    exact (Canon.FiniteType.trivalentWeight_mk S D.1).trans ((map_intCast φ _).symm.trans
      (congrArg φ (Canon.FiniteType.trivalentWeight_mk R D.1).symm))

end Published2.Links.JacobiDiagrams
