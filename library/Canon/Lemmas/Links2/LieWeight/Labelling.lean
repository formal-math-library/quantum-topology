import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Published2.LieWeight.WeightSystem

/-!
# The weight systems of a metrized Lie algebra as sums over labellings

The value of a Jacobi diagram is a sum over the labellings of its half-edges by the vectors of a
basis.  In an orthonormal basis only the labellings count for which both halves of every edge have
the same label.
-/

noncomputable section

namespace Published2.LieWeight

open Jacobi Jacobi.Diagram LieSuperalgebraB

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {B : LinearMap.BilinForm R g} {b : Module.Basis ι R g}

/-- The universal weight system on the class of a diagram. -/
theorem universal_of (hs : B.IsSymm) (hi : B.lieInvariant g)
    (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det) (D : TangleDiagram Unit) :
    universal B hs hi b hb (TangleSpace.of R _ D) =
      UniversalEnvelopingAlgebra.mkAlgHom R g (tensor B b D) := by
  unfold universal
  exact TangleSpace.lift_of _ _ _ _ _ _ D

/-- The weight system of open diagrams on the class of a diagram. -/
theorem symmetric_of (hs : B.IsSymm) (hi : B.lieInvariant g)
    (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det) (D : TangleDiagram Unit) :
    symmetric B hs hi b hb (TangleSpace.of R _ D) =
      SymmetricAlgebra.algHom R g (tensor B b D) := by
  unfold symmetric
  exact TangleSpace.lift_of _ _ _ _ _ _ D

/-- The weight of a labelling of the half-edges of a diagram: the coefficients of the tensor dual to
the form on the edges, times minus the structure constants at the trivalent vertices. -/
def labellingWeight (B : LinearMap.BilinForm R g) (b : Module.Basis ι R g) (D : TangleDiagram Unit)
    (l : HalfEdge D.V D.L → ι) : R :=
  edgeWeight (fun _ => 0) (casimirMatrix B b) (listRank (Fintype.equivFin D.V) (D.legs ()))
      D.graph.pair l *
    ∏ v : D.V, -B ⁅b (l (Sum.inl (v, 0))), b (l (Sum.inl (v, 1)))⁆ (b (l (Sum.inl (v, 2))))

variable {A : Type*} [Ring A] [Algebra R A] (Φ : TensorAlgebra R g →ₐ[R] A)
  (hm : (LieSuper.ofLieAlgebra R g).IsMetrized B)
  (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)

include hm hb in
/-- The image of the tensor of a diagram as a sum over the labellings of the half-edges. -/
theorem map_tensor_eq_sum (D : TangleDiagram Unit) :
    Φ (tensor B b D) = ∑ l : HalfEdge D.V D.L → ι,
      labellingWeight B b D l •
        ((D.legs ()).map fun x => Φ (TensorAlgebra.ι R (b (l (Sum.inr x))))).prod := by
  let : Module Rᵐᵒᵖ A := Module.compHom A ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  refine TrivSqZeroExt.inr_injective (R := R) ?_
  rw [inr_map_tensor Φ hm hb, TrivSqZeroExt.inr_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : edgeWeight (fun _ => 0) (extEdge A B b)
      (listRank (Fintype.equivFin D.V) (D.legs ())) D.graph.pair l *
        ∏ v : D.V, extVertex A B b (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2))) =
      TrivSqZeroExt.inlHom R A (labellingWeight B b D l) := by
    simp only [labellingWeight, edgeWeight, koszul, extEdge, extVertex, map_mul, map_prod,
      apply_ite (TrivSqZeroExt.inlHom R A), map_neg, map_one]
  rw [h1, extWord, List.map_map]
  exact TrivSqZeroExt.inl_mul_inr _ _

include hm hb in
/-- The weight of a labelling does not depend on the order of the legs. -/
theorem labellingWeight_setLegs (D : TangleDiagram Unit) {p : List D.L} (hp : p.Perm (D.legs ()))
    (l : HalfEdge D.V D.L → ι) :
    labellingWeight B b (D.setLegs () p) l = labellingWeight B b D l := by
  have hp' : (D.setLegs () p).legs () = p := by
    change Function.update D.legs () (D.reorder () p) () = p
    rw [Function.update_self, D.reorder_of_perm hp]
  have hc : ∀ (s t : HalfEdge D.V D.L → ℕ), koszul R s t (fun _ => 0) = 1 := fun s t =>
    Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => if_neg (by simp)
  unfold labellingWeight
  refine congrArg (· * _) ?_
  rw [hp']
  refine (edgeWeight_reorder (listRank_injective (Fintype.equivFin D.V) D.mem_legs_unit)
      (listRank_injective _ fun l => hp.mem_iff.2 (D.mem_legs_unit l)) D.graph.pair D.graph.pair_pair
      D.graph.pair_ne (fun _ => 0) (casimirMatrix B b) (fun i j hij => absurd rfl hij)
      (casimirMatrix_symm hm (p := fun _ => 0) (fun i => by simp [LieSuper.ofLieAlgebra]) hb) l).trans
    ?_
  rw [hc, one_mul]

/-- In an orthonormal basis a labelling counts if both halves of every edge have the same label, and
its weight is the product over the trivalent vertices of minus the structure constants. -/
theorem labellingWeight_of_orthonormal (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (D : TangleDiagram Unit) (l : HalfEdge D.V D.L → ι) :
    labellingWeight B b D l = if D.graph.IsColoring l then
      vertexProd (fun i j k => -B ⁅b i, b j⁆ (b k)) l else 0 := by
  have hΩ : casimirMatrix B b = 1 := by
    have h : LinearMap.BilinForm.toMatrix b B = 1 := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, hB, Matrix.one_apply]
    rw [casimirMatrix, h, inv_one]
  have hr := listRank_injective (Fintype.equivFin D.V) D.mem_legs_unit
  unfold labellingWeight edgeWeight
  rw [hΩ, show koszul R _ _ (fun x => (fun _ : ι => (0 : ZMod 2)) (l x)) = 1 from
    Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => if_neg (by simp), one_mul]
  split_ifs with hc
  · rw [Finset.prod_eq_one fun x _ => by rw [hc x, Matrix.one_apply_eq, ite_self], one_mul]
    rfl
  · obtain ⟨x, hx⟩ := not_forall.mp hc
    refine mul_eq_zero_of_left ?_ _
    rcases lt_or_gt_of_ne fun e => D.graph.pair_ne x (hr e) with h | h
    · refine Finset.prod_eq_zero (Finset.mem_univ (D.graph.pair x)) ?_
      rw [D.graph.pair_pair, if_pos h, Matrix.one_apply_ne hx]
    · refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [if_pos h, Matrix.one_apply_ne (Ne.symm hx)]

end Published2.LieWeight
