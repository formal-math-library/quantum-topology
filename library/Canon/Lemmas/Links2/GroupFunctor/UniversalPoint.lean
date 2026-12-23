/-
The coaction of a representation of an affine group scheme by the universal point.
-/
import Canon.Lemmas.Links2.GroupFunctor.ComodAction
import Canon.Published2.GroupFunctor.Rep

/-!
# The action of the universal point

Let `H` be a commutative Hopf algebra over a field `k`.  The universal point of `Spec H` is the
identity of `H`, a point with values in `H`.  Its action on a representation `V` of `Spec H` is a
coaction of `H` on `V`.

* `Published2.GroupFunctor.universalPoint k H`: the universal point.
* `Published2.GroupFunctor.pointAct V R`: the action of the algebra maps `H → R` on `R ⊗ V`.
* `Published2.GroupFunctor.universalCoact V`: the coaction `V → V ⊗ H`.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

noncomputable section

namespace Published2.GroupFunctor

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The universal point of `Spec H`: the identity of `H`. -/
def universalPoint : AffineGroup.Points k H H := AffineGroup.Points.of (AlgHom.id k H)

variable {k H} (V : Rep (AffineGroup.points k H))

/-- The action of the algebra maps from `H` to `R` on `R ⊗ V`. -/
def pointAct (R : Type u) [CommRing R] [Algebra k R] :
    AffineGroup.Points k H R →* Module.End R (R ⊗[k] V) :=
  V.act (CommAlgCat.of k R)

/-- Every point acts through the universal point. -/
theorem pointAct_eq_rTensor {R : Type u} [CommRing R] [Algebra k R] (g : AffineGroup.Points k H R)
    (v : V) : pointAct V R g (1 ⊗ₜ v) =
      g.hom.toLinearMap.rTensor V (pointAct V H (universalPoint k H) (1 ⊗ₜ v)) :=
  V.act_map (CommAlgCat.ofHom g.hom) (universalPoint k H) v

/-- The coaction of `H` on a representation `V` of `Spec H`: the action of the universal point. -/
def universalCoact : V →ₗ[k] V ⊗[k] H :=
  (TensorProduct.comm k H V).toLinearMap ∘ₗ
    (pointAct V H (universalPoint k H)).restrictScalars k ∘ₗ TensorProduct.mk k H V 1

theorem universalCoact_apply (v : V) : universalCoact V v =
    TensorProduct.comm k H V (pointAct V H (universalPoint k H) (1 ⊗ₜ v)) := rfl

/-- The flip of the factors carries a map on the right factor to one on the left factor. -/
theorem lTensor_comm {A B W : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup W] [Module k W] (f : A →ₗ[k] B) (t : A ⊗[k] W) :
    f.lTensor W (TensorProduct.comm k A W t) = TensorProduct.comm k B W (f.rTensor W t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a w => rfl

theorem universalCoact_counit (v : V) :
    (Coalgebra.counit (R := k) (A := H)).lTensor V (universalCoact V v) = v ⊗ₜ[k] (1 : k) := by
  have h := pointAct_eq_rTensor V (1 : AffineGroup.Points k H k) v
  have e : (1 : AffineGroup.Points k H k).hom.toLinearMap = Coalgebra.counit := rfl
  rw [map_one, e, Module.End.one_apply] at h
  rw [universalCoact_apply, lTensor_comm, ← h, comm_tmul]

/-- The universal point acting through the left factor of `H ⊗ H` after the right one. -/
theorem pointAct_includeLeft (t : H ⊗[k] V) :
    TensorProduct.comm k (H ⊗[k] H) V (pointAct V (H ⊗[k] H)
      (AffineGroup.Points.of Algebra.TensorProduct.includeLeft)
        ((Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap.rTensor V t)) =
      TensorProduct.assoc k V H H ((universalCoact V).rTensor H (TensorProduct.comm k H V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul h v =>
    have e : (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap.rTensor V (h ⊗ₜ v) =
        ((1 : H) ⊗ₜ[k] h) • ((1 : H ⊗[k] H) ⊗ₜ[k] v) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [e, map_smul, pointAct_eq_rTensor, comm_tmul, LinearMap.rTensor_tmul, universalCoact_apply]
    induction pointAct V H (universalPoint k H) (1 ⊗ₜ v) using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero, zero_tmul]
    | add x y hx hy => simp only [map_add, smul_add, add_tmul, hx, hy]
    | tmul h' w =>
      rw [LinearMap.rTensor_tmul, smul_tmul', comm_tmul, comm_tmul, assoc_tmul]
      exact congrArg (w ⊗ₜ[k] ·) ((Algebra.TensorProduct.tmul_mul_tmul 1 h' h 1).trans (by
        rw [one_mul, mul_one]))

theorem universalCoact_coassoc (v : V) :
    TensorProduct.assoc k V H H ((universalCoact V).rTensor H (universalCoact V v)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor V (universalCoact V v) := by
  let i₁ : AffineGroup.Points k H (H ⊗[k] H) :=
    AffineGroup.Points.of Algebra.TensorProduct.includeLeft
  let i₂ : AffineGroup.Points k H (H ⊗[k] H) :=
    AffineGroup.Points.of Algebra.TensorProduct.includeRight
  have hi : (i₁ * i₂).hom.toLinearMap = Coalgebra.comul := LinearMap.ext fun x => by
    change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
        (Coalgebra.comul (R := k) x)) = _
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h := pointAct_eq_rTensor V (i₁ * i₂) v
  rw [map_mul, Module.End.mul_apply, pointAct_eq_rTensor V i₂, hi] at h
  rw [universalCoact_apply V v, ← pointAct_includeLeft, lTensor_comm]
  exact congrArg (TensorProduct.comm k (H ⊗[k] H) V) h

/-- A morphism of representations commutes with the coactions. -/
theorem universalCoact_hom {V W : Rep (AffineGroup.points k H)} (f : V ⟶ W) (v : V) :
    universalCoact W (f.1 v) = f.1.rTensor H (universalCoact V v) := by
  have h : pointAct W H (universalPoint k H) (f.1.baseChange H (1 ⊗ₜ v)) =
      f.1.baseChange H (pointAct V H (universalPoint k H) (1 ⊗ₜ v)) :=
    LinearMap.congr_fun (f.2 (CommAlgCat.of k H) (universalPoint k H)) (1 ⊗ₜ v)
  rw [LinearMap.baseChange_tmul] at h
  rw [universalCoact_apply, universalCoact_apply, h]
  induction pointAct V H (universalPoint k H) (1 ⊗ₜ v) using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a w => rfl

/-- Every point acts through the coaction. -/
theorem comm_lTensor_universalCoact {R : Type u} [CommRing R] [Algebra k R]
    (g : AffineGroup.Points k H R) (v : V) :
    TensorProduct.comm k V R (g.hom.toLinearMap.lTensor V (universalCoact V v)) =
      pointAct V R g (1 ⊗ₜ v) := by
  rw [universalCoact_apply, lTensor_comm, ← pointAct_eq_rTensor]
  exact (TensorProduct.comm k R V).symm_apply_apply _

/-- The universal point acts on a comodule by the coaction. -/
theorem comm_comodHom_universalPoint (M : Comod.{u, u, u} k H) (m : M) :
    TensorProduct.comm k H M (comodHom M H (universalPoint k H) (1 ⊗ₜ m)) = M.coact m := by
  have h : (universalPoint k H).hom.toLinearMap = LinearMap.id := rfl
  rw [comodHom_apply, h, LinearMap.lTensor_id, LinearMap.id_apply]
  exact (TensorProduct.comm k M H).symm_apply_apply _

end Published2.GroupFunctor
