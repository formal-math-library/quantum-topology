/-
Linear forms act through a point by maps that commute with the commuting points.
-/
import Canon.Published2.GroupFunctor.DualAction

/-!
# Linear forms and commuting points

Let `V` be a representation of a group functor `G` over a commutative ring.  If the points `w` of
`G(U)` and `h` of `G(S)` commute over `U ⊗ S`, then the linear forms on `U` act through `w` by
linear maps of `V` that commute with `h`.

* `Published2.GroupFunctor.dualAction_comm`: this statement.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor

variable {k : Type u} [CommRing k]

/-- The contraction of `U ⊗ S` with a linear form on `U`. -/
def contract {U : Type u} [CommRing U] [Algebra k U] (S : Type u) [CommRing S] [Algebra k S]
    (l : Module.Dual k U) : U ⊗[k] S →ₗ[k] S :=
  (TensorProduct.lid k S).toLinearMap ∘ₗ l.rTensor S

theorem contract_tmul {U S : Type u} [CommRing U] [Algebra k U] [CommRing S] [Algebra k S]
    (l : Module.Dual k U) (x : U) (s : S) : contract S l (x ⊗ₜ s) = l x • s := by
  rw [contract, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  exact TensorProduct.lid_tmul _ _

theorem contract_mul_one_tmul {U S : Type u} [CommRing U] [Algebra k U] [CommRing S] [Algebra k S]
    (l : Module.Dual k U) (t : U ⊗[k] S) (s : S) :
    contract S l (t * 1 ⊗ₜ s) = contract S l t * s := by
  induction t using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | tmul x s' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, contract_tmul, contract_tmul, smul_mul_assoc]

/-- The linear forms on `U` act through a point of `G(U)` by linear maps that commute with the
points that commute with it. -/
theorem dualAction_comm {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V : Rep G) {U S : CommAlgCat.{u} k}
    (w : G.obj U) (h : G.obj S)
    (hwh : Commute
      ((G.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] S))).hom w)
      ((G.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[k] U ⊗[k] S))).hom h))
    (l : Module.Dual k U) : V.act S h ∘ₗ (V.dualAction w l).baseChange S =
      (V.dualAction w l).baseChange S ∘ₗ V.act S h := by
  let T : CommAlgCat.{u} k := CommAlgCat.of k (U ⊗[k] S)
  let i₁ : U ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let i₂ : S ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let c : T ⊗[k] V →ₗ[k] S ⊗[k] V := (contract S l).rTensor V
  have e : ∀ (R : CommAlgCat.{u} k) (r : R) (v : V), (r ⊗ₜ[k] v : R ⊗[k] V) = r • (1 ⊗ₜ v) :=
    fun R r v => by rw [smul_tmul', smul_eq_mul, mul_one]
  have hc : ∀ z : T ⊗[k] V, c (V.act T ((G.map i₂).hom h) z) = V.act S h (c z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t v =>
      have ec : c (t ⊗ₜ v) = contract S l t • (1 ⊗ₜ v) := e S (contract S l t) v
      rw [ec, e T t v, LinearMap.map_smul (V.act T _), LinearMap.map_smul (V.act S h), V.act_map i₂]
      induction V.act S h (1 ⊗ₜ v) using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]
      | tmul s w => exact congrArg (· ⊗ₜ w) (contract_mul_one_tmul l t s)
  have hd : ∀ t : S ⊗[k] V, c (V.act T ((G.map i₁).hom w) (i₂.hom.toLinearMap.rTensor V t)) =
      (V.dualAction w l).baseChange S t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s v =>
      have e2 : i₂.hom.toLinearMap.rTensor V (s ⊗ₜ v) =
          ((1 : U) ⊗ₜ[k] s : T) • ((1 : T) ⊗ₜ[k] v) := e T _ v
      rw [e2, map_smul, V.act_map i₁, LinearMap.baseChange_tmul]
      change _ = s ⊗ₜ[k] (TensorProduct.lid k V (l.rTensor V (V.act U w (1 ⊗ₜ v))))
      induction V.act U w (1 ⊗ₜ v) using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero, tmul_zero]
      | add x y hx hy => simp only [map_add, smul_add, tmul_add, hx, hy]
      | tmul x v' =>
        have e3 : contract S l ((1 : U) ⊗ₜ[k] s * x ⊗ₜ[k] 1) = l x • s := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, contract_tmul]
        refine (congrArg (· ⊗ₜ[k] v') e3).trans ?_
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_tmul]
  refine hom_ext_one_tmul fun v => ?_
  have e1 : i₂.hom.toLinearMap.rTensor V (1 ⊗ₜ v) = (1 : T) ⊗ₜ[k] v :=
    congrArg (· ⊗ₜ[k] v) (map_one i₂.hom)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hd, ← hd, ← hc, e1, ← V.act_map i₂,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  exact congrArg (fun g => c (V.act T g (1 ⊗ₜ v))) hwh.eq.symm

end Published2.GroupFunctor
