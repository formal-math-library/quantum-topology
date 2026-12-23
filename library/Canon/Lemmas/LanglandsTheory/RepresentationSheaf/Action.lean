import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.PowerRepresentation

/-!
# The action of the points of a power of a group, and changes of frames

A representation of `Gⁿ` gives at every algebra a multiplicative action, natural in the algebra.
Hence changes of frames act functorially: the identity acts trivially, and a composite acts by
the first change extended along the second.

## Main results

* `LanglandsTheory.RepresentationAction.action_mul`, `action_natural`
* `LanglandsTheory.RepresentationAction.frameChange_id`, `frameChange_comp`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory.RepresentationAction

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
  (V : PowerRepresentation k H n) {R S : CommAlgCat.{u} k}

/-- `v ⊗ h` evaluated at the point `g`: `g(h) ⊗ v`. -/
def pointValue (g : HopfAlgebra.Points k H R) : V.carrier ⊗[k] H →ₗ[k] R ⊗[k] V.carrier :=
  (TensorProduct.comm k V.carrier R).toLinearMap ∘ₗ g.1.ofConv.toLinearMap.lTensor V.carrier

/-- `v ⊗ a ⊗ b` evaluated at two points: `g(a) g'(b) ⊗ v`. -/
def pairValue (g g' : HopfAlgebra.Points k H R) :
    (V.carrier ⊗[k] H) ⊗[k] H →ₗ[k] R ⊗[k] V.carrier :=
  (TensorProduct.comm k V.carrier R).toLinearMap ∘ₗ
    (LinearMap.mul' k R ∘ₗ
      TensorProduct.map g.1.ofConv.toLinearMap g'.1.ofConv.toLinearMap).lTensor V.carrier ∘ₗ
      (TensorProduct.assoc k V.carrier H H).toLinearMap

/-- A factor takes `r ⊗ v` to `r` times the value of the coaction of `v` at the point. -/
theorem factorAction_tmul (i : Fin n) (g : HopfAlgebra.Points k H R) (r : R) (v : V.carrier) :
    V.factorAction R i g (r ⊗ₜ[k] v) = r • pointValue V g (V.coact i v) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- Two factors in turn evaluate the twice coacted vector at both points. -/
theorem factorAction_pointValue (i : Fin n) (g g' : HopfAlgebra.Points k H R)
    (t : V.carrier ⊗[k] H) : V.factorAction R i g (pointValue V g' t) =
      pairValue V g g' ((V.coact i).rTensor H t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul w x =>
    rw [show pointValue V g' (w ⊗ₜ[k] x) = g'.1.ofConv x ⊗ₜ[k] w from rfl, factorAction_tmul,
      LinearMap.rTensor_tmul]
    generalize V.coact i w = s
    induction s with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, smul_add, hs, ht]
    | tmul z y => simp [pointValue, pairValue, TensorProduct.smul_tmul', mul_comm]

/-- The unit of a factor acts as the identity. -/
theorem factorAction_one (i : Fin n) : V.factorAction R i 1 = 1 := by
  refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
  have e : pointValue V (1 : HopfAlgebra.Points k H R) =
      (TensorProduct.comm k V.carrier R).toLinearMap ∘ₗ (Algebra.linearMap k R).lTensor V.carrier ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor V.carrier := by
    rw [← LinearMap.lTensor_comp]; rfl
  have h := LinearMap.congr_fun (V.counit i) v
  simp only [LinearMap.comp_apply] at h
  simp [factorAction_tmul, e, h, TensorProduct.smul_tmul']

/-- A factor acts multiplicatively. -/
theorem factorAction_mul (i : Fin n) (g g' : HopfAlgebra.Points k H R) :
    V.factorAction R i (g * g') = V.factorAction R i g * V.factorAction R i g' := by
  refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
  have h := LinearMap.congr_fun (V.coassoc i) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [Module.End.mul_apply, factorAction_tmul, factorAction_tmul, map_smul,
    factorAction_pointValue]
  refine congrArg (r • ·) ?_
  simp only [pairValue, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rw [← LinearMap.comp_apply (f := LinearMap.lTensor _ _), ← LinearMap.lTensor_comp]
  rfl

/-- Different factors commute. -/
theorem factorAction_commute {i j : Fin n} (hij : i ≠ j) (g g' : HopfAlgebra.Points k H R) :
    Commute (V.factorAction R i g) (V.factorAction R j g') := by
  refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
  have h := LinearMap.congr_fun (V.commute hij) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  have swap : pairValue V g g' ∘ₗ (TensorProduct.rightComm k V.carrier H H).toLinearMap =
      pairValue V g' g :=
    TensorProduct.ext_threefold fun z a b => by simp [pairValue, mul_comm]
  simp only [Module.End.mul_apply, factorAction_tmul, map_smul, factorAction_pointValue, h]
  exact congrArg (r • ·) (LinearMap.congr_fun swap _)

/-- The unit of `Gⁿ` acts as the identity. -/
theorem action_one : V.action R 1 = 1 :=
  List.prod_eq_one fun f hf => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact factorAction_one V i

/-- Points of `Gⁿ` act multiplicatively. -/
theorem action_mul (g g' : Fin n → HopfAlgebra.Points k H R) :
    V.action R (g * g') = V.action R g * V.action R g' := by
  simp only [PowerRepresentation.action, List.ofFn_eq_map, Pi.mul_apply, factorAction_mul]
  suffices ∀ l : List (Fin n), l.Nodup →
      (l.map fun i => V.factorAction R i (g i) * V.factorAction R i (g' i)).prod =
        (l.map fun i => V.factorAction R i (g i)).prod *
          (l.map fun i => V.factorAction R i (g' i)).prod from
    this _ (List.nodup_finRange n)
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (V.factorAction R i (g' i)) (l.map fun j => V.factorAction R j (g j)).prod :=
      Commute.list_prod_right _ _ fun f hf => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
        exact factorAction_commute V (fun h => hi (by rwa [h])) _ _
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc]
    rw [← mul_assoc (V.factorAction R i (g' i)), hc.eq, mul_assoc]

/-- A factor is natural in the algebra. -/
theorem factorAction_natural (f : R ⟶ S) (i : Fin n) (g : HopfAlgebra.Points k H R)
    (t : R ⊗[k] V.carrier) : f.hom.toLinearMap.rTensor V.carrier (V.factorAction R i g t) =
      V.factorAction S i (HopfAlgebra.pointsMap k H f.hom g)
        (f.hom.toLinearMap.rTensor V.carrier t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul r v =>
    rw [factorAction_tmul, LinearMap.rTensor_tmul, factorAction_tmul]
    generalize V.coact i v = s
    induction s with
    | zero => simp
    | add s t hs ht => simp only [map_add, smul_add, hs, ht]
    | tmul z y =>
      simp [pointValue, TensorProduct.smul_tmul', HopfAlgebra.pointsMap]

/-- The action is natural in the algebra. -/
theorem action_natural (f : R ⟶ S) (g : Fin n → HopfAlgebra.Points k H R)
    (t : R ⊗[k] V.carrier) : f.hom.toLinearMap.rTensor V.carrier (V.action R g t) =
      V.action S (fun i => HopfAlgebra.pointsMap k H f.hom (g i))
        (f.hom.toLinearMap.rTensor V.carrier t) := by
  simp only [PowerRepresentation.action, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply,
      factorAction_natural, ih]

variable {V}

/-- The identity change of frame takes `v` to `1 ⊗ v`. -/
theorem frameChange_id (o : PowerTorsor k H n) (v : V.carrier) :
    V.frameChange (𝟙 o) v = 1 ⊗ₜ[k] v :=
  LinearMap.congr_fun (action_one V) _

/-- **Changes of frames compose**: the composite takes `v` to the first change of `v`, extended
linearly along the second, `r ⊗ w ↦ f'(r) • g' w`. -/
theorem frameChange_comp {o o' o'' : PowerTorsor k H n} (m : o ⟶ o') (m' : o' ⟶ o'')
    (v : V.carrier) : V.frameChange (m ≫ m') v =
      V.action o''.base m'.elem (m'.base.hom.toLinearMap.rTensor V.carrier (V.frameChange m v)) := by
  change V.action o''.base (m'.elem * (powerGroup k H n).map m'.base m.elem) (1 ⊗ₜ[k] v) =
    V.action o''.base m'.elem (m'.base.hom.toLinearMap.rTensor V.carrier
      (V.action o'.base m.elem (1 ⊗ₜ[k] v)))
  refine Eq.trans ?_ (congrArg (V.action o''.base m'.elem)
    (action_natural V m'.base m.elem (1 ⊗ₜ[k] v))).symm
  refine (LinearMap.congr_fun (action_mul V m'.elem _) _).trans ?_
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  rfl

end LanglandsTheory.RepresentationAction

end
