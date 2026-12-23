/-
Weight representations of the proofs as representations of the official quantum group.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Dual
import Canon.QuantumGroup.Hopf
import Canon.RingTheory.HopfAlgebra.Representation.Rigid

/-!
# Weight representations as representations of the official quantum group

A weight representation of a root datum, over a field `k` and at a parameter `q` for which no
`q_i = q ^ d i` is its own inverse, is a representation of the official quantum group
`QuantumGroup.Uq k q` whose torus part is indexed by the integral functionals on the weight lattice:
`K γ` is the scalar `q ^ γ(μ)` on the weight space of `μ`.  Tensor products, the unit and duals of
weight representations become those of representations of the official Hopf algebra.

## Main definitions

* `Published2.Links.WeightRepresentation.action`: the action of the official quantum group.
* `Published2.Links.WeightRepresentation.toFDRep`: the functor to the official category of
  finite-dimensional representations.
* `Published2.Links.WeightRepresentation.monoidal`: the functor is monoidal.
* `Published2.Links.WeightRepresentation.dualIso`: the functor carries duals to duals.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open QuantumGroup (Uq)

namespace Published2.Links.WeightRepresentation

universe u v w

variable {I : Type w} {X : Type v} [AddCommGroup X]

/-- A Cartan datum of the proofs as an official one. -/
@[simps]
def cartanDatum (D : Canon.CartanDatum I) : QuantumGroup.CartanDatum I where
  cartan := Matrix.of D.a
  d := D.d
  cartan_diag := D.a_self
  cartan_nonpos _ _ h := D.a_nonpos h
  d_pos := D.d_pos
  symm := D.symmetrizable

variable {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- The lattice data, in Lusztig's sense, of a root datum of the proofs: the torus part is indexed
by the integral functionals on the weight lattice. -/
def latticeDatum : QuantumGroup.LatticeDatum (cartanDatum D) (X →ₗ[ℤ] ℤ) :=
  .ofCoroots _ R.coroot (fun i => (LinearMap.applyₗ (R.root i)).toAddMonoidHom) R.coroot_root

variable {R} {k : Type u} [Field k] {q : kˣ} (V W : Canon.WeightRepresentation R q)

/-- The operator of `K γ`: the scalar `q ^ γ(μ)` on the weight space of `μ`. -/
def torus (γ : X →ₗ[ℤ] ℤ) : Module.End k V.space :=
  V.weightScalar fun μ => ((q ^ γ μ : kˣ) : k)

/-- The value of the operator of `K γ` on a weight vector. -/
theorem torus_apply (γ : X →ₗ[ℤ] ℤ) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    torus V γ v = ((q ^ γ μ : kˣ) : k) • v :=
  V.weightScalar_apply _ hv

/-- The operator of `K i` is that of the multiple `d i` of the simple coroot. -/
theorem torus_root (i : I) : torus V ((latticeDatum R).root i) = V.K i :=
  V.ext_weight fun μ v hv => by
    rw [torus_apply V _ hv, V.K_apply i hv]
    change ((q ^ ((D.d i • R.coroot i) μ) : kˣ) : k) • v = ((q ^ D.d i) ^ R.coroot i μ : kˣ) • v
    rw [LinearMap.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast]
    rfl

/-- The operator of `K i⁻¹` is that of the opposite multiple of the simple coroot. -/
theorem torus_neg_root (i : I) : torus V (-(latticeDatum R).root i) = V.Kinv i :=
  V.ext_weight fun μ v hv => by
    rw [torus_apply V _ hv, V.Kinv_apply i hv]
    change ((q ^ (-((D.d i • R.coroot i) μ)) : kˣ) : k) • v = _
    rw [LinearMap.smul_apply, nsmul_eq_mul, zpow_neg, zpow_mul, zpow_natCast]
    rfl

/-- The quantum Serre elements of the proofs are the official ones. -/
theorem quantumSerre_eq {A : Type*} [Ring A] [Algebra k A] (x : I → A) (i j : I) :
    D.quantumSerre q x i j =
      QuantumGroup.qSerre k (q ^ D.d i) ((cartanDatum D).serreExp i j) (x i) (x j) := by
  simp [QuantumGroup.qSerre, Canon.CartanDatum.quantumSerre, QuantumGroup.CartanDatum.serreExp,
    QuantumGroup.otherQBinom_eq]

/-- The action of the official quantum group on a weight representation over a field. -/
def action (hq : ∀ i, ((q ^ D.d i : kˣ) : k) ≠ (((q ^ D.d i)⁻¹ : kˣ) : k)) :
    Uq k q (latticeDatum R) →ₐ[k] Module.End k V.space :=
  Uq.lift V.E V.F (torus V)
    (V.ext_weight fun μ v hv => by simp [torus_apply V 0 hv])
    (fun γ δ => V.ext_weight fun μ v hv => by
      simp [Module.End.mul_apply, torus_apply V _ hv, smul_smul, zpow_add, mul_comm])
    (fun γ i => V.ext_weight fun μ v hv => by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, torus_apply V _ hv, map_smul,
        torus_apply V γ (V.E_mem i μ v hv), smul_smul, map_add, zpow_add, Units.val_mul]
      rw [mul_comm]
      rfl)
    (fun γ i => V.ext_weight fun μ v hv => by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, torus_apply V _ hv, map_smul,
        torus_apply V γ (V.F_mem i μ v hv), smul_smul]
      rw [map_sub, sub_eq_neg_add, zpow_add, Units.val_mul]
      rfl)
    (fun i => V.ext_weight fun μ v hv => by
      rw [torus_root, torus_neg_root]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        V.E_F_self i μ v hv, V.K_apply i hv, V.Kinv_apply i hv]
      rw [← sub_smul, smul_smul, QuantumGroup.otherQInt_eq, Canon.WeightRepresentation.KValue,
        ← zpow_neg, ← QuantumGroup.sub_inv_mul_qInt]
      exact congrArg (· • v) (inv_mul_cancel_left₀ (sub_ne_zero.2 (hq i)) _).symm)
    (fun i j h => V.E_F_ne i j h)
    (fun i j h => (quantumSerre_eq _ i j).symm.trans (V.serre_E i j h))
    (fun i j h => (quantumSerre_eq _ i j).symm.trans (V.serre_F i j h))

variable (hq : ∀ i, ((q ^ D.d i : kˣ) : k) ≠ (((q ^ D.d i)⁻¹ : kˣ) : k))

/-- The generator `E i` acts by the operator `E i`. -/
@[simp]
theorem action_E (i : I) : action V hq (Uq.E k q _ i) = V.E i :=
  Uq.lift_E ..

/-- The generator `F i` acts by the operator `F i`. -/
@[simp]
theorem action_F (i : I) : action V hq (Uq.F k q _ i) = V.F i :=
  Uq.lift_F ..

/-- The generator `K γ` acts by the operator of `K γ`. -/
@[simp]
theorem action_K (γ : X →ₗ[ℤ] ℤ) : action V hq (Uq.K k q _ γ) = torus V γ :=
  Uq.lift_K ..

variable {V W} in
/-- Morphisms of weight representations commute with the operators of `K γ`. -/
theorem map_torus (f : V ⟶ W) (γ : X →ₗ[ℤ] ℤ) :
    f.toLinearMap ∘ₗ torus V γ = torus W γ ∘ₗ f.toLinearMap :=
  V.ext_weight fun μ v hv => by
    simp [torus_apply V γ hv, torus_apply W γ (f.map_mem μ v hv)]

variable {V W} in
/-- A linear map that commutes with the operators `E i`, `F i` and those of `K γ` commutes with the
action of the quantum group. -/
theorem comp_action (f : V.space →ₗ[k] W.space) (hE : ∀ i, f ∘ₗ V.E i = W.E i ∘ₗ f)
    (hF : ∀ i, f ∘ₗ V.F i = W.F i ∘ₗ f) (hK : ∀ γ, f ∘ₗ torus V γ = torus W γ ∘ₗ f)
    (a : Uq k q (latticeDatum R)) : f ∘ₗ action V hq a = action W hq a ∘ₗ f := by
  induction a using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun v => map_smul f r v
  | E i => rw [action_E, action_E, hE]
  | F i => rw [action_F, action_F, hF]
  | K γ => rw [action_K, action_K, hK]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

/-- Weight representations over a field as finite-dimensional representations of the official
quantum group. -/
def toFDRep : Canon.WeightRepresentation R q ⥤ HopfAlgebra.FDRep k (Uq k q (latticeDatum R)) where
  obj V := { carrier := V.space, ρ := action V hq }
  map f := ⟨f.toLinearMap, comp_action hq f.toLinearMap
    (fun i => LinearMap.ext (f.comm_E i)) (fun i => LinearMap.ext (f.comm_F i)) (map_torus f)⟩

/-- The action of the tensor square of the official quantum group on a tensor product. -/
def actionSq : Uq k q (latticeDatum R) ⊗[k] Uq k q (latticeDatum R) →ₐ[k]
    Module.End k (V.space ⊗[k] W.space) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (action V hq) (action W hq))

/-- The coproduct of the official quantum group, for its structure of an algebra. -/
def comulHom : Uq k q (latticeDatum R) →ₐ[k] Uq k q (latticeDatum R) ⊗[k] Uq k q (latticeDatum R) :=
  Bialgebra.comulAlgHom k _

/-- The coproduct of `E i`. -/
theorem comulHom_E (i : I) : comulHom (Uq.E k q (latticeDatum R) i) =
    Uq.E k q _ i ⊗ₜ[k] Uq.K k q _ ((latticeDatum R).root i) + 1 ⊗ₜ[k] Uq.E k q _ i :=
  ((Uq.uniqueHopfAlgebra k q (latticeDatum R)).default.2.2.2 i).1

/-- The coproduct of `F i`. -/
theorem comulHom_F (i : I) : comulHom (Uq.F k q (latticeDatum R) i) =
    Uq.F k q _ i ⊗ₜ[k] 1 + Uq.K k q _ (-(latticeDatum R).root i) ⊗ₜ[k] Uq.F k q _ i :=
  ((Uq.uniqueHopfAlgebra k q (latticeDatum R)).default.2.2.2 i).2.1

/-- The coproduct of `K γ`. -/
theorem comulHom_K (γ : X →ₗ[ℤ] ℤ) : comulHom (Uq.K k q (latticeDatum R) γ) =
    Uq.K k q _ γ ⊗ₜ[k] Uq.K k q _ γ :=
  ((Uq.uniqueHopfAlgebra k q (latticeDatum R)).default.2.2.1 γ).1

/-- The official quantum group acts on a tensor product of weight representations through its
coproduct. -/
theorem action_tensor :
    action (V ⊗ W) hq = (actionSq V W hq).comp comulHom := by
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_
  · refine (action_E _ hq i).trans ?_
    rw [AlgHom.comp_apply, comulHom_E, map_add]
    refine TensorProduct.ext' fun v w => ?_
    change V.E i v ⊗ₜ W.K i w + v ⊗ₜ W.E i w =
      action V hq _ v ⊗ₜ action W hq _ w + action V hq 1 v ⊗ₜ action W hq _ w
    rw [action_E, action_E, action_K, torus_root, map_one, Module.End.one_apply]
  · refine (action_F _ hq i).trans ?_
    rw [AlgHom.comp_apply, comulHom_F, map_add]
    refine TensorProduct.ext' fun v w => ?_
    change V.F i v ⊗ₜ w + V.Kinv i v ⊗ₜ W.F i w =
      action V hq _ v ⊗ₜ action W hq 1 w + action V hq _ v ⊗ₜ action W hq _ w
    rw [action_F, action_F, action_K, torus_neg_root, map_one, Module.End.one_apply]
  · refine (action_K _ hq γ).trans ?_
    rw [AlgHom.comp_apply, comulHom_K]
    refine V.ext_tensor W fun μ ν v hv w hw => ?_
    refine (torus_apply (V ⊗ W) γ (V.tmul_mem_tensorWeightSpace W hv hw)).trans ?_
    change _ = action V hq _ v ⊗ₜ action W hq _ w
    rw [action_K, action_K, torus_apply V γ hv, torus_apply W γ hw, map_add, zpow_add,
      Units.val_mul]
    exact (TensorProduct.smul_tmul_smul _ _ v w).symm

/-- The counit of the official quantum group, for its structure of an algebra. -/
def counitHom : Uq k q (latticeDatum R) →ₐ[k] k :=
  Bialgebra.counitAlgHom k _

/-- The official quantum group acts on the unit through its counit. -/
theorem action_unit :
    action (𝟙_ (Canon.WeightRepresentation R q)) hq =
      (Algebra.ofId k (Module.End k k)).comp counitHom := by
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_
  · refine (action_E _ hq i).trans ((map_zero (Algebra.ofId k (Module.End k k))).symm.trans ?_)
    exact congrArg _ ((Uq.uniqueHopfAlgebra k q (latticeDatum R)).default.2.2.2 i).2.2.1.symm
  · refine (action_F _ hq i).trans ((map_zero (Algebra.ofId k (Module.End k k))).symm.trans ?_)
    exact congrArg _ ((Uq.uniqueHopfAlgebra k q (latticeDatum R)).default.2.2.2 i).2.2.2.1.symm
  · have h : torus (𝟙_ (Canon.WeightRepresentation R q)) γ = 1 := LinearMap.ext fun r => by
      refine (torus_apply (𝟙_ (Canon.WeightRepresentation R q)) γ
        (Canon.WeightRepresentation.mem_unit_weightSpace_zero R q r)).trans ?_
      rw [map_zero, zpow_zero, Units.val_one]
      exact one_smul k r
    refine (action_K _ hq γ).trans (h.trans ((map_one (Algebra.ofId k (Module.End k k))).symm.trans
      ?_))
    exact congrArg _ ((Uq.uniqueHopfAlgebra k q (latticeDatum R)).default.2.2.1 γ).2.1.symm

/-- The action of the official quantum group on the dual through its antipode. -/
def dualAction : Uq k q (latticeDatum R) →ₐ[k] Module.End k (Module.Dual k V.space) :=
  ((toFDRep hq).obj V).dual.ρ

/-- The official quantum group acts on the dual of a weight representation through its antipode. -/
theorem action_dual : action V.dual hq = dualAction V hq := by
  have hS := (Uq.uniqueHopfAlgebra k q (latticeDatum R)).default.2.2
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_
  · refine (action_E _ hq i).trans (Eq.trans ?_ (congrArg (fun x => (action V hq x).dualMap)
      (hS.2 i).2.2.2.2.1.symm))
    rw [map_neg, map_mul, action_E, action_K, torus_neg_root]
    rfl
  · refine (action_F _ hq i).trans (Eq.trans ?_ (congrArg (fun x => (action V hq x).dualMap)
      (hS.2 i).2.2.2.2.2.symm))
    rw [map_neg, map_mul, action_F, action_K, torus_root]
    rfl
  · refine (action_K _ hq γ).trans (Eq.trans ?_ (congrArg (fun x => (action V hq x).dualMap)
      (hS.1 γ).2.2.symm))
    rw [action_K]
    refine V.dual.ext_weight fun μ φ hφ => V.ext_weight fun ν v hv => ?_
    rw [torus_apply V.dual γ hφ, LinearMap.dualMap_apply, torus_apply V (-γ) hv]
    rcases eq_or_ne ν (-μ) with rfl | h
    · simp
    · simp [V.mem_dualWeightSpace.1 hφ ν h v hv]

/-- The tensor product of weight representations is that of representations of the official quantum
group. -/
def tensorIso : (toFDRep hq).obj V ⊗ (toFDRep hq).obj W ≅ (toFDRep hq).obj (V ⊗ W) :=
  HopfAlgebra.FDRep.isoMk (X := (toFDRep hq).obj V ⊗ (toFDRep hq).obj W)
    (Y := (toFDRep hq).obj (V ⊗ W)) (LinearEquiv.refl k _)
    fun a => (DFunLike.congr_fun (action_tensor V W hq) a).symm

/-- The unit of weight representations is the trivial representation of the official quantum
group. -/
def unitIso : 𝟙_ (HopfAlgebra.FDRep k (Uq k q (latticeDatum R))) ≅
    (toFDRep hq).obj (𝟙_ (Canon.WeightRepresentation R q)) :=
  HopfAlgebra.FDRep.isoMk (X := 𝟙_ (HopfAlgebra.FDRep k (Uq k q (latticeDatum R))))
    (Y := (toFDRep hq).obj (𝟙_ (Canon.WeightRepresentation R q))) (LinearEquiv.refl k _)
    fun a => (DFunLike.congr_fun (action_unit hq) a).symm

/-- The dual of a weight representation is the dual representation of the official quantum group. -/
def dualIso : ((toFDRep hq).obj V).dual ≅ (toFDRep hq).obj V.dual :=
  HopfAlgebra.FDRep.isoMk (X := ((toFDRep hq).obj V).dual)
    (Y := (toFDRep hq).obj V.dual) (LinearEquiv.refl k _)
    fun a => (DFunLike.congr_fun (action_dual V hq) a).symm

/-- Weight representations are a monoidal category of representations of the official quantum
group: the functor is monoidal. -/
@[instance_reducible]
def monoidal : (toFDRep hq : Canon.WeightRepresentation R q ⥤ _).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso hq
      μIso := fun V W => tensorIso V W hq
      μIso_hom_natural_left := fun _ _ =>
        HopfAlgebra.FDRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ =>
        HopfAlgebra.FDRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ =>
        HopfAlgebra.FDRep.Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => HopfAlgebra.FDRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => HopfAlgebra.FDRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl) }

end Published2.Links.WeightRepresentation
