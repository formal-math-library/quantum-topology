import Canon.QuantumGroup.LusztigRepDual
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The linear maps and the algebras underlying `Rep_q(G)`

## Main results

* `FurtherNotions.ModuliAlgebra.ofFree V`: an object of finite rank, as a locally finite-dimensional
  one, with its dual.
* `FurtherNotions.ModuliAlgebra.Carrier X`: the `k`-algebra that underlies an algebra object.
-/

universe u

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- The linear map under a morphism of `Rep_q(G)`. -/
abbrev lin {X Y : LocallyFiniteLusztigRep G k q} (f : X ⟶ Y) : X.obj.V →ₗ[k] Y.obj.V :=
  f.hom.1

/-- A morphism of `Rep_q(G)` is determined by its linear map. -/
theorem lin_ext {X Y : LocallyFiniteLusztigRep G k q} {f g : X ⟶ Y} (h : lin f = lin g) : f = g :=
  ObjectProperty.hom_ext _ (LusztigRep.hom_ext h)

/-- An object of finite rank is locally finite-dimensional. -/
theorem isLocallyFiniteDim_free (V : FreeLusztigRep G k q) :
    LusztigRep.isLocallyFiniteDim G k q V.obj := fun v =>
  ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top,
    by simp only [top_inf_eq, V.obj.iSup_weight, le_refl]⟩

/-- An object of finite rank, as a locally finite-dimensional one. -/
def ofFree (V : FreeLusztigRep G k q) : LocallyFiniteLusztigRep G k q :=
  ⟨V.obj, isLocallyFiniteDim_free V⟩

/-- A morphism of objects of finite rank, between the locally finite-dimensional objects. -/
def ofFreeHom {V W : FreeLusztigRep G k q} (f : V ⟶ W) : ofFree V ⟶ ofFree W :=
  ObjectProperty.homMk f.hom

/-- Objects of finite rank that are dual to each other are dual as locally finite-dimensional
ones. -/
@[instance_reducible]
def exactPairingOfFree (X Y : FreeLusztigRep G k q) [ExactPairing X Y] :
    ExactPairing (ofFree X) (ofFree Y) where
  coevaluation' := ObjectProperty.homMk (η_ X Y).hom
  evaluation' := ObjectProperty.homMk (ε_ X Y).hom
  coevaluation_evaluation' := ObjectProperty.hom_ext _
    (congrArg InducedCategory.Hom.hom (ExactPairing.coevaluation_evaluation X Y) :)
  evaluation_coevaluation' := ObjectProperty.hom_ext _
    (congrArg InducedCategory.Hom.hom (ExactPairing.evaluation_coevaluation X Y) :)

instance hasRightDualOfFree (V : FreeLusztigRep G k q) : HasRightDual (ofFree V) where
  rightDual := ofFree (Vᘁ)
  exact := exactPairingOfFree V (Vᘁ)

/-- The dual space, as a dual of an object of finite dimension. -/
@[instance_reducible]
def standardDual (V : LocallyFiniteLusztigRep G k q) [Module.Finite k V.obj.V] : HasRightDual V :=
  hasRightDualOfFree ⟨V.obj, ‹_›, Module.Free.of_divisionRing k _⟩

section Mon

variable (X : LocallyFiniteLusztigRep G k q) [MonObj X]

/-- The ring on the module of an algebra object of `Rep_q(G)`. -/
@[instance_reducible]
def monRing : Ring X.obj.V :=
  { (inferInstance : AddCommGroup X.obj.V) with
    one := lin η[X] (1 : k)
    mul := fun v w => lin μ[X] (v ⊗ₜ[k] w : X.obj.V ⊗[k] X.obj.V)
    one_mul := fun v => (LinearMap.congr_fun (congrArg lin (MonObj.one_mul X))
      ((1 : k) ⊗ₜ[k] v : k ⊗[k] X.obj.V)).trans (one_smul k v)
    mul_one := fun v => (LinearMap.congr_fun (congrArg lin (MonObj.mul_one X))
      (v ⊗ₜ[k] (1 : k) : X.obj.V ⊗[k] k)).trans (one_smul k v)
    mul_assoc := fun v w z => LinearMap.congr_fun (congrArg lin (MonObj.mul_assoc X))
      (v ⊗ₜ[k] w ⊗ₜ[k] z : (X.obj.V ⊗[k] X.obj.V) ⊗[k] X.obj.V)
    left_distrib := fun v w z => by
      change lin μ[X] (v ⊗ₜ[k] (w + z) : X.obj.V ⊗[k] X.obj.V) = _
      rw [TensorProduct.tmul_add]
      exact map_add (lin μ[X]) _ _
    right_distrib := fun v w z => by
      change lin μ[X] ((v + w) ⊗ₜ[k] z : X.obj.V ⊗[k] X.obj.V) = _
      rw [TensorProduct.add_tmul]
      exact map_add (lin μ[X]) _ _
    zero_mul := fun v => by
      change lin μ[X] ((0 : X.obj.V) ⊗ₜ[k] v : X.obj.V ⊗[k] X.obj.V) = _
      rw [TensorProduct.zero_tmul]
      exact map_zero (lin μ[X])
    mul_zero := fun v => by
      change lin μ[X] (v ⊗ₜ[k] (0 : X.obj.V) : X.obj.V ⊗[k] X.obj.V) = _
      rw [TensorProduct.tmul_zero]
      exact map_zero (lin μ[X]) }

/-- The algebra on the module of an algebra object of `Rep_q(G)`. -/
@[instance_reducible]
def monAlgebra : @Algebra k X.obj.V _ (monRing X).toSemiring :=
  letI := monRing X
  Algebra.ofModule
    (fun r v w => by
      change lin μ[X] ((r • v) ⊗ₜ[k] w : X.obj.V ⊗[k] X.obj.V) = _
      rw [← TensorProduct.smul_tmul']
      exact map_smul (lin μ[X]) _ _)
    (fun r v w => by
      change lin μ[X] (v ⊗ₜ[k] (r • w) : X.obj.V ⊗[k] X.obj.V) = _
      rw [TensorProduct.tmul_smul]
      exact map_smul (lin μ[X]) _ _)

/-- The algebra underlying an algebra object of `Rep_q(G)`. -/
@[implicit_reducible]
def Carrier : Type u := X.obj.V

instance : Ring (Carrier X) := monRing X

instance : Algebra k (Carrier X) := monAlgebra X

/-- The product of the underlying algebra. -/
theorem mul_def (a b : Carrier X) : a * b = lin μ[X] (a ⊗ₜ[k] b : X.obj.V ⊗[k] X.obj.V) := rfl

/-- The unit of the underlying algebra. -/
theorem one_def : (1 : Carrier X) = lin η[X] (1 : k) := rfl

end Mon

end FurtherNotions.ModuliAlgebra

end
