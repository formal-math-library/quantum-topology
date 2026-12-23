/-
Elements, linear forms and linear endomorphisms of a finite-dimensional Hopf algebra as morphisms
of its Hopf object.
-/
import Canon.Hopf.FGObject
import Canon.Hopf.Integral

/-!
# Vectors, forms and endomorphisms of the Hopf object of a Hopf algebra

Let `A` be a finite-dimensional Hopf algebra over a field `k` and `Hopf.fgObject k A` the Hopf
object of the category of finite-dimensional vector spaces which it defines. An element of `A`
is a vector of the Hopf object (`Hopf.fgVector`), a linear form on `A` is a form on it
(`Hopf.fgForm`), and a linear endomorphism of `A` is an endomorphism (`Hopf.fgEnd`). Every
vector and every form arises so, once. The endomorphisms of the unit object are the scalars.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

universe u

namespace Hopf

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- The vector of the Hopf object of `A` attached to an element `a` of `A`: the linear map
`k → A` which sends `1` to `a`. -/
noncomputable def fgVector (a : A) : 𝟙_ (FGModuleCat.{u} k) ⟶ (Hopf.fgObject k A).X :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton k A a)

/-- The form on the Hopf object of `A` attached to a linear form on `A`. -/
noncomputable def fgForm (f : A →ₗ[k] k) : (Hopf.fgObject k A).X ⟶ 𝟙_ (FGModuleCat.{u} k) :=
  FGModuleCat.ofHom f

/-- The endomorphism of the Hopf object of `A` attached to a linear endomorphism of `A`. -/
noncomputable def fgEnd (f : A →ₗ[k] A) : End (Hopf.fgObject k A).X :=
  FGModuleCat.ofHom f

/-- A form applied to a vector is a scalar: `f(a)` times the identity of the unit object. -/
theorem fgVector_comp_fgForm (a : A) (f : A →ₗ[k] k) :
    fgVector a ≫ fgForm f = (f a) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  ext : 1
  refine LinearMap.ext_ring ?_
  change f ((1 : k) • a) = f a • (1 : k)
  simp

/-- An endomorphism applied to the vector of `a` is the vector of its value at `a`. -/
theorem fgVector_comp_fgEnd (a : A) (f : A →ₗ[k] A) :
    fgVector a ≫ fgEnd f = fgVector (f a) := by
  ext : 1
  refine LinearMap.ext_ring ?_
  change f ((1 : k) • a) = (1 : k) • f a
  simp

/-- A form after an endomorphism is the form of the composite linear map. -/
theorem fgEnd_comp_fgForm (f : A →ₗ[k] A) (g : A →ₗ[k] k) :
    fgEnd f ≫ fgForm g = fgForm (g ∘ₗ f) := rfl

/-- The product of two endomorphisms of the Hopf object of `A`, in its ring of endomorphisms, is
the endomorphism of the composite of the linear maps. -/
theorem fgEnd_mul (f g : A →ₗ[k] A) : fgEnd f * fgEnd g = fgEnd (f ∘ₗ g) := rfl

/-- The endomorphism of the identity map is the unit of the ring of endomorphisms. -/
theorem fgEnd_id : fgEnd (LinearMap.id : A →ₗ[k] A) = 1 := rfl

/-- The powers of the endomorphism of a linear map are the endomorphisms of its powers. -/
theorem fgEnd_pow (f : A →ₗ[k] A) (n : ℕ) : fgEnd f ^ n = fgEnd (f ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ih, fgEnd_mul]; rfl

/-- The inverse, in the ring of endomorphisms, of the endomorphism of a linear automorphism is
the endomorphism of the inverse automorphism. -/
theorem ringInverse_fgEnd (e : A ≃ₗ[k] A) :
    Ring.inverse (fgEnd e.toLinearMap) = fgEnd e.symm.toLinearMap := by
  have h1 : fgEnd e.symm.toLinearMap * fgEnd e.toLinearMap = 1 := by
    rw [fgEnd_mul, ← fgEnd_id]
    congr 1
    ext x
    simp
  have h2 : fgEnd e.toLinearMap * fgEnd e.symm.toLinearMap = 1 := by
    rw [fgEnd_mul, ← fgEnd_id]
    congr 1
    ext x
    simp
  exact Ring.inverse_unit (Units.mk _ _ h2 h1)

/-- The vector of an element determines the element. -/
theorem fgVector_injective : Function.Injective (fgVector (k := k) (A := A)) := by
  intro a b h
  have h2 := congrArg (fun f => f.hom.hom (1 : k)) h
  change (1 : k) • a = (1 : k) • b at h2
  simpa using h2

/-- The form of a linear form determines the linear form. -/
theorem fgForm_injective : Function.Injective (fgForm (k := k) (A := A)) := fun _ _ h =>
  congrArg (fun f => f.hom.hom) h

/-- Every vector of the Hopf object of `A` is the vector of an element of `A`. -/
theorem exists_eq_fgVector (x : 𝟙_ (FGModuleCat.{u} k) ⟶ (Hopf.fgObject k A).X) :
    ∃ a : A, x = fgVector a := by
  refine ⟨x.hom.hom (1 : k), ?_⟩
  ext : 1
  refine LinearMap.ext_ring ?_
  change x.hom.hom (1 : k) = (1 : k) • x.hom.hom (1 : k)
  rw [one_smul]

/-- Every form on the Hopf object of `A` is the form of a linear form on `A`. -/
theorem exists_eq_fgForm (f : (Hopf.fgObject k A).X ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    ∃ g : A →ₗ[k] k, f = fgForm g :=
  ⟨f.hom.hom, rfl⟩

/-- In the category of finite-dimensional vector spaces over `k`, the endomorphisms of the unit
object are the scalars: `a ↦ a • 𝟙` is a bijection from `k`. -/
theorem smul_id_tensorUnit_bijective :
    Function.Bijective fun a : k => a • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  constructor
  · intro a b h
    have h2 := congrArg (fun f => f.hom.hom (1 : k)) h
    change a • (1 : k) = b • (1 : k) at h2
    simpa using h2
  · intro f
    refine ⟨f.hom.hom (1 : k), ?_⟩
    ext : 1
    refine LinearMap.ext_ring ?_
    change f.hom.hom (1 : k) • (1 : k) = f.hom.hom (1 : k)
    simp

/-- A linear form `f` on `A` is a right integral on `A` exactly when the form of `f` satisfies
the law `(f ⊗ id) ∘ Δ = η ∘ f` of a right integral on the Hopf object of `A`. -/
theorem comul_fgForm_whiskerRight_iff (f : A →ₗ[k] k) :
    Δ[(fgObject k A).X] ≫ fgForm f ▷ (fgObject k A).X ≫ (λ_ (fgObject k A).X).hom =
      fgForm f ≫ η[(fgObject k A).X] ↔ IsRightIntegralOn k f := by
  constructor
  · intro h x
    have h2 := congrArg (fun g => g.hom.hom x) h
    change TensorProduct.lid k A (f.rTensor A (Coalgebra.comul x)) = algebraMap k A (f x) at h2
    rw [h2, Algebra.algebraMap_eq_smul_one]
  · intro hf
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    change TensorProduct.lid k A (f.rTensor A (Coalgebra.comul x)) = algebraMap k A (f x)
    rw [hf x, Algebra.algebraMap_eq_smul_one]

/-- A linear form `f` on `A` is a left integral on `A` exactly when the form of `f` satisfies
the law `(id ⊗ f) ∘ Δ = η ∘ f` of a left integral on the Hopf object of `A`. -/
theorem comul_whiskerLeft_fgForm_iff (f : A →ₗ[k] k) :
    Δ[(fgObject k A).X] ≫ (fgObject k A).X ◁ fgForm f ≫ (ρ_ (fgObject k A).X).hom =
      fgForm f ≫ η[(fgObject k A).X] ↔ IsLeftIntegralOn k f := by
  constructor
  · intro h x
    have h2 := congrArg (fun g => g.hom.hom x) h
    change TensorProduct.rid k A (f.lTensor A (Coalgebra.comul x)) = algebraMap k A (f x) at h2
    rw [h2, Algebra.algebraMap_eq_smul_one]
  · intro hf
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    change TensorProduct.rid k A (f.lTensor A (Coalgebra.comul x)) = algebraMap k A (f x)
    rw [hf x, Algebra.algebraMap_eq_smul_one]

/-- An element `e` of `A` is a right integral in `A` exactly when the vector of `e` satisfies
the law `μ ∘ (e ⊗ id) = e ∘ ε` of a right cointegral of the Hopf object of `A`. -/
theorem fgVector_whiskerRight_mul_iff (e : A) :
    (λ_ (fgObject k A).X).inv ≫ fgVector e ▷ (fgObject k A).X ≫ μ[(fgObject k A).X] =
      ε[(fgObject k A).X] ≫ fgVector e ↔ IsRightIntegral k e := by
  constructor
  · intro h x
    have h2 := congrArg (fun g => g.hom.hom x) h
    change ((1 : k) • e) * x = (Coalgebra.counit x : k) • e at h2
    rw [one_smul] at h2
    exact h2
  · intro he
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    change ((1 : k) • e) * x = (Coalgebra.counit x : k) • e
    rw [one_smul, he x]

/-- An element `e` of `A` is a left integral in `A` exactly when the vector of `e` satisfies the
law `μ ∘ (id ⊗ e) = e ∘ ε` of a left cointegral of the Hopf object of `A`. -/
theorem whiskerLeft_fgVector_mul_iff (e : A) :
    (ρ_ (fgObject k A).X).inv ≫ (fgObject k A).X ◁ fgVector e ≫ μ[(fgObject k A).X] =
      ε[(fgObject k A).X] ≫ fgVector e ↔ IsLeftIntegral k e := by
  constructor
  · intro h x
    have h2 := congrArg (fun g => g.hom.hom x) h
    change x * ((1 : k) • e) = (Coalgebra.counit x : k) • e at h2
    rw [one_smul] at h2
    exact h2
  · intro he
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    change x * ((1 : k) • e) = (Coalgebra.counit x : k) • e
    rw [one_smul, he x]

/-- A form takes the value `1` at a vector exactly when their composite is the identity of the
unit object. -/
theorem fgVector_comp_fgForm_eq_id_iff (a : A) (f : A →ₗ[k] k) :
    fgVector a ≫ fgForm f = 𝟙 (𝟙_ (FGModuleCat.{u} k)) ↔ f a = 1 := by
  rw [fgVector_comp_fgForm]
  constructor
  · intro h
    exact smul_id_tensorUnit_bijective.1 (h.trans (one_smul k _).symm)
  · intro h
    rw [h, one_smul]

end Hopf
