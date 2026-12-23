/-
The algebra on the coend of a lax monoidal functor to modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The algebra on the coend of a lax monoidal functor

For a monoidal category `D` and a lax monoidal functor `G` from `Dᵒᵖ × D` to modules over a ring
`R` the coend `∫ x, G (x, x)` is an algebra over `R`: the product of the classes of `a` at `x` and
of `b` at `y` is the class of `μ (a ⊗ b)` at `x ⊗ y`.

* `CoendAlgebra G`: the coend, with its ring and algebra structures.
* `CoendAlgebra.incl`: the classes of the elements at an object.
* `CoendAlgebra.desc`: linear maps out of the coend.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Opposite TensorProduct

universe w u v

namespace FockRoslyModel

variable {R : Type w} [CommRing R] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (G : Dᵒᵖ × D ⥤ ModuleCat.{w} R)

/-- The value of the functor at an object of the diagonal. -/
abbrev Diag (x : D) : Type w := G.obj (op x, x)

/-- The inclusion of one summand of the sum over the diagonal. -/
def diagLof (x : D) : Diag G x →ₗ[R] DirectSum D (Diag G) :=
  letI := Classical.decEq D
  DirectSum.lof R D (Diag G) x

/-- The relations of the coend: for `f : x ⟶ y` and `b` at `(y, x)`. -/
def coendRel : Submodule R (DirectSum D (Diag G)) :=
  Submodule.span R {z | ∃ (x y : D) (f : x ⟶ y) (b : G.obj (op y, x)),
    z = diagLof G x ((G.map ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x))).hom b) -
      diagLof G y ((G.map ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y))).hom b)}

/-- The coend `∫ x, G (x, x)` of a functor to modules. -/
def CoendAlgebra : Type _ :=
  DirectSum D (Diag G) ⧸ coendRel G

namespace CoendAlgebra

/-- Equal maps of modules have equal values. -/
theorem hom_congr {M N : ModuleCat.{w} R} {f g : M ⟶ N} (h : f = g) (m : M) :
    f.hom m = g.hom m :=
  congrArg (fun φ : M ⟶ N => φ.hom m) h

instance : AddCommGroup (CoendAlgebra G) :=
  inferInstanceAs (AddCommGroup (DirectSum D (Diag G) ⧸ coendRel G))

instance : Module R (CoendAlgebra G) :=
  inferInstanceAs (Module R (DirectSum D (Diag G) ⧸ coendRel G))

/-- The class of an element at an object. -/
def incl (x : D) : Diag G x →ₗ[R] CoendAlgebra G :=
  (coendRel G).mkQ ∘ₗ diagLof G x

omit [MonoidalCategory D] in
/-- The classes satisfy the relation of the coend. -/
theorem incl_map {x y : D} (f : x ⟶ y) (b : G.obj (op y, x)) :
    incl G x ((G.map ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x))).hom b) =
      incl G y ((G.map ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y))).hom b) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨x, y, f, b, rfl⟩)

omit [MonoidalCategory D] in
/-- An isomorphism of objects does not move the class. -/
theorem incl_iso {x y : D} (e : x ≅ y) (a : Diag G x) :
    incl G y ((G.map ((e.inv.op, e.hom) : (op x, x) ⟶ (op y, y))).hom a) = incl G x a := by
  have h := incl_map G e.hom ((G.map ((e.inv.op, 𝟙 x) : (op x, x) ⟶ (op y, x))).hom a)
  simp only [← ModuleCat.comp_apply, ← G.map_comp, prod_comp, Category.id_comp, Category.comp_id,
    ← op_comp, e.hom_inv_id, op_id] at h
  rw [← h]
  exact congrArg (incl G x) (hom_congr (G.map_id (op x, x)) a).symm |>.symm

omit [MonoidalCategory D] in
variable {G} in
/-- Two linear maps out of the coend agree if they agree on classes. -/
theorem hom_ext {P : Type*} [AddCommGroup P] [Module R P] {f g : CoendAlgebra G →ₗ[R] P}
    (h : ∀ x a, f (incl G x a) = g (incl G x a)) : f = g := by
  classical
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun x => LinearMap.ext fun a => ?_)
  simp only [LinearMap.comp_apply]
  convert h x a <;> simp only [incl, diagLof] <;> congr!

omit [MonoidalCategory D] in
variable {G} in
/-- The classes span the coend. -/
theorem induction {p : CoendAlgebra G → Prop} (q : CoendAlgebra G) (h0 : p 0)
    (hi : ∀ x a, p (incl G x a)) (ha : ∀ a b, p a → p b → p (a + b)) : p q := by
  classical
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    induction z using DirectSum.induction_on with
    | zero => exact h0
    | of x a =>
      convert hi x a
      simp only [incl, diagLof]
      congr!
    | add a b iha ihb => exact ha _ _ iha ihb

/-- A family of linear maps that respects the relations descends to the coend. -/
def desc {P : Type*} [AddCommGroup P] [Module R P] (k : ∀ x, Diag G x →ₗ[R] P)
    (hk : ∀ (x y : D) (f : x ⟶ y) (b : G.obj (op y, x)),
      k x ((G.map ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x))).hom b) =
        k y ((G.map ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y))).hom b)) :
    CoendAlgebra G →ₗ[R] P :=
  letI := Classical.decEq D
  (coendRel G).liftQ (DirectSum.toModule R D P k) <| Submodule.span_le.2 <| by
    rintro _ ⟨x, y, f, b, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, diagLof, DirectSum.toModule_lof,
      hk x y f b, sub_self]

omit [MonoidalCategory D] in
@[simp]
theorem desc_incl {P : Type*} [AddCommGroup P] [Module R P] (k : ∀ x, Diag G x →ₗ[R] P) (hk)
    (x : D) (a : Diag G x) : desc G k hk (incl G x a) = k x a := by
  let _ := Classical.decEq D
  exact DirectSum.toModule_lof R (φ := k) x a

variable [G.LaxMonoidal]

/-- The product of two elements of the diagonal. -/
def diagMul (x y : D) : Diag G x →ₗ[R] Diag G y →ₗ[R] CoendAlgebra G :=
  (TensorProduct.mk R (Diag G x) (Diag G y)).compr₂
    (incl G (x ⊗ y) ∘ₗ (μ G (op x, x) (op y, y)).hom)

theorem diagMul_apply {x y : D} (a : Diag G x) (b : Diag G y) :
    diagMul G x y a b = incl G (x ⊗ y) ((μ G (op x, x) (op y, y)).hom (a ⊗ₜ[R] b)) :=
  rfl

theorem diagMul_map_left {x y : D} (f : x ⟶ y) (b : G.obj (op y, x)) {z : D} (c : Diag G z) :
    diagMul G x z ((G.map ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x))).hom b) c =
      diagMul G y z ((G.map ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y))).hom b) c := by
  have h1 := hom_congr (μ_natural_left G ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x))
    (op z, z)) (b ⊗ₜ[R] c)
  have h2 := hom_congr (μ_natural_left G ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y))
    (op z, z)) (b ⊗ₜ[R] c)
  have := incl_map G (f ▷ z) ((μ G (op y, x) (op z, z)).hom (b ⊗ₜ[R] c))
  refine ((congrArg (incl G (x ⊗ z)) h1).trans ?_).trans (congrArg (incl G (y ⊗ z)) h2).symm
  have e1 : ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x)) ▷ (op z, z) = ((f ▷ z).op, 𝟙 (x ⊗ z)) :=
    Prod.ext rfl (MonoidalCategory.id_whiskerRight x z)
  have e2 : ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y)) ▷ (op z, z) = (𝟙 (op (y ⊗ z)), f ▷ z) :=
    Prod.ext (MonoidalCategory.id_whiskerRight (op y) (op z)) rfl
  rw [e1, e2]
  exact this

theorem diagMul_map_right {x y : D} (f : x ⟶ y) (b : G.obj (op y, x)) {z : D} (c : Diag G z) :
    diagMul G z x c ((G.map ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x))).hom b) =
      diagMul G z y c ((G.map ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y))).hom b) := by
  have h1 := hom_congr (μ_natural_right G (op z, z)
    ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x))) (c ⊗ₜ[R] b)
  have h2 := hom_congr (μ_natural_right G (op z, z)
    ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y))) (c ⊗ₜ[R] b)
  have := incl_map G (z ◁ f) ((μ G (op z, z) (op y, x)).hom (c ⊗ₜ[R] b))
  refine ((congrArg (incl G (z ⊗ x)) h1).trans ?_).trans (congrArg (incl G (z ⊗ y)) h2).symm
  have e1 : (op z, z) ◁ ((f.op, 𝟙 x) : (op y, x) ⟶ (op x, x)) = ((z ◁ f).op, 𝟙 (z ⊗ x)) :=
    Prod.ext rfl (MonoidalCategory.whiskerLeft_id z x)
  have e2 : (op z, z) ◁ ((𝟙 (op y), f) : (op y, x) ⟶ (op y, y)) = (𝟙 (op (z ⊗ y)), z ◁ f) :=
    Prod.ext (MonoidalCategory.whiskerLeft_id (op z) (op y)) rfl
  rw [e1, e2]
  exact this

/-- The product of an element of the diagonal and a class. -/
def mulIncl (x : D) : Diag G x →ₗ[R] CoendAlgebra G →ₗ[R] CoendAlgebra G where
  toFun a := desc G (fun y => diagMul G x y a) fun _ _ f b => diagMul_map_right G f b a
  map_add' a a' := hom_ext fun y b => by simp
  map_smul' r a := hom_ext fun y b => by simp

/-- The bilinear product of the coend. -/
def mulMap : CoendAlgebra G →ₗ[R] CoendAlgebra G →ₗ[R] CoendAlgebra G :=
  desc G (mulIncl G) fun _ _ f b => hom_ext fun z c => by
    simp [mulIncl, diagMul_map_left G f b c]

@[simp]
theorem mulMap_incl {x y : D} (a : Diag G x) (b : Diag G y) :
    mulMap G (incl G x a) (incl G y b) = diagMul G x y a b := by
  simp [mulMap, mulIncl]

instance : One (CoendAlgebra G) := ⟨incl G (𝟙_ D) ((ε G).hom (1 : R))⟩

instance : Mul (CoendAlgebra G) := ⟨fun a b => mulMap G a b⟩

theorem one_def : (1 : CoendAlgebra G) = incl G (𝟙_ D) ((ε G).hom (1 : R)) := rfl

theorem mul_def (a b : CoendAlgebra G) : a * b = mulMap G a b := rfl

/-- The product of two classes. -/
theorem incl_mul_incl {x y : D} (a : Diag G x) (b : Diag G y) :
    incl G x a * incl G y b = incl G (x ⊗ y) ((μ G (op x, x) (op y, y)).hom (a ⊗ₜ[R] b)) := by
  rw [mul_def, mulMap_incl, diagMul_apply]

theorem one_mul' (q : CoendAlgebra G) : 1 * q = q := by
  induction q using induction with
  | h0 => rw [mul_def, map_zero]
  | ha a b ha hb => rw [mul_def, map_add, ← mul_def, ← mul_def, ha, hb]
  | hi x a =>
    rw [one_def, incl_mul_incl]
    refine (incl_iso G (λ_ x) _).symm.trans (congrArg (incl G x) ?_)
    have h := hom_congr (left_unitality G (op x, x)) ((1 : R) ⊗ₜ[R] a)
    exact h.symm.trans (one_smul R a)

theorem mul_one' (q : CoendAlgebra G) : q * 1 = q := by
  induction q using induction with
  | h0 => rw [mul_def, map_zero, LinearMap.zero_apply]
  | ha a b ha hb => rw [mul_def, map_add, LinearMap.add_apply, ← mul_def, ← mul_def, ha, hb]
  | hi x a =>
    rw [one_def, incl_mul_incl]
    refine (incl_iso G (ρ_ x) _).symm.trans (congrArg (incl G x) ?_)
    have h := hom_congr (right_unitality G (op x, x)) (a ⊗ₜ[R] (1 : R))
    exact h.symm.trans (one_smul R a)

theorem mul_assoc' (p q r : CoendAlgebra G) : p * q * r = p * (q * r) := by
  induction p using induction with
  | h0 => simp [mul_def]
  | ha a b ha hb =>
    simp only [mul_def, map_add, LinearMap.add_apply] at ha hb ⊢
    rw [ha, hb]
  | hi x a =>
    induction q using induction with
    | h0 => simp [mul_def]
    | ha b c hb hc =>
      simp only [mul_def, map_add, LinearMap.add_apply] at hb hc ⊢
      rw [hb, hc]
    | hi y b =>
      induction r using induction with
      | h0 => simp [mul_def]
      | ha c d hc hd =>
        simp only [mul_def, map_add] at hc hd ⊢
        rw [hc, hd]
      | hi z c =>
        rw [incl_mul_incl, incl_mul_incl, incl_mul_incl, incl_mul_incl]
        refine (incl_iso G (α_ x y z) _).symm.trans (congrArg (incl G _) ?_)
        have h := hom_congr (associativity G (op x, x) (op y, y) (op z, z))
          ((a ⊗ₜ[R] b) ⊗ₜ[R] c)
        exact h

instance : Ring (CoendAlgebra G) where
  mul_assoc := mul_assoc' G
  one_mul := one_mul' G
  mul_one := mul_one' G
  left_distrib a b c := by simp [mul_def]
  right_distrib a b c := by simp [mul_def]
  zero_mul a := by simp [mul_def]
  mul_zero a := by simp [mul_def]

instance : Algebra R (CoendAlgebra G) :=
  Algebra.ofModule (fun r a b => by simp [mul_def]) (fun r a b => by simp [mul_def])

end CoendAlgebra

end FockRoslyModel
