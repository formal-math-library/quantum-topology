/-
The action of points on the base change of a space of linear maps.
-/
import Canon.Lemmas.Links2.GroupFunctor.StableEnd
import Canon.Lemmas.Links2.GroupFunctor.TensorEnd
import Canon.Published2.GroupFunctor.DualAction
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The base change of a space of linear maps

Let `V` and `W` be modules over a commutative ring `k` and `N` a module of linear maps from `V` to
`W`.  An element of `R ⊗ N` is an `R`-linear map from `R ⊗ V` to `R ⊗ W`.  If `k` is a field and `V`
has finite dimension, then this makes `R ⊗ N` a module of `R`-linear maps, and endomorphisms of
`R ⊗ W` act on it by composition if they keep it.

* `Published2.GroupFunctor.homEval N R`: the `R`-linear map of an element of `R ⊗ N`.
* `Published2.GroupFunctor.homEnd a h`: the action on `R ⊗ N` by composition.
* `Published2.GroupFunctor.act_comp_homEval_mem`: a point of a group functor keeps `R ⊗ N` if the
  linear forms on `R` act on `W` through it by linear maps that keep `N`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor

section

variable {k : Type u} [CommRing k] {A V W W' : Type u} [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- The `R`-linear map `R ⊗ V → R ⊗ W` of an element of `R ⊗ N`, for a submodule `N` of the linear
maps from `V` to `W`. -/
def homEval (N : Submodule k (V →ₗ[k] W)) (R : Type u) [CommRing R] [Algebra k R] :
    R ⊗[k] N →ₗ[R] R ⊗[k] V →ₗ[R] R ⊗[k] W :=
  LinearMap.liftBaseChange R (LinearMap.baseChangeHom k R V W ∘ₗ N.subtype)

variable {N : Submodule k (V →ₗ[k] W)} {R : Type u} [CommRing R] [Algebra k R]

theorem homEval_tmul (r : R) (f : N) : homEval N R (r ⊗ₜ f) = r • f.1.baseChange R := rfl

/-- The linear map of an element is natural in the algebra. -/
theorem homEval_rTensor {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (t : R ⊗[k] N)
    (v : V) : homEval N S (φ.toLinearMap.rTensor N t) (1 ⊗ₜ v) =
      φ.toLinearMap.rTensor W (homEval N R t (1 ⊗ₜ v)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul r f =>
    rw [LinearMap.rTensor_tmul, homEval_tmul, homEval_tmul, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, smul_tmul',
      smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- Composition with a linear map. -/
theorem homEval_baseChange_comp {N' : Submodule k (V →ₗ[k] W')} {f : W →ₗ[k] W'} {F : N →ₗ[k] N'}
    (h : ∀ n : N, (F n).1 = f ∘ₗ n.1) (y : R ⊗[k] N) :
    homEval N' R (F.baseChange R y) = f.baseChange R ∘ₗ homEval N R y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.comp_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, LinearMap.comp_add]
  | tmul r n =>
    rw [LinearMap.baseChange_tmul, homEval_tmul, homEval_tmul, h, LinearMap.baseChange_comp,
      LinearMap.comp_smul]

/-- A linear map to a space of linear maps as a linear map on the tensor product. -/
theorem homEval_baseChange (f : A →ₗ[k] N) (x : R ⊗[k] A) (y : R ⊗[k] V) :
    homEval N R (f.baseChange R x) y =
      (TensorProduct.lift (N.subtype ∘ₗ f)).baseChange R (baseMul x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s v =>
      rw [LinearMap.baseChange_tmul, homEval_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
        baseMul_tmul, LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
      rfl

/-- The base change of the map `v ↦ f (a ⊗ v)`. -/
theorem baseChange_curry (f : A ⊗[k] V →ₗ[k] W) (a : A) (y : R ⊗[k] V) :
    (TensorProduct.curry f a).baseChange R y = f.baseChange R (baseMul (1 ⊗ₜ a) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul s v =>
    rw [LinearMap.baseChange_tmul, baseMul_tmul, LinearMap.baseChange_tmul, one_mul]
    rfl

end

variable {k : Type u} [Field k] {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Module.Finite k V]

/-- The elements of `R ⊗ Hom(V, W)` are the `R`-linear maps from `R ⊗ V` to `R ⊗ W`. -/
theorem bijective_liftBaseChange (R : Type u) [CommRing R] [Algebra k R] :
    Function.Bijective (LinearMap.liftBaseChange R (LinearMap.baseChangeHom k R V W)) :=
  have := Module.finitePresentation_of_finite k V
  Module.FinitePresentation.isBaseChange_map k V W R

theorem injective_homEval (N : Submodule k (V →ₗ[k] W)) (R : Type u) [CommRing R] [Algebra k R] :
    Function.Injective (homEval N R) := by
  have h : homEval N R = (LinearMap.liftBaseChange R (LinearMap.baseChangeHom k R V W)) ∘ₗ
      N.subtype.baseChange R :=
    hom_ext_one_tmul (V := N) (M := R ⊗[k] V →ₗ[R] R ⊗[k] W) fun f => by
      rw [LinearMap.comp_apply, LinearMap.baseChange_tmul]
      rfl
  rw [h]
  exact (bijective_liftBaseChange R).1.comp (injective_baseChange_subtype N)

/-- The action on `R ⊗ N` by composition: an action on `R ⊗ W` that keeps the linear maps of `R ⊗ N`
gives an action on `R ⊗ N`. -/
def homEnd {M : Type*} [Monoid M] {N : Submodule k (V →ₗ[k] W)} {R : Type u} [CommRing R]
    [Algebra k R] (a : M →* Module.End R (R ⊗[k] W))
    (h : ∀ m x, a m ∘ₗ homEval N R x ∈ LinearMap.range (homEval N R)) :
    M →* Module.End R (R ⊗[k] N) :=
  stableEnd (P := R ⊗[k] V →ₗ[R] R ⊗[k] W)
    { toFun := fun m => (a m).compRight R
      map_one' := by rw [map_one]; rfl
      map_mul' := fun m m' => by rw [map_mul]; rfl }
    (homEval N R) (injective_homEval N R) h

theorem homEval_homEnd {M : Type*} [Monoid M] {N : Submodule k (V →ₗ[k] W)} {R : Type u}
    [CommRing R] [Algebra k R] (a : M →* Module.End R (R ⊗[k] W))
    (h : ∀ m x, a m ∘ₗ homEval N R x ∈ LinearMap.range (homEval N R)) (m : M) (x : R ⊗[k] N) :
    homEval N R (homEnd a h m x) = a m ∘ₗ homEval N R x :=
  apply_stableEnd (P := R ⊗[k] V →ₗ[R] R ⊗[k] W) _ (homEval N R) (injective_homEval N R) h m x

/-- The action by composition is natural in the algebra. -/
theorem homEnd_map {M M' : Type*} [Monoid M] [Monoid M'] {N : Submodule k (V →ₗ[k] W)}
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    {a : M →* Module.End R (R ⊗[k] W)} {a' : M' →* Module.End S (S ⊗[k] W)}
    {h : ∀ m x, a m ∘ₗ homEval N R x ∈ LinearMap.range (homEval N R)}
    {h' : ∀ m x, a' m ∘ₗ homEval N S x ∈ LinearMap.range (homEval N S)} (φ : R →ₐ[k] S) {m : M}
    {m' : M'} (H : ∀ w : W, a' m' (1 ⊗ₜ w) = φ.toLinearMap.rTensor W (a m (1 ⊗ₜ w))) (f : N) :
    homEnd a' h' m' (1 ⊗ₜ f) = φ.toLinearMap.rTensor N (homEnd a h m (1 ⊗ₜ f)) := by
  refine injective_homEval N S (hom_ext_one_tmul fun v => ?_)
  rw [homEval_rTensor, homEval_homEnd, homEval_homEnd, homEval_tmul, homEval_tmul, one_smul,
    one_smul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, H]

/-- The action by composition is natural in the target of the linear maps. -/
theorem homEnd_comp_baseChange {W' : Type u} [AddCommGroup W'] [Module k W'] {M : Type*} [Monoid M]
    {N : Submodule k (V →ₗ[k] W)} {N' : Submodule k (V →ₗ[k] W')} {R : Type u} [CommRing R]
    [Algebra k R] {a : M →* Module.End R (R ⊗[k] W)} {a' : M →* Module.End R (R ⊗[k] W')}
    {h : ∀ m x, a m ∘ₗ homEval N R x ∈ LinearMap.range (homEval N R)}
    {h' : ∀ m x, a' m ∘ₗ homEval N' R x ∈ LinearMap.range (homEval N' R)} {f : W →ₗ[k] W'}
    {F : N →ₗ[k] N'} (hF : ∀ n : N, (F n).1 = f ∘ₗ n.1) {m : M}
    (H : a' m ∘ₗ f.baseChange R = f.baseChange R ∘ₗ a m) :
    homEnd a' h' m ∘ₗ F.baseChange R = F.baseChange R ∘ₗ homEnd a h m := by
  refine LinearMap.ext fun y => injective_homEval N' R ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, homEval_homEnd, homEval_baseChange_comp hF,
    homEval_baseChange_comp hF, homEval_homEnd, ← LinearMap.comp_assoc, H, LinearMap.comp_assoc]

/-- A point of a group functor keeps `R ⊗ N` if the linear forms on `R` act through it by linear
maps that keep `N`. -/
theorem act_comp_homEval_mem {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (X : Rep G)
    (N : Submodule k (V →ₗ[k] X)) (R : CommAlgCat.{u} k) (g : G.obj R)
    (h : ∀ l : Module.Dual k R, ∀ f ∈ N, X.dualAction g l ∘ₗ f ∈ N) (x : R ⊗[k] N) :
    X.act R g ∘ₗ homEval N R x ∈ LinearMap.range (homEval N R) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.comp_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add, LinearMap.comp_add]; exact add_mem hx hy
  | tmul r f =>
    rw [homEval_tmul, LinearMap.comp_smul]
    refine Submodule.smul_mem _ r ?_
    obtain ⟨y, hy⟩ := (bijective_liftBaseChange (V := V) (W := X) R).2
      (X.act R g ∘ₗ f.1.baseChange R)
    classical
    let B := Module.Basis.ofVectorSpace k R
    have hB : ∀ i, TensorProduct.equivFinsuppOfBasisLeft B y i ∈ N := fun i => by
      have e : TensorProduct.equivFinsuppOfBasisLeft B y i = X.dualAction g (B.coord i) ∘ₗ f.1 := by
        refine LinearMap.ext fun v => ?_
        have e' : X.dualAction g (B.coord i) (f.1 v) = TensorProduct.lid k X
            ((B.coord i).rTensor X ((X.act R g ∘ₗ f.1.baseChange R) (1 ⊗ₜ v))) := by
          rw [LinearMap.comp_apply, LinearMap.baseChange_tmul]
          rfl
        rw [LinearMap.comp_apply, e', ← hy, TensorProduct.equivFinsuppOfBasisLeft_apply]
        clear hy
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
        | tmul s f' => simp [smul_tmul']
      rw [e]
      exact h _ _ f.2
    rw [← hy, ← (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply y,
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply, map_finsuppSum]
    exact sum_mem fun i _ => ⟨B i ⊗ₜ ⟨_, hB i⟩, rfl⟩

end Published2.GroupFunctor
