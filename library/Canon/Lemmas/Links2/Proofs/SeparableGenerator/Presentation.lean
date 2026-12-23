/-
Separable generators and separable algebras.
-/
import Canon.Lemmas.Frobenius.ClassicallySeparable
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Natural
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Separable generators

A separable generator of the proofs (`FusionFieldTheory.Dualizable.SeparableGenerator`) is an object
of a linear category together with a separability element of its algebra of endomorphisms and, for
every object, a way to write its identity as a finite sum of composites through the generator.  A
linear category over a field with finite sums and split idempotents has one exactly if it is
equivalent to the finitely generated modules over a separable algebra
(`Frobenius.IsSeparableAlgebra`).  Over a perfect field the finite abelian categories with a
separable generator are the semisimple ones (`TensorCat.IsSemisimple`).

## Main results

* `Published2.Links.SeparableGenerator.exists_gen_eq_iff`
* `Published2.Links.SeparableGenerator.nonempty_iff_exists_equivalence`
* `Published2.Links.SeparableGenerator.nonempty_iff_isSemisimple`
-/

open CategoryTheory Limits MulOpposite
open scoped TensorProduct
open FusionFieldTheory.Dualizable (SeparableGenerator)

universe w v u

namespace Published2.Links.SeparableGenerator

variable {k : Type w} [Field k]

/-- The opposite of a separable algebra is separable. -/
theorem isSeparableAlgebra_op {A : Type*} [Ring A] [Algebra k A]
    (h : Frobenius.IsSeparableAlgebra k A) : Frobenius.IsSeparableAlgebra k Aᵐᵒᵖ := by
  obtain ⟨e, he, he1⟩ := h
  let φ : A ⊗[k] A →ₗ[k] Aᵐᵒᵖ ⊗[k] Aᵐᵒᵖ :=
    (TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap).comp
      (TensorProduct.comm k A A).toLinearMap
  have h1 (w : A) (x : A ⊗[k] A) : (op w ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * φ x = φ (x * ((1 : A) ⊗ₜ[k] w)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, hx, hy, add_mul, map_add]
    | tmul x y => simp [φ]
  have h2 (w : A) (x : A ⊗[k] A) : φ x * ((1 : Aᵐᵒᵖ) ⊗ₜ[k] op w) = φ ((w ⊗ₜ[k] (1 : A)) * x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, add_mul, hx, hy, mul_add, map_add]
    | tmul x y => simp [φ]
  have h3 (x : A ⊗[k] A) : LinearMap.mul' k Aᵐᵒᵖ (φ x) = op (LinearMap.mul' k A x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, MulOpposite.op_add]
    | tmul x y => simp [φ]
  exact ⟨φ e, fun w => (h1 w.unop e).trans ((congrArg φ (he w.unop)).symm.trans (h2 w.unop e).symm),
    by rw [h3, he1, op_one]⟩

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]

/-- The endomorphisms of a separable generator are a separable algebra. -/
theorem isSeparableAlgebra (P : SeparableGenerator k M) :
    Frobenius.IsSeparableAlgebra k (End P.gen) := by
  refine ⟨∑ i, End.of (P.fst i) ⊗ₜ[k] End.of (P.snd i), fun w => ?_, ?_⟩
  · rw [Finset.mul_sum, Finset.sum_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact P.central w
  · rw [map_sum]
    simp only [LinearMap.mul'_apply]
    exact P.sum_snd_fst

/-- **Which objects are separable generators.** An object underlies a separable generator exactly
when its algebra of endomorphisms is separable and the identity of every object is a finite sum of
composites through it. -/
theorem exists_gen_eq_iff {g : M} : (∃ P : SeparableGenerator k M, P.gen = g) ↔
    (∀ X : M, ∃ (n : ℕ) (a : Fin n → (X ⟶ g)) (b : Fin n → (g ⟶ X)), ∑ t, a t ≫ b t = 𝟙 X) ∧
      Frobenius.IsSeparableAlgebra k (End g) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨fun X => ⟨_, P.toGen X, P.ofGen X, P.sum_toGen_ofGen X⟩, isSeparableAlgebra P⟩
  · rintro ⟨hg, e, hc, hm⟩
    obtain ⟨r, x, y, rfl⟩ := TensorCat.GeneratorCoend.exists_fin_sum_tmul e
    choose n a b hab using hg
    refine ⟨⟨g, n, a, b, hab, r, x, y, ?_, fun w => ?_⟩, rfl⟩
    · rw [map_sum] at hm
      simp only [LinearMap.mul'_apply] at hm
      exact hm
    · have h := hc (End.of w)
      rw [Finset.mul_sum, Finset.sum_mul] at h
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h
      exact h

/-! ### From a separable generator to modules -/

section Functor

variable (P : SeparableGenerator k M)

/-- A morphism is the sum of its parts through the generator. -/
theorem sum_comp_toGen_ofGen {X Y : M} (h : Y ⟶ X) :
    ∑ i, (h ≫ P.toGen X i) ≫ P.ofGen X i = h := by
  conv_rhs => rw [← Category.comp_id h, ← P.sum_toGen_ofGen X, Preadditive.comp_sum]
  simp only [Category.assoc]

/-- The morphisms from the generator to an object, as a module over the opposite of the algebra of
endomorphisms. -/
def homFunctor : M ⥤ FGModuleCat.{v} (End P.gen)ᵐᵒᵖ :=
  (ModuleCat.isFG _).lift (preadditiveCoyonedaObj P.gen) fun X => ⟨Submodule.fg_def.2
    ⟨Set.range (P.ofGen X), Set.finite_range _, eq_top_iff.2 fun h _ => by
      rw [← sum_comp_toGen_ofGen P h]
      exact sum_mem fun i _ => Submodule.smul_mem _ (op (End.of (h ≫ P.toGen X i)))
        (Submodule.subset_span ⟨i, rfl⟩)⟩⟩

instance : (homFunctor P).Faithful := ⟨fun {X Y} f f' h => by
  have h1 (x : P.gen ⟶ X) : x ≫ f = x ≫ f' := LinearMap.congr_fun
    (congrArg (fun φ : (homFunctor P).obj X ⟶ (homFunctor P).obj Y => φ.hom.hom) h) x
  rw [← Category.id_comp f, ← Category.id_comp f', ← P.sum_toGen_ofGen X, Preadditive.sum_comp,
    Preadditive.sum_comp]
  simp only [Category.assoc, h1]⟩

instance : (homFunctor P).Full := ⟨fun {X Y} φ => by
  let φ' : (P.gen ⟶ X) →ₗ[(End P.gen)ᵐᵒᵖ] (P.gen ⟶ Y) := φ.hom.hom
  refine ⟨∑ i, P.toGen X i ≫ φ' (P.ofGen X i),
    FGModuleCat.hom_ext (LinearMap.ext fun (h : P.gen ⟶ X) => ?_)⟩
  show h ≫ ∑ i, P.toGen X i ≫ φ' (P.ofGen X i) = φ' h
  conv_rhs => rw [← sum_comp_toGen_ofGen P h, map_sum]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc]
  exact (φ'.map_smul (op (End.of (h ≫ P.toGen X i))) (P.ofGen X i)).symm⟩

instance : (homFunctor P).Additive := ⟨fun {_ _ f f'} => FGModuleCat.hom_ext (LinearMap.ext fun h =>
  Preadditive.comp_add _ _ _ h f f')⟩

instance : (homFunctor P).Linear k := ⟨fun {X Y} f c =>
  FGModuleCat.hom_ext (LinearMap.ext fun (h : P.gen ⟶ X) => by
    show h ≫ (c • f) = (c • 𝟙 P.gen) ≫ h ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp])⟩

variable [HasFiniteBiproducts M]

/-- The morphisms from the generator to a finite sum of copies of it are a free module. -/
noncomputable def homBiproduct (n : ℕ) : (P.gen ⟶ ⨁ fun _ : Fin n => P.gen) ≃ₗ[(End P.gen)ᵐᵒᵖ]
    (Fin n → (End P.gen)ᵐᵒᵖ) where
  toFun h i := op (End.of (h ≫ biproduct.π _ i))
  map_add' h h' := funext fun _ => congrArg op (Preadditive.add_comp _ _ _ h h' _)
  map_smul' v h := funext fun _ => congrArg op (Category.assoc v.unop h _)
  invFun x := biproduct.lift fun i => (x i).unop
  left_inv _ := biproduct.hom_ext _ _ fun _ => biproduct.lift_π _ _
  right_inv _ := funext fun _ => unop_injective (biproduct.lift_π _ _)

instance [IsIdempotentComplete M] : (homFunctor P).EssSurj := ⟨fun Y => by
  have := (isSeparableAlgebra_op (isSeparableAlgebra P)).isSemisimpleRing
  have := Module.projective_of_isSemisimpleRing (End P.gen)ᵐᵒᵖ Y
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (End P.gen)ᵐᵒᵖ Y
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let G : M := ⨁ fun _ : Fin n => P.gen
  let t : (homFunctor P).obj G ⟶ Y := ConcreteCategory.ofHom (p.comp (homBiproduct P n).toLinearMap)
  let u : Y ⟶ (homFunctor P).obj G :=
    ConcreteCategory.ofHom ((homBiproduct P n).symm.toLinearMap.comp s)
  have hut : u ≫ t = 𝟙 Y := FGModuleCat.hom_ext (LinearMap.ext fun y => by
    show p (homBiproduct P n ((homBiproduct P n).symm (s y))) = y
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hs y)
  obtain ⟨e, he⟩ := (homFunctor P).map_surjective (t ≫ u)
  have hee : e ≫ e = e := (homFunctor P).map_injective (by
    rw [Functor.map_comp, he, Category.assoc, reassoc_of% hut])
  obtain ⟨X, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split G e hee
  refine ⟨X, ⟨⟨(homFunctor P).map i ≫ t, u ≫ (homFunctor P).map r, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc t, ← he, ← Functor.map_comp, ← Functor.map_comp, ← hr,
      Category.assoc, reassoc_of% hi, hi, CategoryTheory.Functor.map_id]
  · rw [Category.assoc, ← Category.assoc ((homFunctor P).map r), ← Functor.map_comp, hr, he,
      Category.assoc, hut, Category.comp_id, hut]⟩

instance [IsIdempotentComplete M] : (homFunctor P).IsEquivalence where

end Functor

/-! ### From modules to a separable generator -/

/-- A separable generator passes along an equivalence of linear categories. -/
theorem nonempty_of_equivalence {N : Type*} [Category.{v} N] [Preadditive N] [Linear k N]
    (e : M ≌ N) [e.functor.Additive] [e.functor.Linear k] (P : SeparableGenerator k N) :
    Nonempty (SeparableGenerator k M) := by
  let φ : End P.gen →ₐ[k] End (e.inverse.obj P.gen) :=
    { toFun := fun f => e.inverse.map f
      map_one' := e.inverse.map_id _
      map_mul' := fun f f' => e.inverse.map_comp _ _
      map_zero' := e.inverse.map_zero _ _
      map_add' := fun f f' => e.inverse.map_add
      commutes' := fun c => (e.inverse.map_smul c (𝟙 _)).trans (by rw [e.inverse.map_id]; rfl) }
  refine (exists_gen_eq_iff (g := e.inverse.obj P.gen).2 ⟨fun X => ⟨_,
    fun i => e.unit.app X ≫ e.inverse.map (P.toGen (e.functor.obj X) i),
    fun i => e.inverse.map (P.ofGen (e.functor.obj X) i) ≫ e.unitInv.app X, ?_⟩,
    (isSeparableAlgebra P).of_surjective φ e.inverse.map_surjective⟩).nonempty
  have h := congrArg (fun f => e.unit.app X ≫ e.inverse.map f ≫ e.unitInv.app X)
    (P.sum_toGen_ofGen (e.functor.obj X))
  simp only [Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp, Functor.map_comp,
    Category.assoc] at h ⊢
  rw [h, CategoryTheory.Functor.map_id]
  exact (congrArg _ (Category.id_comp _)).trans (e.unitIso.hom_inv_id_app X)

/-- The finitely generated modules over a separable algebra have a separable generator, the free
module of rank one. -/
theorem nonempty_of_isSeparableAlgebra {A : Type v} [Ring A] [Algebra k A]
    (hA : Frobenius.IsSeparableAlgebra k A) :
    Nonempty (SeparableGenerator k (FGModuleCat.{v} A)) := by
  refine (exists_gen_eq_iff (g := FGModuleCat.of A A).2 ⟨fun X => ?_, ?_⟩).nonempty
  · have := hA.isSemisimpleRing
    have := Module.projective_of_isSemisimpleRing A X
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A X
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    refine ⟨n, fun i => FGModuleCat.ofHom ((LinearMap.proj i).comp s),
      fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton A X (p (Pi.single i 1))), ?_⟩
    let φ : (X ⟶ X) →+ (X →ₗ[A] X) := ⟨⟨fun f => f.hom.hom, rfl⟩, fun _ _ => rfl⟩
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (LinearMap.congr_fun (map_sum φ _ _) x).trans ?_
    rw [LinearMap.sum_apply]
    refine Eq.trans ?_ (LinearMap.congr_fun hs x)
    show ∑ i, s x i • p (Pi.single i 1) = p (s x)
    conv_rhs => rw [pi_eq_sum_univ' (s x), map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul p _ _).symm
  · let r : Aᵐᵒᵖ →ₐ[k] End (FGModuleCat.of A A) :=
      { toFun := fun a => FGModuleCat.ofHom (LinearMap.toSpanSingleton A A a.unop)
        map_one' := FGModuleCat.hom_ext (LinearMap.ext_ring (mul_one _))
        map_mul' := fun a b => FGModuleCat.hom_ext (LinearMap.ext_ring (by
          show (1 : A) * (b.unop * a.unop) = (1 * b.unop) * a.unop
          rw [one_mul, one_mul]))
        map_zero' := FGModuleCat.hom_ext (LinearMap.ext_ring (mul_zero _))
        map_add' := fun a b => FGModuleCat.hom_ext (LinearMap.ext_ring (mul_add _ _ _))
        commutes' := fun c => FGModuleCat.hom_ext (LinearMap.ext_ring (by
          show (1 : A) * algebraMap k A c = algebraMap k A c * 1
          rw [one_mul, mul_one])) }
    exact (isSeparableAlgebra_op hA).of_surjective r fun f => ⟨op (f.hom.hom 1),
      FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul _ _))⟩

variable (k M) in
/-- **Separable linear categories.** A linear category over a field with finite sums and split
idempotents has a separable generator exactly when it is equivalent to the finitely generated
modules over a separable algebra. -/
theorem nonempty_iff_exists_equivalence [HasFiniteBiproducts M] [IsIdempotentComplete M] :
    Nonempty (SeparableGenerator k M) ↔
      ∃ (A : Type v) (_ : Ring A) (_ : Algebra k A) (e : M ≌ FGModuleCat.{v} A),
        Frobenius.IsSeparableAlgebra k A ∧ e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · rintro ⟨P⟩
    exact ⟨(End P.gen)ᵐᵒᵖ, inferInstance, inferInstance, (homFunctor P).asEquivalence,
      isSeparableAlgebra_op (isSeparableAlgebra P), inferInstanceAs (homFunctor P).Additive,
      inferInstanceAs ((homFunctor P).Linear k)⟩
  · rintro ⟨A, _, _, e, hA, _, _⟩
    obtain ⟨P⟩ := nonempty_of_isSeparableAlgebra hA
    exact nonempty_of_equivalence e P

variable (k M) in
/-- Over a perfect field a finite abelian category has a separable generator exactly when it is
semisimple. -/
theorem nonempty_iff_isSemisimple [PerfectField k] [h : TensorCat.IsFiniteAbelian k M] :
    Nonempty (SeparableGenerator k M) ↔ TensorCat.IsSemisimple M := by
  refine ⟨fun hP => ?_, fun _ => FusionFieldTheory.Dualizable.nonempty_separableGenerator k M⟩
  obtain ⟨_, rfl⟩ := h.abelian
  have : HasFiniteBiproducts M := Abelian.hasFiniteBiproducts
  obtain ⟨A, _, _, e, hA, _, _⟩ := (nonempty_iff_exists_equivalence k M).1 hP
  have := hA.isSemisimpleRing
  exact (TensorCat.isSemisimple_congr e).2
    (TensorCat.FiniteModules.isSemisimple_iff_isSemisimpleRing.2 this)

end Published2.Links.SeparableGenerator
