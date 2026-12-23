import Canon.Lemmas.Ocneanu.GaugeSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Finiteness
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Monoidal natural transformations are finitely many

Let `F` and `G` be monoidal functors from a category to a fusion category over an algebraically
closed field. The monoidal natural transformations `F ⟶ G` are linearly independent: their matrix
coefficients are closed under multiplication, so this is the independence of characters. If the
source is a multifusion category and `F` is additive, then the space of natural transformations is
finite-dimensional, so only finitely many of them are monoidal.

## Main definitions

* `FurtherProofs.MultifusionClassification.coefficients`: the matrix coefficients.

## Main results

* `FurtherProofs.MultifusionClassification.linearIndependent_monoidal_natTrans`
* `FurtherProofs.MultifusionClassification.finite_natTrans_isMonoidal`
* `FurtherProofs.MultifusionClassification.finite_superFiberFunctor_hom`: the isomorphisms of
  super fibre functors are finitely many.
-/

universe w v u v' u'

open CategoryTheory Limits MonoidalCategory TensorCat HigherFusion
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherProofs.MultifusionClassification

variable (k : Type w) [Field k] [IsAlgClosed k] {E : Type u} [Category.{v} E] [MonoidalCategory E]

section

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D] (F G : E ⥤ D) [F.Monoidal] [G.Monoidal]

/-- The matrix coefficients of monoidal natural transformations. -/
def coefficients : Submonoid ({α : F ⟶ G // NatTrans.IsMonoidal α} → k) where
  carrier := {c | ∃ (X : E) (S : D) (u : S ⟶ F.obj X) (v : G.obj X ⟶ S), ¬ IsZero S ∧
    ∀ α, u ≫ α.1.app X ≫ v = c α • 𝟙 S}
  one_mem' := by
    have := IsFusion.simple_unit k D
    refine ⟨𝟙_ E, 𝟙_ D, ε F, η G, Simple.not_isZero _, fun α => ?_⟩
    have := α.2
    rw [NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η]
    exact (one_smul k _).symm
  mul_mem' := by
    rintro c c' ⟨X, S, u, v, hS, h⟩ ⟨X', S', u', v', hS', h'⟩
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
    have : MonoidalLinear k D := IsMultitensor.monoidalLinear
    refine ⟨X ⊗ X', S ⊗ S', (u ⊗ₘ u') ≫ μ F X X', δ G X X' ≫ (v ⊗ₘ v'),
      not_isZero_tensor_of_isFusion k hS hS', fun α => ?_⟩
    have := α.2
    rw [Category.assoc, NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, h', MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
      whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    rfl

/-- Different monoidal natural transformations have different coefficients. -/
theorem exists_coefficient_ne {α β : {α : F ⟶ G // NatTrans.IsMonoidal α}} (h : α ≠ β) :
    ∃ c ∈ coefficients k F G, c α ≠ c β := by
  obtain ⟨X, hX⟩ : ∃ X, α.1.app X ≠ β.1.app X := by
    by_contra! h'
    exact h (Subtype.ext (NatTrans.ext (funext h')))
  obtain ⟨m, s, i, p, hsum⟩ := exists_simpleClass_decomposition k (G.obj X)
  obtain ⟨j, hj⟩ : ∃ j, α.1.app X ≫ p j ≠ β.1.app X ≫ p j := by
    by_contra! h'
    refine hX ?_
    rw [← Category.comp_id (α.1.app X), ← Category.comp_id (β.1.app X), ← hsum,
      Preadditive.comp_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Category.assoc, h', Category.assoc]
  have hS : Simple (s j).out := inferInstance
  obtain ⟨u, hu⟩ : ∃ u : (s j).out ⟶ F.obj X, u ≫ α.1.app X ≫ p j ≠ u ≫ β.1.app X ≫ p j := by
    by_contra! h'
    exact hj (hom_ext_of_simple k h')
  choose c hc using fun γ : {α : F ⟶ G // NatTrans.IsMonoidal α} =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k (s j).out hS (u ≫ γ.1.app X ≫ p j)
  exact ⟨c, ⟨X, _, u, p j, Simple.not_isZero _, hc⟩, fun h' => hu ((hc α).trans
    ((congrArg (· • 𝟙 _) h').trans (hc β).symm))⟩

/-- **Monoidal natural transformations are linearly independent.** -/
theorem linearIndependent_monoidal_natTrans :
    LinearIndependent k fun α : {α : F ⟶ G // NatTrans.IsMonoidal α} => α.1 := by
  choose X S u v hS h using fun c : coefficients k F G => c.2
  have hψ (c) : ∃ ψ : (S c ⟶ S c) →ₗ[k] k, ψ (𝟙 _) = 1 :=
    Module.Projective.exists_dual_eq_one k fun h' => hS c ((IsZero.iff_id_eq_zero _).2 h')
  choose ψ hψ using hψ
  let R : (F ⟶ G) →ₗ[k] (coefficients k F G → k) :=
    { toFun := fun w c => ψ c (u c ≫ w.app (X c) ≫ v c)
      map_add' := fun w w' => by
        ext c
        simp
      map_smul' := fun r w => by
        ext c
        simp }
  let ev (α : {α : F ⟶ G // NatTrans.IsMonoidal α}) : coefficients k F G →* k :=
    { toFun := fun c => c.1 α
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hev : Function.Injective ev := fun α β h' => by
    by_contra hne
    obtain ⟨c, hc, hc'⟩ := exists_coefficient_ne k F G hne
    exact hc' (DFunLike.congr_fun h' ⟨c, hc⟩)
  have h1 := (linearIndependent_monoidHom (coefficients k F G) k).comp ev hev
  have h2 : (R ∘ fun α : {α : F ⟶ G // NatTrans.IsMonoidal α} => α.1) =
      (fun f : coefficients k F G →* k => (f : coefficients k F G → k)) ∘ ev := by
    ext α c
    change ψ c (u c ≫ α.1.app (X c) ≫ v c) = c.1 α
    rw [h, map_smul, hψ, smul_eq_mul, mul_one]
  exact .of_comp R (h2 ▸ h1)

variable [Preadditive E] [Linear k E] [IsMultifusion k E] [F.Additive]

include k in
/-- **There are finitely many monoidal natural transformations.** -/
theorem finite_natTrans_isMonoidal : Finite {α : F ⟶ G // NatTrans.IsMonoidal α} := by
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k E
  have : ∀ X Y : D, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  let e : (F ⟶ G) →ₗ[k] ((a : TensorCat.SimpleClass E) → (F.obj a.out ⟶ G.obj a.out)) :=
    { toFun := fun w a => w.app a.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite k (F ⟶ G) := Module.Finite.of_injective e fun w w' h =>
    Ocneanu.natTrans_ext_of_app_out k fun a => congrFun h a
  exact (linearIndependent_monoidal_natTrans k F G).finite

end

variable [Preadditive E] [Linear k E] [IsMultifusion k E] [BraidedCategory E]

/-- The isomorphisms of super fibre functors are finitely many. -/
theorem finite_superFiberFunctor_hom (t t' : SuperFiberFunctor k E) : Finite (t ⟶ t') := by
  have := SuperVec.isFusion k
  have := t.linear.1
  have := finite_natTrans_isMonoidal k t.functor t'.functor
  exact Finite.of_injective (fun f => (⟨f.iso.hom, f.isMonoidal⟩ :
    {α : t.functor ⟶ t'.functor // NatTrans.IsMonoidal α})) fun f g h =>
      SuperFiberFunctor.Hom.ext (Iso.ext (congrArg Subtype.val h))

end FurtherProofs.MultifusionClassification
