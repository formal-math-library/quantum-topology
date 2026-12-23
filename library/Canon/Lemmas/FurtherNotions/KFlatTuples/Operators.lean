import Canon.AlgebraicTopology.Operad.Colored.Tensor
import Canon.Lemmas.FurtherNotions.KFlatTuples.Operations
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Tuples of K-flat complexes on one scheme as the category of operators of a coloured operad

The tuples of K-flat complexes on a scheme, with their morphisms over the identity of the scheme,
are the category of operators of the coloured operad of K-flat complexes.

## Main definitions and results

* `FurtherNotions.KFlatTuples.toHom`: the morphism of tuples of a map of the category of operators.
* `FurtherNotions.KFlatTuples.operatorFunctor`: the equivalence.
-/

universe u

open CategoryTheory Opposite InfinityCat AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ComplexMultilinearMap ColoredOperad.Tensor

noncomputable section

namespace FurtherNotions.KFlatTuples

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} (Y : P.FullSubcategory)

section Morphisms

variable {A B C : ColoredOperad.Tensor (colouredOperad Y.obj.left)}

/-- A sequence of K-flat complexes on a scheme as a tuple. -/
abbrev tuple (A : ColoredOperad.Tensor (colouredOperad Y.obj.left)) : KFlatTuple P :=
  ⟨Y, A.len, A.color⟩

/-- A map of the category of operators as a morphism of tuples over the identity of the scheme. -/
def toHom (f : A ⟶ B) : tuple Y A ⟶ tuple Y B where
  base := 𝟙 Y.obj
  index i := f.base.hom.toFun (some i)
  map j := Operation.numbered (K := fun i : fiber f.base j => (A.color i.1).obj)
    (L := (B.color j).obj) (f.mul j) (.refl _)

/-- The exponent of a Koszul sign does not depend on the names of the variables. -/
theorem koszulExponent_equiv {ι ι' μ : Type} [Fintype ι] [LinearOrder ι] [Fintype ι']
    [LinearOrder ι'] [LinearOrder μ] (τ : ι ≃ ι') (hτ : StrictMono τ) (π : ι' → μ) (d : ι' → ℤ) :
    koszulExponent (fun i => π (τ i)) (fun i => d (τ i)) = koszulExponent π d := by
  rw [koszulExponent, koszulExponent, ← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ]
  simp only [hτ.lt_iff_lt]

theorem toHom_comp (f : A ⟶ B) (g : B ⟶ C) : toHom Y (f ≫ g) = toHom Y f ≫ toHom Y g := by
  have hi : (toHom Y (f ≫ g)).index = (toHom Y f ≫ toHom Y g).index := by
    funext i
    change g.base.hom.toFun (f.base.hom.toFun (some i)) =
      (f.base.hom.toFun (some i)).bind fun j => g.base.hom.toFun (some j)
    cases f.base.hom.toFun (some i)
    exacts [g.base.hom.map_point, rfl]
  refine KFlatTuple.Hom.ext' rfl hi fun k U x n => heq_of_eq ?_
  let r := compFiberEquiv f.base g.base k
  have h₁ := Operation.relabel_numbered_app r (Operation.comp
    (K := fun (j : fiber g.base k) (i : fiber f.base j.1) => (A.color i.1).obj)
    (fun j => f.mul j.1) (g.mul k)) (.refl _) U (fun p => x p.2.1) n
  have h₂ := Operation.comp_numbered_app
    (K := fun (j : fiber g.base k) (i : fiber f.base j.1) => (A.color i.1).obj)
    (fun j => f.mul j.1) (g.mul k) (.refl _) (fun _ => .refl _) r (fun _ _ _ => Iff.rfl) U
    (fun _ i => x i.1) n
  refine h₁.trans (h₂.trans (congrArg (fun t : ℤ => t.negOnePow • _) ?_))
  let τ : fiber (f ≫ g).base k ≃ {i // ((toHom Y f).index i).bind (toHom Y g).index = some k} :=
    Equiv.subtypeEquivRight fun i => iff_of_eq (congrArg (· = some k) (congrFun hi i))
  refine Eq.trans ?_ (koszulExponent_equiv τ (fun _ _ h => h)
    (fun i => ((KFlatTuple.fiberEquiv (toHom Y f).index (toHom Y g).index k).symm i).1)
    fun i => (x i.1).1)
  refine congrArg (fun π : fiber (f ≫ g).base k → fiber g.base k =>
    koszulExponent π fun i => (x i.1).1) (funext fun i => ?_)
  exact Subtype.ext (Option.some_injective _ ((r i).2.2.symm.trans
    (KFlatTuple.fiberEquiv_symm_fst (toHom Y f).index (toHom Y g).index k (τ i))))

theorem toHom_injective : Function.Injective (toHom Y : (A ⟶ B) → (tuple Y A ⟶ tuple Y B)) := by
  intro f g h
  have hb : f.base = g.base := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => exact f.base.hom.map_point.trans g.base.hom.map_point.symm
    | some i => exact congrFun (congrArg KFlatTuple.Hom.index h) i))
  obtain ⟨b, m⟩ := f
  obtain ⟨b', m'⟩ := g
  obtain rfl : b = b' := hb
  have hm := eq_of_heq (KFlatTuple.Hom.mk.inj h).2.2
  exact congrArg (Hom.mk b) (funext fun j => Operation.numbered_injective (.refl _) (congrFun hm j))

/-- Every morphism of tuples over the identity of the scheme comes from the category of
operators. -/
theorem exists_toHom_eq (φ : tuple Y A ⟶ tuple Y B) (hφ : φ.base = 𝟙 Y.obj) :
    ∃ f : A ⟶ B, toHom Y f = φ := by
  obtain ⟨b, α, ψ⟩ := φ
  obtain rfl : b = 𝟙 Y.obj := hφ
  let f : A ⟶ B := Hom.mk (FinPointed.ofPartial α) fun j =>
    Operation.ofNumbered (K := fun i : fiber (FinPointed.ofPartial α) j => (A.color i.1).obj)
      (.refl _) (ψ j)
  refine ⟨f, congrArg (KFlatTuple.Hom.mk (𝟙 Y.obj) α) (funext fun j => ?_)⟩
  exact (Operation.numbered_ofNumbered _ _ _).trans (reorder_self _ _)

theorem toHom_id : toHom Y (𝟙 A) = 𝟙 (tuple Y A) := by
  obtain ⟨g, hg⟩ := exists_toHom_eq Y (𝟙 (tuple Y A)) rfl
  have h := toHom_comp Y (𝟙 A) g
  rw [Category.id_comp, hg, Category.comp_id] at h
  exact h.symm

end Morphisms

/-- The category of operators of the coloured operad of K-flat complexes on a scheme, as the
category of tuples on the scheme with their morphisms over its identity. -/
def operatorFunctor : ColoredOperad.Tensor (colouredOperad Y.obj.left) ⥤
    (KFlatTuple.proj.{u} (P := P) ⋙ CategoryTheory.Prod.fst _ _).Fiber (op Y) where
  obj A := ⟨tuple Y A, rfl⟩
  map f := ⟨toHom Y f, (inferInstance : (KFlatTuple.proj.{u} (P := P) ⋙
    CategoryTheory.Prod.fst _ _).IsHomLift ((KFlatTuple.proj.{u} (P := P) ⋙
      CategoryTheory.Prod.fst _ _).map (toHom Y f)) (toHom Y f))⟩
  map_id _ := Subtype.ext (toHom_id Y)
  map_comp f g := Subtype.ext (toHom_comp Y f g)

instance faithful_operatorFunctor : (operatorFunctor Y).Faithful where
  map_injective h := toHom_injective Y (congrArg Subtype.val h)

instance full_operatorFunctor : (operatorFunctor Y).Full where
  map_surjective {A B} f := by
    obtain ⟨f, hf⟩ := f
    have e : (KFlatTuple.proj.{u} (P := P) ⋙ CategoryTheory.Prod.fst _ _).map f = 𝟙 _ :=
      (IsHomLift.fac' (KFlatTuple.proj.{u} (P := P) ⋙ CategoryTheory.Prod.fst _ _) (𝟙 (op Y))
        f).trans ((Category.id_comp _).trans (Category.id_comp _))
    obtain ⟨g, hg⟩ := exists_toHom_eq Y f (congrArg (fun t => t.unop.hom) e)
    exact ⟨g, Subtype.ext hg⟩

instance essSurj_operatorFunctor : (operatorFunctor Y).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨Y', n, K⟩, h⟩ := a
    obtain rfl : Y' = Y := congrArg (fun t => t.unop) h
    exact ⟨⟨n, K⟩, ⟨Iso.refl _⟩⟩

instance isEquivalence_operatorFunctor : (operatorFunctor Y).IsEquivalence where

end FurtherNotions.KFlatTuples

end
