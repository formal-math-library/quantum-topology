/-
Inclusions of classes of manifolds.
-/
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp

/-!
# Inclusions of classes of manifolds

A class `P` of manifolds that is contained in a class `Q` gives a map from the symmetric monoidal
∞-category of `P` to that of `Q`: the inclusion of the full part on the families whose members
belong to `P`.

## Main definitions and results

* `FurtherTheory.GluedHomology.MfldOp.incl h`: this map.
* `FurtherTheory.GluedHomology.MfldOp.incl_comp_proj`: it lies over the nerve of pointed finite
  sets.
* `FurtherTheory.GluedHomology.MfldOp.mono_incl`,
  `FurtherTheory.GluedHomology.MfldOp.exists_incl_eq`: it is injective, and its image consists of
  the simplices all of whose vertices are families of members of `P`.
-/

universe v u u'

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite InfinityCat

noncomputable section

namespace FurtherTheory.GluedHomology

/-- A simplicial functor `F` does not change the chain of images of a simplex under a functor to a
category, when this functor factors through the functor underlying `F`. -/
theorem toNerveApp_comp_enriched {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    {B : Type u'} [Category B] {G : C ⥤ B} {G' : D ⥤ B} (hG : CoherentNerve.IsConstantOnEdges G)
    (hG' : CoherentNerve.IsConstantOnEdges G') (h : CoherentNerve.underlying F ⋙ G' = G) (m : ℕ)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C) :
    CoherentNerve.toNerveApp hG' m (S.comp SSet F) = CoherentNerve.toNerveApp hG m S := by
  subst h
  unfold CoherentNerve.toNerveApp
  congr 1
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact congrArg G'.map (CoherentNerve.underlying_comp_map S F _)

variable {n : ℕ} {P Q : ManifoldClass.{u} n}
  (h : ∀ (M : Type u) [TopologicalSpace M], P.Mem M → Q.Mem M)

/-- The members of a class, as members of a larger class. -/
def Mfld.incl : Mfld P ⥤ Mfld Q where
  obj M := ⟨M.1, h _ M.2⟩
  map f := f

namespace MfldOp

/-- The topological category of finite families of manifolds of a class. -/
abbrev Fam (P : ManifoldClass.{u} n) : Type (u + 1) :=
  OperadicNerve.Fam (Mfld.forget P) Mfld.continuous_comp

/-- The functor from families of members of `P` to families of members of a larger class `Q`. -/
def Fam.incl : Fam P ⥤ Fam Q where
  obj X := ⟨X.1, fun i => (Mfld.incl h).obj (X.2 i)⟩
  map f := f

/-- The simplicial functor from families of members of `P` to families of members of `Q`; it is
the identity on the spaces of morphisms. -/
def Fam.inclEnriched : EnrichedFunctor SSet.{u} (Fam P) (Fam Q) where
  obj := (Fam.incl h).obj
  map X Y := 𝟙 (TopCat.toSSet.obj (TopCat.of (X ⟶ Y)))
  map_id _ := Category.comp_id _
  map_comp _ Y _ := (Category.comp_id _).trans ((congrArg (· ≫ eComp SSet _ Y _)
    (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm

/-- The functor underlying the inclusion of families is the inclusion of families. -/
theorem Fam.underlying_inclEnriched :
    CoherentNerve.underlying (Fam.inclEnriched h) = Fam.incl h :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (by
    rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
    exact OperadicNerve.Fam.homEquiv'_symm_eq _)

/-- The map from the families of members of `P` to those of a larger class `Q`. -/
def incl : MfldOp P ⟶ MfldOp Q :=
  CoherentNerve.mapOfEnriched (Fam.inclEnriched h)

/-- The inclusion of a class in a larger one lies over the nerve of pointed finite sets. -/
theorem incl_comp_proj : incl h ≫ proj Q = proj P := by
  ext d S
  refine toNerveApp_comp_enriched (Fam.inclEnriched h)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) ?_ d.unop.len S
  rw [Fam.underlying_inclEnriched]
  rfl

/-- A family of manifolds is determined by its image in a larger class. -/
theorem Fam.incl_obj_injective : Function.Injective (Fam.incl h).obj := by
  rintro ⟨k, X⟩ ⟨k', X'⟩ hX
  obtain ⟨rfl, hX⟩ := Sigma.mk.inj hX
  refine congrArg (Sigma.mk k) (funext fun i => Subtype.ext ?_)
  exact congrArg (fun M : Mfld Q => M.1) (congrFun (eq_of_heq hX) i)

/-- The inclusion of a class in a larger one is injective on simplices. -/
instance mono_incl : Mono (incl h) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun _ => (mono_iff_injective _).2
    (CoherentNerve.comp_injective (Fam.incl_obj_injective h) fun _ _ _ _ _ => id)

/-- A simplex of families of members of `Q` whose vertices are families of members of `P` is a
simplex of families of members of `P`. -/
theorem exists_incl_eq {d : SimplexCategoryᵒᵖ} (τ : (MfldOp Q).obj d)
    (hτ : ∀ (v : ⦋0⦌ ⟶ d.unop) i, P.Mem ((OperadicNerve.family ((MfldOp Q).map v.op τ)).2 i)) :
    ∃ σ, (incl h).app d σ = τ :=
  CoherentNerve.exists_comp_eq (G := Fam.inclEnriched h) (fun _ _ _ _ _ => id) τ
    (fun a => ⟨(τ.obj ⟨a⟩).1, fun i => ⟨((τ.obj ⟨a⟩).2 i).1,
      hτ (SimplexCategory.const ⦋0⦌ d.unop a.down) i⟩⟩) (fun _ => rfl) fun _ _ _ _ => ⟨_, rfl⟩

end MfldOp

end FurtherTheory.GluedHomology

end
