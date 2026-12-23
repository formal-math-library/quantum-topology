import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullyFaithfulPostcomp
import Canon.Lemmas.InfinityCat.MappingSpaceInvertible

/-!
# Whiskering with a functor that is fully faithful on a full subcategory

Let `Ψ : I ⟶ Q` be a functor of quasicategories that is fully faithful on the full subcategory of
`I` on a set `S` of objects.  Then whiskering with `Ψ` is bijective on the 2-cells of the homotopy
2-category between functors with values in `S`, and two such functors are naturally equivalent as
soon as their composites with `Ψ` are.

## Main results

* `InfinityCat.TwoCells.bijective_whiskerRight_of_isFullyFaithful`: the bijection.
* `InfinityCat.areNaturallyEquivalent_of_comp_isFullyFaithful`: natural equivalences are detected.
* `InfinityCat.isFullyFaithful_iUnion`: unions of sets on which `Ψ` is fully faithful.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SimplicialCategory (sHom)
open InfinityCat.MapEdge (mapVertex)
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

namespace InfinityCat

/-- A functor `M` is bijective on the morphisms between values of a full functor `L` when the
composite of `L` and `M` is fully faithful. -/
theorem bijective_map_of_full_comp {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (L : A ⥤ B) (M : B ⥤ E) [L.Full] [(L ⋙ M).Full] [(L ⋙ M).Faithful] {a a' : A} {b b' : B}
    (h : L.obj a = b) (h' : L.obj a' = b') : Function.Bijective fun m : b ⟶ b' => M.map m := by
  subst h h'
  refine ⟨fun m m' h => ?_, fun m => ?_⟩
  · obtain ⟨m, rfl⟩ := L.map_surjective m
    obtain ⟨m', rfl⟩ := L.map_surjective m'
    exact congrArg L.map ((L ⋙ M).map_injective h)
  · obtain ⟨m, rfl⟩ := (L ⋙ M).map_surjective m
    exact ⟨L.map m, rfl⟩

section

variable {K I Q : SSet.{u}} [Quasicategory I] [Quasicategory Q] {Ψ : I ⟶ Q} {S : Set (I _⦋0⦌)}
  (hΨ : SSet.Quasicategory.IsFullyFaithful ((fullSubcomplex I S).ι ≫ Ψ)) {a b : K ⟶ I}
  (ha : ∀ k, a.app _ k ∈ S) (hb : ∀ k, b.app _ k ∈ S)

include hΨ ha hb

/-- Composition with a functor that is fully faithful on the full subcategory on `S` is bijective
on the classes of transformations between functors with values in `S`. -/
theorem bijective_map_postcomp_of_isFullyFaithful :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj (sHom K I))
        (mapVertex a) ⟶ HomotopyCategory.mk (mapVertex b) =>
      (mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K) Ψ))).map m := by
  let ι := (fullSubcomplex I S).ι
  let L := mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K) ι))
  let M := mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K) Ψ))
  have hLM : (hoFunctor.map ((ihom K).map (ι ≫ Ψ))).toFunctor = L ⋙ M := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor]
    rfl
  have : L.Full := full_mapHomotopyCategory_of_isFullyFaithful (isFullyFaithful_ihom_map
    ((isFullyFaithful_iff_infinityCat _).2 (isFullyFaithful_fullSubcomplex_ι S)) K)
  have : (L ⋙ M).Full := hLM ▸ full_mapHomotopyCategory_of_isFullyFaithful
    (isFullyFaithful_ihom_map hΨ K)
  have : (L ⋙ M).Faithful := hLM ▸ faithful_mapHomotopyCategory_of_isFullyFaithful
    (isFullyFaithful_ihom_map hΨ K)
  exact bijective_map_of_full_comp L M
    (a := HomotopyCategory.mk (mapVertex (Subcomplex.lift a (range_le_fullSubcomplex a ha))))
    (a' := HomotopyCategory.mk (mapVertex (Subcomplex.lift b (range_le_fullSubcomplex b hb))))
    rfl rfl

/-- **Natural equivalences are detected** by a functor that is fully faithful on a full subcategory
in which the functors have their values. -/
theorem areNaturallyEquivalent_of_comp_isFullyFaithful
    (h : AreNaturallyEquivalent (a ≫ Ψ) (b ≫ Ψ)) : AreNaturallyEquivalent a b := by
  obtain ⟨i⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 h
  let M := mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K) Ψ))
  obtain ⟨f, hf⟩ := (bijective_map_postcomp_of_isFullyFaithful hΨ ha hb).2 i.hom
  obtain ⟨g, hg⟩ := (bijective_map_postcomp_of_isFullyFaithful hΨ hb ha).2 i.inv
  refine areNaturallyEquivalent_iff_nonempty_iso.2 ⟨⟨f, g,
    (bijective_map_postcomp_of_isFullyFaithful hΨ ha ha).1 ?_,
    (bijective_map_postcomp_of_isFullyFaithful hΨ hb hb).1 ?_⟩⟩
  · exact (M.map_comp f g).trans ((congrArg₂ (· ≫ ·) hf hg).trans
      (i.hom_inv_id.trans (M.map_id (HomotopyCategory.mk (mapVertex a))).symm))
  · exact (M.map_comp g f).trans ((congrArg₂ (· ≫ ·) hg hf).trans
      (i.inv_hom_id.trans (M.map_id (HomotopyCategory.mk (mapVertex b))).symm))

end

/-- A functor that is fully faithful on each member of a directed family of full subcategories is
fully faithful on their union. -/
theorem isFullyFaithful_iUnion {I Q : SSet.{u}} [Quasicategory I] [Quasicategory Q] {Ψ : I ⟶ Q}
    {J : Type*} {S : J → Set (I _⦋0⦌)} (hS : Directed (· ⊆ ·) S)
    (hΨ : ∀ j, SSet.Quasicategory.IsFullyFaithful ((fullSubcomplex I (S j)).ι ≫ Ψ)) :
    SSet.Quasicategory.IsFullyFaithful ((fullSubcomplex I (⋃ j, S j)).ι ≫ Ψ) := by
  intro x y
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((vertex_mem_fullSubcomplex_iff x.1).1 x.2)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((vertex_mem_fullSubcomplex_iff y.1).1 y.2)
  obtain ⟨k, hik, hjk⟩ := hS i j
  let f : (fullSubcomplex I (S k) : SSet.{u}) ⟶ (fullSubcomplex I (⋃ j, S j) : SSet.{u}) :=
    Subcomplex.lift (fullSubcomplex I (S k)).ι (range_le_fullSubcomplex _ fun z =>
      Set.mem_iUnion.2 ⟨k, (vertex_mem_fullSubcomplex_iff _).1 z.2⟩)
  have hf : SSet.Quasicategory.IsFullyFaithful f :=
    isFullyFaithful_of_comp_fullInclusion (isFullInclusion_infinityCat_fullSubcomplex _)
      ((isFullyFaithful_iff_infinityCat _).2 (isFullyFaithful_fullSubcomplex_ι (S k)))
  have h : SSet.Quasicategory.IsFullyFaithful (f ≫ (fullSubcomplex I (⋃ j, S j)).ι ≫ Ψ) := by
    rw [Subcomplex.lift_ι_assoc]
    exact hΨ k
  let x' : (fullSubcomplex I (S k) : SSet.{u}) _⦋0⦌ :=
    ⟨x.1, (vertex_mem_fullSubcomplex_iff x.1).2 (hik hi)⟩
  let y' : (fullSubcomplex I (S k) : SSet.{u}) _⦋0⦌ :=
    ⟨y.1, (vertex_mem_fullSubcomplex_iff y.1).2 (hjk hj)⟩
  have key := MappingClass.isHomotopyEquivalence_mapSpaceMap_of_comp_left (F := f)
    (G := (fullSubcomplex I (⋃ j, S j)).ι ≫ Ψ) (hf x' y') (h x' y')
  rwa [show f.app _ x' = x from rfl, show f.app _ y' = y from rfl] at key

namespace TwoCells

attribute [local instance] homCategoryQCat

variable {K I Q : SSet.QCat.{u}} {a b : K ⟶ I}

/-- Whiskering with a functor is composition with it on the homotopy categories of functors. -/
theorem base_whiskerRight (m : a ⟶ b) (Ψ : I ⟶ Q) :
    CatEnrichedOrdinary.Hom.base (Bicategory.whiskerRight m Ψ) =
      (mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K.obj) Ψ.hom))).map
        (CatEnrichedOrdinary.Hom.base m) := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [twoCell_whiskerRight h h₀ h₁ Ψ (by rw [← Category.assoc, h₀]; rfl)
    (by rw [← Category.assoc, h₁]; rfl)]
  rfl

/-- **Whiskering with a fully faithful functor is bijective** on the 2-cells between functors with
values in a set `S` of objects, if the functor is fully faithful on the full subcategory on `S`. -/
theorem bijective_whiskerRight_of_isFullyFaithful [Quasicategory I.obj] [Quasicategory Q.obj]
    {Ψ : I ⟶ Q} {S : Set (I.obj _⦋0⦌)}
    (hΨ : SSet.Quasicategory.IsFullyFaithful ((fullSubcomplex I.obj S).ι ≫ Ψ.hom))
    (ha : ∀ k, a.hom.app _ k ∈ S) (hb : ∀ k, b.hom.app _ k ∈ S) :
    Function.Bijective fun m : a ⟶ b => Bicategory.whiskerRight m Ψ := by
  have h := bijective_map_postcomp_of_isFullyFaithful hΨ ha hb
  refine ⟨fun m m' e => CatEnrichedOrdinary.Hom.ext _ _ (h.1 ?_), fun n => ?_⟩
  · exact (base_whiskerRight m Ψ).symm.trans
      ((congrArg CatEnrichedOrdinary.Hom.base e).trans (base_whiskerRight m' Ψ))
  · obtain ⟨m, hm⟩ := h.2 (CatEnrichedOrdinary.Hom.base n)
    exact ⟨CatEnrichedOrdinary.Hom.mk m, CatEnrichedOrdinary.Hom.ext _ _
      ((base_whiskerRight _ Ψ).trans hm)⟩

end TwoCells

end InfinityCat
