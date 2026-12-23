/-
The linear Gray categories of pairs as a functor on relations.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Map

/-!
# Pairs of related objects as a functor

## Main definitions

* `Related.total`: the linear Gray categories of pairs with their central functors, as a functor.
* `Related.fst`, `Related.snd`: its natural transformations to the two sides.

## Main results

* `Related.isWeakEquivalence_fst`, `Related.isWeakEquivalence_snd`: when they are weak equivalences.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayRelation
open GrayCategories (functor_ext)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {i j : ι}

namespace Related

section

variable {A B C : Related.{w, u} k ι E}

/-- Morphisms to a linear Gray category of pairs are equal if they are equal as strict functors and
on the first side. -/
theorem cat_ext {X : CentralCat.{w, u} k ι E} {f g : X ⟶ B.cat} (h : f.functor = g.functor)
    (h' : f ≫ B.fstHom = g ≫ B.fstHom) : f = g := by
  refine centralHom_ext h fun i e => cell_of_fst rfl rfl ?_ HEq.rfl ?_
  · rw [h]
  · have h₁ := congrArg (fun f => Cells.cell (compatIso f i e).hom) h'
    have h₂ : Cells.cell (compatIso B.fstHom i e).hom = 1 := B.cell_fstIso i e
    rwa [cell_compatIso_comp, cell_compatIso_comp, h₂, mul_one, mul_one] at h₁

variable (Φ : A ⟶ B)

/-- The morphism to the first side is natural. -/
theorem catMap_fst : Φ.catMap ≫ B.fstHom = A.fstHom ≫ Φ.left :=
  centralHom_ext rfl fun i e => by
    have h₁ : Cells.cell (compatIso A.fstHom i e).hom = 1 := A.cell_fstIso i e
    have h₂ : Cells.cell (compatIso B.fstHom i e).hom = 1 := B.cell_fstIso i e
    rw [cell_compatIso_comp, cell_compatIso_comp, h₁, h₂, mul_one, map_one, one_mul]
    exact Φ.valueIso_fst i e

/-- The second member of an endomorphism of a renamed pair. -/
theorem snd_castEnd {X Y : LinearGrayCat.{w, u} k ι} {R : GrayRelation X Y} {a b : R.pairs i j}
    (h : a = b) (z : a ⟶ a) : PairPredicates.Hom.snd ((LinearTwoCat.castEnd h).obj z) =
      (LinearTwoCat.castEnd (congrArg PairPredicates.Obj.snd h)).obj
        (PairPredicates.Hom.snd z) := by
  subst h; rfl

/-- The morphism to the second side is natural. -/
theorem catMap_snd : Φ.catMap ≫ B.sndHom = A.sndHom ≫ Φ.right :=
  centralHom_ext (functor_ext fun α => congrArg GrayCategories.cell
    (second_eq (Φ.two (two_second α)))) fun i e => by
      have h₁ : Cells.cell (compatIso A.sndHom i e).hom = 1 := A.cell_sndIso i e
      have h₂ : Cells.cell (compatIso B.sndHom i e).hom = 1 := B.cell_sndIso i e
      have h : PairPredicates.Hom.snd ((Φ.grayMap.endMap i).obj (A.value i e)) =
          (Φ.right.functor.endMap i).obj ((A.right.central.fn i).obj e) := snd_castEnd _ _
      rw [cell_compatIso_comp, cell_compatIso_comp, h₁, h₂, mul_one, map_one, one_mul]
      exact (congrArg Cells.cell (second_eq (B.rel.P.two_eqToIso (Φ.endMap_fst (A.value i e)) rfl h
        rfl
        (Φ.iso i e)))).trans (cell_eqToIso_trans (B := B.right.toGrayCat.hom i i) _ _ _)

end

/-- The linear Gray categories of pairs, with their central functors.  Their 2-morphisms are those
of the first side. -/
def total : Related.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E where
  obj A := A.cat
  map Φ := Φ.catMap
  map_id A := cat_ext (functor_ext fun _ => rfl)
    ((catMap_fst (𝟙 A)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  map_comp Φ Ψ := cat_ext (functor_ext fun _ => rfl) (by
    rw [catMap_fst, Category.assoc, catMap_fst, ← Category.assoc, catMap_fst]
    exact (Category.assoc _ _ _).symm)

/-- The first side of a pair. -/
def fst : total (k := k) (ι := ι) (E := E) ⟶ leftFunctor where
  app := fstHom
  naturality _ _ Φ := catMap_fst Φ

/-- The second side of a pair. -/
noncomputable def snd : total (k := k) (ι := ι) (E := E) ⟶ rightFunctor where
  app := sndHom
  naturality _ _ Φ := catMap_snd Φ

/-- The first sides of pairs are a weak equivalence if they are all 1-morphisms up to isomorphism,
and generate. -/
theorem isWeakEquivalence_fst (A : Related.{w, u} k ι E)
    (h₁ : ∀ {i j : ι} {a b : A.rel.P.Obj i j} (f : a.fst ⟶ b.fst),
      ∃ F : PairPredicates.Hom a b, Nonempty (F.fst ≅ f))
    (h₀ : ∀ i j, (A.left.toGrayCat.hom i j).Generates fun a : A.rel.P.Obj i j => a.fst) :
    LinearGrayCat.Functor.IsWeakEquivalence (fst.app A).functor :=
  A.rel.isWeakEquivalence_fstFunctor h₁ h₀

/-- The second sides of pairs are a weak equivalence if they are all 1-morphisms up to isomorphism,
and generate, and every 2-morphism of the second side belongs to exactly one pair. -/
theorem isWeakEquivalence_snd (A : Related.{w, u} k ι E)
    (h₂ : ∀ {i j : ι} {a b : A.rel.P.Obj i j} (f g : PairPredicates.Hom a b) (κ : f.snd ⟶ g.snd),
      ∃! θ : f.fst ⟶ g.fst, A.rel.two θ κ)
    (h₁ : ∀ {i j : ι} {a b : A.rel.P.Obj i j} (f : a.snd ⟶ b.snd),
      ∃ F : PairPredicates.Hom a b, Nonempty (F.snd ≅ f))
    (h₀ : ∀ i j, (A.right.toGrayCat.hom i j).Generates fun a : A.rel.P.Obj i j => a.snd) :
    LinearGrayCat.Functor.IsWeakEquivalence (snd.app A).functor :=
  A.rel.isWeakEquivalence_sndFunctor h₂ h₁ h₀

end Related

end FurtherProofs.MultifusionClassification
