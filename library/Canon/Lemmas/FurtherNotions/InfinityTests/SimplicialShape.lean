import Canon.InfinityCat.NDelta
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.SimplexCategoryOp
import Canon.Lemmas.InfinityCat.NerveAsSmall

/-!
# The shape of simplicial objects is sifted

The nerve of the opposite of a category equivalent to the simplex category is sifted (Lurie,
*Higher topos theory*, Lemma 5.5.8.4).  So the shape of simplicial objects is sifted in every
universe, and geometric realisations are sifted colimits.

* `InfinityCat.isSifted_nDelta_one`
* `InfinityCat.small_nDelta_one`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FoundationalLemmas SiftedCategory

noncomputable section

namespace InfinityCat

/-- A category has a weakly contractible nerve when an equivalent one has transformations from the
identity and from a constant functor to one functor. -/
theorem isWeakEquivalence_nerve_of_equivalence {A : Type u} [SmallCategory A] {B : Type v}
    [Category.{w} B] (e : A ≌ B) {T : B ⥤ B} {b : B} (α : 𝟭 B ⟶ T)
    (β : (Functor.const B).obj b ⟶ T) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve A)) := by
  let α' : 𝟭 A ⟶ e.functor ⋙ T ⋙ e.inverse :=
    e.unit ≫ Functor.whiskerLeft e.functor (Functor.whiskerRight α e.inverse)
  let β' : (Functor.const A).obj (e.inverse.obj b) ⟶ e.functor ⋙ T ⋙ e.inverse :=
    { app := fun X => e.inverse.map (β.app (e.functor.obj X))
      naturality := fun X Y f => (Category.id_comp _).trans ((congrArg e.inverse.map
        ((Category.id_comp _).symm.trans (β.naturality (e.functor.map f)))).trans
          (e.inverse.map_comp _ _)) }
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (SSet.const (nerveEquiv.symm (e.inverse.obj b))) ?_
    (congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (homotopyMk (nerveHomotopy β') (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _))).trans
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk (nerveHomotopy α')
      (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _))).symm

/-- A category equivalent to the simplex category has weakly contractible categories of pairs of
maps into two objects. -/
theorem isWeakEquivalence_nerve_costructuredArrow_diag_of_equivalence {D : Type u} [SmallCategory D]
    (E : D ⥤ SimplexCategory) [E.IsEquivalence] (y : D × D) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from
      (nerve (CostructuredArrow (Functor.diag D) y))) := by
  let P := CostructuredArrow.post (Functor.diag D) (E.prod E) y
  let Q := CostructuredArrow.pre E (Functor.diag SimplexCategory) (E.obj y.1, E.obj y.2)
  have : (E.prod E).Full := ⟨fun f => ⟨(E.preimage f.1, E.preimage f.2),
    Prod.ext (E.map_preimage _) (E.map_preimage _)⟩⟩
  have : (E.prod E).Faithful := ⟨fun h => Prod.ext (E.map_injective (congrArg Prod.fst h))
    (E.map_injective (congrArg Prod.snd h))⟩
  have : P.IsEquivalence := inferInstance
  have : Q.IsEquivalence := inferInstance
  exact isWeakEquivalence_nerve_of_equivalence (P.asEquivalence.trans Q.asEquivalence)
    (toAddVertex _ _) (fromFirstPair _ _)

/-- The nerve of the opposite of a product is the product of the nerves of the opposites. -/
def nerveOpDiagIso (D : Type u) [SmallCategory D] : nerve (D × D)ᵒᵖ ≅ nerve Dᵒᵖ ⊗ nerve Dᵒᵖ where
  hom :=
    lift (nerveMap (CategoryTheory.Prod.fst D D).op) (nerveMap (CategoryTheory.Prod.snd D D).op)
  inv :=
    { app := fun _ ↦ ↾fun xy ↦ Functor.prod' xy.1 xy.2 ⋙ (prodOpEquiv D).inverse
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The nerve of the opposite of a category equivalent to the simplex category is sifted. -/
theorem isSifted_nerve_op_of_equivalence {D : Type u} [SmallCategory D] (E : D ⥤ SimplexCategory)
    [E.IsEquivalence] : IsSifted (nerve Dᵒᵖ) := by
  refine ⟨⟨nerveEquiv.symm (op (E.inv.obj ⦋0⦌))⟩, ?_⟩
  have h : IsCofinal (opFunctor.map (nerveMap (Functor.diag D))) :=
    Cofinal.isRightCofinal_nerveMap_of_isWeakEquivalence _
      (isWeakEquivalence_nerve_costructuredArrow_diag_of_equivalence E)
  have e : (SSet.nerveOppositeIso D).hom ≫ opFunctor.map (nerveMap (Functor.diag D)) ≫
      (SSet.nerveOppositeIso (D × D)).inv = nerveMap (Functor.diag D).op := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    rfl
  have h' := ((isCofinal_iso_comp_iff (SSet.nerveOppositeIso D) _).2
    (h.comp_iso (SSet.nerveOppositeIso (D × D)).symm)).comp_iso (nerveOpDiagIso D)
  rw [Iso.symm_hom, e] at h'
  exact h'

/-- The shape of simplicial objects is sifted. -/
theorem isSifted_nDelta_one : IsSifted (NDelta.{u} 1) := by
  let D := AsSmall.{u} (DeltaN.{u} 1)
  let E : D ⥤ SimplexCategory :=
    { obj := fun X => (AsSmall.down.obj X).shape 0
      map := fun f => AsSmall.down.map f 0 }
  have : E.Full := ⟨fun {X Y} g => ⟨AsSmall.up.map (X := AsSmall.down.obj X)
    (Y := AsSmall.down.obj Y) (Fin.cons g fun i => i.elim0), rfl⟩⟩
  have : E.Faithful := ⟨fun h => ULift.ext _ _ (funext fun i => by rwa [Subsingleton.elim i 0])⟩
  have : E.EssSurj := ⟨fun S => ⟨AsSmall.up.obj (DeltaN.of fun _ => S), ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := { }
  obtain ⟨⟨x⟩, hc⟩ := isSifted_nerve_op_of_equivalence E
  let e : nerve Dᵒᵖ ≅ NDelta.{u} 1 :=
    { hom := { app := fun _ => ↾fun F => F ⋙ AsSmall.down.op }
      inv := { app := fun _ => ↾fun F => F ⋙ AsSmall.up.op } }
  refine ⟨⟨e.hom.app _ x⟩, ?_⟩
  have hd : lift (𝟙 (NDelta.{u} 1)) (𝟙 _) =
      e.symm.hom ≫ lift (𝟙 _) (𝟙 _) ≫ (tensorIso e e).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hd]
  exact (isCofinal_iso_comp_iff e.symm _).2 (hc.comp_iso (tensorIso e e))

/-- The simplices of the shape of simplicial objects form small sets. -/
theorem small_nDelta_one (n : SimplexCategoryᵒᵖ) : Small.{w} ((NDelta.{u} 1).obj n) := by
  let F : DeltaN.{u} 1 ⥤ (Fin 1 → SimplexCategory) := { obj := DeltaN.shape, map := id }
  let G : (Fin 1 → SimplexCategory) ⥤ DeltaN.{u} 1 := { obj := DeltaN.of, map := id }
  exact ⟨ULift.{w} (ComposableArrows (Fin 1 → SimplexCategory)ᵒᵖ n.unop.len),
    ⟨{ toFun := fun X => ⟨X ⋙ F.op⟩
       invFun := fun X => X.down ⋙ G.op
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }⟩⟩

end InfinityCat
