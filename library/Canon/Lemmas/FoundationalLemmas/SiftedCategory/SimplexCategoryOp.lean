import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FoundationalLemmas.Cofinal.ContractibleCommas
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# The opposite of the simplex category has a sifted nerve

A pair of monotone maps out of one simplex extends to the simplex with a new first vertex, sent
to the two first vertices, and the pair of maps out of the point to these vertices maps to the
extension.  So the pairs of maps into two given simplices form a contractible category and, by
Theorem A, the diagonal of the opposite of the simplex category is cofinal (Lurie, *Higher topos
theory*, Lemma 5.5.8.4): geometric realisations are sifted colimits.

## Main results

* `FoundationalLemmas.SiftedCategory.isWeakEquivalence_nerve_costructuredArrow_diag`: the comma
  categories of the diagonal of the simplex category are weakly contractible.
* `FoundationalLemmas.SiftedCategory.isSifted_nerve_simplexCategory_op`: the nerve of the opposite
  of the simplex category is sifted.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FoundationalLemmas.SiftedCategory

/-- The object with one more vertex, put first. -/
abbrev addVertex (c : SimplexCategory) : SimplexCategory := ⦋c.len + 1⦌

/-- A map extended to the new first vertex by the first vertex of its target. -/
def extendFirst {c a : SimplexCategory} (f : c ⟶ a) : addVertex c ⟶ a :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun i => f.toOrderHom i
      monotone' := fun i j h => by
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
          | succ j => exact f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h) }

/-- The inclusion of a simplex next to the new first vertex. -/
def succVertex (c : SimplexCategory) : c ⟶ addVertex c :=
  SimplexCategory.Hom.mk
    { toFun := Fin.succ
      monotone' := fun _ _ h => Fin.succ_le_succ_iff.2 h }

/-- The point at the new first vertex. -/
def firstVertex (c : SimplexCategory) : (⦋0⦌ : SimplexCategory) ⟶ addVertex c :=
  SimplexCategory.const _ _ 0

variable (a b : SimplexCategory)

/-- A morphism of pairs of maps extends to the new first vertices. -/
theorem comp_extendFirst {c c' x : SimplexCategory} (φ : c ⟶ c') {f' : c' ⟶ x} {f : c ⟶ x}
    (h : φ ≫ f' = f) : extendFirst (φ ≫ succVertex c') ≫ extendFirst f' = extendFirst f := by
  subst h
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Adding a first vertex to pairs of maps. -/
def addVertexFunctor : CostructuredArrow (Functor.diag SimplexCategory) (a, b) ⥤
    CostructuredArrow (Functor.diag SimplexCategory) (a, b) where
  obj X := CostructuredArrow.mk (Y := addVertex X.left) (extendFirst X.hom.1, extendFirst X.hom.2)
  map {X Y} φ := CostructuredArrow.homMk (extendFirst (φ.left ≫ succVertex Y.left)) (Prod.ext
    (comp_extendFirst φ.left (congrArg Prod.fst (CostructuredArrow.w φ)))
    (comp_extendFirst φ.left (congrArg Prod.snd (CostructuredArrow.w φ))))
  map_id X := CostructuredArrow.hom_ext _ _ (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by induction i using Fin.cases <;> rfl)))
  map_comp f g := CostructuredArrow.hom_ext _ _ (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by induction i using Fin.cases <;> rfl)))

/-- The pair of maps from the point to the first vertices. -/
def firstPair : CostructuredArrow (Functor.diag SimplexCategory) (a, b) :=
  CostructuredArrow.mk (Y := (⦋0⦌ : SimplexCategory))
    (SimplexCategory.const _ a 0, SimplexCategory.const _ b 0)

/-- A pair of maps maps to its extension. -/
def toAddVertex : 𝟭 _ ⟶ addVertexFunctor a b where
  app X := CostructuredArrow.homMk (succVertex X.left) (Prod.ext
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))
  naturality _ _ _ := CostructuredArrow.hom_ext _ _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

/-- The pair of first vertices maps to every extension. -/
def fromFirstPair : (Functor.const _).obj (firstPair a b) ⟶ addVertexFunctor a b where
  app X := CostructuredArrow.homMk (firstVertex X.left) (Prod.ext
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))
  naturality _ _ _ := CostructuredArrow.hom_ext _ _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

/-- **The pairs of maps into two simplices form a weakly contractible category.** -/
theorem isWeakEquivalence_nerve_costructuredArrow_diag (y : SimplexCategory × SimplexCategory) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from
      (nerve (CostructuredArrow (Functor.diag SimplexCategory) y))) := by
  obtain ⟨a, b⟩ := y
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (SSet.const (nerveEquiv.symm (firstPair a b))) ?_
    (congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (homotopyMk (nerveHomotopy (fromFirstPair a b)) (ι₀_nerveHomotopy _)
        (ι₁_nerveHomotopy _))).trans
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk (nerveHomotopy (toAddVertex a b))
      (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _))).symm

/-- The nerve of the opposite of a product is the product of the nerves of the opposites. -/
def nerveOpProdIso (C D : Type) [SmallCategory C] [SmallCategory D] :
    nerve (C × D)ᵒᵖ ≅ nerve Cᵒᵖ ⊗ nerve Dᵒᵖ where
  hom :=
    lift (nerveMap (CategoryTheory.Prod.fst C D).op) (nerveMap (CategoryTheory.Prod.snd C D).op)
  inv :=
    { app := fun _ ↦ ↾fun xy ↦ Functor.prod' xy.1 xy.2 ⋙ (prodOpEquiv C).inverse
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **The nerve of the opposite of the simplex category is sifted.** -/
theorem isSifted_nerve_simplexCategory_op : IsSifted (nerve SimplexCategoryᵒᵖ) := by
  refine ⟨⟨nerveEquiv.symm (op ⦋0⦌)⟩, ?_⟩
  have h : IsCofinal (opFunctor.map (nerveMap (Functor.diag SimplexCategory))) :=
    Cofinal.isRightCofinal_nerveMap_of_isWeakEquivalence _
      isWeakEquivalence_nerve_costructuredArrow_diag
  have e : (SSet.nerveOppositeIso SimplexCategory).hom ≫
      opFunctor.map (nerveMap (Functor.diag SimplexCategory)) ≫
        (SSet.nerveOppositeIso (SimplexCategory × SimplexCategory)).inv =
      nerveMap (Functor.diag SimplexCategory).op := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    rfl
  have h' := ((isCofinal_iso_comp_iff (SSet.nerveOppositeIso SimplexCategory) _).2
    (h.comp_iso (SSet.nerveOppositeIso (SimplexCategory × SimplexCategory)).symm)).comp_iso
      (nerveOpProdIso SimplexCategory SimplexCategory)
  rw [Iso.symm_hom, e] at h'
  exact h'

end FoundationalLemmas.SiftedCategory

end
