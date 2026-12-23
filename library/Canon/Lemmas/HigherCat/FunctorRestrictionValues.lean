import Canon.HigherCat.FunctorRestriction
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The zigzag of the functor category on represented spaces, and in one direction

The two legs of the zigzag that compares the homotopy coherent transformations out of `A × E`
with the homotopy coherent maps from `E` into the functor category out of `A`.  For a represented
`E`, with any number of directions and any two functors from `Γ`, restriction along the cells is
a weak homotopy equivalence, by the coherent Yoneda lemma.  The collapse leg is injective on all
simplices, and with one direction it is an isomorphism.  So with one direction the two legs are
weak homotopy equivalences on every represented space.

## Main results

* `HigherCat.symmMonoidalNUpleFun.isWeakEquivalence_restrictCells_representable`
* `HigherCat.symmMonoidalFun.toNUpleFun_app_injective`
* `HigherCat.symmMonoidalFun.isIso_toNUpleFun_one`
* `HigherCat.symmMonoidalFun.restrictCells_notMem_range_toNUpleFun`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {n : ℕ} (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The identity of a multi-index is a universal element of the represented presheaf. -/
def representableIdElement (k : Fin n → SimplexCategory) :
    UniversalElement (yoneda.obj k ⋙ uliftFunctor.{u, 0}) (op k) where
  elt := ULift.up (𝟙 k)
  arrow p := p.down.op
  map_arrow p := ULift.ext _ _ (Category.comp_id p.down)
  arrow_map f := Quiver.Hom.unop_inj (Category.comp_id f.unop)

/-- Evaluation at the identity is a left inverse of restriction along the cells of a represented
n-uple simplicial space. -/
theorem symmMonoidalNUpleFun.restrictCells_evalAt_id (k : Fin n → SimplexCategory) :
    symmMonoidalNUpleFun.restrictCells A B ((representableFunctor.{u} n).obj k) ≫
      coherentNat.evalAt (op k) (ULift.up (𝟙 k) :
        (((representableFunctor.{u} n).obj k).obj (op k)) _⦋0⦌) = 𝟙 _ := by
  ext q Z
  show SSet.yonedaEquiv ((CoherentFamily.ofParam
    (symmMonoidalNUpleFun.restrictCellsTrans A B ((representableFunctor.{u} n).obj k))
      (SSet.yonedaEquiv.symm Z)).evalAt (op k) (ULift.up (𝟙 k))) = Z
  refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply Z)
  refine congrArg SSet.yonedaEquiv ?_
  ext q' p
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext q'' ⟨⟨a, f⟩, t, s⟩
  refine congrArg (fun z => (((SSet.yonedaEquiv.symm Z).app q' p).1 m σ).app q'' (((a, z) :
    ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (representableFunctor.{u} n).obj k)).obj σ.left).obj q''), t, s)) ?_
  exact ULift.ext _ _ ((congrArg (f.down ≫ ·) (Category.id_comp (𝟙 k))).trans
    (Category.comp_id f.down))

/-- Restriction along the cells of a represented n-uple simplicial space is a weak homotopy
equivalence, for all `A` and `B`. -/
theorem symmMonoidalNUpleFun.isWeakEquivalence_restrictCells_representable
    (k : Fin n → SimplexCategory) :
    IsWeakEquivalence
      (symmMonoidalNUpleFun.restrictCells A B ((representableFunctor.{u} n).obj k)) := by
  refine IsWeakEquivalence.of_comp_right
    ((representableIdElement.{u} k).isWeakEquivalence_evalAt (symmMonoidalNUpleFun A B)) ?_
  rw [show symmMonoidalNUpleFun.restrictCells A B ((representableFunctor.{u} n).obj k) ≫
    coherentNat.evalAt (F := (yoneda.obj k ⋙ uliftFunctor.{u, 0}) ⋙ discrete)
      (op k) (representableIdElement.{u} k).elt = 𝟙 _ from
        symmMonoidalNUpleFun.restrictCells_evalAt_id A B k]
  exact isWeakEquivalence_id _

/-- The collapse leg is injective on all simplices: every cell of a walking cell is the class of
a morphism of multi-indices. -/
theorem symmMonoidalFun.toNUpleFun_app_injective (E : NUpleSimplicialSpace.{u} n)
    (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((symmMonoidalFun.toNUpleFun A B E).app q) := by
  intro φ ψ h
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext q' x
  refine Subtype.ext (funext fun j => funext fun τ => ?_)
  ext q'' ⟨⟨a, c⟩, t, s⟩
  obtain ⟨f, hf⟩ := Quot.exists_rep c.down
  have e := congrArg (fun z => z.app q'' (((a, ULift.up f) :
    ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (representableFunctor.{u} n).obj σ.right.unop)).obj τ.left).obj q''), t, s))
    (congrFun (congrFun (congrArg Subtype.val (congrArg (fun z => z.app q' x)
      (congrFun (congrFun (congrArg Subtype.val h) m) σ))) j) τ)
  rw [show c = ULift.up (Quot.mk _ f) from ULift.ext _ _ hf.symm]
  exact e

/-- With one direction the collapse leg is an isomorphism, for every `E`. -/
theorem symmMonoidalFun.isIso_toNUpleFun_one (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (E : NUpleSimplicialSpace.{u} 1) : IsIso (symmMonoidalFun.toNUpleFun A B E) := by
  have h1 : ∀ k : Fin 1 → SimplexCategory,
      IsIso ((NUpleSimplicialSpace.toCellSet 1).app k) := by
    intro k
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    rw [isIso_iff_bijective]
    refine ⟨fun f g hfg => ?_, fun c => Quot.exists_rep c⟩
    refine congrArg (Quot.lift id ?_) hfg
    rintro a b ⟨i, hi, -⟩
    exact funext fun j => hi j (le_of_eq (Subsingleton.elim j i))
  have h2 : ∀ k : (Fin 1 → SimplexCategory)ᵒᵖ,
      IsIso ((symmMonoidalFun.collapse A B).app k) := by
    intro k
    have := h1 k.unop
    let α := Functor.uncurry.obj A ◁ Functor.whiskerLeft
      (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ)
      (Functor.whiskerRight ((NUpleSimplicialSpace.toCellSet 1).app k.unop)
        (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)))
    exact ⟨coherentNat.precomp (inv α) (Functor.uncurry.obj B),
      (coherentNat.precomp_comp _ _ _).symm.trans
        ((congrArg (coherentNat.precomp · _) (IsIso.inv_hom_id α)).trans
          (coherentNat.precomp_id _ _)),
      (coherentNat.precomp_comp _ _ _).symm.trans
        ((congrArg (coherentNat.precomp · _) (IsIso.hom_inv_id α)).trans
          (coherentNat.precomp_id _ _))⟩
  have := h2
  have : IsIso (symmMonoidalFun.collapse A B) := NatIso.isIso_of_isIso_app _
  exact ⟨coherentNat.postcomp E (inv (symmMonoidalFun.collapse A B)),
    by rw [symmMonoidalFun.toNUpleFun, ← coherentNat.postcomp_comp, IsIso.hom_inv_id,
      coherentNat.postcomp_id],
    by rw [symmMonoidalFun.toNUpleFun, ← coherentNat.postcomp_comp, IsIso.inv_hom_id,
      coherentNat.postcomp_id]⟩

/-- A transformation out of the product with a represented space that separates two morphisms
with the same class in the walking cell restricts to a map that is not in the image of the
collapse leg. -/
theorem symmMonoidalFun.restrictCells_notMem_range_toNUpleFun (k : Fin n → SimplexCategory)
    (τ : Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{u} n).obj k) ⟶ Functor.uncurry.obj B)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌)
    {f g : d.2.unop ⟶ k} (hfg : NUpleSimplicialSpace.CellRel f g)
    (hne : (τ.app d).app (op ⦋0⦌) (a, ULift.up f) ≠ (τ.app d).app (op ⦋0⦌) (a, ULift.up g)) :
    (symmMonoidalNUpleFun.restrictCells A B ((representableFunctor.{u} n).obj k)).app (op ⦋0⦌)
        (coherentNat.ofNatTrans τ) ∉
      Set.range ((symmMonoidalFun.toNUpleFun A B ((representableFunctor.{u} n).obj k)).app
        (op ⦋0⦌)) := by
  rintro ⟨W, hW⟩
  let e : (((representableFunctor.{u} n).obj k).obj (op k)) _⦋0⦌ := ULift.up (𝟙 k)
  let Z := (coherentNat.evalAt (op k) e).app (op ⦋0⦌) W
  have hZ : ((symmMonoidalFun.collapse A B).app (op k)).app (op ⦋0⦌) Z =
      coherentNat.ofNatTrans τ := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentNat.postcomp_evalAt (F := (representableFunctor.{u} n).obj k)
        (symmMonoidalFun.collapse A B) (op k) e) (op ⦋0⦌)) W
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (symmMonoidalNUpleFun.restrictCells_evalAt_id A B k) (op ⦋0⦌)) (coherentNat.ofNatTrans τ)
    exact h1.symm.trans ((congrArg ((coherentNat.evalAt (op k) e).app (op ⦋0⦌)) hW).trans h2)
  have key : ∀ f : d.2.unop ⟶ k,
      (coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k)) d
          (a, ULift.up (Quot.mk _ f))).app (op ⦋0⦌) Z =
        (τ.app d).app (op ⦋0⦌) (a, ULift.up f) := by
    intro f
    have e1 : (symmMonoidalFun.collapse A B).app (op k) ≫
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{u} n).obj k)) d
            (a, ULift.up f) =
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k)) d
            (a, ULift.up (Quot.mk _ f)) := coherentNat.precomp_evalAt _ _ _
    rw [← e1]
    change (coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{u} n).obj k)) d
          (a, ULift.up f)).app (op ⦋0⦌)
        (((symmMonoidalFun.collapse A B).app (op k)).app (op ⦋0⦌) Z) = _
    rw [hZ]
    exact coherentNat.evalAt_ofNatTrans τ d _
  refine hne ((key f).symm.trans (Eq.trans ?_ (key g)))
  rw [Quot.sound hfg]

/-- With two directions, the square with two objects in the direction `1`: its projection out of
the product of the constant point with the represented space of `(0, 1)` restricts to a map of
that space that is not in the image of the collapse leg. -/
theorem symmMonoidalFun.not_surjective_toNUpleFun_zero_one :
    ¬ Function.Surjective ((symmMonoidalFun.toNUpleFun
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 2 (Δ[0] : SSet.{0})))
      ((Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))
      ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)) := by
  intro h
  let v : Fin 2 → (zeroIndex 2 ⟶ (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory)) := fun c j =>
    match j with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ c
  let τ : Functor.uncurry.obj ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const 2 (Δ[0] : SSet.{0}))) ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin 2 → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]) ⟶
      Functor.uncurry.obj ((Functor.const SegalGamma).obj
        ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])) :=
    { app := fun d => snd _ _
      naturality := fun d d' f => by ext q x; rfl }
  refine symmMonoidalFun.restrictCells_notMem_range_toNUpleFun _ _ _ τ
    ((0 : ℕ), op (zeroIndex 2)) (SSet.stdSimplex.obj₀Equiv.symm 0)
    (f := v 0) (g := v 1) ⟨0, fun j hj => ?_, 0, SimplexCategory.isTerminalZero.hom_ext _ _⟩
    (fun e => ?_) (h _)
  · rw [Fin.le_zero_iff.1 hj]
  · exact absurd (congrArg (fun g : ULift (zeroIndex 2 ⟶ _) => (g.down 1).toOrderHom 0) e)
      (by decide)

end HigherCat
