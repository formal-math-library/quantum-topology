/-
The restriction of a homotopy coherent natural transformation along a pairing, at a vertex,
as a precomposition.
-/
import Canon.Bordism.Higher.BoundaryTheory
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# The vertices of a restriction along a pairing are precompositions

A pairing `ι d : F(d) × S ⟶ F'(d)` of diagrams of simplicial sets and a vertex `s` of `S`
give a natural transformation `x ↦ ι (x, s)` from `F` to `F'`, and the restriction along the
pairing of a homotopy coherent natural transformation `Z` out of `F'` is, at the vertex `s`,
the composite of `Z` with this natural transformation.

* `HigherCat.coherentNat.restrict_app_eq_precomp`: the statement for homotopy coherent
  natural transformations.
* `HigherCat.symmMonoidalFun.restrict_app_eq_objMap_precomp`: the statement for symmetric
  monoidal functors between functors from Segal's category `Γ` to n-uple simplicial spaces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Maps

variable {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{u}} {S : SSet.{u}}

/-- At a vertex `s` at which a pairing `ι` is the natural transformation `β`, the restriction
of a transformation `Z` is the composite of `β` and `Z`. -/
theorem coherentNat.restrict_app_eq_precomp (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) {C : D ⥤ SSet.{u}}
    (Z : coherentNat F' C _⦋0⦌) (s : S _⦋0⦌) (β : F ⟶ F')
    (hs : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (x : (F.obj d).obj c),
      (ι d).app c (x, S.map (c.unop.const ⦋0⦌ 0).op s) = (β.app d).app c x) :
    (coherentNat.restrict ι hι Z).app (op ⦋0⦌) s = (coherentNat.precomp β C).app (op ⦋0⦌) Z := by
  refine Subtype.ext ((coherentNat.restrict_app_vertex ι hι Z s).trans ?_)
  funext n σ
  have h : pairTwist S Δ[n] (ι σ.left) (SSet.const (X := Δ[0]) s) =
      β.app σ.left ▷ (Δ[n] ⊗ Δ[0]) := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (hs σ.left c x.1) rfl
  exact congrArg (· ≫ Z.1 n σ) h

end Maps

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {S : SSet.{u}}

/-- At a vertex `s` at which a pairing `j` of `A` with `S` into `A'` is the map `ι` of
`Γ`-objects, the restriction of a symmetric monoidal functor `Z` out of `A'` is the composite
of `ι` and `Z`. -/
theorem symmMonoidalFun.restrict_app_eq_objMap_precomp
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun A' B).Obj)
    (s : S _⦋0⦌) (ι : A ⟶ A')
    (hs : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (x : ((A.obj m).obj K).obj c),
      (j m K).app c (x, S.map (c.unop.const ⦋0⦌ 0).op s) = ((ι.app m).app K).app c x) :
    (symmMonoidalFun.restrict j hmap happ Z).app (op ⦋0⦌) s =
      NUpleSimplicialSpace.objMap (symmMonoidalFun.precomp ι B) Z :=
  coherentNat.restrict_app_eq_precomp
    (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A')
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ)) Z s
    (Functor.uncurry.map ι ▷ _)
    (fun d c x => Prod.ext (hs d.1 d.2 c x.1) rfl)

end HigherCat
