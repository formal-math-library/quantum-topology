import Canon.Lemmas.IntegralTransform.CofreeComparison
import Canon.Lemmas.IntegralTransform.DeformationClass

/-!
# The map of comonads at a nontrivial deformation

Let `β : l ≫ f' ≅ f` be a square of forgetful functors and `d` an object of the source.  The
comparison of cofree objects carries the image of the unit at `d` to the unit at `l d`.  So the
map of comonads is invertible at `f d` as soon as the image of the unit does not split, the cones
of the two units have only invertible nonzero maps between them and no maps of degree minus one
come from `l d`.  For the transform of a curve this is the nontriviality of the universal local
system along the derived point, and no class is computed.

## Main results

* `InfinityCat.TwoCells.map_unit_comp_mateEquiv_app`: the two units and the comparison.
* `InfinityCat.TwoCells.isIso_comonadMap_app_of_not_isSplitMono`: invertibility at `f d`.
* `InfinityCat.TwoCells.isEquivalence_of_split_comonad`: the equivalence on one component.
-/

universe w v u

open CategoryTheory SSet Simplicial CategoryTheory.Pretriangulated
open SSet.Truncated.HomotopyCategory (mk)

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {l : a ⟶ b}
  {f : a ⟶ c} {g : c ⟶ a} {f' : b ⟶ c} {g' : c ⟶ b} (adj₁ : f ⊣ g) (adj₂ : f' ⊣ g')

/-- The map of comonads is the comparison of cofree objects after `f'`, up to an isomorphism. -/
theorem exists_comonadMap_eq (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β] :
    ∃ A : g ≫ f ⟶ (g ≫ l) ≫ f', IsIso A ∧
      comonadMap adj₁ adj₂ β = A ≫ (mateEquiv adj₁ adj₂ β ≫ (λ_ g').hom) ▷ f' :=
  ⟨g ◁ ((ρ_ f).inv ≫ inv β) ≫ (α_ g l f').inv, inferInstance, (Category.assoc _ _ _).symm⟩

end CategoryTheory.Bicategory

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatGenerators (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D E : SSet.QCat.{u}} {l : D ⟶ E} {f : D ⟶ C} {g : C ⟶ D} {f' : E ⟶ C} {g' : C ⟶ E}
  (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction f' g')

/-- The image of the unit followed by the comparison of cofree objects is the unit followed by
the square. -/
theorem map_unit_comp_mateEquiv_app (β : l ≫ f' ⟶ f ≫ 𝟙 C) (d : D.obj _⦋0⦌) :
    (HoCat.functor l).map ((toHo.map adj₁.unit).app (mk d)) ≫
        (toHo.map (Bicategory.mateEquiv adj₁ adj₂ β)).app (mk (f.hom.app _ d)) =
      (toHo.map adj₂.unit).app (mk (l.hom.app _ d)) ≫
        (HoCat.functor g').map ((toHo.map β).app (mk d)) := by
  refine (congrArg ((HoCat.functor l).map _ ≫ ·)
    (toHo_mateEquiv_app adj₁ adj₂ β (f.hom.app _ d))).trans ?_
  let u := (toHo.map adj₁.unit).app (mk d)
  have hn : (HoCat.functor l).map u ≫
      (toHo.map adj₂.unit).app (mk (l.hom.app _ (g.hom.app _ (f.hom.app _ d)))) =
      (toHo.map adj₂.unit).app (mk (l.hom.app _ d)) ≫
        (HoCat.functor g').map ((HoCat.functor f').map ((HoCat.functor l).map u)) :=
    (congrArg (· ≫ _) (functor_id_map _).symm).trans
      (((toHo.map adj₂.unit).naturality _).trans (congrArg (_ ≫ ·) (functor_comp_map f' g' _)))
  have hβ : (HoCat.functor f').map ((HoCat.functor l).map u) ≫
      (toHo.map β).app (mk (g.hom.app _ (f.hom.app _ d))) =
      (toHo.map β).app (mk d) ≫ (HoCat.functor (𝟙 C)).map ((HoCat.functor f).map u) :=
    (congrArg (· ≫ _) (functor_comp_map l f' u).symm).trans
      (((toHo.map β).naturality u).trans (congrArg (_ ≫ ·) (functor_comp_map f (𝟙 C) u)))
  have ht : (HoCat.functor (𝟙 C)).map ((HoCat.functor f).map u) ≫
      (HoCat.functor (𝟙 C)).map ((toHo.map adj₁.counit).app (mk (f.hom.app _ d))) = 𝟙 _ := by
    refine ((HoCat.functor (𝟙 C)).map_comp _ _).symm.trans ?_
    exact (congrArg _ ((homotopyAdjunction adj₁).left_triangle_components (mk d))).trans
      ((HoCat.functor (𝟙 C)).map_id _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine ((congrArg (_ ≫ ·) ((HoCat.functor g').map_comp _ _).symm).trans
    ((HoCat.functor g').map_comp _ _).symm).trans ?_
  exact congrArg (HoCat.functor g').map ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hβ).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ht).trans (Category.comp_id _)))))

/-- **Invertibility at a nontrivial deformation.**  The map of comonads is invertible at `f d`
when the image of the unit at `d` does not split, the cones of that map and of the unit at `l d`
have only invertible nonzero maps between them and no maps of degree minus one come from `l d`. -/
theorem isIso_comonadMap_app_of_not_isSplitMono (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β]
    [Preadditive ((truncation 2).obj E.obj).HomotopyCategory]
    [Limits.HasZeroObject ((truncation 2).obj E.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj E.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj E.obj).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj E.obj).HomotopyCategory] (d : D.obj _⦋0⦌)
    {Q Q' : ((truncation 2).obj E.obj).HomotopyCategory}
    {p : mk (l.hom.app _ (g.hom.app _ (f.hom.app _ d))) ⟶ Q}
    {δ : Q ⟶ (mk (l.hom.app _ d))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((HoCat.functor l).map ((toHo.map adj₁.unit).app (mk d))) p δ ∈
      distTriang ((truncation 2).obj E.obj).HomotopyCategory)
    {p' : mk (g'.hom.app _ (f'.hom.app _ (l.hom.app _ d))) ⟶ Q'}
    {δ' : Q' ⟶ (mk (l.hom.app _ d))⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk ((toHo.map adj₂.unit).app (mk (l.hom.app _ d))) p' δ' ∈
      distTriang ((truncation 2).obj E.obj).HomotopyCategory)
    (hns : ¬IsSplitMono ((HoCat.functor l).map ((toHo.map adj₁.unit).app (mk d))))
    (hsimple : ∀ θ : Q ⟶ Q', θ ≠ 0 → IsIso θ)
    (hvan : ∀ b : mk (l.hom.app _ d) ⟶ Q'⟦(-1 : ℤ)⟧, b = 0) :
    IsIso ((toHo.map (Bicategory.comonadMap adj₁ adj₂ β)).app (mk (f.hom.app _ d))) := by
  let M := (toHo.map (Bicategory.mateEquiv adj₁ adj₂ β)).app (mk (f.hom.app _ d))
  let b := (HoCat.functor g').map ((toHo.map β).app (mk d))
  have : IsIso ((toHo.map β).app (mk d)) := (isIso_iff_forall_app β).1 ‹_› d
  have hb : IsIso b := Functor.map_isIso (HoCat.functor g') ((toHo.map β).app (mk d))
  let bi := @inv _ _ _ _ b hb
  have hm : IsIso (M ≫ bi) :=
    isIso_hom₂_of_not_isSplitMono hT hT' (Iso.refl _) (M ≫ bi)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ bi)
        (map_unit_comp_mateEquiv_app adj₁ adj₂ β d)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (@IsIso.hom_inv_id _ _ _ _ b hb)).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm))))) hns hsimple hvan
  have hM : IsIso M := @IsIso.of_isIso_comp_right _ _ _ _ _ M bi (@IsIso.inv_isIso _ _ _ _ b hb) hm
  obtain ⟨A, hA₂, hA₃⟩ := Bicategory.exists_comonadMap_eq adj₁ adj₂ β
  have hA := (isIso_iff_forall_app A).1 hA₂ (f.hom.app _ d)
  have hB : IsIso ((toHo.map (Bicategory.mateEquiv adj₁ adj₂ β ≫
      (Bicategory.leftUnitor g').hom)).app (mk (f.hom.app _ d))) :=
    (congrArg (fun m => IsIso m) (toHo_comp_app _ _ _)).mpr
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hM
        ((isIso_iff_forall_app (Bicategory.leftUnitor g').hom).1 (Iso.isIso_hom _) _))
  have hC := @Functor.map_isIso _ _ _ _ _ _ (HoCat.functor f') _ hB
  refine ((congrArg (fun m => IsIso m) ?_).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ hA hC))
  refine (congrArg (fun m => (toHo.map m).app _) hA₃).trans
    ((toHo_comp_app A _ _).trans (congrArg (_ ≫ ·) (toHo_whiskerRight_app _ f' _)))

open MonoidalCategory in
/-- **A comparison of two adjunctions with split comonads.**  Let `f` be conservative with both
adjoints and split monad, `f'` comonadic with split comonad, the quotient and kernel functors
being fully faithful, and let the left adjoint `l` commute with `f` and `f'`.  Then `l` is an
equivalence as soon as the map of comonads is invertible at `f d` for a set of objects `d` that
tells the invertible maps between the images of each member of a detecting family, as the closed
points do for line bundles. -/
theorem isEquivalence_of_split_comonad {r : E ⟶ D} {h : C ⟶ D}
    (adj : Bicategory.Adjunction l r) (adj₀ : Bicategory.Adjunction h f)
    (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β] (hf : IsConservative f.hom) (hf' : IsConservative f'.hom)
    (hlim : ∀ y : E.obj _⦋0⦌, ∃ (K : SSet.{u}) (c : K ⊗ Δ[1] ⟶ E.obj.op),
      IsColimitCocone c (opObjEquiv.symm y) ∧
      IsColimitCocone (c ≫ opFunctor.map f'.hom) (opObjEquiv.symm (f'.hom.app _ y)) ∧
      ∀ v : K _⦋0⦌, ∃ x, opObjEquiv ((ι₀ ≫ c).app _ v) = g'.hom.app _ x)
    [Preadditive ((truncation 2).obj C.obj).HomotopyCategory]
    [(HoCat.functor (𝟙 C)).Additive] [(HoCat.functor (h ≫ f)).Additive]
    {N M M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory}
    [N.Additive] [M.Full] [M'.Full] [M'.Faithful] (adjN : N ⊣ M)
    (q : toHo.obj (h ≫ f) ⟶ N) (w : ∀ a, (toHo.map adj₀.unit).app a ≫ q.app a = 0)
    (hN : ∀ a, Nonempty (ShortComplex.mk _ _ (w a)).Splitting)
    {ι' : M' ⟶ toHo.obj (g' ≫ f')} (w' : ∀ x, ι'.app x ≫ (toHo.map adj₂.counit).app x = 0)
    (hM' : ∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting)
    {J : Type*} (s : J → ((truncation 2).obj C.obj).HomotopyCategory)
    (hdet : ∀ ⦃X Y : ((truncation 2).obj C.obj).HomotopyCategory⦄ (m : X ⟶ Y),
      (∀ j, Function.Bijective fun a : M.obj (s j) ⟶ X => a ≫ m) → IsIso m)
    (P : Set (D.obj _⦋0⦌))
    (hP : ∀ d ∈ P, IsIso ((toHo.map (Bicategory.comonadMap adj₁ adj₂ β)).app (mk (f.hom.app _ d))))
    (hs : ∀ (j : J) (a : M.obj (s j) ⟶ M'.obj (s j)),
      (∀ d ∈ P, ∀ φ : s j ⟶ mk (f.hom.app _ d), M.map φ ≠ 0 → a ≫ M'.map φ ≠ 0) → IsIso a) :
    IsEquivalence l.hom := by
  obtain ⟨ι, hι, hsplit⟩ := exists_splitting_counit adj₀ adj₁ adjN q w hN
  have : IsIso (Bicategory.mateEquiv adj₁ adj₂ β) :=
    isIso_mateEquiv_of_split adj₁ adj₂ β hf' hι w' hsplit hM' s hdet fun j a ha =>
      hs j a fun d hd φ => ha _ φ (hP d hd)
  exact isEquivalence_of_comonad adj adj₀ adj₁ adj₂ β hf hf' hlim

end InfinityCat.TwoCells
