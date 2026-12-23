import Canon.Lemmas.CategoryTheory.SplitConjugate
import Canon.Lemmas.CategoryTheory.SplitExtensionComparison
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Canon.Lemmas.IntegralTransform.ComonadicComparison

/-!
# The comparison of cofree objects through a map of comonads

A square `β : l ≫ f' ≅ f` of forgetful functors with right adjoints `g` and `g'` gives a map of
comonads `g ≫ f ⟶ g' ≫ f'` compatible with the counits.  When `f'` is conservative the comparison
of cofree objects is invertible as soon as this map is.  If both comonads are split extensions of
the identity by fully faithful functors in the homotopy category, this holds as soon as the map is
invertible at a family detecting invertibility: the degree one part is then a natural map of
shifts, known from its values on generators.  This is the comparison of the comonad of dual
numbers with that of the de Rham cohomology of the multiplicative group.

## Main results

* `CategoryTheory.Bicategory.comonadMap_comp_counit`
* `InfinityCat.TwoCells.exists_splitting_counit`: the comonad splits when the monad does.
* `InfinityCat.TwoCells.isIso_mateEquiv_of_split`: invertibility from generators.
-/

universe w v u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {l : a ⟶ b}
  {f : a ⟶ c} {g : c ⟶ a} {f' : b ⟶ c} {g' : c ⟶ b} (adj₁ : f ⊣ g) (adj₂ : f' ⊣ g')

/-- The map of comonads given by a square of forgetful functors. -/
noncomputable def comonadMap (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β] : g ≫ f ⟶ g' ≫ f' :=
  g ◁ ((ρ_ f).inv ≫ inv β) ≫ (α_ g l f').inv ≫ (mateEquiv adj₁ adj₂ β ≫ (λ_ g').hom) ▷ f'

/-- The map of comonads is compatible with the counits. -/
theorem comonadMap_comp_counit (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β] :
    comonadMap adj₁ adj₂ β ≫ adj₂.counit = adj₁.counit := by
  have h : ((mateEquiv adj₁ adj₂ β ≫ (λ_ g').hom) ▷ f') ≫ adj₂.counit =
      (α_ g l f').hom ≫ g ◁ (β ≫ (ρ_ f).hom) ≫ adj₁.counit := by
    simp only [mateEquiv_apply']
    calc
      _ = 𝟙 _ ⊗≫ g ◁ l ◁ adj₂.unit ▷ f' ⊗≫ g ◁ β ▷ (g' ≫ f') ⊗≫
          (adj₁.counit ▷ (g' ≫ f') ≫ 𝟙 c ◁ adj₂.counit) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ g ◁ l ◁ adj₂.unit ▷ f' ⊗≫
          g ◁ (β ▷ (g' ≫ f') ≫ (f ≫ 𝟙 c) ◁ adj₂.counit) ⊗≫ adj₁.counit ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ g ◁ l ◁ leftZigzag adj₂.unit adj₂.counit ⊗≫ g ◁ β ⊗≫ adj₁.counit ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        dsimp only [leftZigzag]
        bicategory
      _ = _ := by
        rw [adj₂.left_triangle]
        bicategory
  rw [comonadMap, Category.assoc, Category.assoc, h]
  simp [← whiskerLeft_comp_assoc]

/-- If whiskering with `f'` reflects invertibility, the comparison of cofree objects is invertible
when the map of comonads is. -/
theorem isIso_mateEquiv_of_comonadMap (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β]
    (hf' : ∀ ⦃x y : c ⟶ b⦄ (γ : x ⟶ y), IsIso (γ ▷ f') → IsIso γ)
    [h : IsIso (comonadMap adj₁ adj₂ β)] : IsIso (mateEquiv adj₁ adj₂ β) := by
  rw [comonadMap] at h
  simp only [isIso_comp_left_iff] at h
  simpa only [isIso_comp_right_iff] using hf' _ h

/-- For adjunctions `h ⊣ f ⊣ g` the unit of the monad, followed by the pairing with the comonad,
is the counit of the comonad. -/
theorem whiskerLeft_unit_comp_counit {h : c ⟶ a} (adj₀ : h ⊣ f) (adj₁ : f ⊣ g) :
    (g ≫ f) ◁ adj₀.unit ≫ (adj₀.comp adj₁).counit = (ρ_ _).hom ≫ adj₁.counit := by
  simp only [Adjunction.comp_counit, Adjunction.compCounit]
  calc
    _ = 𝟙 _ ⊗≫ g ◁ rightZigzag adj₀.unit adj₀.counit ⊗≫ adj₁.counit ⊗≫ 𝟙 _ := by
      dsimp only [rightZigzag]
      bicategory
    _ = _ := by
      rw [adj₀.right_triangle]
      bicategory

end CategoryTheory.Bicategory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatCofree (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D E : SSet.QCat.{u}} {l : D ⟶ E} {f : D ⟶ C} {g : C ⟶ D} {f' : E ⟶ C} {g' : C ⟶ E}

/-- The counit of the comonad of `h ⊣ f ⊣ g` is conjugate to the unit of the monad on homotopy
categories. -/
theorem conjugateEquiv_toHo_unit {h : C ⟶ D} (adj₀ : Bicategory.Adjunction h f)
    (adj₁ : Bicategory.Adjunction f g) :
    conjugateEquiv (homotopyAdjunction (adj₀.comp adj₁))
      (homotopyAdjunction (Bicategory.Adjunction.id C)) (toHo.map adj₀.unit) =
      toHo.map adj₁.counit := by
  ext X
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  apply ((homotopyAdjunction (Bicategory.Adjunction.id C)).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  refine (conjugateEquiv_counit _ _ _ _).trans ?_
  have h₂ := congrArg (fun m => (toHo.map m).app (Truncated.HomotopyCategory.mk x))
    (Bicategory.whiskerLeft_unit_comp_counit adj₀ adj₁)
  refine (congrArg₂ (· ≫ ·) (toHo_whiskerLeft_app (g ≫ f) adj₀.unit x).symm ?_).trans
    ((toHo_comp_app _ _ _).symm.trans (h₂.trans ((toHo_comp_app _ _ _).trans
      ((congrArg (· ≫ _) (toHo_rightUnitor_app (g ≫ f) _)).trans
        ((Category.id_comp _).trans ?_)))))
  · rfl
  · refine Eq.symm ?_
    refine (congrArg₂ (· ≫ ·) (functor_id_map _) (toHo_leftUnitor_app (𝟙 C) _)).trans ?_
    exact Category.comp_id _

open Limits in
/-- **The comonad splits when the monad does.**  If the unit of the monad of `h ⊣ f ⊣ g` extends
to pointwise split short sequences on the homotopy category by a left adjoint `N`, then the counit
of the comonad does so by the right adjoint `N'`. -/
theorem exists_splitting_counit {h : C ⟶ D} (adj₀ : Bicategory.Adjunction h f)
    (adj₁ : Bicategory.Adjunction f g)
    [Preadditive (((truncation 2).obj C.obj).HomotopyCategory)]
    [(HoCat.functor (𝟙 C)).Additive] [(HoCat.functor (h ≫ f)).Additive]
    {N N' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory} [N.Additive] (adjN : N ⊣ N')
    (q : toHo.obj (h ≫ f) ⟶ N) (w : ∀ a, (toHo.map adj₀.unit).app a ≫ q.app a = 0)
    (hs : ∀ a, Nonempty (ShortComplex.mk _ _ (w a)).Splitting) :
    ∃ (ι : N' ⟶ toHo.obj (g ≫ f)) (w' : ∀ x, ι.app x ≫ (toHo.map adj₁.counit).app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting := by
  let adjP := homotopyAdjunction (Bicategory.Adjunction.id C)
  let adjT := homotopyAdjunction (adj₀.comp adj₁)
  rw [← conjugateEquiv_toHo_unit adj₀ adj₁]
  exact ⟨conjugateEquiv adjN adjT q,
    fun x => Adjunction.conjugateEquiv_app_comp_eq_zero adjP adjT adjN _ q w x,
    fun x => Adjunction.nonempty_splitting_conjugateEquiv adjP adjT adjN _ q w hs x⟩

open Limits in
/-- **The comparison of cofree objects from generators.**  Let `f'` be conservative and let both
comonads be split extensions of the identity by fully faithful functors on the homotopy category.
The comparison of cofree objects is invertible when a family whose images detect invertibility
sees invertibility along its maps to objects at which the map of comonads is so. -/
theorem isIso_mateEquiv_of_split (adj₁ : Bicategory.Adjunction f g)
    (adj₂ : Bicategory.Adjunction f' g') (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β]
    (hf' : IsConservative f'.hom)
    [Preadditive (((truncation 2).obj C.obj).HomotopyCategory)]
    {N N' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory} [N.Full] [N'.Full] [N'.Faithful]
    {ι : N ⟶ toHo.obj (g ≫ f)} {ι' : N' ⟶ toHo.obj (g' ≫ f')}
    (w : ∀ x, ι.app x ≫ (toHo.map adj₁.counit).app x = 0)
    (w' : ∀ x, ι'.app x ≫ (toHo.map adj₂.counit).app x = 0)
    (hT : ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting)
    (hT' : ∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting)
    {J : Type*} (s : J → ((truncation 2).obj C.obj).HomotopyCategory)
    (hdet : ∀ ⦃X Y : ((truncation 2).obj C.obj).HomotopyCategory⦄ (m : X ⟶ Y),
      (∀ j, Function.Bijective fun a : N.obj (s j) ⟶ X => a ≫ m) → IsIso m)
    (hs : ∀ (j : J) (a : N.obj (s j) ⟶ N'.obj (s j)),
      (∀ (y : _) (φ : s j ⟶ y), IsIso ((toHo.map (Bicategory.comonadMap adj₁ adj₂ β)).app y) →
        N.map φ ≠ 0 → a ≫ N'.map φ ≠ 0) → IsIso a) :
    IsIso (Bicategory.mateEquiv adj₁ adj₂ β) := by
  have h := NatTrans.isIso_of_split_detecting w w' hT hT'
    (toHo.map (Bicategory.comonadMap adj₁ adj₂ β))
    ((toHo.map_comp _ _).symm.trans
      (congrArg toHo.map (Bicategory.comonadMap_comp_counit adj₁ adj₂ β))) s hdet hs
  have : IsIso (Bicategory.comonadMap adj₁ adj₂ β) :=
    (isIso_iff_forall_app _).2 fun k => h.out.elim fun i hi =>
      ⟨i.app _, congr_app hi.1 _, congr_app hi.2 _⟩
  exact Bicategory.isIso_mateEquiv_of_comonadMap adj₁ adj₂ β fun _ _ γ hγ =>
    isIso_of_forall_whiskerRight (fun _ : Unit => f') (fun _ _ e he => hf' e (he ())) γ
      fun _ => hγ

end InfinityCat.TwoCells
