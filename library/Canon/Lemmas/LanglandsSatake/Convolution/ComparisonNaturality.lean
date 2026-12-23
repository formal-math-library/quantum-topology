import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalkNatural
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ComparisonMaps

/-!
# The comparisons of inverse images and external products are natural

The comparison of inverse images along a composite takes `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`, those of external
products with inverse images take `1 ⊗ (m ⊠ n)` to `(1 ⊗ m) ⊠ n` and `m ⊠ (1 ⊗ n)`.  So they commute
with maps of D-modules, and products of classes that are moved along them are natural.

## Main results

* `LanglandsSatake.IsPullbackComposition.natural`
* `LanglandsSatake.IsPairingPullback.natural_left`,
  `LanglandsSatake.IsPairingPullback.natural_right`
* `LanglandsSatake.gradedComp_moved_natural`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prod

variable {k : Type u} [Field k] [CharZero k]

section Moved

variable {C D E C' D' E' : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Category* D] [Abelian D]
  [HasExt.{u} D] [Category* E] [Abelian E] [HasExt.{u} E] [Category* C'] [Abelian C']
  [HasExt.{u} C'] [Category* D'] [Abelian D'] [HasExt.{u} D'] [Category* E'] [Abelian E']
  [HasExt.{u} E']
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F : E ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G' : C' ⥤ D') [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  (F' : E' ⥤ D') [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- A product of two moved families is natural in both. -/
theorem gradedComp_moved_natural {A B A₁ B₁ : C} {R S R₁ : E} {Z Z₁ : D}
    {y : ∀ n, Abelian.Ext A B n} {y₁ : ∀ n, Abelian.Ext A₁ B₁ n} (x : ∀ n, Abelian.Ext R S n)
    {γ : Z ⟶ G.obj A} {γ₁ : Z₁ ⟶ G.obj A₁} {θ : G.obj B ⟶ F.obj R} {θ₁ : G.obj B₁ ⟶ F.obj R₁}
    {f : Z₁ ⟶ Z} {p : B₁ ⟶ B} {q : A₁ ⟶ A} {g : R₁ ⟶ R} (hγ : f ≫ γ = γ₁ ≫ G.map q)
    (hθ : G.map p ≫ θ = θ₁ ≫ F.map g) (hy : gradedPost y₁ p = gradedPre q y) :
    gradedComp (gradedPre γ₁ (gradedPost (gradedMap G y₁) θ₁)) (gradedMap F (gradedPre g x)) =
      gradedPre f (gradedComp (gradedPre γ (gradedPost (gradedMap G y) θ)) (gradedMap F x)) := by
  rw [gradedMap_gradedPre, ← gradedPost_gradedComp, gradedPre_gradedPost, gradedPost_gradedPost,
    ← hθ, ← gradedPost_gradedPost, ← gradedMap_gradedPost, hy, gradedMap_gradedPre,
    gradedPre_gradedPost, gradedPre_gradedPre, ← hγ, ← gradedPre_gradedPre, gradedPre_gradedComp]

/-- The equation of associated families is carried along maps of all objects. -/
theorem equation_of_natural {A B A₁ B₁ : C} {R S R₁ : E} {A' B' A₁' B₁' : C'} {R' S' R₁' : E'}
    {Z Z₁ W W₁ : D} {Y Y₁ : D'} {y : ∀ n, Abelian.Ext A B n} {y₁ : ∀ n, Abelian.Ext A₁ B₁ n}
    {x : ∀ n, Abelian.Ext R S n} {y' : ∀ n, Abelian.Ext A' B' n}
    {y₁' : ∀ n, Abelian.Ext A₁' B₁' n} {x' : ∀ n, Abelian.Ext R' S' n}
    {γ : Z ⟶ G.obj A} {γ₁ : Z₁ ⟶ G.obj A₁} {θ : G.obj B ⟶ F.obj R} {θ₁ : G.obj B₁ ⟶ F.obj R₁}
    {γ' : Y ⟶ G'.obj A'} {γ₁' : Y₁ ⟶ G'.obj A₁'} {θ' : G'.obj B' ⟶ F'.obj R'}
    {θ₁' : G'.obj B₁' ⟶ F'.obj R₁'} {δ : Z ⟶ W} {δ₁ : Z₁ ⟶ W₁} {t : W ⟶ T.obj Y}
    {t₁ : W₁ ⟶ T.obj Y₁} {a : T.obj (F'.obj S') ⟶ F.obj S}
    {f : Z₁ ⟶ Z} {p : B₁ ⟶ B} {q : A₁ ⟶ A} {g : R₁ ⟶ R} {f' : Y₁ ⟶ Y} {p' : B₁' ⟶ B'}
    {q' : A₁' ⟶ A'} {g' : R₁' ⟶ R'} {v : W₁ ⟶ W}
    (hγ : f ≫ γ = γ₁ ≫ G.map q) (hθ : G.map p ≫ θ = θ₁ ≫ F.map g)
    (hγ' : f' ≫ γ' = γ₁' ≫ G'.map q') (hθ' : G'.map p' ≫ θ' = θ₁' ≫ F'.map g')
    (ht : v ≫ t = t₁ ≫ T.map f') (hδ : δ₁ ≫ v = f ≫ δ) (hy : gradedPost y₁ p = gradedPre q y)
    (hy' : gradedPost y₁' p' = gradedPre q' y')
    (h : gradedComp (gradedPre γ (gradedPost (gradedMap G y) θ)) (gradedMap F x) =
      gradedPre (δ ≫ t) (gradedPost (gradedMap T (gradedComp
        (gradedPre γ' (gradedPost (gradedMap G' y') θ')) (gradedMap F' x'))) a)) :
    gradedComp (gradedPre γ₁ (gradedPost (gradedMap G y₁) θ₁)) (gradedMap F (gradedPre g x)) =
      gradedPre (δ₁ ≫ t₁) (gradedPost (gradedMap T (gradedComp
        (gradedPre γ₁' (gradedPost (gradedMap G' y₁') θ₁')) (gradedMap F' (gradedPre g' x'))))
          a) := by
  rw [gradedComp_moved_natural G F x hγ hθ hy, gradedComp_moved_natural G' F' x' hγ' hθ' hy', h,
    gradedMap_gradedPre, gradedPre_gradedPost, gradedPre_gradedPre, gradedPre_gradedPre,
    Category.assoc, ← ht, ← Category.assoc, ← Category.assoc, hδ]

end Moved

/-- The comparison of inverse images along a composite is natural. -/
theorem IsPullbackComposition.natural {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {e : f ≫ g = h}
    {M M₁ : SheafOfModules.{u} (differentialOperatorSheaf Z)} (i : M₁ ⟶ M)
    {γ : (modulePullback h).obj M ⟶ (modulePullback f).obj ((modulePullback g).obj M)}
    (hγ : IsPullbackComposition e M γ)
    {γ₁ : (modulePullback h).obj M₁ ⟶ (modulePullback f).obj ((modulePullback g).obj M₁)}
    (hγ₁ : IsPullbackComposition e M₁ γ₁) :
    (modulePullback h).map i ≫ γ =
      γ₁ ≫ (modulePullback f).map ((modulePullback g).map i) := by
  subst e
  refine ((isGeneratedBy_univ M₁).transferPullback _).hom_ext ?_
  rintro _ ⟨⟨V, m⟩, _, rfl⟩
  refine (congrArg (γ.val.app _) (map_transferUnitOn _ i _ m)).trans
    ((hγ _ V _ le_rfl le_rfl).trans ?_)
  refine Eq.symm ((congrArg (((modulePullback f).map ((modulePullback g).map i)).val.app _)
    (hγ₁ _ V m le_rfl le_rfl)).trans ((map_transferUnitOn _ _ _ _).trans ?_))
  exact congrArg _ (map_transferUnitOn _ i _ m)

variable {X Y X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [Smooth X'.hom] [Smooth Y'.hom]

/-- The comparison `(a × 1)^* (M ⊠ N) ⟶ a^* M ⊠ N` is natural in `M`. -/
theorem IsPairingPullback.natural_left {M M₁ : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {a : X' ⟶ X} (i : M₁ ⟶ M)
    {θ : (modulePullback (prod.map a (𝟙 Y))).obj (((externalProduct X Y).obj M).obj N) ⟶
      ((externalProduct X' Y).flip.obj N).obj ((modulePullback a).obj M)}
    (hθ : IsPairingPullback (prod.map a (𝟙 Y)) (externalPairing X Y M N)
      (externalPairing X' Y ((modulePullback a).obj M) N) (fun _ => transferUnitOn a M le_rfl)
      (fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O)) θ)
    {θ₁ : (modulePullback (prod.map a (𝟙 Y))).obj (((externalProduct X Y).obj M₁).obj N) ⟶
      ((externalProduct X' Y).flip.obj N).obj ((modulePullback a).obj M₁)}
    (hθ₁ : IsPairingPullback (prod.map a (𝟙 Y)) (externalPairing X Y M₁ N)
      (externalPairing X' Y ((modulePullback a).obj M₁) N) (fun _ => transferUnitOn a M₁ le_rfl)
      (fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O)) θ₁) :
    (modulePullback (prod.map a (𝟙 Y))).map (((externalProduct X Y).map i).app N) ≫ θ =
      θ₁ ≫ ((externalProduct X' Y).flip.obj N).map ((modulePullback a).map i) := by
  refine IsPairingPullback.eq (u := fun U => (transferUnitOn a M le_rfl).comp
      (i.val.app (op U)).hom.toAddMonoidHom)
    (v := fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O))
    (φ' := externalPairing X' Y ((modulePullback a).obj M) N)
    (by simp) (by simp) (isGeneratedBy_externalPairing X Y M₁ N) ?_ ?_
  · intro W U V m n hW hW'
    refine (congrArg (θ.val.app (op W)) ((map_transferUnitOn _ _ hW _).trans
      (congrArg (transferUnitOn _ _ hW) ?_))).trans (hθ W U V _ n hW hW')
    have h := externalProduct_map_externalPairing i (𝟙 N) U V m n
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  · have h := hθ₁.comp_externalProduct_map (u' := fun U => (transferUnitOn a M le_rfl).comp
        (i.val.app (op U)).hom.toAddMonoidHom)
      (v' := fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O))
      ((modulePullback a).map i) (𝟙 N) (fun U m => map_transferUnitOn a i le_rfl m)
      (fun _ _ => rfl)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

/-- The comparison `(1 × b)^* (M ⊠ N) ⟶ M ⊠ b^* N` is natural in `N`. -/
theorem IsPairingPullback.natural_right {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N₁ : SheafOfModules.{u} (differentialOperatorSheaf Y)} {b : Y' ⟶ Y} (j : N₁ ⟶ N)
    {θ : (modulePullback (prod.map (𝟙 X) b)).obj (((externalProduct X Y).obj M).obj N) ⟶
      ((externalProduct X Y').obj M).obj ((modulePullback b).obj N)}
    (hθ : IsPairingPullback (prod.map (𝟙 X) b) (externalPairing X Y M N)
      (externalPairing X Y' M ((modulePullback b).obj N))
      (fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn b N le_rfl) θ)
    {θ₁ : (modulePullback (prod.map (𝟙 X) b)).obj (((externalProduct X Y).obj M).obj N₁) ⟶
      ((externalProduct X Y').obj M).obj ((modulePullback b).obj N₁)}
    (hθ₁ : IsPairingPullback (prod.map (𝟙 X) b) (externalPairing X Y M N₁)
      (externalPairing X Y' M ((modulePullback b).obj N₁))
      (fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn b N₁ le_rfl) θ₁) :
    (modulePullback (prod.map (𝟙 X) b)).map (((externalProduct X Y).obj M).map j) ≫ θ =
      θ₁ ≫ ((externalProduct X Y').obj M).map ((modulePullback b).map j) := by
  refine IsPairingPullback.eq
    (u := fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
    (v := fun V => (transferUnitOn b N le_rfl).comp (j.val.app (op V)).hom.toAddMonoidHom)
    (φ' := externalPairing X Y' M ((modulePullback b).obj N))
    (by simp) (by simp) (isGeneratedBy_externalPairing X Y M N₁) ?_ ?_
  · intro W U V m n hW hW'
    refine (congrArg (θ.val.app (op W)) ((map_transferUnitOn _ _ hW _).trans
      (congrArg (transferUnitOn _ _ hW) ?_))).trans (hθ W U V m _ hW hW')
    have h := externalProduct_map_externalPairing (𝟙 M) j U V m n
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h
  · have h := hθ₁.comp_externalProduct_map
      (u' := fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
      (v' := fun V => (transferUnitOn b N le_rfl).comp (j.val.app (op V)).hom.toAddMonoidHom)
      (𝟙 M) ((modulePullback b).map j) (fun _ _ => rfl) (fun V n => map_transferUnitOn b j le_rfl n)
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h

end LanglandsSatake
