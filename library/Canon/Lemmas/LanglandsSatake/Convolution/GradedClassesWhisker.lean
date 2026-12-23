import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesUniversal

/-!
# Products of a map of graded classes with an object

The product of a map of graded classes along `μ` with an object `(Q, C)` is the image of its
family by `- ⊠ C` preceded by the comparison `θ` of inverse images along `μ × 1`, a transformation
of exact functors; likewise on the other side. Following a map of degree zero that commutes with
the parts keeps maps with the degrees of the parts.

## Main definitions

* `LanglandsSatake.ExternalSystem.thetaLeft`, `LanglandsSatake.ExternalSystem.thetaRight`

## Main results

* `LanglandsSatake.ExternalSystem.cls_prodHom_id_right`,
  `LanglandsSatake.ExternalSystem.cls_prodHom_id_left`
* `LanglandsSatake.PullbackSystem.Classes.mapsTo_comp_partsHoms_of_commutes`
-/

noncomputable section

open CategoryTheory Limits

universe w v v' u u'

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M}

namespace ExternalSystem

variable (E : ExternalSystem Φ) {P U Q : V} (μ : P ⟶ U)

/-- The comparison along `μ × 1`, natural in the first variable. -/
def thetaLeft (C : M Q) :
    (E.ext U Q).flip.obj C ⋙ Φ.pull (E.tmap μ (𝟙 Q)) ⟶ Φ.pull μ ⋙ (E.ext P Q).flip.obj C where
  app A := E.theta μ (𝟙 Q) A C ≫ ((E.ext P Q).obj _).map ((Φ.idMap Q).app C)
  naturality A A' a := by
    dsimp
    rw [reassoc_of% E.theta_naturality_left μ (𝟙 Q) a C, Category.assoc, NatTrans.naturality]

/-- The comparison along `1 × μ`, natural in the second variable. -/
def thetaRight (A : M Q) :
    (E.ext Q U).obj A ⋙ Φ.pull (E.tmap (𝟙 Q) μ) ⟶ Φ.pull μ ⋙ (E.ext Q P).obj A where
  app C := E.theta (𝟙 Q) μ A C ≫ ((E.ext Q P).map ((Φ.idMap Q).app A)).app _
  naturality C C' c := by
    dsimp
    rw [reassoc_of% E.theta_naturality_right (𝟙 Q) μ A c, Category.assoc, NatTrans.naturality]

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {Z : M U} {K : M P}
  {x : ∀ n, Abelian.Ext ((Φ.pull μ).obj Z) K n} (hx : IsEven x)

open PullbackSystem PullbackSystem.Classes

/-- **The family of the product with an object on the right.** -/
theorem cls_prodHom_id_right (C : M Q) :
    Hom.cls (E.prodHom (classHom μ x hx : (⟨U, Z⟩ : Φ.Classes) ⟶ ⟨P, K⟩) (𝟙 (⟨Q, C⟩ : Φ.Classes))) =
      gradedPre ((E.thetaLeft μ C).app Z) (gradedMap ((E.ext P Q).flip.obj C) x) := by
  change gradedPre (E.theta μ (𝟙 Q) Z C) (E.extClasses x (gradedOf ((Φ.idMap Q).app C))) = _
  rw [extClasses, gradedMap_gradedOf, gradedComp_gradedOf]
  have h := gradedMap_naturality ((E.ext P Q).flip.map ((Φ.idMap Q).app C)) x
  simp only [Functor.flip_map_app] at h
  erw [h]
  exact gradedPre_gradedPre _ _ _

/-- **The family of the product with an object on the left.** -/
theorem cls_prodHom_id_left (A : M Q) :
    Hom.cls (E.prodHom (𝟙 (⟨Q, A⟩ : Φ.Classes)) (classHom μ x hx : (⟨U, Z⟩ : Φ.Classes) ⟶ ⟨P, K⟩)) =
      gradedPre ((E.thetaRight μ A).app Z) (gradedMap ((E.ext Q P).obj A) x) := by
  change gradedPre (E.theta (𝟙 Q) μ A Z) (E.extClasses (gradedOf ((Φ.idMap Q).app A)) x) = _
  rw [extClasses, gradedMap_gradedOf, gradedOf_gradedComp]
  exact gradedPre_gradedPre _ _ _

end ExternalSystem

namespace PullbackSystem.Classes

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {W P P' : V} (f : P ⟶ W)
  {κ : Type} [Fintype κ] {N : κ → M P} {bN : Bicone N} {N' : κ → M P'} {bN' : Bicone N'}
  (d : κ → ℤ) (g : P' ⟶ P) (m : (Φ.pull g).obj bN.pt ⟶ bN'.pt)

omit [Fintype κ] in
/-- Following a map of degree zero that commutes with the parts keeps the degrees of the parts. -/
theorem mapsTo_comp_partsHoms_of_commutes
    (hm : ∀ k, (Φ.pull g).map (bN.π k ≫ bN.ι k) ≫ m = m ≫ bN'.π k ≫ bN'.ι k) (Z : M W) :
    Set.MapsTo (fun p : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨P, bN.pt⟩ =>
        p ≫ (classHom g (gradedOf m) (isEven_gradedOf m) : (⟨P, bN.pt⟩ : Φ.Classes) ⟶ ⟨P', bN'.pt⟩))
      (partsHoms f bN d Z) (partsHoms (g ≫ f) bN' d Z) := by
  rintro p ⟨x, hx, hxm, rfl⟩
  refine ⟨gradedPost (gradedPre ((Φ.compMap g f _ rfl).app Z) (gradedMap (Φ.pull g) x)) m,
    ((hx.gradedMap _).gradedPre _).gradedPost m, fun n k hk => ?_, ?_⟩
  swap
  · refine Hom.ext' rfl ?_
    change gradedComp (gradedPre _ (gradedMap _ x)) (gradedOf m) = gradedPre (eqToHom _) _
    erw [gradedComp_gradedOf]
    exact (gradedPre_id _).symm
  have hmk : m ≫ bN'.π k = (Φ.pull g).map (bN.π k) ≫ (Φ.pull g).map (bN.ι k) ≫ m ≫ bN'.π k := by
    rw [← Functor.map_comp_assoc, reassoc_of% hm k]
    simp
  have h0 := congrArg (fun e => e.mapExactFunctor (Φ.pull g)) (hxm n k hk)
  simp only [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mapExactFunctor_zero] at h0
  simp only [gradedPost, gradedPre, gradedMap, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀]
  rw [hmk, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc_of_third_deg_zero ((x n).mapExactFunctor (Φ.pull g)), h0,
    Abelian.Ext.zero_comp, Abelian.Ext.comp_zero]

end PullbackSystem.Classes

end LanglandsSatake

end
