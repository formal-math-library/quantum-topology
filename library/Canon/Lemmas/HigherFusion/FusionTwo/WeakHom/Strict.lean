import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Identity
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictCarries
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictSquares
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictTrans

/-!
# Strict compatible equivalences are weak ones

A strict compatible equivalence of identified multifusion 2-categories is a weak one.  This respects
identities and composites up to equivalence.  A weak compatible equivalence whose monoidal 2-functor
is a strict functor comes from a strict one.

## Main definitions

* `HigherFusion.StrictIdentified.toWeakHom f`: a strict compatible equivalence, as a weak one.

## Main results

* `HigherFusion.StrictIdentified.toWeakHom_id`, `toWeakHom_comp`: identities and composites.
* `HigherFusion.StrictIdentified.exists_toWeakHom_eq`: weak equivalences that are strict.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

open LinearGrayCat FurtherNotions.PathGray FurtherNotions.CentralEnd
open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

namespace StrictIdentified

open IdentifiedMultifusion

variable {X Y Z : IdentifiedMultifusion.{w, u} (k := k) π}

/-- Whiskering with the comparison keeps isomorphisms monoidal. -/
theorem isMonoidal_strictEndIso_trans {C D : LinearGrayCat.{w, u} k (Fin 1)} (Φ : C ⟶ D)
    {A : Type*} [Category A] [MonoidalCategory A] {P : A ⥤ C.EndUnit 0} [P.Monoidal]
    {Q : A ⥤ D.EndUnit 0} [Q.Monoidal] {α : P ⋙ Functor.endMap Φ 0 ≅ Q}
    (hα : NatTrans.IsMonoidal α.hom) : NatTrans.IsMonoidal
      (CategoryTheory.Functor.isoWhiskerLeft P (strictEndIso Φ) ≪≫ α).hom := by
  have := isMonoidal_strictEndIso Φ
  dsimp only [Iso.trans_hom, CategoryTheory.Functor.isoWhiskerLeft_hom]
  infer_instance

/-- Isomorphisms are monoidal if they are after whiskering with the comparison. -/
theorem isMonoidal_of_strictEndIso_trans {C D : LinearGrayCat.{w, u} k (Fin 1)} (Φ : C ⟶ D)
    {A : Type*} [Category A] [MonoidalCategory A] {P : A ⥤ C.EndUnit 0} [P.Monoidal]
    {Q : A ⥤ D.EndUnit 0} [Q.Monoidal] {α : P ⋙ Functor.endMap Φ 0 ≅ Q}
    (hα : NatTrans.IsMonoidal
      (CategoryTheory.Functor.isoWhiskerLeft P (strictEndIso Φ) ≪≫ α).hom) :
    NatTrans.IsMonoidal α.hom := by
  have := isMonoidal_strictEndIso Φ
  have : NatTrans.IsMonoidal
      (CategoryTheory.Functor.isoWhiskerLeft P (strictEndIso Φ)).hom := by
    dsimp only [CategoryTheory.Functor.isoWhiskerLeft_hom]
    infer_instance
  have h := NatTrans.IsMonoidal.comp
    (CategoryTheory.Functor.isoWhiskerLeft P (strictEndIso Φ)).inv
    (CategoryTheory.Functor.isoWhiskerLeft P (strictEndIso Φ) ≪≫ α).hom
  rwa [Iso.trans_hom, Iso.inv_hom_id_assoc] at h

/-- A strict compatible equivalence, as a weak one. -/
def toWeakHom (f : StrictIdentified.Hom X Y) : WeakHom X Y where
  hom := strictHom f.toHom.functor
  isLinearBiequivalence := f.isEquivalence.isLinearBiequivalence
  centralIso := Functor.isoWhiskerLeft _ (strictEndIso f.toHom.functor) ≪≫ f.toHom.compat.iso 0
  centralIso_isMonoidal := isMonoidal_strictEndIso_trans _ (f.toHom.compat.isMonoidal 0)
  carries e := (carries_strictHom_iff (z := X.toCentralCat.central.obj e)
    (z' := Y.toCentralCat.central.obj e) f.isEquivalence ((f.toHom.compat.iso 0).app e)).2 fun x =>
      mapBraiding_compat _ f.toHom.compat e x
  centreIso := Functor.isoWhiskerLeft _ (strictEndIso f.toHom.functor) ≪≫ f.centreIso
  centreIso_isMonoidal := isMonoidal_strictEndIso_trans _ f.isMonoidal
  square e := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((strictEndIso f.toHom.functor).hom.naturality _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (f.square e)).trans (Category.assoc _ _ _).symm)))

/-- A weak compatible equivalence whose monoidal 2-functor is a strict functor comes from a strict
one. -/
theorem exists_toWeakHom_eq {Φ : X.toCentralCat.toGrayCat ⟶ Y.toCentralCat.toGrayCat}
    (H : WeakHom X Y) (hH : H.hom = strictHom Φ) :
    ∃ f : StrictIdentified.Hom X Y, f.toHom.functor = Φ ∧ toWeakHom f = H := by
  obtain ⟨_, hL, α, hα, hc, β, hβ, hs⟩ := H
  dsimp only at hH
  subst hH
  obtain ⟨α, rfl⟩ : ∃ α', α = CategoryTheory.Functor.isoWhiskerLeft _ (strictEndIso Φ) ≪≫ α' :=
    ⟨_, (Iso.self_symm_id_assoc _ _).symm⟩
  obtain ⟨β, rfl⟩ : ∃ β', β = CategoryTheory.Functor.isoWhiskerLeft _ (strictEndIso Φ) ≪≫ β' :=
    ⟨_, (Iso.self_symm_id_assoc _ _).symm⟩
  have hΦ : (Functor.fn Φ 0 0).IsEquivalence :=
    ⟨hL.isEquivalence.isBiequivalence.2, hL.isEquivalence.isBiequivalence.1⟩
  have h (e : E) := (carries_strictHom_iff (z := X.toCentralCat.central.obj e)
    (z' := Y.toCentralCat.central.obj e) hΦ (α.app e)).1 (hc e)
  let c : CentralFunctor.Compat Φ X.toCentralCat.central Y.toCentralCat.central :=
    { iso := fun | 0 => α
      isMonoidal := fun | 0 => isMonoidal_of_strictEndIso_trans Φ hα
      halfBraiding := fun e {i j} x => match i, j, x with
        | 0, 0, x => halfBraiding_of_mapBraiding (h e x) }
  refine ⟨⟨⟨Φ, c⟩, hΦ, β, isMonoidal_of_strictEndIso_trans Φ hβ, fun e => ?_⟩, rfl, rfl⟩
  refine (cancel_epi ((strictEndIso Φ).hom.app _)).1 (Eq.trans ?_ ((hs e).trans
    (Category.assoc _ _ _)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((strictEndIso Φ).hom.naturality _).symm).trans (Category.assoc _ _ _))

/-- Weak equivalences with equal squares are equivalent along identities. -/
theorem equiv_of_isIdentities {H K : WeakHom X Y} {θ : MonoidalTransformation H.hom K.hom}
    (hθ : IsIdentities θ) (h₁ : ∀ e, cell (H.centralSquare e).hom = cell (K.centralSquare e).hom)
    (h₂ : ∀ z, cell (H.centreSquare z).hom = cell (K.centreSquare z).hom) : H ≈ K :=
  ⟨.ofSquares θ (fun a => isEquivalence_of_arr (hθ.app a))
    (fun e => unitsAlong_of_cell θ (hθ.app _) hθ.unitMod (hθ.naturality _) (h₁ e))
    fun z => unitsAlong_of_cell θ (hθ.app _) hθ.unitMod (hθ.naturality _) (h₂ z)⟩

/-- The identity, as a weak equivalence. -/
theorem toWeakHom_id : toWeakHom (StrictIdentified.Hom.id X) ≈ WeakHom.id X := by
  obtain ⟨θ, h₀, h₁, h₂⟩ := exists_strictId X.toCentralCat.toGrayCat
  exact equiv_of_isIdentities (H := toWeakHom (StrictIdentified.Hom.id X))
    (K := WeakHom.id X) (θ := θ) ⟨h₀, h₁, h₂⟩
    (fun e => by
      refine Eq.trans ?_ ((congrArg (fun n => cell n.hom) (WeakHom.centralSquare_id X e)).trans
        (cell_idNat _)).symm
      exact cell_inv (e := ((strictHom _).ι.conjSquare _).symm) (e' := Iso.refl _)
        (cell_conjSquare_strictEndIso (𝟙 X.toCentralCat.toGrayCat)
          (z := (X.toCentralCat.central.fn 0).obj e) (Iso.refl _)))
    fun z => by
      refine Eq.trans ?_ ((congrArg (fun n => cell n.hom) (WeakHom.centreSquare_id X z)).trans
        (cell_idNat _)).symm
      exact cell_inv (e := ((strictHom _).ι.conjSquare _).symm) (e' := Iso.refl _)
        (cell_conjSquare_strictEndIso (𝟙 X.toCentralCat.toGrayCat)
          (z := X.identification.centre.obj z) (Iso.refl _))

/-- Composites of strict equivalences, as weak equivalences. -/
theorem toWeakHom_comp (f : StrictIdentified.Hom X Y) (g : StrictIdentified.Hom Y Z) :
    toWeakHom (f.comp g) ≈ (toWeakHom f).comp (toWeakHom g) := by
  obtain ⟨θ, h₀, h₁, h₂⟩ := exists_strictComp f.toHom.functor g.toHom.functor
  exact equiv_of_isIdentities (H := toWeakHom (f.comp g)) (K := (toWeakHom f).comp (toWeakHom g))
    (θ := θ) ⟨h₀, h₁, h₂⟩
    (fun e => by
      rw [WeakHom.centralSquare_comp]
      refine cell_conjSquare_comp f.toHom.functor g.toHom.functor ((f.toHom.compat.iso 0).app e)
        ((g.toHom.compat.iso 0).app e) (((f.toHom ≫ g.toHom).compat.iso 0).app e) ?_
      refine (congrArg cell (CentralCat.comp_app f.toHom g.toHom 0 e)).trans
        ((cell_eqToHom_comp _ _).trans ((cell_comp_eq _ _).trans
          (congrArg (vcomp · _) (cell_endMap _ _)))))
    fun z => by
      rw [WeakHom.centreSquare_comp]
      refine cell_conjSquare_comp f.toHom.functor g.toHom.functor (f.centreIso.app z)
        (g.centreIso.app z) ((f.comp g).centreIso.app z) ?_
      refine (congrArg cell (compIso_app f g z)).trans
        ((cell_eqToHom_comp _ _).trans ((cell_comp_eq _ _).trans
          (congrArg (vcomp · _) (cell_endMap _ _))))

end StrictIdentified

end HigherFusion
