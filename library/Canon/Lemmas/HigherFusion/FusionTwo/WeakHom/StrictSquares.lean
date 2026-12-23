import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictEnd

/-!
# Composites of strict functors and squares of isomorphisms

A strict functor gives a square for every isomorphism between endomorphisms of the units.  The
squares for a composite are those of composites, and squares that agree correspond along every
monoidal transformation that consists of identities.

## Main definitions

* `HigherFusion.LinearGrayCat.IsIdentities θ`: the transformation `θ` consists of identities.

## Main results

* `HigherFusion.LinearGrayCat.cell_conjSquare_comp`: the squares for a composite.
* `HigherFusion.LinearGrayCat.unitsAlong_of_cell`: squares that agree correspond.
-/

universe w u

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion.LinearGrayCat

open FurtherNotions.PathGray FurtherNotions.CentralEnd FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

variable {C D D' : LinearGrayCat.{w, u} k (Fin 1)}

/-- Equal squares correspond along a monoidal transformation that consists of equalities. -/
theorem unitsAlong_of_cell
    {H K : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0)}
    (θ : MonoidalTransformation H K) (h₀ : ∃ d, arr (θ.app (C.unit 0)) = idArr d)
    (h₁ : ∃ e, θ.unitMod.hom = eqToHom e) {z : C.EndUnit 0} {z' : D.EndUnit 0}
    (h₂ : ∃ e, (θ.naturality z).hom = eqToHom e) {s : z' ≫ H.ι.hom ≅ H.ι.hom ≫ H.map z}
    {t : z' ≫ K.ι.hom ≅ K.ι.hom ≫ K.map z} (h : cell s.hom = cell t.hom) :
    θ.toMonoidalTransformationData.UnitsAlong s t :=
  eq_of_cell ((cell_comp_of_left _ (exists_whiskerLeft_eqToHom _ h₁)).trans (h.symm.trans
    ((cell_comp_of_right _ (exists_whiskerRight_eqToHom _ h₁)).trans
      (cell_pasteNat_right s h₂ h₀)).symm))

/-- The squares of a composite of strict functors are composites. -/
theorem cell_pasteNat_mapSquare (Φ : C ⟶ D) (Ψ : D ⟶ D') {z : C.EndUnit 0} {z' : D.EndUnit 0}
    {z'' : D'.EndUnit 0}
    (s : z'' ≫ (strictHom Ψ).ι.hom ≅ (strictHom Ψ).ι.hom ≫ (strictHom Ψ).map z')
    (t : z' ≫ (strictHom Φ).ι.hom ≅ (strictHom Φ).ι.hom ≫ (strictHom Φ).map z) :
    cell (pasteNat s ((strictHom Ψ).mapSquare t)).hom =
      vcomp (cell s.hom) (mapCell (Functor.fn Ψ 0 0) (cell t.hom)) :=
  (cell_pasteNat _ _ ⟨_, arr_eqToHom (Functor.obj_unit Ψ 0).symm⟩
    ⟨_, (congrArg (mapArr (Functor.fn Ψ 0 0)) (arr_eqToHom (Functor.obj_unit Φ 0).symm)).trans
      (congrArg arr ((Functor.fn Ψ 0 0).map_id _))⟩).trans <| congrArg (vcomp _) <|
    (cell_comp_of_left _ (exists_inv_eqToHom ((Functor.fn Ψ 0 0).exists_mapComp_eq _ _))).trans
      (cell_comp_of_right _ ((Functor.fn Ψ 0 0).exists_mapComp_eq _ _))

/-- The square of a composite isomorphism. -/
theorem cell_conjSquare_comp (Φ : C ⟶ D) (Ψ : D ⟶ D') {z : C.EndUnit 0} {z' : D.EndUnit 0}
    {z'' : D'.EndUnit 0} (a : (Functor.endMap Φ 0).obj z ≅ z')
    (b : (Functor.endMap Ψ 0).obj z' ≅ z'') (c : (Functor.endMap (Φ ≫ Ψ) 0).obj z ≅ z'')
    (h : cell c.hom = vcomp (mapCell (Functor.fn Ψ 0 0) (cell a.hom)) (cell b.hom)) :
    cell ((strictHom (Φ ≫ Ψ)).ι.conjSquare ((strictEndIso (Φ ≫ Ψ)).app z ≪≫ c)).hom =
      cell (pasteNat ((strictHom Ψ).ι.conjSquare ((strictEndIso Ψ).app z' ≪≫ b))
        ((strictHom Ψ).mapSquare
          ((strictHom Φ).ι.conjSquare ((strictEndIso Φ).app z ≪≫ a)))).hom := by
  have h' : cell c.hom = cell ((Functor.endMap Ψ 0).mapIso a ≪≫ b).hom :=
    h.trans ((congrArg (vcomp · _) (cell_endMap Ψ a.hom).symm).trans (cell_comp_eq _ _).symm)
  have hs {C D : LinearGrayCat.{w, u} k (Fin 1)} (Φ : C ⟶ D) {z : C.EndUnit 0} {z' : D.EndUnit 0}
      (a : (Functor.endMap Φ 0).obj z ≅ z') :
      cell ((strictHom Φ).ι.conjSquare ((strictEndIso Φ).app z ≪≫ a)).hom = cell a.inv :=
    cell_inv (e := ((strictHom Φ).ι.conjSquare _).symm) (e' := a) (cell_conjSquare_strictEndIso Φ a)
  refine (hs _ c).trans ((cell_inv h').trans ((cell_comp_eq _ _).trans ?_))
  refine Eq.trans ?_ (cell_pasteNat_mapSquare Φ Ψ _ _).symm
  exact congrArg₂ vcomp (hs Ψ b).symm ((cell_endMap Ψ a.inv).trans
    (congrArg (mapCell (Functor.fn Ψ 0 0)) (hs Φ a).symm))

/-- A monoidal transformation that consists of identities. -/
structure IsIdentities
    {H K : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0)}
    (θ : MonoidalTransformation H K) : Prop where
  /-- Its components are identities. -/
  app (a : C.hom 0 0) : ∃ d, arr (θ.app a) = idArr d
  /-- It is natural by equalities. -/
  naturality {a b : C.hom 0 0} (f : a ⟶ b) : ∃ e, (θ.naturality f).hom = eqToHom e
  /-- Its unit modification is an equality. -/
  unitMod : ∃ e, θ.unitMod.hom = eqToHom e

/-- An identity between equal objects is an equivalence. -/
theorem isEquivalence_of_arr {B : LinearTwoCat.{w, u} k} {a b : B} {f : a ⟶ b}
    (h : ∃ d, arr f = idArr d) : Bicategory.IsEquivalence f := by
  obtain ⟨d, h⟩ := h
  cases h
  exact .id _

end HigherFusion.LinearGrayCat
