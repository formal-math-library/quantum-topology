/-
Two lifts of the unit of a monoidal homomorphism to half-braided objects agree.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift.Squares
import Canon.Lemmas.Supplements.DrinfeldCentre.UnitBySquare

/-!
# Lifts of the unit are unique

Between the half-braided units of two lifts of the unit there is exactly one family of cells over
the identity that carries the unit comparisons to one another. It is a 1-morphism of the centre, and
it carries the unitors to one another.

Cells over the unit comparison of a monoidal homomorphism that respect the unitors are determined by
the unit cell at the unit object, because the tensor product with that object loses nothing.

* `HigherFusion.UnitLift`: lifts of the unit.
* `HigherFusion.UnitLift.existsUnique_cell`: the family of cells.
* `HigherFusion.UnitLift.natural_monoidal`: it is a 1-morphism of the centre.
* `HigherFusion.UnitLift.left_compatible`, `HigherFusion.UnitLift.right_compatible`: the unitors.
* `HigherFusion.RespectsUnitors.unique`: the cells over the unit comparison are unique.
* `HigherFusion.liftsUnit_iff_existsUnique`: a lift of the unit is a unique one.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

open FarTopology.Fusion FurtherProofs.EmergentFermions

/-- A lift of the unit of `U` along cells `c` over the 1-morphisms `U f` and `s` over the tensor
comparisons: a half-braiding of the unit object for which the unit comparison is a 1-morphism of the
centre, with cells over the unitors that the unit cells of `U` carry to the cells `c` and `s`. -/
structure UnitLift {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
    {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M} (U : MonoidalHomomorphism MZ C)
    (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (U.map f))
    (s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
      (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))) where
  /-- The half-braiding of the unit object. -/
  braiding : TwoHalfBraiding C C.tensorUnit.unit
  /-- The cells over the unit comparison. -/
  cell : CellOver C.toTensorAssociator braiding.app (h MZ.tensorUnit.unit).app U.ι.hom
  /-- The cells over the unit comparison are natural. -/
  natural : CellNatural braiding.squares (h MZ.tensorUnit.unit).squares cell
  /-- The cells over the unit comparison are monoidal. -/
  monoidal : CellMonoidal braiding.monoidality (h MZ.tensorUnit.unit).monoidality cell
  /-- The cells over the left unitors. -/
  left : ∀ b, CellOver C.toTensorAssociator (tensorFamily braiding.app (h b).app) (h b).app
    (C.tensorUnit.lApp (U.obj b))
  /-- The cells over the right unitors. -/
  right : ∀ b, CellOver C.toTensorAssociator (tensorFamily (h b).app braiding.app) (h b).app
    (C.tensorUnit.rApp (U.obj b))
  /-- The left unit cells of `U` are 2-morphisms of the centre. -/
  gamma : ∀ b, CellCompatible (left b) (compCell (tensorCell cell (idCell (h b).app))
    (compCell (s MZ.tensorUnit.unit b) (c (MZ.tensorUnit.lApp b)))) (U.γ b).hom
  /-- The right unit cells of `U` are 2-morphisms of the centre. -/
  delta : ∀ b, CellCompatible (compCell (tensorCell (idCell (h b).app) cell)
    (compCell (s b MZ.tensorUnit.unit) (c (MZ.tensorUnit.rApp b)))) (right b) (U.δ b).hom

end HigherFusion

namespace HigherFusion.UnitLift

open FarTopology.Fusion FurtherProofs.EmergentFermions
open FarTopology.Fusion.Descent (cellCompatible_whiskerLeft cellCompatible_whiskerRight)

section Plain

variable {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- The tensor product of two left unitors contracts the tensor product of two identities. -/
theorem tensorator_leftUnitor {S : TensorAssociator M} {P Q P' Q' : M} (f : P ⟶ P') (g : Q ⟶ Q') :
    (tensorator S.tensor (𝟙 P) f (𝟙 Q) g).hom ≫ S.tensor.map₂ ((λ_ f).hom ×ₘ (λ_ g).hom) =
      (S.tensorIdIso P Q).hom ▷ S.tensorHom f g ≫ (λ_ (S.tensorHom f g)).hom := by
  rw [← Iso.eq_inv_comp]
  exact S.tensor.map₂_left_unitor (f ×ₘ g)

/-- An invertible 2-morphism and its inverse, around the contraction of an endomorphism. -/
theorem conj_contraction {P Q R : M} {W : P ⟶ P} (i : W ⟶ 𝟙 P) {l : P ⟶ R} {m : P ⟶ Q}
    {n : Q ⟶ R} (γ : l ≅ m ≫ n) :
    W ◁ γ.hom ≫ (α_ W m n).inv ≫ (i ▷ m ≫ (λ_ m).hom) ▷ n ≫ γ.inv = i ▷ l ≫ (λ_ l).hom := by
  have h : (α_ W m n).inv ≫ (i ▷ m ≫ (λ_ m).hom) ▷ n = i ▷ (m ≫ n) ≫ (λ_ (m ≫ n)).hom := by
    simp
  rw [reassoc_of% h, whisker_exchange_assoc]
  simp

end Plain

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M} {U : MonoidalHomomorphism MZ C}
  {h : ∀ b, TwoHalfBraiding C (U.obj b)}
  {c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (U.map f)}
  {s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
    (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))}

/-- **The unit lifts in one way**: between the half-braided units of two lifts there is a unique
family of cells over the identity that carries the unit comparisons to one another. -/
theorem existsUnique_cell (L L' : UnitLift U h c s) :
    ∃! γ : CellOver C.toTensorAssociator L.braiding.app L'.braiding.app (𝟙 C.tensorUnit.unit),
      CellCompatible (compCell γ L'.cell) L.cell (λ_ U.ι.hom).hom := by
  have hι : Bicategory.IsEquivalence U.ι.hom := ⟨U.ι.inv, ⟨U.ι.unit⟩, ⟨U.ι.counit⟩⟩
  have he : CellCompatible L.cell L.cell ((λ_ U.ι.hom).inv ≫ (λ_ U.ι.hom).hom) := by
    rw [Iso.inv_hom_id]
    exact CellCompatible.id _
  obtain ⟨γ, hγ⟩ :=
    exists_compCell_eq_right hι L'.cell (retractCell L.cell (λ_ U.ι.hom).hom_inv_id he)
  have hγ' : CellCompatible (compCell γ L'.cell) L.cell (λ_ U.ι.hom).hom :=
    (congrArg (CellCompatible · _ _) hγ).mpr (cellCompatible_section _ he)
  refine ⟨γ, hγ', fun δ hδ => eq_of_cellCompatible (Iso.refl _) (CellCompatible.id δ)
    (cellCompatible_of_whiskerRight hι L'.cell ?_)⟩
  have e := hδ.comp (CellCompatible.symm hγ')
  rwa [Iso.hom_inv_id, ← id_whiskerRight] at e

variable {L L' : UnitLift U h c s}
  {γ : CellOver C.toTensorAssociator L.braiding.app L'.braiding.app (𝟙 C.tensorUnit.unit)}
  (hγ : CellCompatible (compCell γ L'.cell) L.cell (λ_ U.ι.hom).hom)

include hγ

/-- The cells between the half-braided units of two lifts are a 1-morphism of the centre. -/
theorem natural_monoidal : CellNatural L.braiding.squares L'.braiding.squares γ ∧
    CellMonoidal L.braiding.monoidality L'.braiding.monoidality γ := by
  obtain ⟨δ, hδ, hδ', hi⟩ := exists_cell_of_inverse
    (⟨U.ι.hom, L'.cell, L'.natural, L'.monoidal⟩ : TwoHalfBraiding.Hom L'.braiding _) U.ι.unit
    U.ι.counit
  let e : 𝟙 C.tensorUnit.unit ≅ U.ι.hom ≫ U.ι.inv := (ρ_ _).symm ≪≫ whiskerLeftIso _ U.ι.unit ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (λ_ U.ι.hom) _
  have he : CellCompatible γ (compCell L.cell δ) e.hom :=
    (CellCompatible.symm (cellCompatible_rightUnitor γ)).comp <|
    (cellCompatible_whiskerLeft γ hi).comp <|
    (CellCompatible.symm (cellCompatible_associator γ L'.cell δ)).comp <|
      cellCompatible_whiskerRight hγ δ
  have hr : CellCompatible (compCell L.cell δ) (compCell L.cell δ) (e.inv ≫ e.hom) := by
    rw [e.inv_hom_id]
    exact CellCompatible.id _
  rw [eq_of_cellCompatible e.symm (CellCompatible.symm he)
    (cellCompatible_retraction e.hom_inv_id hr)]
  exact ⟨CellNatural.retractCell _ hr (CellNatural.compCell L.natural hδ),
    CellMonoidal.retractCell _ hr (CellMonoidal.compCell L.monoidal hδ')⟩

/-- The cells between the half-braided units of two lifts carry the left unitors to one another. -/
theorem left_compatible (b : Z) :
    CellCompatible (compCell (tensorCell γ (idCell (h b).app)) (L'.left b)) (L.left b)
      ((C.tensorIdIso _ _).hom ▷ _ ≫ (λ_ _).hom) := by
  have e := (cellCompatible_whiskerLeft (tensorCell γ (idCell (h b).app)) (L'.gamma b)).comp <|
    (CellCompatible.symm (cellCompatible_associator _ _ _)).comp <|
    (cellCompatible_whiskerRight ((cellCompatible_compCell_tensorCell γ (idCell (h b).app) L'.cell
      (idCell (h b).app)).comp (cellCompatible_tensorCell hγ (cellCompatible_leftUnitor _))) _).comp
    (CellCompatible.symm (L.gamma b))
  rw [tensorator_leftUnitor] at e
  exact conj_contraction _ (U.γ b) ▸ e

/-- The cells between the half-braided units of two lifts carry the right unitors to one
another. -/
theorem right_compatible (b : Z) :
    CellCompatible (compCell (tensorCell (idCell (h b).app) γ) (L'.right b)) (L.right b)
      ((C.tensorIdIso _ _).hom ▷ _ ≫ (λ_ _).hom) := by
  have e := (cellCompatible_whiskerLeft (tensorCell (idCell (h b).app) γ)
      (CellCompatible.symm (L'.delta b))).comp <|
    (CellCompatible.symm (cellCompatible_associator _ _ _)).comp <|
    (cellCompatible_whiskerRight ((cellCompatible_compCell_tensorCell (idCell (h b).app) γ
      (idCell (h b).app) L'.cell).comp (cellCompatible_tensorCell (cellCompatible_leftUnitor _) hγ))
        _).comp (L.delta b)
  rw [tensorator_leftUnitor] at e
  exact conj_contraction _ (U.δ b).symm ▸ e

end HigherFusion.UnitLift

namespace HigherFusion

open FarTopology.Fusion FurtherProofs.EmergentFermions

/-- The cells over an equivalence from the unit object to a half-braided object `J` are determined
by their tensor product with `J`. -/
theorem unitCell_unique {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M} {J : M}
    (h : TwoHalfBraiding C J) {ι : C.tensorUnit.unit ⟶ J} (hι : Bicategory.IsEquivalence ι)
    {m : C.tensorObj J J ⟶ J} (hm : Bicategory.IsEquivalence m)
    {ε : CellOver C.toTensorAssociator (tensorFamily h.app h.app) h.app m}
    {t t' : CellOver C.toTensorAssociator (unitBraid C).app h.app ι}
    (e : ∀ x, HigherFusion.compCell (tensorCell t (idCell h.app)) ε x =
      HigherFusion.compCell (tensorCell t' (idCell h.app)) ε x) : t = t' := by
  have hk (x : M) : Bicategory.IsEquivalence (h.app x) := isEquivalence_braid h x
  funext x
  have e₁ := (Supplements.bijective_compCell (h := tensorFamily (unitBraid C).app h.app)
    (f := C.tensorHom ι (𝟙 J)) hm ε x).1 (e x)
  exact (Supplements.bijective_tensorSquare_left hι (hk x) (idCell h.app x)).1 e₁

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M} {U : MonoidalHomomorphism MZ C}
  {h : ∀ b, TwoHalfBraiding C (U.obj b)}
  {c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (U.map f)}
  {s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
    (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))}

/-- **The cells over the unit comparison are unique** if they respect the unitors. -/
theorem RespectsUnitors.unique
    {t t' : CellOver C.toTensorAssociator (unitBraid C).app (h MZ.tensorUnit.unit).app U.ι.hom}
    (ht : RespectsUnitors U h c s t) (ht' : RespectsUnitors U h c s t') : t = t' := by
  let J := MZ.tensorUnit.unit
  have hι : Bicategory.IsEquivalence U.ι.hom := ⟨U.ι.inv, ⟨U.ι.unit⟩, ⟨U.ι.counit⟩⟩
  have hm : Bicategory.IsEquivalence (U.χ.hom.app (J, J) ≫ U.map (MZ.tensorUnit.lApp J)) :=
    (U.toMonoidalHomomorphismData.isEquivalence_χApp J J).comp
      (SymBicatGeneral.isEquivalence_pseudofunctor_map U.toPseudofunctor
        (FurtherNotions.UnitUnique.isEquivalence_lApp MZ.tensorUnit J))
  refine unitCell_unique (h J) hι hm (ε := compCell (s J J) (c (MZ.tensorUnit.lApp J)))
    fun x => Iso.ext ?_
  let r := (tensorRightBy C.toTensorAssociator x).map₂Iso (U.γ J)
  exact (cancel_epi (whiskerRightIso r ((h J).app x)).hom).1
    (((ht J).1 x).trans ((ht' J).1 x).symm)

/-- **The lift of the unit is unique.** -/
theorem liftsUnit_iff_existsUnique : LiftsUnit U h c s ↔
    ∃! t : CellOver C.toTensorAssociator (unitBraid C).app (h MZ.tensorUnit.unit).app U.ι.hom,
      CellNatural (fun g => (unitBraid C).naturality g) (h MZ.tensorUnit.unit).squares t ∧
      CellMonoidal (unitMonoidality C) (h MZ.tensorUnit.unit).monoidality t ∧
      RespectsUnitors U h c s t :=
  ⟨fun ⟨t, h₁, h₂, h₃⟩ => ⟨t, ⟨h₁, h₂, h₃⟩, fun _ h' => h'.2.2.unique h₃⟩, fun ⟨t, h, _⟩ => ⟨t, h⟩⟩

end HigherFusion

end
