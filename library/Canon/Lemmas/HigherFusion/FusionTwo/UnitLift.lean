/-
Lifts of a monoidal homomorphism to half-braided objects lift the unit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift.Squares
import Canon.Lemmas.Supplements.DrinfeldCentre.UnitBySquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.OuterCells

/-!
# The unit of a lift to half-braided objects

A lift of a monoidal homomorphism `U` to half-braided objects that respects composites and tensor
products lifts the unit as well. The unit object is half-braided along the unit comparison `ι`, and
the unit cells of `U` give the cells of the unitors. Their naturality squares and the 2-unitors
lie over those of the source, so they are 2-morphisms of the centre.

* `HigherFusion.LiftLaws.unitLift`: the lift of the unit.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

open FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory.MonoidalHomomorphismData (γSquareAt δEndSquareAt overCell_lNat
  overCell_rNat leftOver rightOver middleOver_of_hta2
  isEquivalence_tensorEnd γSquareAt_id δEndSquareAt_id)
open FarTopology.Fusion.Descent (cellCompatible_whiskerLeft cellCompatible_whiskerRight)

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}

namespace LiftLaws

section Cells

variable {H : MonoidalHomomorphismData MZ.tensorUnit C.tensorUnit}
  {h : ∀ b, TwoHalfBraiding C (H.obj b)}
  {c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (H.map f)}
  {s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
    (h (MZ.tensorObj b b')).app (H.χ.hom.app (b, b'))}
  (L : LiftLaws H h c s)
  {P P' Q : M} {p : BraidFamily C.toTensorAssociator P} {p' : BraidFamily C.toTensorAssociator P'}
  {q : BraidFamily C.toTensorAssociator Q} {A A' B : Z}
  {e : P ⟶ H.obj A} {e' : P' ⟶ H.obj A'} {f : Q ⟶ H.obj B}
  (E : CellOver C.toTensorAssociator p (h A).app e)
  (E' : CellOver C.toTensorAssociator p' (h A').app e')
  (F : CellOver C.toTensorAssociator q (h B).app f)

include L

section Unit

variable {i : BraidFamily C.toTensorAssociator C.tensorUnit.unit}
  (t : CellOver C.toTensorAssociator i (h MZ.tensorUnit.unit).app H.ι.hom)

variable (s) in
omit L in
/-- A cell over the left unitor of an end that fits the square of the left unit cell. -/
def IsLeftCell (T : CellOver C.toTensorAssociator (tensorFamily i p) p (C.tensorUnit.lApp P)) :
    Prop :=
  CellCompatible (compCell T E) (compCell (tensorEnd s t E) (c (MZ.tensorUnit.lApp A)))
    (γSquareAt e).hom

/-- The naturality squares of the left unitor are squares of the centre. -/
theorem lNat {u : P ⟶ P'} {x : A ⟶ A'} {γ : CellOver C.toTensorAssociator p p' u}
    {n : u ≫ e' ≅ e ≫ H.map x} (he' : Bicategory.IsEquivalence e')
    (hn : CellCompatible (compCell γ E') (compCell E (c x)) n.hom)
    {T : CellOver C.toTensorAssociator (tensorFamily i p) p (C.tensorUnit.lApp P)}
    {T' : CellOver C.toTensorAssociator (tensorFamily i p') p' (C.tensorUnit.lApp P')}
    (hT : IsLeftCell (c := c) s E t T) (hT' : IsLeftCell (c := c) s E' t T') :
    CellCompatible (compCell (tensorCell (idCell i) γ) T') (compCell T γ)
      (C.tensorUnit.lNat u).hom :=
  L.of_overCell (tensorEnd s t E) E' he'
    (L.compOver (tensorEnd s t E) (tensorEnd s t E') (L.tensorSquare t t E (L.idOver t) hn) hT')
    (L.compOver (tensorEnd s t E) E hT hn) (overCell_lNat n)

variable (s) in
omit L in
/-- A cell over the right unitor of an end that fits the square of the right unit cell. -/
def IsRightCell (T : CellOver C.toTensorAssociator (tensorFamily p i) p (C.tensorUnit.rApp P)) :
    Prop :=
  CellCompatible (compCell T E) (compCell (tensorEnd s E t) (c (MZ.tensorUnit.rApp A)))
    (δEndSquareAt e).hom

/-- The naturality squares of the right unitor are squares of the centre. -/
theorem rNat {u : P ⟶ P'} {x : A ⟶ A'} {γ : CellOver C.toTensorAssociator p p' u}
    {n : u ≫ e' ≅ e ≫ H.map x} (he' : Bicategory.IsEquivalence e')
    (hn : CellCompatible (compCell γ E') (compCell E (c x)) n.hom)
    {T : CellOver C.toTensorAssociator (tensorFamily p i) p (C.tensorUnit.rApp P)}
    {T' : CellOver C.toTensorAssociator (tensorFamily p' i) p' (C.tensorUnit.rApp P')}
    (hT : IsRightCell (c := c) s E t T) (hT' : IsRightCell (c := c) s E' t T') :
    CellCompatible (compCell (tensorCell γ (idCell i)) T') (compCell T γ)
      (C.tensorUnit.rNat u).hom :=
  L.of_overCell (tensorEnd s E t) E' he'
    (L.compOver (tensorEnd s E t) (tensorEnd s E' t) (L.tensorSquare E E' t hn (L.idOver t)) hT')
    (L.compOver (tensorEnd s E t) E hT hn) (overCell_rNat n)

omit L in
/-- Every end that is an equivalence has a cell over its left unitor. -/
theorem exists_isLeftCell (he : Bicategory.IsEquivalence e) : ∃ T, IsLeftCell (c := c) s E t T := by
  have hid : CellCompatible (compCell (tensorEnd s t E) (c (MZ.tensorUnit.lApp A)))
      (compCell (tensorEnd s t E) (c (MZ.tensorUnit.lApp A)))
      ((γSquareAt e).inv ≫ (γSquareAt e).hom) := by
    rw [Iso.inv_hom_id]
    exact CellCompatible.id _
  obtain ⟨T, hT⟩ := exists_compCell_eq_right he E (retractCell _ (γSquareAt e).hom_inv_id hid)
  exact ⟨T, (congrArg (CellCompatible · _ _) hT).mpr (cellCompatible_section _ hid)⟩

omit L in
/-- Every end that is an equivalence has a cell over its right unitor. -/
theorem exists_isRightCell (he : Bicategory.IsEquivalence e) :
    ∃ T, IsRightCell (c := c) s E t T := by
  have hid : CellCompatible (compCell (tensorEnd s E t) (c (MZ.tensorUnit.rApp A)))
      (compCell (tensorEnd s E t) (c (MZ.tensorUnit.rApp A)))
      ((δEndSquareAt e).inv ≫ (δEndSquareAt e).hom) := by
    rw [Iso.inv_hom_id]
    exact CellCompatible.id _
  obtain ⟨T, hT⟩ := exists_compCell_eq_right he E (retractCell _ (δEndSquareAt e).hom_inv_id hid)
  exact ⟨T, (congrArg (CellCompatible · _ _) hT).mpr (cellCompatible_section _ hid)⟩

/-- The middle 2-unitors are 2-morphisms of the centre. -/
theorem mu (hH' : H.HTA2 MZ C) (he : Bicategory.IsEquivalence e) (hf : Bicategory.IsEquivalence f)
    {T : CellOver C.toTensorAssociator (tensorFamily p i) p (C.tensorUnit.rApp P)}
    {T' : CellOver C.toTensorAssociator (tensorFamily i q) q (C.tensorUnit.lApp Q)}
    (hT : IsRightCell (c := c) s E t T) (hT' : IsLeftCell (c := c) s F t T') :
    CellCompatible (tensorCell T (idCell q))
      (compCell (associatorCell C.pentagonator p i q) (tensorCell (idCell p) T'))
      (C.twoUnitors.mu P Q).hom :=
  CellCompatible.symm (e := C.twoUnitors.middleApp P Q)
    (L.of_overCell (tensorEnd s (tensorEnd s E t) F) (tensorEnd s E F)
      (isEquivalence_tensorEnd he hf)
      (L.compOver _ (tensorEnd s E (tensorEnd s t F)) (L.ωSquareAt E t F)
        (L.tensorSquare E E (tensorEnd s t F) (L.idOver E) hT'))
      (L.tensorSquare (tensorEnd s E t) E F hT (L.idOver F)) (middleOver_of_hta2 hH' e f))

/-- The left 2-unitors are 2-morphisms of the centre. -/
theorem lambda (hH : H.HTA1 MZ C) (hH' : H.HTA2 MZ C) (he : Bicategory.IsEquivalence e)
    (hf : Bicategory.IsEquivalence f)
    {T : CellOver C.toTensorAssociator (tensorFamily i p) p (C.tensorUnit.lApp P)}
    {T' : CellOver C.toTensorAssociator (tensorFamily i (tensorFamily p q)) (tensorFamily p q)
      (C.tensorUnit.lApp (C.tensorObj P Q))}
    (hT : IsLeftCell (c := c) s E t T) (hT' : IsLeftCell (c := c) s (tensorEnd s E F) t T') :
    CellCompatible (tensorCell T (idCell q))
      (compCell (associatorCell C.pentagonator i p q) T') (C.twoUnitors.lambda P Q).hom :=
  CellCompatible.symm (e := C.twoUnitors.leftApp P Q)
    (L.of_overCell (tensorEnd s (tensorEnd s t E) F) (tensorEnd s E F)
      (isEquivalence_tensorEnd he hf)
      (L.compOver _ (tensorEnd s t (tensorEnd s E F)) (L.ωSquareAt t E F) hT')
      (L.tensorSquare (tensorEnd s t E) E F hT (L.idOver F)) (leftOver hH hH' he hf))

/-- The right 2-unitors are 2-morphisms of the centre. -/
theorem rho (hH : H.HTA1 MZ C) (hH' : H.HTA2 MZ C) (he : Bicategory.IsEquivalence e)
    (hf : Bicategory.IsEquivalence f)
    {T : CellOver C.toTensorAssociator (tensorFamily q i) q (C.tensorUnit.rApp Q)}
    {T' : CellOver C.toTensorAssociator (tensorFamily (tensorFamily p q) i) (tensorFamily p q)
      (C.tensorUnit.rApp (C.tensorObj P Q))}
    (hT : IsRightCell (c := c) s F t T) (hT' : IsRightCell (c := c) s (tensorEnd s E F) t T') :
    CellCompatible T' (compCell (associatorCell C.pentagonator p q i)
      (tensorCell (idCell p) T)) (C.twoUnitors.rho P Q).hom :=
  CellCompatible.symm (e := C.twoUnitors.rightApp P Q)
    (L.of_overCell (tensorEnd s (tensorEnd s E F) t) (tensorEnd s E F)
      (isEquivalence_tensorEnd he hf)
      (L.compOver _ (tensorEnd s E (tensorEnd s F t)) (L.ωSquareAt E F t)
        (L.tensorSquare E E (tensorEnd s F t) (L.idOver E) hT)) hT' (rightOver hH hH' he hf))

end Unit

section Identity

variable {b b' : Z} {i : BraidFamily C.toTensorAssociator C.tensorUnit.unit}
  {t : CellOver C.toTensorAssociator i (h MZ.tensorUnit.unit).app H.ι.hom}

omit L in
/-- A cell over the left unitor at `H b` that is compatible with the left unit cell. -/
theorem isLeftCell_id
    {T : CellOver C.toTensorAssociator (tensorFamily i (h b).app) (h b).app
      (C.tensorUnit.lApp (H.obj b))}
    (hT : CellCompatible T (compCell (tensorCell t (idCell (h b).app))
      (compCell (s MZ.tensorUnit.unit b) (c (MZ.tensorUnit.lApp b)))) (H.γ b).hom) :
    IsLeftCell (c := c) s (idCell (h b).app) t T := by
  unfold IsLeftCell
  rw [γSquareAt_id]
  exact (cellCompatible_rightUnitor T).comp
    (hT.comp (CellCompatible.symm (cellCompatible_associator _ _ _)))

omit L in
/-- A cell over the right unitor at `H b` that is compatible with the right unit cell. -/
theorem isRightCell_id
    {T : CellOver C.toTensorAssociator (tensorFamily (h b).app i) (h b).app
      (C.tensorUnit.rApp (H.obj b))}
    (hT : CellCompatible (compCell (tensorCell (idCell (h b).app) t)
      (compCell (s b MZ.tensorUnit.unit) (c (MZ.tensorUnit.rApp b)))) T (H.δ b).hom) :
    IsRightCell (c := c) s (idCell (h b).app) t T := by
  unfold IsRightCell
  rw [δEndSquareAt_id]
  exact (cellCompatible_rightUnitor T).comp
    ((CellCompatible.symm hT).comp (CellCompatible.symm (cellCompatible_associator _ _ _)))

omit L in
/-- The identity squares of 1-morphisms are squares of the centre. -/
theorem idNat (f : b ⟶ b') : CellCompatible (compCell (c f) (idCell (h b').app))
    (compCell (idCell (h b).app) (c f)) (Bicategory.idNat (H.map f)).hom :=
  (cellCompatible_rightUnitor _).comp (CellCompatible.symm (cellCompatible_leftUnitor _))

variable (b b') in
/-- The square of the tensor comparison over an identity is a square of the centre. -/
theorem chi : CellCompatible (compCell (s b b') (idCell (h (MZ.tensorObj b b')).app))
    (compCell (tensorEnd s (idCell (h b).app) (idCell (h b').app)) (c (𝟙 (MZ.tensorObj b b'))))
    (ρ_ (H.χApp b b') ≪≫ (H.unitEnd b b').symm ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso _ (H.mapId (MZ.tensorObj b b')).symm).hom :=
  (cellCompatible_rightUnitor _).comp <|
    (CellCompatible.symm (e := H.unitEnd b b') ((cellCompatible_whiskerRight
      (cellCompatible_tensorCell_idCell _ _) (s b b')).comp (cellCompatible_leftUnitor _))).comp <|
    (CellCompatible.symm (cellCompatible_rightUnitor _)).comp <|
      cellCompatible_whiskerLeft _ (CellCompatible.symm (L.cell_id _))

end Identity

end Cells

variable {U : MonoidalHomomorphism MZ C} {h : ∀ b, TwoHalfBraiding C (U.obj b)}
  {c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (U.map f)}
  {s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
    (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))}

/-- **A lift of a monoidal homomorphism to half-braided objects lifts the unit.** -/
theorem liftsUnit
    (L : LiftLaws U.toMonoidalHomomorphismData (fun b => h b) (fun f => c f) (fun b b' => s b b')) :
    LiftsUnit U h c s := by
  let J := MZ.tensorUnit.unit
  have hι : Bicategory.IsEquivalence U.ι.hom := ⟨U.ι.inv, ⟨U.ι.unit⟩, ⟨U.ι.counit⟩⟩
  have hJ (x : M) : Bicategory.IsEquivalence ((h J).app x) := isEquivalence_braid (h J) x
  have hm : Bicategory.IsEquivalence (U.χ.hom.app (J, J) ≫ U.map (MZ.tensorUnit.lApp J)) :=
    (U.toMonoidalHomomorphismData.isEquivalence_χApp J J).comp
      (SymBicatGeneral.isEquivalence_pseudofunctor_map U.toPseudofunctor
        (FurtherNotions.UnitUnique.isEquivalence_lApp MZ.tensorUnit J))
  obtain ⟨t, ht, ht', hγ⟩ := Supplements.exists_unitCell (h J) hι hm
    (CellNatural.compCell (L.tensorLift_natural J J) (L.cell_natural (MZ.tensorUnit.lApp J)))
    (CellMonoidal.compCell (L.tensorLift_monoidal J J) (L.cell_monoidal (MZ.tensorUnit.lApp J)))
    (U.γ J)
  have he {a a' : M} {j : BraidFamily C.toTensorAssociator a}
      {k : BraidFamily C.toTensorAssociator a'} {f f' : a ⟶ a'}
      (γ : CellOver C.toTensorAssociator j k f) (e : f ≅ f') :
      CellCompatible γ γ (e.hom ≫ e.inv) := by
    rw [e.hom_inv_id]
    exact CellCompatible.id γ
  let l (b : Z) := retractCell (compCell (tensorCell t (idCell (h b).app))
    (compCell (s J b) (c (MZ.tensorUnit.lApp b)))) (U.γ b).hom_inv_id (he _ (U.γ b).symm)
  let r (b : Z) := retractCell (compCell (tensorCell (idCell (h b).app) t)
    (compCell (s b J) (c (MZ.tensorUnit.rApp b)))) (U.δ b).inv_hom_id (he _ (U.δ b))
  have hl (b : Z) : CellCompatible (l b) (compCell (tensorCell t (idCell (h b).app))
      (compCell (s J b) (c (MZ.tensorUnit.lApp b)))) (U.γ b).hom := cellCompatible_section _ _
  have hr (b : Z) : CellCompatible (compCell (tensorCell (idCell (h b).app) t)
      (compCell (s b J) (c (MZ.tensorUnit.rApp b)))) (r b) (U.δ b).hom :=
    cellCompatible_retraction _ _
  have hμ (a b : Z) := L.mu (idCell (h a).app) (idCell (h b).app) t U.hta2 (.id _) (.id _)
    (isRightCell_id (hr a)) (isLeftCell_id (hl b))
  have hlJ : l J = leftUnitorCell C (h J).app :=
    eq_of_cellCompatible (U.γ J).symm (CellCompatible.symm (hl J)) (CellCompatible.symm hγ)
  have hr' (a : Z) : r a = rightUnitorCell C (h a).app := by
    have e := hμ a J
    rw [hlJ] at e
    have e' := eq_of_cellCompatible (C.twoUnitors.mu (U.obj a) (U.obj J)).symm
      (CellCompatible.symm e) (CellCompatible.symm ((Supplements.unitLaws C).mu (h a) (h J)))
    exact funext fun x => (Supplements.bijective_tensorSquare_left hι (hJ x)
      (idCell (h J).app x)).1 (congrFun e' x)
  have hl' (b : Z) : l b = leftUnitorCell C (h b).app := by
    have e := hμ J b
    rw [hr'] at e
    have e' := eq_of_cellCompatible (C.twoUnitors.mu (U.obj J) (U.obj b)) e
      ((Supplements.unitLaws C).mu (h J) (h b))
    have e'' : tensorCell (idCell (h J).app) (l b) =
        tensorCell (idCell (h J).app) (leftUnitorCell C (h b).app) := by
      refine eq_of_cellCompatible (Iso.refl _) (CellCompatible.id _) <|
        FarTopology.Fusion.Descent.cellCompatible_of_whiskerLeft
          (FurtherNotions.UnitUnique.isEquivalence_assocApp _ _ _) (γ := associatorCell C.pentagonator
            (h J).app (unitBraid C).app (h b).app) ?_
      rw [Iso.refl_hom, whiskerLeft_id, e']
      exact CellCompatible.id _
    exact funext fun x => (Supplements.bijective_tensorSquare_right hι (hJ x)
      (idCell (h J).app x)).1 (congrFun e'' x)
  exact ⟨t, ht, ht', fun b => ⟨hl' b ▸ hl b, hr' b ▸ hr b⟩⟩

end LiftLaws

end HigherFusion

end
