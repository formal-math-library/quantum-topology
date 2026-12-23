import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictEnd

/-!
# Strict functors and half-braidings

A strict functor of linear Gray monoids carries a central endomorphism to another one, as a monoidal
2-functor, exactly when the image of the half-braiding of the first is that of the second.

## Main results

* `HigherFusion.LinearGrayCat.cellAtOver_strictHom_iff`: cells over endomorphisms of the units.
* `HigherFusion.LinearGrayCat.carries_strictHom_iff`: central endomorphisms.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.LinearGrayCat

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification FurtherNotions.CentralEnd
open AdditionalLemmas.EndUnit LinearTwoCat FurtherProofs.EmergentFermions Supplements
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open HigherFusion hiding idCell

variable {k : Type w} [Field k]

section Strict

variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b c a' b' c' : B}

/-- A right unitor is an equality. -/
theorem exists_rightUnitor (f : a ⟶ b) : ∃ e, (ρ_ f).hom = eqToHom e :=
  ⟨Strict.comp_id f, by rw [Strict.rightUnitor_eqToIso]; rfl⟩

/-- A left unitor is an equality. -/
theorem exists_leftUnitor (f : a ⟶ b) : ∃ e, (λ_ f).hom = eqToHom e :=
  ⟨Strict.id_comp f, by rw [Strict.leftUnitor_eqToIso]; rfl⟩

omit [Bicategory.Strict B] in
/-- An isomorphism equal to an equality is one. -/
theorem exists_of_iso_eq {f g : a ⟶ b} {i j : f ≅ g} (h : i = j) (hj : ∃ e, j.hom = eqToHom e) :
    ∃ e, i.hom = eqToHom e :=
  h ▸ hj

/-- The mate of an equality along equalities is an equality. -/
theorem exists_mateSquare {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'} {r₂ : b' ⟶ b}
    {X : a ⟶ b} {X' : a' ⟶ b'} {η : 𝟙 b ≅ l₂ ≫ r₂} {ε : r₁ ≫ l₁ ≅ 𝟙 a'}
    {n : l₁ ≫ X' ≅ X ≫ l₂} (hη : ∃ e, η.hom = eqToHom e) (hε : ∃ e, ε.hom = eqToHom e)
    (hn : ∃ e, n.hom = eqToHom e) : ∃ e, (mateSquare η ε n).hom = eqToHom e :=
  exists_comp_eqToHom (exists_whiskerLeft_eqToHom _ (exists_comp_eqToHom
    (exists_inv_eqToHom (exists_rightUnitor _)) (exists_comp_eqToHom
      (exists_whiskerLeft_eqToHom _ hη) (exists_comp_eqToHom (SameCell.associator_inv _ _ _)
        (exists_comp_eqToHom (exists_whiskerRight_eqToHom _ (exists_inv_eqToHom hn))
          (SameCell.associator_hom _ _ _))))))
    (exists_comp_eqToHom (SameCell.associator_inv _ _ _) (exists_comp_eqToHom
      (exists_whiskerRight_eqToHom _ hε) (exists_leftUnitor _)))

/-- A square followed by an equality, if the side between them is an identity. -/
theorem cell_sqVPaste_left {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u') {τ : v ≫ z ≅ y ≫ v'}
    (hτ : ∃ e, τ.hom = eqToHom e) (hv : ∃ d, arr v' = idArr d) :
    cell (sqVPaste σ τ).hom = cell σ.hom :=
  (cell_associator_hom_comp _ _ _ _).trans <|
    (cell_comp_of_left _ (exists_whiskerLeft_eqToHom _ hτ)).trans <|
      (cell_associator_inv_comp _ _ _ _).trans <|
        (cell_comp_of_right _ (SameCell.associator_hom _ _ _)).trans <|
          cell_whiskerRight_of_id _ hv

/-- An equality followed by a square, if the side between them is an identity. -/
theorem cell_sqVPaste_right {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} {σ : u ≫ y ≅ x ≫ u'} (τ : v ≫ z ≅ y ≫ v')
    (hσ : ∃ e, σ.hom = eqToHom e) (hu : ∃ d, arr u = idArr d) :
    cell (sqVPaste σ τ).hom = cell τ.hom :=
  (cell_associator_hom_comp _ _ _ _).trans <|
    (cell_comp_of_right _ (exists_comp_eqToHom (SameCell.associator_inv _ _ _)
      (exists_comp_eqToHom (exists_whiskerRight_eqToHom _ hσ)
        (SameCell.associator_hom _ _ _)))).trans <| cell_whiskerLeft_of_id _ hu

/-- An equality after an equality is one. -/
theorem exists_sqVPaste {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} {σ : u ≫ y ≅ x ≫ u'} {τ : v ≫ z ≅ y ≫ v'}
    (hσ : ∃ e, σ.hom = eqToHom e) (hτ : ∃ e, τ.hom = eqToHom e) :
    ∃ e, (sqVPaste σ τ).hom = eqToHom e :=
  exists_comp_eqToHom (SameCell.associator_hom _ _ _) <| exists_comp_eqToHom
    (exists_whiskerLeft_eqToHom _ hτ) <| exists_comp_eqToHom (SameCell.associator_inv _ _ _) <|
      exists_comp_eqToHom (exists_whiskerRight_eqToHom _ hσ) (SameCell.associator_hom _ _ _)

end Strict

variable {C D : LinearGrayCat.{w, u} k (Fin 1)} (Φ : C ⟶ D)

/-- The image of a 1-morphism that an equality marks is marked by an equality. -/
theorem exists_iso_map {a b : C.hom 0 0} {f : a ⟶ b}
    {m : (C.strictTensor 0).companions.toCompanions.Marked f}
    (h : ∃ e, m.iso.hom = eqToHom e) :
    ∃ e, ((Functor.strictTensorHom 0 Φ).markedMap f).iso.hom = eqToHom e := by
  refine exists_comp_eqToHom (exists_map₂_eqToHom _ h) ?_
  obtain ⟨⟨rfl⟩, i⟩ := m
  exact (Functor.fn Φ 0 0).exists_mapId_eq a

/-- The left unit cells of a strict functor are equalities. -/
theorem exists_γ (x : C.hom 0 0) : ∃ e, ((strictHom Φ).γ x).hom = eqToHom e :=
  exists_of_isCanonical ⟨rfl, rfl⟩ (exists_iso_comp
    (exists_iso_tensor D 0 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (exists_iso_comp ⟨rfl, rfl⟩
      (exists_iso_map Φ ⟨rfl, rfl⟩))) ((Functor.strictTensorHom 0 Φ).isCanonical_γ x)

/-- The right unit cells of a strict functor are equalities. -/
theorem exists_δ (x : C.hom 0 0) : ∃ e, ((strictHom Φ).δ x).hom = eqToHom e :=
  exists_of_isCanonical (exists_iso_comp
    (exists_iso_tensor D 0 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (exists_iso_comp ⟨rfl, rfl⟩
      (exists_iso_map Φ ⟨rfl, rfl⟩))) ⟨rfl, rfl⟩ ((Functor.strictTensorHom 0 Φ).isCanonical_δ x)

/-- The squares of the half-braidings of the units are equalities. -/
theorem exists_unitBraidSquares (x : C.hom 0 0) : ∃ e,
    (unitBraidSquares (strictHom Φ).toMonoidalHomomorphismData
      (𝟙 ((strictHom Φ).obj x))).hom = eqToHom e := by
  have h₁ : ∃ e, (γSquareAt (H := (strictHom Φ).toMonoidalHomomorphismData)
      (𝟙 ((strictHom Φ).obj x))).hom = eqToHom e :=
    exists_of_iso_eq (γSquareAt_id x) (exists_comp_eqToHom (exists_rightUnitor _)
      (exists_comp_eqToHom (exists_γ Φ x) (SameCell.associator_inv _ _ _)))
  have h₂ : ∃ e, (δSquareAt (H := (strictHom Φ).toMonoidalHomomorphismData)
      (𝟙 ((strictHom Φ).obj x))).hom = eqToHom e := by
    refine exists_of_iso_eq (δSquareAt_id x) (exists_mateSquare ?_ (exists_cancelIso rfl)
      (exists_comp_eqToHom (exists_rightUnitor _) (exists_comp_eqToHom
        (exists_inv_eqToHom (exists_δ Φ x)) (SameCell.associator_inv _ _ _))))
    exact exists_comp_eqToHom (exists_inv_eqToHom ((Functor.fn Φ 0 0).exists_mapId_eq _))
      (exists_comp_eqToHom (exists_map₂_eqToHom (strictHom Φ).toPseudofunctor
        (exists_inv_eqToHom (exists_cancelIso rfl))) ((Functor.fn Φ 0 0).exists_mapComp_eq _ _))
  exact exists_comp_eqToHom (exists_sqVPaste h₁ h₂) (exists_whiskerLeft_eqToHom _
    (exists_inv_eqToHom ((Functor.fn Φ 0 0).exists_mapComp_eq _ _)))

/-- The comparison of tensor products is an identity. -/
theorem exists_arr_χApp (x y : C.hom 0 0) : ∃ d, arr ((strictHom Φ).χ.hom.app (x, y)) = idArr d :=
  ⟨_, arr_eqToHom (Functor.obj_tensor Φ x y).symm⟩

/-- The comparison of tensor products is natural by equalities. -/
theorem exists_χNat {x x' y y' : C.hom 0 0} (f : x ⟶ x') (g : y ⟶ y') :
    ∃ e, (tensorComparisonNat (strictHom Φ).χ.hom f g).hom = eqToHom e :=
  exists_equalityCell _ _ _

/-- The square over an identity is an equality. -/
theorem exists_idOver (x : C.hom 0 0) : ∃ e, ((strictHom Φ).toPseudofunctor.idOver
    (𝟙 ((strictHom Φ).obj x))).hom = eqToHom e :=
  exists_comp_eqToHom (exists_leftUnitor _) (exists_comp_eqToHom
    (exists_inv_eqToHom (exists_rightUnitor _)) (exists_whiskerLeft_eqToHom _
      (exists_inv_eqToHom ((Functor.fn Φ 0 0).exists_mapId_eq _))))

variable {f : D.EndUnit 0} {p : C.EndUnit 0}
  (n : f ≫ (strictHom Φ).ι.hom ≅ (strictHom Φ).ι.hom ≫ (strictHom Φ).map p) (x : C.hom 0 0)

/-- A square of endomorphisms of the units, tensored with an object on the right. -/
theorem cell_tensorSquare_right : cell ((strictHom Φ).toMonoidalHomomorphismData.tensorSquare n
    ((strictHom Φ).toPseudofunctor.idOver (𝟙 ((strictHom Φ).obj x)))).hom =
      rightCell D ((strictHom Φ).obj x) (cell n.hom) :=
  (cell_pasteNat_right _ (exists_χNat Φ _ _) (exists_arr_χApp Φ _ _)).trans <|
    (cell_comp_of_left _ (exists_inv_eqToHom (exists_mapComp D 0 _ _ _ _ (Or.inr rfl)))).trans <|
      (cell_comp_of_right _ (exists_mapComp D 0 _ _ _ _ (Or.inr rfl))).trans <|
        cell_map₂_left D 0 n.hom (exists_idOver Φ x) (arr_id_comp_id D 0 _)

/-- A square of endomorphisms of the units, tensored with an object on the left. -/
theorem cell_tensorSquare_left : cell ((strictHom Φ).toMonoidalHomomorphismData.tensorSquare
    ((strictHom Φ).toPseudofunctor.idOver (𝟙 ((strictHom Φ).obj x))) n).hom =
      leftCell D ((strictHom Φ).obj x) (cell n.hom) := by
  have h : arr ((strictHom Φ).map (𝟙 x)) = idArr ((strictHom Φ).obj x) :=
    congrArg arr ((Functor.fn Φ 0 0).map_id x)
  exact (cell_pasteNat_right _ (exists_χNat Φ _ _) (exists_arr_χApp Φ _ _)).trans <|
    (cell_comp_of_left _ (exists_inv_eqToHom (exists_mapComp D 0 _ _ _ _ (Or.inl rfl)))).trans <|
      (cell_comp_of_right _ (exists_mapComp D 0 _ _ _ _ (Or.inl h))).trans <|
        cell_map₂_right D 0 n.hom (exists_idOver Φ x)
          ((arr_comp_eq _ _).trans ((congrArg (hcomp _) h).trans (hcomp_id _ _)))

variable {x}

/-- **A cell lies over another one along a strict functor** when the cell and the image of the
other agree, up to the square of the endomorphisms. -/
theorem cellAtOver_strictHom_iff
    (γ : UnitCells C 0 p) (δ : UnitCells D 0 f) :
    CellAtOver (unitBraidSquares (strictHom Φ).toMonoidalHomomorphismData)
        (unitBraidSquares (strictHom Φ).toMonoidalHomomorphismData) n (𝟙 ((strictHom Φ).obj x))
        (δ ((strictHom Φ).obj x)) (γ x) ↔
      vcomp (cell (δ ((strictHom Φ).obj x)).hom) (leftCell D ((strictHom Φ).obj x) (cell n.hom)) =
        vcomp (rightCell D ((strictHom Φ).obj x) (cell n.hom))
          (mapCell (Functor.fn Φ 0 0) (cell (γ x).hom)) := by
  have hi : ∃ d, arr (strictHom Φ).ι.hom = idArr d := ⟨_, arr_eqToHom (Functor.obj_unit Φ 0).symm⟩
  have h₁ : ∃ d, arr ((strictHom Φ).toMonoidalHomomorphismData.tensorEnd (strictHom Φ).ι.hom
      (𝟙 ((strictHom Φ).obj x))) = idArr d := exists_arr_comp (by
    obtain ⟨d, hi⟩ := hi
    exact ⟨_, (arr_tensorHom_id D 0 _ _).trans ((congrArg _ hi).trans (rightArr_id D _ _))⟩)
    (exists_arr_χApp Φ _ _)
  have h₂ : ∃ d, arr ((strictHom Φ).toMonoidalHomomorphismData.tensorEnd
      (𝟙 ((strictHom Φ).obj x)) (strictHom Φ).ι.hom) = idArr d := exists_arr_comp (by
    obtain ⟨d, hi⟩ := hi
    exact ⟨_, (arr_id_tensorHom D 0 _ _).trans ((congrArg _ hi).trans (leftArr_id D _ _))⟩)
    (exists_arr_χApp Φ _ _)
  have hb : ∃ d, arr ((strictHom Φ).map ((unitBraid (C.monoidalBicategory 0)).app x)) = idArr d :=
    ⟨_, (congrArg (mapArr (Functor.fn Φ 0 0)) (arr_unitBraid C 0 x)).trans
      (congrArg arr ((Functor.fn Φ 0 0).map_id x))⟩
  have e₁ := (cell_comp_of_right _ (exists_whiskerLeft_eqToHom _ (exists_inv_eqToHom
    ((Functor.fn Φ 0 0).exists_mapComp_eq _ _)))).trans ((cell_sqVPaste_left
      ((strictHom Φ).toMonoidalHomomorphismData.tensorSquare n
        ((strictHom Φ).toPseudofunctor.idOver (𝟙 ((strictHom Φ).obj x))))
      (exists_unitBraidSquares Φ x) hb).trans (cell_tensorSquare_right Φ n x))
  have e₂ := (cell_comp_of_right _ (exists_whiskerLeft_eqToHom _ (exists_inv_eqToHom
    ((Functor.fn Φ 0 0).exists_mapComp_eq _ _)))).trans ((cell_sqVPaste_right
      ((strictHom Φ).toMonoidalHomomorphismData.tensorSquare
        ((strictHom Φ).toPseudofunctor.idOver (𝟙 ((strictHom Φ).obj x))) n)
      (exists_unitBraidSquares Φ x) ⟨_, arr_unitBraid D 0 _⟩).trans (cell_tensorSquare_left Φ n x))
  have e₃ := (cell_comp_eq _ _).trans (congrArg₂ vcomp (cell_whiskerRight_of_id (δ _).hom h₂) e₂)
  have e₄ := (cell_comp_eq _ _).trans (congrArg₂ vcomp e₁
    (cell_whiskerLeft_of_id ((strictHom Φ).map₂ (γ x).hom) h₁))
  exact ⟨fun h => e₃.symm.trans ((congrArg cell h).trans e₄),
    fun h => eq_of_cell (e₃.trans (h.trans e₄.symm))⟩

variable {Φ}

/-- A strict functor carries a central endomorphism to another one, as a monoidal 2-functor, exactly
when it carries the half-braidings to one another. -/
theorem carries_strictHom_iff (hΦ : (Functor.fn Φ 0 0).IsEquivalence) {z : C.CentralEnd}
    {z' : D.CentralEnd} (a : (Functor.endMap Φ 0).obj (z.app 0) ≅ z'.app 0) :
    Carries (strictHom Φ) z z' ((strictEndIso Φ).app (z.app 0) ≪≫ a) ↔ ∀ x : C.hom 0 0,
      (D.actRight (Functor.obj Φ 0 0 x)).map a.hom ≫
          (z'.halfBraiding (Functor.obj Φ 0 0 x)).hom =
        (mapBraiding Φ (z.halfBraiding x)).hom ≫
          (D.actLeft (Functor.obj Φ 0 0 x)).map a.hom := by
  refine (carries_iff_cellAtOver hΦ.isLinearBiequivalence.isEquivalence _).trans
    (forall_congr' fun x => (cellAtOver_strictHom_iff Φ _ _ _).trans ?_)
  have hn : cell ((strictHom Φ).ι.conjSquare ((strictEndIso Φ).app (z.app 0) ≪≫ a)).hom =
      cell a.inv := cell_inv (e := ((strictHom Φ).ι.conjSquare _).symm) (e' := a)
    (cell_conjSquare_strictEndIso Φ a)
  have h₁ : cell (ofHalfBraiding D 0 z'.halfBraiding ((strictHom Φ).obj x)).hom =
    cell (z'.halfBraiding (Functor.obj Φ 0 0 x)).hom := cell_castIso_hom _ _ _
  have h₂ : cell (ofHalfBraiding C 0 z.halfBraiding x).hom = cell (z.halfBraiding x).hom :=
    cell_castIso_hom _ _ _
  have eL : vcomp _ (leftCell D (Functor.obj Φ 0 0 x) _) = vcomp _ (leftCell D _ _) :=
    congrArg₂ vcomp h₁ (congrArg (leftCell D (Functor.obj Φ 0 0 x)) hn)
  have eR : vcomp (rightCell D (Functor.obj Φ 0 0 x) _) (mapCell (Functor.fn Φ 0 0) _) =
      vcomp (rightCell D _ _) (mapCell _ _) := congrArg₂ vcomp
    (congrArg (rightCell D (Functor.obj Φ 0 0 x)) hn) (congrArg (mapCell (Functor.fn Φ 0 0)) h₂)
  have e : (D.actRight (Functor.obj Φ 0 0 x)).map a.hom ≫
          (z'.halfBraiding (Functor.obj Φ 0 0 x)).hom =
        (mapBraiding Φ (z.halfBraiding x)).hom ≫
          (D.actLeft (Functor.obj Φ 0 0 x)).map a.hom ↔
      (z'.halfBraiding (Functor.obj Φ 0 0 x)).hom ≫
          (D.actLeft (Functor.obj Φ 0 0 x)).map a.inv =
        (D.actRight (Functor.obj Φ 0 0 x)).map a.inv ≫ (mapBraiding Φ (z.halfBraiding x)).hom := by
    rw [← Functor.mapIso_hom, ← Functor.mapIso_inv, ← Functor.mapIso_inv, ← Functor.mapIso_hom,
      Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  rw [e]
  have h₃ : cell ((z'.halfBraiding (Functor.obj Φ 0 0 x)).hom ≫
      (D.actLeft (Functor.obj Φ 0 0 x)).map a.inv) = _ :=
    (cell_comp_eq _ _).trans (congrArg (vcomp _) (cell_actLeft D _ _))
  have h₄ : cell ((D.actRight (Functor.obj Φ 0 0 x)).map a.inv ≫
      (mapBraiding Φ (z.halfBraiding x)).hom) = _ :=
    (cell_comp_eq _ _).trans (congrArg₂ vcomp (cell_actRight D _ _) (cell_mapBraiding Φ _))
  exact ⟨fun h => eq_of_cell (h₃.trans (eL.symm.trans (h.trans (eR.trans h₄.symm)))),
    fun h => eL.trans (h₃.symm.trans ((congrArg cell h).trans (h₄.trans eR.symm)))⟩

/-- Half-braidings that correspond along a strict functor are compatible. -/
theorem halfBraiding_of_mapBraiding {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] {J : C.CentralFunctor E} {J' : D.CentralFunctor E}
    {α : J.fn 0 ⋙ Functor.endMap Φ 0 ≅ J'.fn 0} {e : E} {x : C.hom 0 0}
    (h : (D.actRight (Functor.obj Φ 0 0 x)).map (α.hom.app e) ≫
        (J'.halfBraiding e (Functor.obj Φ 0 0 x)).hom =
      (mapBraiding Φ (J.halfBraiding e x)).hom ≫
        (D.actLeft (Functor.obj Φ 0 0 x)).map (α.hom.app e)) :
    ((Functor.fn Φ 0 0).map x x).map (J.halfBraiding e x).hom ≫
        eqToHom (Functor.congr_obj (Functor.actLeft_comp_fn Φ x) _) ≫
        (D.actLeft (Functor.obj Φ 0 0 x)).map (α.hom.app e) =
      eqToHom (Functor.congr_obj (Functor.actRight_comp_fn Φ x) _) ≫
        (D.actRight (Functor.obj Φ 0 0 x)).map (α.hom.app e) ≫
        (J'.halfBraiding e (Functor.obj Φ 0 0 x)).hom :=
  eq_of_cell (by simpa using congrArg cell h.symm)

end HigherFusion.LinearGrayCat
