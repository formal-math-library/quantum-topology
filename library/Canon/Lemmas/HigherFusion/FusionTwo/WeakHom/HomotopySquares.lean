import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Homotopy
import Canon.Lemmas.FurtherNotions.CentralEnd.UnitCells

/-!
# Squares of monoidal 2-categories as squares between equivalences

A square with equivalences as vertical sides is a 1-morphism of the 2-category of equivalences.
Pastings become composites, and tensor products of squares become tensor products of equivalences.
-/

universe w u

open CategoryTheory Bicategory
open HigherFusion hiding idCell
open LinearTwoCat FurtherProofs.MultifusionClassification
open AdditionalLemmas.EndUnit FurtherNotions.CentralEnd
open scoped CategoryTheory.Prod

namespace FurtherNotions.PathGray

variable {k : Type w} [Field k]

section TwoCat

variable {B : LinearTwoCat.{w, u} k} {x y z : Path B}

/-- A square between two equivalences, as a 1-morphism between them. -/
abbrev ofSquare (x y : Path B) {s : x.src ⟶ y.src} {t : x.tgt ⟶ y.tgt}
    (n : x.mor ≫ t ≅ s ≫ y.mor) : x ⟶ y :=
  ⟨s, t, n.symm⟩

/-- Pasted squares are composites. -/
theorem ofSquare_pasteNat {s : x.src ⟶ y.src} {t : x.tgt ⟶ y.tgt} {s' : y.src ⟶ z.src}
    {t' : y.tgt ⟶ z.tgt} (n : x.mor ≫ t ≅ s ≫ y.mor) (m : y.mor ≫ t' ≅ s' ≫ z.mor) :
    ofSquare x z (pasteNat n m) = ofSquare x y n ≫ ofSquare y z m := by
  refine congrArg (Path.Hom.mk (s ≫ s') (t ≫ t')) (Iso.ext ?_)
  simp [pasteNat, sqVPaste]

/-- Squares that commute with equalities are equal. -/
theorem ofSquare_eq {s s' : x.src ⟶ y.src} {t t' : x.tgt ⟶ y.tgt} {n : x.mor ≫ t ≅ s ≫ y.mor}
    {m : x.mor ≫ t' ≅ s' ≫ y.mor} {σ : s ⟶ s'} {τ : t ⟶ t'} (h : SquareComm n m σ τ)
    (hσ : ∃ e, σ = eqToHom e) (hτ : ∃ e, τ = eqToHom e) : ofSquare x y n = ofSquare x y m := by
  obtain ⟨rfl, rfl⟩ := hσ
  obtain ⟨rfl, rfl⟩ := hτ
  have h' : m = n := Iso.ext (by simpa [SquareComm] using h)
  rw [h']

end TwoCat

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i : ι} {x x' y y' : Path (D.hom i i)}

/-- The inverse of a pasting of two squares, without its ends. -/
theorem cell_pasteNat_inv {B : Type*} [Bicategory B] [Strict B] {a b c a' b' c' : B} {u : a ⟶ a'}
    {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) : cell (pasteNat n₁ n₂).inv =
      vcomp (lwhisker (arr x₁) (cell n₂.inv)) (rwhisker (cell n₁.inv) (arr x₂')) := by
  simp [pasteNat]

/-- The tensor product with an identity square on the left. -/
theorem ofSquare_idNat_tensorNat (a : Path (D.hom i i)) {s : x.src ⟶ y.src} {t : x.tgt ⟶ y.tgt}
    (n : x.mor ≫ t ≅ s ≫ y.mor) :
    ofSquare (tensorPath D a x) (tensorPath D a y)
      ((D.monoidalBicategory i).tensorNat (idNat a.mor) n) = leftHom a (ofSquare x y n) := by
  have h₁ : cell ((D.monoidalBicategory i).tensor.map₂ (f := (a.mor ≫ 𝟙 a.tgt) ×ₘ (x.mor ≫ t))
      (g := (𝟙 a.src ≫ a.mor) ×ₘ (s ≫ y.mor)) ((idNat a.mor).hom ×ₘ n.hom)) =
      lwhisker (rightArr D x.src (arr a.mor)) (leftCell D a.tgt (cell n.hom)) := by
    refine (cell_comp_of_left (η := ((D.right x.src).map _ _).map (idNat a.mor).hom ▷
      ((D.left a.tgt).map _ _).obj (x.mor ≫ t)) (((D.right x.src).map _ _).obj (𝟙 a.src ≫ a.mor) ◁
        ((D.left a.tgt).map _ _).map n.hom) (exists_whiskerRight_eqToHom _ ?_)).trans
          ((cell_whiskerLeft_eq _ _).trans ?_)
    · obtain ⟨e, h⟩ := exists_comp_eqToHom (exists_unitors D i a.mor).1
        (exists_inv_eqToHom (exists_unitors D i a.mor).2)
      exact ⟨congrArg _ e, (congrArg _ h).trans (eqToHom_map _ e)⟩
    · rw [Strict.id_comp]
      rfl
  have h₂ : cell ((D.monoidalBicategory i).tensorNat (idNat a.mor) n).hom =
      cell (leftHom a (ofSquare x y n)).iso.inv := by
    refine (cell_comp_of_left _ (exists_inv_eqToHom (exists_mapComp D i _ _ _ _
      (Or.inl rfl)))).trans ((cell_comp_eq _ _).trans ((congrArg₂ vcomp h₁
        (cell_mapComp D i _ _ _ _)).trans ?_))
    refine Eq.trans ?_ (cell_pasteNat_inv (D.interchange a.mor s).symm
      (mapSquare (D.left a.tgt) n.symm)).symm
    simp [mapSquare]
  exact ext_sq (sq_ext (arr_id_tensorHom D i a.src s) (arr_id_tensorHom D i a.tgt t) rfl rfl
    (cell_inv (e := (D.monoidalBicategory i).tensorNat (idNat a.mor) n)
      (e' := (leftHom a (ofSquare x y n)).iso.symm) h₂))

/-- The tensor product with an identity square on the right. -/
theorem ofSquare_tensorNat_idNat (a : Path (D.hom i i)) {s : x.src ⟶ y.src} {t : x.tgt ⟶ y.tgt}
    (n : x.mor ≫ t ≅ s ≫ y.mor) :
    ofSquare (tensorPath D x a) (tensorPath D y a)
      ((D.monoidalBicategory i).tensorNat n (idNat a.mor)) = rightHom a (ofSquare x y n) := by
  have h₁ : cell ((D.monoidalBicategory i).tensor.map₂ (f := (x.mor ≫ t) ×ₘ (a.mor ≫ 𝟙 a.tgt))
      (g := (s ≫ y.mor) ×ₘ (𝟙 a.src ≫ a.mor)) (n.hom ×ₘ (idNat a.mor).hom)) =
      rwhisker (rightCell D a.src (cell n.hom)) (leftArr D y.tgt (arr a.mor)) := by
    refine (cell_comp_of_right (((D.right a.src).map _ _).map n.hom ▷
      ((D.left y.tgt).map _ _).obj (a.mor ≫ 𝟙 a.tgt)) (θ := ((D.right a.src).map _ _).obj
        (s ≫ y.mor) ◁ ((D.left y.tgt).map _ _).map (idNat a.mor).hom)
          (exists_whiskerLeft_eqToHom _ ?_)).trans ((cell_whiskerRight_eq _ _).trans ?_)
    · obtain ⟨e, h⟩ := exists_comp_eqToHom (exists_unitors D i a.mor).1
        (exists_inv_eqToHom (exists_unitors D i a.mor).2)
      exact ⟨congrArg _ e, (congrArg _ h).trans (eqToHom_map _ e)⟩
    · rw [Strict.comp_id]
      rfl
  have h₂ : cell ((D.monoidalBicategory i).tensorNat n (idNat a.mor)).hom =
      cell (rightHom a (ofSquare x y n)).iso.inv := by
    refine (cell_comp_eq _ _).trans ((congrArg₂ vcomp (cell_inv
      (e' := whiskerLeftIso (((D.right a.src).map _ _).obj x.mor) (whiskerRightIso
        (D.interchange t a.mor) (((D.left y.tgt).map _ _).obj (𝟙 a.tgt))))
      (cell_of_sameCell (D.sameCell_mapComp i (x.mor ×ₘ a.mor) (t ×ₘ 𝟙 a.tgt))))
      ((cell_comp_of_right _ (exists_mapComp D i _ _ _ _ (Or.inr rfl))).trans h₁)).trans ?_)
    refine Eq.trans ?_ (cell_pasteNat_inv (mapSquare (D.right a.src) n.symm)
      (D.interchange t a.mor)).symm
    simp [mapSquare]
  exact ext_sq (sq_ext (arr_tensorHom_id D i s a.src) (arr_tensorHom_id D i t a.tgt) rfl rfl
    (cell_inv (e := (D.monoidalBicategory i).tensorNat n (idNat a.mor))
      (e' := (rightHom a (ofSquare x y n)).iso.symm) h₂))

/-- The tensor product of two squares is that of equivalences. -/
theorem ofSquare_tensorNat {s : x.src ⟶ y.src} {t : x.tgt ⟶ y.tgt} {s' : x'.src ⟶ y'.src}
    {t' : x'.tgt ⟶ y'.tgt} (n : x.mor ≫ t ≅ s ≫ y.mor) (m : x'.mor ≫ t' ≅ s' ≫ y'.mor) :
    ofSquare (tensorPath D x x') (tensorPath D y y') ((D.monoidalBicategory i).tensorNat n m) =
      rightHom x' (ofSquare x y n) ≫ leftHom y (ofSquare x' y' m) := by
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (ofSquare_tensorNat_idNat x' n)
    (ofSquare_idNat_tensorNat y m))
  refine Eq.trans (ofSquare_eq (x := tensorPath D x x') (y := tensorPath D y y')
    (((D.monoidalBicategory i).tensorator_squareComm n (idNat y.mor)
      (idNat x'.mor) m).comp ((D.monoidalBicategory i).tensorNat_squareComm
        (SquareComm.rightUnitor_hom n) (SquareComm.leftUnitor_hom m))) ?_ ?_).symm
    (ofSquare_pasteNat (x := tensorPath D x x') (y := tensorPath D y x') (z := tensorPath D y y')
      _ _)
  · exact exists_comp_eqToHom (exists_inv_eqToHom (exists_mapComp D i _ _ _ _ (Or.inl rfl)))
      (exists_tensor_eqToHom D i (exists_unitors D i s).1 (exists_unitors D i s').2)
  · exact exists_comp_eqToHom (exists_inv_eqToHom (exists_mapComp D i _ _ _ _ (Or.inl rfl)))
      (exists_tensor_eqToHom D i (exists_unitors D i t).1 (exists_unitors D i t').2)

end FurtherNotions.PathGray
