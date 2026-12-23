/-
The first axiom of a monoidal homomorphism at the images of another one.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorOver

/-!
# (HTA1) at images

Let the tensor comparisons and associativity cells of `K` lie over those of `H` along `P`
(`TensorOver`). If `H` and `K` satisfy (HTA1), then the pentagonator at the images of `K` lies over
that at the images of `H` (`TensorOver.overCell_pentagonator`); if moreover the ends are
equivalences, then `P` satisfies (HTA1) at the images of `H` (`TensorOver.hta1_images`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Legs

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : M ⥤ᵖ D} {p q p' q' : D} {P Q P' Q' : M}
  {e : p ⟶ F.obj P} {f : q ⟶ F.obj Q} {e' : p' ⟶ F.obj P'} {f' : q' ⟶ F.obj Q'}
  {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ F.map X}
  {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ F.map X'}
  {u u₂ : p ⟶ p'} {U U₂ : P ⟶ P'} {nu : u ≫ e' ≅ e ≫ F.map U} {nu₂ : u₂ ≫ e' ≅ e ≫ F.map U₂}
  {v v₂ : q ⟶ q'} {V V₂ : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ F.map V} {nv₂ : v₂ ≫ f' ≅ f ≫ F.map V₂}

/-- If the squares and the second of two commuting pairs of 2-cells lie over one another, so do the
first. -/
theorem overCell_of_legsComm (hX : Bicategory.IsEquivalence X')
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {m : u₂ ≫ x' ≅ x ≫ v₂} {N₂ : U₂ ≫ X' ≅ X ≫ V₂}
    {s : u ⟶ u₂} {S : U ⟶ U₂} {t : v ⟶ v₂} {T : V ⟶ V₂}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (h₂ : F.OverCell (F.compOver nu₂ nx') (F.compOver nx nv₂) m.hom N₂.hom)
    (ht : F.OverCell nv nv₂ t T) (hl : LegsComm n m s t) (hL : LegsComm N N₂ S T) :
    F.OverCell nu nu₂ s S := by
  refine Pseudofunctor.OverCell.of_whiskerRight (nx' := nx') hX ?_
  have := (h.comp (ht.whiskerLeft nx)).comp h₂.inv
  refine LegsComm.of_eq this ((Iso.comp_inv_eq m).2 hl.symm) ?_
  exact congrArg F.map₂ ((Iso.comp_inv_eq N₂).2 hL.symm)

/-- Two cubes over commuting pairs of legs transport a relation between the legs, if the first edge
between them is an equivalence. -/
theorem legsComm_of_cubes {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : D} {a f : a₀ ⟶ a₁} {n g : b₀ ⟶ b₁}
    {a' f' : c₀ ⟶ c₁} {n' g' : d₀ ⟶ d₁} {x : a₀ ⟶ b₀} {y : a₁ ⟶ b₁} {x' : c₀ ⟶ d₀}
    {y' : c₁ ⟶ d₁} {m₀ : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁} {k₀ : b₀ ⟶ d₀} {k₁ : b₁ ⟶ d₁}
    {A : m₀ ≫ a' ≅ a ≫ m₁} {A₀ : m₀ ≫ f' ≅ f ≫ m₁} {N : k₀ ≫ n' ≅ n ≫ k₁}
    {N₀ : k₀ ≫ g' ≅ g ≫ k₁} {X : m₀ ≫ x' ≅ x ≫ k₀} {Y : m₁ ≫ y' ≅ y ≫ k₁}
    {W : a ≫ y ≅ x ≫ n} {V : f ≫ y ≅ x ≫ g} {W' : a' ≫ y' ≅ x' ≫ n'} {V' : f' ≫ y' ≅ x' ≫ g'}
    {s : a ⟶ f} {t : n ⟶ g} {s' : a' ⟶ f'} {t' : n' ⟶ g'} (hm : Bicategory.IsEquivalence m₀)
    (hW : SquareComm (pasteNat A Y) (pasteNat X N) W.hom W'.hom)
    (hV : SquareComm (pasteNat A₀ Y) (pasteNat X N₀) V.hom V'.hom)
    (hA : SquareComm A A₀ s s') (hN : SquareComm N N₀ t t') (h : LegsComm W V s t) :
    LegsComm W' V' s' t' := by
  have h₁ := (hA.whiskerRight Y).comp hV
  have h₂ := hW.comp (hN.whiskerLeft X)
  unfold SquareComm LegsComm at *
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hm _ _ ?_
  rw [← cancel_mono (pasteNat X N₀).hom, h₁, h₂, h]

end Legs

section Ends

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {SM : TensorAssociator M} {SD : TensorAssociator D} {UM : TensorUnit SM} {UD : TensorUnit SD}
  {P : MonoidalHomomorphismData UM UD} {π : Pentagonator SM} {π' : Pentagonator SD}

/-- (HTA1) at four objects follows from the pentagon relation at four equivalences to their
images. -/
theorem hta1_of_overCell {p q r t : D} {a b c d : M} {e₁ : p ⟶ P.obj a} {e₂ : q ⟶ P.obj b}
    {e₃ : r ⟶ P.obj c} {e₄ : t ⟶ P.obj d} (he₁ : Bicategory.IsEquivalence e₁)
    (he₂ : Bicategory.IsEquivalence e₂) (he₃ : Bicategory.IsEquivalence e₃)
    (he₄ : Bicategory.IsEquivalence e₄)
    (h : P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver
        (P.tensorSquare (P.ωSquareAt e₁ e₂ e₃) (P.toPseudofunctor.idOver e₄))
        (P.toPseudofunctor.compOver (P.ωSquareAt e₁ (P.tensorEnd e₂ e₃) e₄)
          (P.tensorSquare (P.toPseudofunctor.idOver e₁) (P.ωSquareAt e₂ e₃ e₄))))
      (P.toPseudofunctor.compOver (P.ωSquareAt (P.tensorEnd e₁ e₂) e₃ e₄)
        (P.ωSquareAt e₁ e₂ (P.tensorEnd e₃ e₄)))
      (π'.app p q r t).hom (π.app a b c d).hom) :
    P.hta1Left π' a b c d = P.hta1Right π a b c d := by
  let θ := SymBicatGeneral.idMTD P
  have hω : θ.AssocCube := θ.mbta1_iff_assocCube.1 (SymBicatGeneral.idMTD_mbta1 P)
  let f₁ := rhoFace (ρ_ e₁)
  let f₂ := rhoFace (ρ_ e₂)
  let f₃ := rhoFace (ρ_ e₃)
  let f₄ := rhoFace (ρ_ e₄)
  let f₁₂ := rhoFace (Iso.refl (SD.tensorHom e₁ e₂ ≫ P.χApp a b))
  let f₂₃ := rhoFace (Iso.refl (SD.tensorHom e₂ e₃ ≫ P.χApp b c))
  let f₃₄ := rhoFace (Iso.refl (SD.tensorHom e₃ e₄ ≫ P.χApp c d))
  have h₁ := θ.tensorSquareCube (ωSquareAt_cube e₁ e₂ e₃) (idOver_cube (H := P) e₄)
  have h₂ := θ.ωAtCube hω f₁ f₂₃ f₄
  have h₃ := θ.tensorSquareCube (idOver_cube (H := P) e₁) (ωSquareAt_cube e₂ e₃ e₄)
  have h₄ := (θ.ωAtCube hω f₁₂ f₃ f₄).congr_cube
    (eL := Iso.refl _) (eL' := Iso.refl _)
    (eR := P.tensorEndIso (Iso.refl _) (Iso.refl _))
    (eR' := P.tensorEndIso (Iso.refl _) (P.unitEnd c d))
    (R' := θ.endFace f₁₂ f₃₄)
    (W := P.ωSquareAt (P.tensorEnd e₁ e₂) e₃ e₄) (W' := P.pentagonSecond a b c d)
    (SquareComm.whiskerRight (SD.tensorNat_squareComm (SquareComm.refl _)
      (endFace_unitEnd_squareComm e₃ e₄)) _)
    (SquareComm.refl _) (by simp [SquareComm, TensorAssociator.tensorHomIso_refl])
        (conjSquare_squareComm _ _ _)
  have h₅ := (θ.ωAtCube hω f₁ f₂ f₃₄).congr_cube
    (eR := Iso.refl _) (eR' := Iso.refl _)
    (eL := P.tensorEndIso (Iso.refl _) (Iso.refl _))
    (eL' := P.tensorEndIso (P.unitEnd a b) (Iso.refl _))
    (L' := θ.endFace f₁₂ f₃₄)
    (W := P.ωSquareAt e₁ e₂ (P.tensorEnd e₃ e₄)) (W' := P.pentagonFourth a b c d)
    (SquareComm.refl _)
    (SquareComm.whiskerRight (SD.tensorNat_squareComm (endFace_unitEnd_squareComm e₁ e₂)
      (SquareComm.refl _)) _)
    (by simp [SquareComm, TensorAssociator.tensorHomIso_refl]) (conjSquare_squareComm _ _ _)
  rw [hta1Left_eq, hta1Right_eq, Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right,
    ← legsComm_iff_inv]
  refine legsComm_of_cubes ?_ (SquareComm.stack h₁ (SquareComm.stack h₂ h₃))
    (SquareComm.stack h₄ h₅) (π'.app_squareComm e₁ e₂ e₃ e₄)
    (t := ((P.mapComp₃ _ _ _).symm ≪≫ P.map₂Iso (π.app a b c d) ≪≫
        P.mapComp _ _).hom) ?_ ?_
  · exact SymBicatGeneral.isEquivalence_tensorHom _ (SymBicatGeneral.isEquivalence_tensorHom _
      (SymBicatGeneral.isEquivalence_tensorHom _ he₁ he₂) he₃) he₄
  · exact ((SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp
      (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp <|
      (θ.naturality_symm_map₂ _).comp (θ.naturality_symm_mapComp _ _)
  · have h' := (Pseudofunctor.OverCell.compOver₃_legsComm _ _ _).comp (LegsComm.comp h
      (LegsComm.inv (Iso.refl _) (P.mapComp _ _).symm
        (Pseudofunctor.OverCell.compOver_legsComm _ _)))
    refine LegsComm.of_eq h' ?_ ?_ <;> simp

end Ends

section Images

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

section

variable {SA : TensorAssociator A} {SM : TensorAssociator M}
  {SD : TensorAssociator D} {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}
  {H : MonoidalHomomorphismData UA UM} {K : MonoidalHomomorphismData UA UD}
  {P : MonoidalHomomorphismData UM UD}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp P.toPseudofunctor} (T : TensorOver H K P τ)

/-- The second square of the pentagon of `K` lies over that of `H`. -/
theorem TensorOver.overCell_pentagonSecond (a b c d : A) :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver
        (P.ωSquareAt (P.tensorEnd (τ.app a) (τ.app b)) (τ.app c) (τ.app d))
        (T.endOver (T.square a b) (T.square c d)))
      (P.toPseudofunctor.compOver
        (T.endOver (T.endOver (T.square a b) (P.toPseudofunctor.idOver (τ.app c)))
          (P.toPseudofunctor.idOver (τ.app d)))
        (τ.naturality (SA.assocApp (SA.tensorObj a b) c d)))
      (K.pentagonSecond a b c d).hom (H.pentagonSecond a b c d).hom :=
  (T.overCell_ωSquareAt (T.square a b) _ _).conjSquare (Pseudofunctor.OverCell.refl _)
    (T.overCell_tensorEndIso _ _ (Pseudofunctor.OverCell.refl _) (T.overCell_unitEnd c d))

/-- The fourth square of the pentagon of `K` lies over that of `H`. -/
theorem TensorOver.overCell_pentagonFourth (a b c d : A) :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver
        (P.ωSquareAt (τ.app a) (τ.app b) (P.tensorEnd (τ.app c) (τ.app d)))
        (T.endOver (P.toPseudofunctor.idOver (τ.app a))
          (T.endOver (P.toPseudofunctor.idOver (τ.app b)) (T.square c d))))
      (P.toPseudofunctor.compOver (T.endOver (T.square a b) (T.square c d))
        (τ.naturality (SA.assocApp a b (SA.tensorObj c d))))
      (K.pentagonFourth a b c d).hom (H.pentagonFourth a b c d).hom :=
  (T.overCell_ωSquareAt _ _ (T.square c d)).conjSquare
    (T.overCell_tensorEndIso _ _ (T.overCell_unitEnd a b) (Pseudofunctor.OverCell.refl _))
    (Pseudofunctor.OverCell.refl _)

end

variable {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} {H : MonoidalHomomorphismData MA.tensorUnit MM.tensorUnit}
  {K : MonoidalHomomorphismData MA.tensorUnit MD.tensorUnit}
  {P : MonoidalHomomorphismData MM.tensorUnit MD.tensorUnit}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp P.toPseudofunctor}

/-- The pentagonator at the images of `K` lies over that at the images of `H`. -/
theorem TensorOver.overCell_pentagonator (T : TensorOver H K P τ) (hH : H.HTA1 MA MM)
    (hK : K.HTA1 MA MD) (a b c d : A) :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver
        (P.tensorSquare (P.ωSquareAt (τ.app a) (τ.app b) (τ.app c))
          (P.toPseudofunctor.idOver (τ.app d)))
        (P.toPseudofunctor.compOver
          (P.ωSquareAt (τ.app a) (P.tensorEnd (τ.app b) (τ.app c)) (τ.app d))
          (P.tensorSquare (P.toPseudofunctor.idOver (τ.app a))
            (P.ωSquareAt (τ.app b) (τ.app c) (τ.app d)))))
      (P.toPseudofunctor.compOver
        (P.ωSquareAt (P.tensorEnd (τ.app a) (τ.app b)) (τ.app c) (τ.app d))
        (P.ωSquareAt (τ.app a) (τ.app b) (P.tensorEnd (τ.app c) (τ.app d))))
      (MD.pentagonator.app (K.obj a) (K.obj b) (K.obj c) (K.obj d)).hom
      (MM.pentagonator.app (H.obj a) (H.obj b) (H.obj c) (H.obj d)).hom := by
  have h₁ := Pseudofunctor.OverCell.sqVPaste
      (T.overCell_tensorSquare (T.overCell_ωSquare a b c) (overCell_idSquare τ d))
      (Pseudofunctor.OverCell.sqVPaste
        (T.overCell_ωSquareAt (P.toPseudofunctor.idOver (τ.app a)) (T.square b c)
          (P.toPseudofunctor.idOver (τ.app d)))
        (T.overCell_tensorSquare (overCell_idSquare τ a) (T.overCell_ωSquare b c d)))
  have h₂ := (T.overCell_pentagonSecond a b c d).sqVPaste (T.overCell_pentagonFourth a b c d)
  have h₃ : P.toPseudofunctor.OverCell (τ.naturality _) (τ.naturality _)
      (K.map₂ (MA.pentagonator.app a b c d).hom) (H.map₂ (MA.pentagonator.app a b c d).hom) :=
    τ.naturality_naturality _
  exact overCell_of_legsComm
    (isEquivalence_tensorEnd (IsEquivalence.id _)
      (isEquivalence_tensorEnd (IsEquivalence.id _) (isEquivalence_χApp c d))) h₁ h₂
    ((((Pseudofunctor.overCell_naturality_comp τ _ _).comp
      ((Pseudofunctor.overCell_naturality_comp τ _ _).whiskerLeft _)).inv
        (t := K.mapComp₃ _ _ _) (s := H.mapComp₃ _ _ _)).comp <|
      h₃.comp (Pseudofunctor.overCell_naturality_comp τ _ _))
    ((hta1_iff K).1 hK a b c d) ((hta1_iff H).1 hH a b c d)

/-- (HTA1) holds at the images of `H`, if it holds for `H` and for `K`. -/
theorem TensorOver.hta1_images (T : TensorOver H K P τ)
    (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) (hH : H.HTA1 MA MM) (hK : K.HTA1 MA MD)
    (a b c d : A) :
    P.hta1Left MD.pentagonator (H.obj a) (H.obj b) (H.obj c) (H.obj d) =
      P.hta1Right MM.pentagonator (H.obj a) (H.obj b) (H.obj c) (H.obj d) :=
  hta1_of_overCell (hτ a) (hτ b) (hτ c) (hτ d) (T.overCell_pentagonator hH hK a b c d)

end Images

end FurtherProofs.EmergentFermions

end
