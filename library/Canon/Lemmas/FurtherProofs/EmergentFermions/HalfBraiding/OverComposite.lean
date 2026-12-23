import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SquareCancel
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.RightSquare

/-!
# Cells over cells along a composite

Let `F` and `G` be composable homomorphisms of bicategories. A square over `p` along `F` and a
square along `G` over the leg of the first are pasted to a square over `p` along `F.comp G`. The
pastings of composites are composites. Of the statements that cells lie over one another along `F`,
along `G` and along `F.comp G` two imply the third.

* `CategoryTheory.Pseudofunctor.idOver_composite`, `CategoryTheory.Pseudofunctor.compOver_composite`
* `CategoryTheory.Pseudofunctor.OverCell.composite`: cells over cells along a composite.
* `CategoryTheory.Pseudofunctor.OverCell.of_composite`: the second factor is cancelled.
* `CategoryTheory.Pseudofunctor.OverCell.composite_squareComm_iff`: pastings move along cells.
* `CategoryTheory.Pseudofunctor.exists_composite`: the second factor of a pasting.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

/-- Trivial squares at endomorphisms that are equivalent to identities are pasted to a trivial
square. -/
theorem core_pasteNat_unit {C : Type u₁} [Bicategory.{w₁, v₁} C] {a b c : C} {x : a ⟶ b}
    {y : b ⟶ c} {z : a ⟶ c} (ε : x ≫ y ≅ z) {i : b ⟶ b} (μ : i ≅ 𝟙 b) {j : c ⟶ c}
    (ν : j ≅ 𝟙 c) :
    SquareComm (pasteNat (λ_ x ≪≫ (ρ_ x).symm ≪≫ whiskerLeftIso x μ.symm)
        (whiskerRightIso μ y ≪≫ λ_ y ≪≫ (ρ_ y).symm ≪≫ whiskerLeftIso y ν.symm))
      (λ_ z ≪≫ (ρ_ z).symm ≪≫ whiskerLeftIso z ν.symm) ε.hom ε.hom := by
  unfold SquareComm
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = (λ_ _).hom ≫ (ρ_ _).inv ≫ ε.hom ▷ 𝟙 _ ≫ z ◁ ν.inv := by simp
    _ = (λ_ _).hom ⊗≫ x ◁ (μ.inv ≫ μ.hom) ▷ y ⊗≫ (x ≫ y) ◁ ν.inv ≫ ε.hom ▷ j := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- If the first end of a square is an equivalence, every square is pasted from it and a second
one. -/
theorem core_exists_pasteNat {C : Type u₁} [Bicategory.{w₁, v₁} C] {a b c a' b' c' : C} {x : a ⟶ b}
    {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {z : a ⟶ c}
    {z' : a' ⟶ c'} (he : Bicategory.IsEquivalence x) (n : u ≫ x' ≅ x ≫ v) (N : u ≫ z' ≅ z ≫ w)
    (ε : x ≫ y ≅ z) (ε' : x' ≫ y' ≅ z') :
    ∃ m : v ≫ y' ≅ y ≫ w, SquareComm (pasteNat n m) N ε.hom ε'.hom := by
  obtain ⟨r, ⟨η⟩, ⟨μ⟩⟩ := he
  have : (precomp c' x).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η μ).precompEquivalence
      c').isEquivalence_functor
  let T : x ≫ v ≫ y' ≅ x ≫ y ≫ w := (α_ _ _ _).symm ≪≫ whiskerRightIso n.symm y' ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso u ε' ≪≫ N ≪≫ whiskerRightIso ε.symm w ≪≫ α_ _ _ _
  have h : x ◁ ((precomp c' x).preimageIso T).hom = T.hom :=
    (precomp c' x).map_preimage T.hom
  refine ⟨(precomp c' x).preimageIso T, ?_⟩
  unfold SquareComm
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, h, T,
    Category.assoc]
  simp

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {F : A ⥤ᵖ B} {G : B ⥤ᵖ D}

/-- Squares commute with cells of their legs if their images under a homomorphism do that is
faithful on 2-morphisms. -/
theorem legsComm_of_mapSquare [∀ a b : B, (G.mapFunctor a b).Faithful] {a b a' b' : B} {x : a ⟶ b}
    {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂}
    {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm (G.mapSquare n) (G.mapSquare m) (G.map₂ s) (G.map₂ t)) : LegsComm n m s t := by
  unfold LegsComm at *
  apply (G.mapFunctor a b').map_injective
  simp only [mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc] at h
  change G.map₂ (s ▷ x' ≫ m.hom) = G.map₂ (n.hom ≫ x ◁ t)
  rw [← cancel_epi (G.mapComp u x').inv, ← cancel_mono (G.mapComp x v₂).hom]
  simpa [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right] using h

variable {P P' P'' : D} {Q Q' Q'' : B} {X Y Z : A} {e₁ : P ⟶ G.obj Q} {e₁' : P' ⟶ G.obj Q'}
  {e₁'' : P'' ⟶ G.obj Q''} {e₂ : Q ⟶ F.obj X} {e₂' : Q' ⟶ F.obj Y} {e₂'' : Q'' ⟶ F.obj Z}
  {e : P ⟶ (F.comp G).obj X} {e' : P' ⟶ (F.comp G).obj Y} {e'' : P'' ⟶ (F.comp G).obj Z}
  {ε : e₁ ≫ G.map e₂ ≅ e} {ε' : e₁' ≫ G.map e₂' ≅ e'} {ε'' : e₁'' ≫ G.map e₂'' ≅ e''}

/-- The image of an identity square. -/
theorem mapSquare_idOver (e₂ : Q ⟶ F.obj X) : G.mapSquare (F.idOver e₂) =
    whiskerRightIso (G.mapId Q) (G.map e₂) ≪≫ (F.comp G).idOver (X := X) (G.map e₂) := by
  have hr : G.map₂ (ρ_ e₂).inv = (ρ_ (G.map e₂)).inv ≫ G.map e₂ ◁ (G.mapId (F.obj X)).inv ≫
      (G.mapComp e₂ (𝟙 (F.obj X))).inv := by
    rw [← cancel_mono (G.map₂ (ρ_ e₂).hom), ← G.map₂_comp]
    simp
  ext
  have h : (G.mapSquare (F.idOver e₂)).hom = (G.mapId Q).hom ▷ G.map e₂ ≫ (λ_ (G.map e₂)).hom ≫
      (ρ_ (G.map e₂)).inv ≫ G.map e₂ ◁ ((G.mapId (F.obj X)).inv ≫ G.map₂ (F.mapId X).inv) := by
    simp only [idOver, mapSquare, PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, PrelaxFunctor.map₂_comp, hr, Pseudofunctor.map₂_left_unitor,
      Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
      Iso.inv_hom_id, Category.comp_id]
  exact h

/-- Identity squares are pasted to an identity square. -/
theorem idOver_composite (ε : e₁ ≫ G.map e₂ ≅ e) :
    SquareComm (pasteNat (G.idOver e₁) (G.mapSquare (F.idOver e₂))) ((F.comp G).idOver e) ε.hom
      ε.hom := by
  rw [mapSquare_idOver]
  exact core_pasteNat_unit ε (G.mapId Q) ((F.comp G).mapId X)

/-- If `G` is a local equivalence and the first end is an equivalence, every square along the
composite is pasted from a given square along `G` and a square along `F`. -/
theorem exists_composite [∀ a b : B, (G.mapFunctor a b).IsEquivalence]
    (he : Bicategory.IsEquivalence e₁) {u : P ⟶ P'} {u₁ : Q ⟶ Q'} {p : X ⟶ Y}
    (N₁ : u ≫ e₁' ≅ e₁ ≫ G.map u₁) (N : u ≫ e' ≅ e ≫ (F.comp G).map p) (ε : e₁ ≫ G.map e₂ ≅ e)
    (ε' : e₁' ≫ G.map e₂' ≅ e') : ∃ N₂ : u₁ ≫ e₂' ≅ e₂ ≫ F.map p,
      SquareComm (pasteNat N₁ (G.mapSquare N₂)) N ε.hom ε'.hom := by
  obtain ⟨m, hm⟩ : ∃ m : G.map u₁ ≫ G.map e₂' ≅ G.map e₂ ≫ G.map (F.map p),
    SquareComm (pasteNat N₁ m) N ε.hom ε'.hom := core_exists_pasteNat he N₁ N ε ε'
  let m' : G.map (u₁ ≫ e₂') ≅ G.map (e₂ ≫ F.map p) :=
    G.mapComp u₁ e₂' ≪≫ m ≪≫ (G.mapComp e₂ (F.map p)).symm
  have h' : G.map₂ ((G.mapFunctor Q (F.obj Y)).preimage m'.hom) = m'.hom :=
    (G.mapFunctor _ _).map_preimage m'.hom
  have h : G.mapSquare ((G.mapFunctor Q (F.obj Y)).preimageIso m') = m := by
    ext
    change (G.mapComp u₁ e₂').inv ≫ G.map₂ ((G.mapFunctor Q (F.obj Y)).preimage m'.hom) ≫
      (G.mapComp e₂ (F.map p)).hom = m.hom
    rw [h']
    simp [m']
  exact ⟨(G.mapFunctor _ _).preimageIso m', by rwa [h]⟩

section

variable {u : P ⟶ P'} {u₁ : Q ⟶ Q'} {p : X ⟶ Y} {v : P' ⟶ P''} {v₁ : Q' ⟶ Q''} {q : Y ⟶ Z}
  {N₁ : u ≫ e₁' ≅ e₁ ≫ G.map u₁} {N₂ : u₁ ≫ e₂' ≅ e₂ ≫ F.map p}
  {N : u ≫ e' ≅ e ≫ (F.comp G).map p} {M₁ : v ≫ e₁'' ≅ e₁' ≫ G.map v₁}
  {M₂ : v₁ ≫ e₂'' ≅ e₂' ≫ F.map q} {M : v ≫ e'' ≅ e' ≫ (F.comp G).map q}

/-- Composite squares are pasted from two factors if the pastings along ends are. -/
theorem compOver_composite_iff :
    SquareComm (pasteNat (G.compOver N₁ M₁) (G.mapSquare (F.compOver N₂ M₂)))
        ((F.comp G).compOver N M) ε.hom ε''.hom ↔
      SquareComm (sqVPaste (pasteNat N₁ (G.mapSquare N₂)) (pasteNat M₁ (G.mapSquare M₂)))
        (sqVPaste N M) ε.hom ε''.hom := by
  have h₁ : LegsComm (sqVPaste (G.mapSquare N₂) (G.mapSquare M₂)) (G.mapSquare (F.compOver N₂ M₂))
      (G.mapComp u₁ v₁).inv ((F.comp G).mapComp p q).inv := by
    have e := (G.mapSquare_sqVPaste N₂ M₂).comp
      (G.mapSquare_legsComm (OverCell.compOver_legsComm (F := F) N₂ M₂))
    rw [PrelaxFunctor.map₂_id, Category.comp_id] at e
    exact e
  have h₂ := (OverCell.compOver_legsComm (F := G) N₁ M₁).pasteNat h₁
  have h₃ := OverCell.compOver_legsComm (F := F.comp G) N M
  rw [pasteNat_sqVPaste] at h₂
  exact ⟨SquareComm.of_legsComm_iso (Iso.refl _) ((F.comp G).mapComp p q)
    (h₂.inv (Iso.refl _) ((F.comp G).mapComp p q).symm)
    (h₃.inv (Iso.refl _) ((F.comp G).mapComp p q).symm),
    SquareComm.of_legsComm_iso (Iso.refl _) ((F.comp G).mapComp p q).symm h₂ h₃⟩

/-- Composite squares are pasted to composite squares. -/
theorem compOver_composite (hN : SquareComm (pasteNat N₁ (G.mapSquare N₂)) N ε.hom ε'.hom)
    (hM : SquareComm (pasteNat M₁ (G.mapSquare M₂)) M ε'.hom ε''.hom) :
    SquareComm (pasteNat (G.compOver N₁ M₁) (G.mapSquare (F.compOver N₂ M₂)))
      ((F.comp G).compOver N M) ε.hom ε''.hom :=
  compOver_composite_iff.2 (hN.sqVPaste hM)

/-- The second factors of composite squares are pasted if the composites and the first factors are
and if the first 1-morphism is an equivalence. -/
theorem of_compOver_composite (hu : Bicategory.IsEquivalence u)
    (hN : SquareComm (pasteNat N₁ (G.mapSquare N₂)) N ε.hom ε'.hom)
    (h : SquareComm (pasteNat (G.compOver N₁ M₁) (G.mapSquare (F.compOver N₂ M₂)))
      ((F.comp G).compOver N M) ε.hom ε''.hom) :
    SquareComm (pasteNat M₁ (G.mapSquare M₂)) M ε'.hom ε''.hom :=
  SquareComm.cancel_sqVPaste
    (fun h => SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hu _ _ h) hN
    (compOver_composite_iff.1 h)

end

namespace OverCell

variable {u v : P ⟶ P'} {u₁ v₁ : Q ⟶ Q'} {p q : X ⟶ Y}
  {N₁ : u ≫ e₁' ≅ e₁ ≫ G.map u₁} {N₂ : u₁ ≫ e₂' ≅ e₂ ≫ F.map p}
  {N : u ≫ e' ≅ e ≫ (F.comp G).map p} {M₁ : v ≫ e₁' ≅ e₁ ≫ G.map v₁}
  {M₂ : v₁ ≫ e₂' ≅ e₂ ≫ F.map q} {M : v ≫ e' ≅ e ≫ (F.comp G).map q}

/-- Cells over cells along two homomorphisms lie over one another along the composite. -/
theorem composite {t : u ⟶ v} {t₁ : u₁ ⟶ v₁} {s : p ⟶ q}
    (hN : SquareComm (pasteNat N₁ (G.mapSquare N₂)) N ε.hom ε'.hom)
    (hM : SquareComm (pasteNat M₁ (G.mapSquare M₂)) M ε.hom ε'.hom) (h₁ : G.OverCell N₁ M₁ t t₁)
    (h₂ : F.OverCell N₂ M₂ t₁ s) : (F.comp G).OverCell N M t s :=
  LegsComm.congr_ends ε ε' hN hM (h₁.pasteNat (G.mapSquare_legsComm h₂))

/-- Cells over cells along a composite and along its second factor lie over one another along the
first factor. -/
theorem of_composite [∀ a b : B, (G.mapFunctor a b).Faithful] (he : Bicategory.IsEquivalence e₁)
    {t : u ⟶ v} {t₁ : u₁ ⟶ v₁} {s : p ⟶ q}
    (hN : SquareComm (pasteNat N₁ (G.mapSquare N₂)) N ε.hom ε'.hom)
    (hM : SquareComm (pasteNat M₁ (G.mapSquare M₂)) M ε.hom ε'.hom) (h₁ : G.OverCell N₁ M₁ t t₁)
    (h : (F.comp G).OverCell N M t s) : F.OverCell N₂ M₂ t₁ s :=
  legsComm_of_mapSquare <| FarTopology.Fusion.LegsComm.of_pasteNat he
    (LegsComm.congr_ends ε.symm ε'.symm (SquareComm.inv ε ε' hN) (SquareComm.inv ε ε' hM) h) h₁

/-- Whether a square is pasted from two factors does not change along invertible cells that lie over
one another. -/
theorem composite_squareComm_iff {t : u ≅ v} {t₁ : u₁ ≅ v₁} {s : p ≅ q}
    (h₁ : G.OverCell N₁ M₁ t.hom t₁.hom) (h₂ : F.OverCell N₂ M₂ t₁.hom s.hom)
    (h : (F.comp G).OverCell N M t.hom s.hom) :
    SquareComm (pasteNat N₁ (G.mapSquare N₂)) N ε.hom ε'.hom ↔
      SquareComm (pasteNat M₁ (G.mapSquare M₂)) M ε.hom ε'.hom :=
  have h' := h₁.pasteNat (G.mapSquare_legsComm h₂)
  ⟨SquareComm.of_legsComm_iso t ((F.comp G).map₂Iso s) h' h,
    SquareComm.of_legsComm_iso t.symm ((F.comp G).map₂Iso s).symm
      (LegsComm.inv t ((F.comp G).map₂Iso s) h') (LegsComm.inv t ((F.comp G).map₂Iso s) h)⟩

end OverCell

end CategoryTheory.Pseudofunctor
