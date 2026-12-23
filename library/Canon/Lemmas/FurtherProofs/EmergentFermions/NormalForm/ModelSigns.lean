import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Sign

/-!
# Signs of the associator of a charge

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.associatorSigns_tensorAssociator`: the
  associator of a charge passes the fermions of the first two variables as the braiding does, and
  that of the third one up to the sign of the twist.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

section Slides

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {X X' A A' : M}

/-- The right unitor slides when the unit crosses by the unitors. -/
theorem Slides.rightUnitor (s : X ⊗ A' ≅ A ⊗ X') :
    Slides (ρ_ X).hom (ρ_ X').hom (crossTensor s (λ_ A' ≪≫ (ρ_ A').symm)) s := by
  unfold Slides
  simp only [crossTensor_hom, Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- The left unitor slides when the unit crosses by the unitors. -/
theorem Slides.leftUnitor (s : X ⊗ A' ≅ A ⊗ X') :
    Slides (λ_ X).hom (λ_ X').hom (crossTensor (λ_ A ≪≫ (ρ_ A).symm) s) s := by
  unfold Slides
  simp only [crossTensor_hom, Iso.trans_hom, Iso.symm_hom]
  monoidal

theorem braiding_unit [BraidedCategory M] (A : M) : β_ (𝟙_ M) A = λ_ A ≪≫ (ρ_ A).symm := by
  ext
  simp

end Slides

namespace FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F) (x : AssociatorCochain c)

/-- The square of the associator of a charge at objects whose product is the fermion. -/
theorem assocSquare_comp_eq {k l m : FermionDelooping F c} {X Y Z : M}
    (hX : (F.steps c).IsStep k.elt k.elt X) (hY : (F.steps c).IsStep l.elt l.elt Y)
    (hZ : (F.steps c).IsStep m.elt m.elt Z) {v : X ⊗ (Y ⊗ Z) ⟶ F.line 1}
    {u : (X ⊗ Y) ⊗ Z ⟶ F.line 1} {ε : ZMod 2}
    {t : F.line 1 ⊗ F.line (x.charge k.elt l.elt m.elt) ≅
      F.line (x.charge k.elt l.elt m.elt) ⊗ F.line 1} (hu : (α_ X Y Z).hom ≫ v = u)
    (ht : t.hom = sign ε • (β_ (F.line 1) (F.line (x.charge k.elt l.elt m.elt))).hom)
    (hs : ∀ hc, Slides v v (crossTriple P (b := x.twist k.elt l.elt) X Y Z hc) t) :
    (assocSquare P x ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩).hom ≫ F.line _ ◁ v =
      sign ε • (u ▷ _ ≫ (β_ (F.line 1) _).hom) := by
  by_cases hz : IsZero ((X ⊗ Y) ⊗ Z)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  have h := hs (carries x ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ hz)
  unfold Slides at h
  rw [assocSquare, dif_neg hz, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, ← h, ht,
    Linear.comp_smul, Linear.comp_smul, ← hu, comp_whiskerRight_assoc]

/-- **The signs of the associator of a charge are the twist in the third variable.** -/
theorem associatorSigns_tensorAssociator :
    AssociatorSigns (tensorAssociator P x).associator 0 0 fun p q _ => x.twist p q where
  first k l m := by
    refine assocSquare_comp_eq P x (k := k) (l := l) (m := m) (X := F.line 1) (Y := 𝟙_ M)
      (Z := 𝟙_ M) _ _ _ (v := (𝟙 (F.line 1) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (F.line 1)).hom)
      (u := ((ρ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom) (ε := 0) (t := β_ _ _)
      (by simp) (by simp) fun _ => ?_
    rw [crossTriple, P.cross_unit, braiding_unit, MonoidalCategory.id_tensorHom]
    exact .comp (.whiskerLeft _ (.leftUnitor _)) (.rightUnitor _)
  second k l m := by
    refine assocSquare_comp_eq P x (k := k) (l := l) (m := m) (X := 𝟙_ M) (Y := F.line 1)
      (Z := 𝟙_ M) _ _ _ (v := (𝟙 (𝟙_ M) ⊗ₘ (ρ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom)
      (u := ((λ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom) (ε := 0) (t := β_ _ _)
      (by simp) (by simp) fun _ => ?_
    rw [crossTriple, P.cross_unit, braiding_unit, MonoidalCategory.id_tensorHom]
    exact .comp (.whiskerLeft _ (.rightUnitor _)) (.leftUnitor _)
  third k l m := by
    have hc : F.Carries (x.twist k.elt l.elt) (F.line 1) (x.charge k.elt l.elt m.elt)
      (x.charge k.elt l.elt m.elt) := .inr ⟨0, F.hasCharge_line 1, by simp⟩
    refine assocSquare_comp_eq P x (k := k) (l := l) (m := m) (X := 𝟙_ M) (Y := 𝟙_ M)
      (Z := F.line 1) _ _ _ (v := (𝟙 (𝟙_ M) ⊗ₘ (λ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom)
      (u := ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (F.line 1)) ≫ (λ_ (F.line 1)).hom) (t := P.cross _ _ hc)
      (by simp) (by rw [P.cross_line, mul_one]) fun _ => ?_
    rw [crossTriple, braiding_unit, MonoidalCategory.id_tensorHom]
    exact .comp (.whiskerLeft _ (.leftUnitor _)) (.leftUnitor _)

end FermionDelooping

end FurtherProofs.EmergentFermions
