import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.HomomorphismValues

/-!
# Passing a line that is joined to another

An object passes a line, which is then joined to another line. The squares of half-braidings along
homomorphisms of data have this form. We prove that they are natural.

## Main definitions

* `FurtherProofs.EmergentFermions.joinPast`
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

open StepDelooping FermionDelooping

section Braided

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- An object passes a line by the inverse of a crossing, and the line is joined to another. -/
def joinPast {X B B' L L' : M} (c : X ⊗ B' ≅ B ⊗ X) (m : B' ⊗ L ≅ L') :
    B ⊗ ((X ⊗ 𝟙_ M) ⊗ L) ≅ ((𝟙_ M ⊗ X) ⊗ L') ⊗ 𝟙_ M :=
  (α_ B (X ⊗ 𝟙_ M) L).symm ≪≫ whiskerRightIso (whiskerLeftIso B (ρ_ X) ≪≫ c.symm) L ≪≫
    α_ X B' L ≪≫ ((λ_ X).symm ⊗ᵢ m) ≪≫ (ρ_ _).symm

variable {U X Y V B B₁ B' B₁' L L₁ L' L₁' : M} {n : U ⊗ Y ≅ X ⊗ V} {cU : U ⊗ B₁ ≅ B ⊗ U}
  {cX : X ⊗ B' ≅ B ⊗ X} {cY : Y ⊗ B₁' ≅ B₁ ⊗ Y} {cV : V ⊗ B₁' ≅ B' ⊗ V}
  (hn : Slides n.hom n.hom (crossTensor cU cY) (crossTensor cX cV)) {m : B' ⊗ L ≅ L'}
  {m' : B₁' ⊗ L₁ ≅ L₁'} {s : V ⊗ L₁ ≅ L ⊗ V} {t : V ⊗ L₁' ≅ L' ⊗ V}
  (hm : V ◁ m'.hom ≫ t.hom = (crossPair cV s).hom ≫ m.hom ▷ V)

include hn hm in
/-- `joinPast_natural` without the units. -/
theorem join_natural : cU.hom ▷ (Y ⊗ L₁) ≫ (α_ B U (Y ⊗ L₁)).hom ≫ B ◁ (α_ U Y L₁).inv ≫
      B ◁ n.hom ▷ L₁ ≫ B ◁ (α_ X V L₁).hom ≫ B ◁ X ◁ s.hom ≫ (α_ B X (L ⊗ V)).inv ≫
        cX.inv ▷ (L ⊗ V) ≫ (α_ X B' (L ⊗ V)).hom ≫ X ◁ (α_ B' L V).inv ≫ X ◁ m.hom ▷ V =
    (α_ U B₁ (Y ⊗ L₁)).hom ≫ U ◁ (α_ B₁ Y L₁).inv ≫ U ◁ cY.inv ▷ L₁ ≫ U ◁ (α_ Y B₁' L₁).hom ≫
      U ◁ Y ◁ m'.hom ≫ (α_ U Y L₁').inv ≫ n.hom ▷ L₁' ≫ (α_ X V L₁').hom ≫ X ◁ t.hom := by
  have h₁ : cU.hom ▷ Y ≫ (α_ B U Y).hom ≫ B ◁ n.hom ≫ (α_ B X V).inv ≫ cX.inv ▷ V =
      (α_ U B₁ Y).hom ≫ U ◁ cY.inv ≫ (α_ U Y B₁').inv ≫ n.hom ▷ B₁' ≫ (α_ X V B₁').hom ≫
        X ◁ cV.hom ≫ (α_ X B' V).inv := by
    have h₂ : n.hom ▷ B₁' ≫ (α_ X V B₁').hom ≫ X ◁ cV.hom ≫ (α_ X B' V).inv =
        ((α_ U Y B₁').hom ≫ U ◁ cY.hom ≫ (α_ U B₁ Y).inv ≫ cU.hom ▷ Y ≫ (α_ B U Y).hom) ≫
          B ◁ n.hom ≫ (α_ B X V).inv ≫ cX.inv ▷ V := by
      unfold Slides at hn
      simp only [crossTensor_hom] at hn
      simp only [← reassoc_of% hn, Category.assoc]
      simp
    rw [h₂]
    simp
  have h₂ : (α_ V B₁' L₁).inv ≫ cV.hom ▷ L₁ ≫ (α_ B' V L₁).hom ≫ B' ◁ s.hom ≫ (α_ B' L V).inv ≫
      m.hom ▷ V = V ◁ m'.hom ≫ t.hom := by
    simp [hm]
  have h₃ : B ◁ X ◁ s.hom ≫ (α_ B X (L ⊗ V)).inv ≫ cX.inv ▷ (L ⊗ V) =
      (α_ B X (V ⊗ L₁)).inv ≫ cX.inv ▷ (V ⊗ L₁) ≫ (X ⊗ B') ◁ s.hom := by
    rw [← whisker_exchange]
    simp
  have h₄ : (α_ U Y (B₁' ⊗ L₁)).inv ≫ n.hom ▷ (B₁' ⊗ L₁) ≫ (α_ X V (B₁' ⊗ L₁)).hom ≫
      X ◁ V ◁ m'.hom = U ◁ Y ◁ m'.hom ≫ (α_ U Y L₁').inv ≫ n.hom ▷ L₁' ≫ (α_ X V L₁').hom := by
    have := whisker_exchange n.hom m'.hom
    rw [← associator_naturality_right, ← reassoc_of% this]
    simp
  calc
    _ = (α_ (U ⊗ B₁) Y L₁).inv ≫ (cU.hom ▷ Y ≫ (α_ B U Y).hom ≫ B ◁ n.hom ≫ (α_ B X V).inv ≫
          cX.inv ▷ V) ▷ L₁ ≫ (α_ (X ⊗ B') V L₁).hom ≫ (X ⊗ B') ◁ s.hom ≫ (α_ X B' (L ⊗ V)).hom ≫
            X ◁ (α_ B' L V).inv ≫ X ◁ m.hom ▷ V := by
      rw [reassoc_of% h₃]
      monoidal
    _ = (α_ U B₁ (Y ⊗ L₁)).hom ≫ U ◁ (α_ B₁ Y L₁).inv ≫ U ◁ cY.inv ▷ L₁ ≫ U ◁ (α_ Y B₁' L₁).hom ≫
          ((α_ U Y (B₁' ⊗ L₁)).inv ≫ n.hom ▷ (B₁' ⊗ L₁) ≫ (α_ X V (B₁' ⊗ L₁)).hom ≫
            X ◁ ((α_ V B₁' L₁).inv ≫ cV.hom ▷ L₁ ≫ (α_ B' V L₁).hom ≫ B' ◁ s.hom ≫
              (α_ B' L V).inv ≫ m.hom ▷ V)) := by
      rw [h₁]
      monoidal
    _ = _ := by rw [h₂, MonoidalCategory.whiskerLeft_comp, reassoc_of% h₄]

/-- An object passes the unit. -/
def unitCross (X : M) : X ⊗ 𝟙_ M ≅ 𝟙_ M ⊗ X := ρ_ X ≪≫ (λ_ X).symm

theorem slides_unitCross (n : U ⊗ Y ⟶ X ⊗ V) : Slides n n (crossTensor (unitCross U) (unitCross Y))
    (crossTensor (unitCross X) (unitCross V)) := by
  unfold Slides
  simp only [crossTensor_hom, unitCross, Iso.trans_hom, Iso.symm_hom]
  monoidal

variable [BraidedCategory M]

include hn hm in
theorem joinPast_natural {i j : 𝟙_ M ⊗ 𝟙_ M ≅ 𝟙_ M ⊗ 𝟙_ M} (hi : i = Iso.refl _)
    (hj : j = Iso.refl _) {s₁ : (V ⊗ 𝟙_ M) ⊗ L₁ ≅ L ⊗ (V ⊗ 𝟙_ M)}
    (hs : s₁ = whiskerRightIso (ρ_ V) L₁ ≪≫ s ≪≫ whiskerLeftIso L (ρ_ V).symm)
    {t₁ : (𝟙_ M ⊗ V) ⊗ L₁' ≅ L' ⊗ (𝟙_ M ⊗ V)}
    (ht : t₁ = whiskerRightIso (λ_ V) L₁' ≪≫ t ≪≫ whiskerLeftIso L' (λ_ V).symm) :
    (whiskerRightIso (λ_ U) B₁ ≪≫ cU ≪≫ whiskerLeftIso B (ρ_ U).symm).hom ▷ _ ≫
        (crossTensor (joinPast cX m) (crossPair (squareTensor n i) s₁)).hom =
      (crossTensor (crossPair (squareTensor j n) t₁) (joinPast cY m')).hom ≫
        _ ◁ (α_ (𝟙_ M) V (𝟙_ M)).hom := by
  subst hi hj hs ht
  simp only [crossTensor_hom, crossPair_hom, squareTensor_hom, tensorμ, tensorδ, joinPast,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    MonoidalCategory.tensorHom_def, tensorIso_hom, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, braiding_tensorUnit_left, braiding_tensorUnit_right,
    braiding_inv_tensorUnit_left, braiding_inv_tensorUnit_right]
  refine Eq.trans (b := ((λ_ U).hom ▷ B₁ ⊗ₘ (ρ_ Y).hom ▷ L₁) ≫ _ ≫ (α_ X L' V).inv ≫
    ((λ_ X).inv ▷ L' ⊗ₘ ((ρ_ V).inv ≫ (λ_ _).inv))) ?_
      ((congrArg (fun z => _ ≫ z ≫ _) (join_natural hn hm)).trans ?_)
  · monoidal
  · monoidal

end Braided

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}

theorem hasValue_joinPast {X B B' L L' : M} {a b b' l l' : ZMod 2} (p : X ≅ F.line a)
    {q : B ≅ F.line b} {q' : B' ≅ F.line b'} {r : L ≅ F.line l} {r' : L' ≅ F.line l'}
    {c : X ⊗ B' ≅ B ⊗ X} {m : B' ⊗ L ≅ L'} {z z' : ℂ}
    (hc : F.HasValue (F.prodIso p q') (F.prodIso q p) c.hom z) (hz : z * z' = 1)
    (hm : F.HasValue (F.prodIso q' r) r' m.hom 1) :
    F.HasValue (F.prodIso q (F.prodIso (F.prodIso p F.unit) r))
      (F.prodIso (F.prodIso (F.prodIso F.unit p) r') F.unit) (joinPast c m).hom z' := by
  have h := ((FermionLines.HasValue.associator q (F.prodIso p F.unit) r).inv (one_mul 1)).comp
      (((((FermionLines.HasValue.rightUnitor p).whiskerLeft q).comp
        (FermionLines.HasValue.inv (f := c) hc hz)).whiskerRight r).comp
          ((FermionLines.HasValue.associator p q' r).comp
            (((FermionLines.HasValue.inv (f := λ_ X) (FermionLines.HasValue.leftUnitor p)
              (one_mul 1)).tensor hm).comp (FermionLines.HasValue.inv (f := ρ_ _)
                (FermionLines.HasValue.rightUnitor (F.prodIso (F.prodIso F.unit p) r'))
                  (one_mul 1)))))
  simp only [one_mul, mul_one] at h
  exact h

variable (P : LineCrossing F)

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
/-- Crossings of equal lines agree. -/
theorem LineCrossing.cross_eqToHom {b a' a a₁' a₁ : ZMod 2} {X : M} (h' : a' = a₁') (h : a = a₁)
    (c : F.Carries b X a' a) (c₁ : F.Carries b X a₁' a₁) :
    X ◁ eqToHom (congrArg F.line h') ≫ (P.cross b X c₁).hom =
      (P.cross b X c).hom ≫ eqToHom (congrArg F.line h) ▷ X := by
  subst h' h
  simp

namespace FermionDelooping

variable {K : Type*} [Group K] {c : CentralInvolution K}

section Comparison

variable (r : ComparisonCochain c) {A A' : FermionDelooping F c} (g : A ⟶ A')
  (hg : ¬ IsZero (Hom.obj g)) (B : FermionDelooping F c)

include hg

theorem comparisonSquare_id_right (h : F.Carries 0 (Hom.obj g) (r.charge A'.elt B.elt)
      (r.charge A.elt B.elt)) : comparisonSquare P r g (𝟙 B) =
    whiskerRightIso (ρ_ (Hom.obj g)) _ ≪≫ P.cross 0 (Hom.obj g) h ≪≫
      whiskerLeftIso _ (ρ_ (Hom.obj g)).symm := by
  have hz : ¬ IsZero (Hom.obj g ⊗ Hom.obj (𝟙 B)) := fun hz => hg (hz.of_iso (ρ_ _).symm)
  have he : r.charge A'.elt B.elt = r.charge A.elt B.elt := by
    obtain h | ⟨e, -, h⟩ := h
    · exact absurd h hg
    · rw [h, zero_mul, add_zero]
  have h₁ {a a' b : ZMod 2} (e : a' = a) (h₁ : F.Carries b (𝟙_ M) a' a)
      (h₂ : F.Carries 0 (Hom.obj g) a' a) :
      crossTensor (β_ (Hom.obj g) (F.line a)) (P.cross b (𝟙_ M) h₁) =
        whiskerRightIso (ρ_ (Hom.obj g)) _ ≪≫ P.cross 0 (Hom.obj g) h₂ ≪≫
          whiskerLeftIso _ (ρ_ (Hom.obj g)).symm := by
    subst e
    rw [P.cross_unit, P.cross_zero]
    ext
    simp only [crossTensor_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    monoidal
  exact (dif_neg hz).trans (h₁ he _ _)

theorem comparisonSquare_id_left {b : ZMod 2} (hb : r.twist B.elt = b)
    (h : F.Carries b (Hom.obj g) (r.charge B.elt A'.elt) (r.charge B.elt A.elt)) :
    comparisonSquare P r (𝟙 B) g = whiskerRightIso (λ_ (Hom.obj g)) _ ≪≫
      P.cross b (Hom.obj g) h ≪≫ whiskerLeftIso _ (λ_ (Hom.obj g)).symm := by
  subst hb
  have hz : ¬ IsZero (Hom.obj (𝟙 B) ⊗ Hom.obj g) := fun hz => hg (hz.of_iso (λ_ _).symm)
  refine (dif_neg hz).trans ?_
  change crossTensor (β_ (𝟙_ M) _) _ = _
  ext
  simp

end Comparison

end FermionDelooping

end FurtherProofs.EmergentFermions
