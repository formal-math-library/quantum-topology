import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Value

/-!
# Multiples of crossings

Isomorphisms by which copies of an object pass lines may be multiples of a crossing of the object.
We compute with these multiples, as with the values of morphisms between lines. For an object of
charge `e` the multiples of two lines have to be corrected by a scalar.

## Main definition

* `FurtherProofs.EmergentFermions.LineCrossing.HasCrossing`

## Main results

* `FurtherProofs.EmergentFermions.LineCrossing.HasCrossing.pair`
* `FurtherProofs.EmergentFermions.LineCrossing.HasCrossing.comm`
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

theorem crossPair_whiskerIso {M : Type u} [Category.{v} M] [MonoidalCategory M]
    {σ U V V' W' W T' T : M} (p : U ≅ σ) (q : V ≅ σ) (r : V' ≅ σ) (s : U ⊗ W' ≅ W ⊗ V)
    (s' : V ⊗ T' ≅ T ⊗ V') :
    crossPair (whiskerRightIso p.symm W' ≪≫ s ≪≫ whiskerLeftIso W q)
        (whiskerRightIso q.symm T' ≪≫ s' ≪≫ whiskerLeftIso T r) =
      whiskerRightIso p.symm (W' ⊗ T') ≪≫ crossPair s s' ≪≫ whiskerLeftIso (W ⊗ T) r := by
  ext
  simp only [crossPair_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ p.inv ▷ W' ▷ T' ⊗≫ s.hom ▷ T' ⊗≫ W ◁ (q.hom ≫ q.inv) ▷ T' ⊗≫ W ◁ s'.hom ⊗≫
        W ◁ T ◁ r.hom ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [Iso.hom_inv_id]
      monoidal

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} {σ U V V' W' W T' T : M} {a' a : ZMod 2}

/-- Copies of an object pass two lines by a multiple of a crossing. -/
def LineCrossing.HasCrossing (P : LineCrossing F) (b : ZMod 2) (p : U ≅ σ) (q : V ≅ σ)
    (i' : W' ≅ F.line a') (i : W ≅ F.line a) (s : U ⊗ W' ≅ W ⊗ V) (z : ℂ) : Prop :=
  ∃ h : F.Carries b σ a' a,
    Scales z i'.hom i.hom (whiskerRightIso p.symm W' ≪≫ s ≪≫ whiskerLeftIso W q) (P.cross b σ h)

namespace LineCrossing.HasCrossing

variable {P : LineCrossing F} {c' c b b' e : ZMod 2} {p : U ≅ σ} {q : V ≅ σ} {r : V' ≅ σ}
  {i' : W' ≅ F.line a'} {i : W ≅ F.line a} {j' : T' ≅ F.line c'} {j : T ≅ F.line c}
  {s : U ⊗ W' ≅ W ⊗ V} {s' : V ⊗ T' ≅ T ⊗ V'} {z z' : ℂ}

theorem conj {U' V₁ : M} (h : P.HasCrossing b p q i' i s z) (e : U' ≅ U) (e' : V ≅ V₁) :
    P.HasCrossing b (e ≪≫ p) (e'.symm ≪≫ q) i' i
      (whiskerRightIso e W' ≪≫ s ≪≫ whiskerLeftIso W e') z := by
  obtain ⟨g, h⟩ := h
  refine ⟨g, ?_⟩
  have h₁ : whiskerRightIso (e ≪≫ p).symm W' ≪≫ (whiskerRightIso e W' ≪≫ s ≪≫
      whiskerLeftIso W e') ≪≫ whiskerLeftIso W (e'.symm ≪≫ q) =
        whiskerRightIso p.symm W' ≪≫ s ≪≫ whiskerLeftIso W q := by
    ext
    simp
  rwa [h₁]

theorem tensor_unit (h : P.HasCrossing b p q i' i s z) :
    P.HasCrossing b (ρ_ U ≪≫ p) (ρ_ V ≪≫ q) (F.prodIso i' F.unit) (F.prodIso i F.unit)
      (squareTensor s (ρ_ (𝟙_ M) ≪≫ (λ_ (𝟙_ M)).symm)) z := by
  obtain ⟨g, h⟩ := h
  obtain ⟨e', v'⟩ := FermionLines.HasValue.rightUnitor i'
  obtain ⟨e, v⟩ := FermionLines.HasValue.rightUnitor i
  generalize F.prodIso i' F.unit = k' at *
  generalize F.prodIso i F.unit = k at *
  generalize a' + 0 = d' at *
  generalize a + 0 = d at *
  subst e' e
  rw [eqToHom_refl, Category.comp_id, one_smul] at v v'
  refine ⟨g, ?_⟩
  rw [← v, ← v']
  unfold Scales at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    squareTensor_hom, tensorμ, tensorδ, braiding_inv_tensorUnit_right, braiding_tensorUnit_right,
    Iso.trans_inv] at h ⊢
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, Linear.comp_smul]
  congr 1
  monoidal

theorem unit_tensor (h : P.HasCrossing b p q i' i s z) :
    P.HasCrossing b (λ_ U ≪≫ p) (λ_ V ≪≫ q) (F.prodIso F.unit i') (F.prodIso F.unit i)
      (squareTensor (ρ_ (𝟙_ M) ≪≫ (λ_ (𝟙_ M)).symm) s) z := by
  obtain ⟨g, h⟩ := h
  obtain ⟨e', v'⟩ := FermionLines.HasValue.leftUnitor i'
  obtain ⟨e, v⟩ := FermionLines.HasValue.leftUnitor i
  generalize F.prodIso F.unit i' = k' at *
  generalize F.prodIso F.unit i = k at *
  generalize 0 + a' = d' at *
  generalize 0 + a = d at *
  subst e' e
  rw [eqToHom_refl, Category.comp_id, one_smul] at v v'
  refine ⟨g, ?_⟩
  rw [← v, ← v']
  unfold Scales at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    squareTensor_hom, tensorμ, tensorδ, braiding_inv_tensorUnit_left, braiding_tensorUnit_left,
    Iso.trans_inv] at h ⊢
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, Linear.comp_smul]
  congr 1
  monoidal

/-- The first factor passes a line by the braiding when the two others are units. -/
theorem assoc_left (hσ : F.HasCharge e σ) (h : F.Carries b (𝟙_ M) a' a) (ha : a' = a) :
    P.HasCrossing 0 (ρ_ _ ≪≫ ρ_ σ) ((Iso.refl σ ⊗ᵢ λ_ (𝟙_ M)) ≪≫ ρ_ σ) (Iso.refl (F.line a'))
      (Iso.refl (F.line a)) (whiskerRightIso (α_ σ (𝟙_ M) (𝟙_ M)) _ ≪≫
        crossTensor (β_ σ _) (crossTensor (β_ (𝟙_ M) _) (P.cross b (𝟙_ M) h))) 1 := by
  subst ha
  refine ⟨hσ.carries (by ring), ?_⟩
  rw [P.cross_unit, P.cross_zero]
  unfold Scales
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    Iso.trans_inv, crossTensor_hom, braiding_tensorUnit_left, one_smul, Iso.refl_hom, tensorIso_hom,
    MonoidalCategory.id_tensorHom]
  monoidal

/-- The second factor passes a line by the braiding when the two others are units. -/
theorem assoc_middle (hσ : F.HasCharge e σ) (h : F.Carries b (𝟙_ M) a' a) (ha : a' = a) :
    P.HasCrossing 0 (ρ_ _ ≪≫ λ_ σ) (λ_ _ ≪≫ ρ_ σ) (Iso.refl (F.line a')) (Iso.refl (F.line a))
      (whiskerRightIso (α_ (𝟙_ M) σ (𝟙_ M)) _ ≪≫
        crossTensor (β_ (𝟙_ M) _) (crossTensor (β_ σ _) (P.cross b (𝟙_ M) h))) 1 := by
  subst ha
  refine ⟨hσ.carries (by ring), ?_⟩
  rw [P.cross_unit, P.cross_zero]
  unfold Scales
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    Iso.trans_inv, crossTensor_hom, braiding_tensorUnit_left, one_smul, Iso.refl_hom]
  monoidal

/-- The third factor passes a line by the crossing when the two others are units. -/
theorem assoc_right (h : F.Carries b σ a' a) :
    P.HasCrossing b ((λ_ (𝟙_ M) ⊗ᵢ Iso.refl σ) ≪≫ λ_ σ) (λ_ _ ≪≫ λ_ σ) (Iso.refl (F.line a'))
      (Iso.refl (F.line a)) (whiskerRightIso (α_ (𝟙_ M) (𝟙_ M) σ) _ ≪≫
        crossTensor (β_ (𝟙_ M) _) (crossTensor (β_ (𝟙_ M) _) (P.cross b σ h))) 1 := by
  refine ⟨h, ?_⟩
  unfold Scales
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    Iso.trans_inv, tensorIso_inv, crossTensor_hom, braiding_tensorUnit_left, one_smul, Iso.refl_hom,
    Iso.refl_inv, MonoidalCategory.tensorHom_id]
  monoidal

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- Copies of an object pass two lines, one after the other. -/
theorem pair (hσ : F.HasCharge e σ) (h : P.HasCrossing b p q i' i s z)
    (h' : P.HasCrossing b' q r j' j s' z') :
    P.HasCrossing (b + b') p r (F.prodIso i' j') (F.prodIso i j) (crossPair s s')
      (z * z' * pairScalar e a b b') := by
  obtain ⟨h₀, h⟩ := h
  obtain ⟨h₀', h'⟩ := h'
  have h₁ : F.Carries (b + b') σ (a' + c') (a + c) := by
    by_cases hz : IsZero σ
    · exact .inl hz
    obtain ⟨e₁, he, h₀⟩ := h₀.resolve_left hz
    obtain ⟨e₂, he', h₀'⟩ := h₀'.resolve_left hz
    obtain rfl := he.eq he' hz
    exact .inr ⟨e₁, he, by rw [h₀, h₀']; ring⟩
  refine ⟨h₁, ?_⟩
  have h₂ := (h.pair h').comp (P.scales_pair hσ rfl h₀ h₀' h₁ rfl rfl)
  rw [crossPair_whiskerIso] at h₂
  exact h₂

/-- Two multiples of a crossing commute with morphisms of lines if the values fit. -/
theorem comm {c₁' c₁ : ZMod 2} {j' : T' ≅ F.line c₁'} {j : T ≅ F.line c₁} {t : U ⊗ T' ≅ T ⊗ V}
    {f' : T' ⟶ W'} {f : T ⟶ W} {w' w : ℂ} (h : P.HasCrossing b p q i' i s z)
    (h' : P.HasCrossing b p q j' j t z') (hf' : F.HasValue j' i' f' w') (hf : F.HasValue j i f w)
    (hz : z ≠ 0) (hw : w' * z' = w * z) : U ◁ f' ≫ s.hom = t.hom ≫ f ▷ V := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', h'⟩ := h'
  obtain ⟨rfl, hf'⟩ := hf'
  obtain ⟨rfl, hf⟩ := hf
  unfold Scales at h h'
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    eqToHom_refl, Category.comp_id] at h h' hf hf'
  have h₃ : z • p.inv ▷ T' ≫ U ◁ f' ≫ s.hom ≫ W ◁ q.hom ≫ i.hom ▷ σ =
      z • p.inv ▷ T' ≫ t.hom ≫ f ▷ V ≫ W ◁ q.hom ≫ i.hom ▷ σ := by
    calc
      _ = σ ◁ f' ≫ (z • p.inv ▷ W' ≫ s.hom ≫ W ◁ q.hom ≫ i.hom ▷ σ) := by
        rw [Linear.comp_smul, whisker_exchange_assoc]
      _ = w' • σ ◁ j'.hom ≫ (P.cross b σ g').hom := by
        rw [← h, ← MonoidalCategory.whiskerLeft_comp_assoc, hf', MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp]
      _ = z • p.inv ▷ T' ≫ t.hom ≫ T ◁ q.hom ≫ (f ≫ i.hom) ▷ σ := by
        rw [h', smul_smul, hw, hf, MonoidalLinear.smul_whiskerRight]
        simp only [Linear.comp_smul, smul_smul, mul_comm z]
      _ = _ := by
        rw [comp_whiskerRight, whisker_exchange_assoc]
  simpa [← cancel_epi (p.inv ▷ T'), ← cancel_mono (W ◁ q.hom), ← cancel_mono (i.hom ▷ σ)]
    using smul_right_injective _ hz h₃

end LineCrossing.HasCrossing

end FurtherProofs.EmergentFermions
