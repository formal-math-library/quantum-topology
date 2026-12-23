/-
Tensor products of multiples of crossings.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.HasCrossing
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Reading

/-!
# Products of multiples of crossings

Two objects pass lines one after the other, and an object passes lines beside another one that
passes them by the braiding. All this gives multiples of crossings, and morphisms slide through
equal multiples.

## Main results

* `FurtherProofs.EmergentFermions.LineCrossing.HasCrossing.slides`
* `FurtherProofs.EmergentFermions.LineCrossing.HasCrossing.tensor`
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

section

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

theorem crossTensor_whiskerIso {σ τ U V V' W' W W'' U' : M} (p : U ≅ σ) (q : V ≅ σ)
    (p' : U' ≅ τ) (q' : V' ≅ τ) (s : U ⊗ W' ≅ W ⊗ V) (s' : U' ⊗ W'' ≅ W' ⊗ V') :
    crossTensor (whiskerRightIso p.symm W' ≪≫ s ≪≫ whiskerLeftIso W q)
        (whiskerRightIso p'.symm W'' ≪≫ s' ≪≫ whiskerLeftIso W' q') =
      whiskerRightIso (p ⊗ᵢ p').symm W'' ≪≫ crossTensor s s' ≪≫ whiskerLeftIso W (q ⊗ᵢ q') := by
  rw [crossTensor_whiskerRight]
  congr 1
  ext
  simp only [crossTensor_hom, Iso.trans_hom, whiskerLeftIso_hom, tensorIso_hom,
    MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ U ◁ s'.hom ⊗≫ ((U ⊗ W') ◁ q'.hom ≫ s.hom ▷ τ) ⊗≫ W ◁ q.hom ▷ τ ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

end

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} {P : LineCrossing F}

namespace LineCrossing.HasCrossing

variable {σ τ U U' V V' W W' W'' T T' : M} {a'' a' a c' c b e : ZMod 2} {p : U ≅ σ} {q : V ≅ σ}
  {p' : U' ≅ τ} {q' : V' ≅ τ} {i'' : W'' ≅ F.line a''} {i' : W' ≅ F.line a'} {i : W ≅ F.line a}
  {j' : T' ≅ F.line c'} {j : T ≅ F.line c} {s : U ⊗ W' ≅ W ⊗ V} {s' : U' ⊗ W'' ≅ W' ⊗ V'}
  {z z' y : ℂ}

/-- The multiple does not change when copies are replaced by isomorphic ones. -/
theorem congr {U₁ V₁ : M} {p₁ : U₁ ≅ σ} {q₁ : V₁ ≅ σ} {s₁ : U₁ ⊗ W' ≅ W ⊗ V₁}
    (h : P.HasCrossing b p q i' i s z) (e : U₁ ≅ U) (e' : V ≅ V₁) (hp : p₁ = e ≪≫ p)
    (hq : q₁ = e'.symm ≪≫ q) (hs : s₁ = whiskerRightIso e W' ≪≫ s ≪≫ whiskerLeftIso W e') :
    P.HasCrossing b p₁ q₁ i' i s₁ z := by
  subst hp hq hs
  exact h.conj e e'

/-- The lines may be replaced by isomorphic ones. -/
theorem of_scales {t : U ⊗ T' ≅ T ⊗ V} {f' : T' ⟶ W'} {f : T ⟶ W}
    (h : P.HasCrossing b p q i' i s z) (hs : Scales y f' f t s) (hf' : F.HasValue j' i' f' 1)
    (hf : F.HasValue j i f 1) : P.HasCrossing b p q j' j t (y * z) := by
  obtain ⟨g, h⟩ := h
  obtain ⟨rfl, hf'⟩ := hf'
  obtain ⟨rfl, hf⟩ := hf
  refine ⟨g, ?_⟩
  unfold Scales at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    eqToHom_refl, Category.comp_id, one_smul] at h hf' hf ⊢
  rw [← hf', ← hf, MonoidalCategory.whiskerLeft_comp, Category.assoc, h, Linear.comp_smul,
    whisker_exchange_assoc, reassoc_of% hs, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
  simp [whisker_exchange_assoc]

/-- **Morphisms slide through the same multiples of crossings.** -/
theorem slides (h : P.HasCrossing b p q i' i s z) {s₁ : U' ⊗ W' ≅ W ⊗ V'}
    (h' : P.HasCrossing b p' q' i' i s₁ z) (hz : z ≠ 0) {η : U ⟶ U'} {η' : V ⟶ V'} {ξ : σ ⟶ τ}
    (hη : η ≫ p'.hom = p.hom ≫ ξ) (hη' : η' ≫ q'.hom = q.hom ≫ ξ) : Slides η η' s s₁ := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', h'⟩ := h'
  have h₁ : ξ ▷ F.line a' ≫ (P.cross b τ g').hom = (P.cross b σ g).hom ≫ F.line a ◁ ξ :=
    P.cross_natural ξ g g'
  unfold Scales at h h'
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
    at h h'
  have h₂ : z • (η ▷ W' ≫ s₁.hom ≫ W ◁ q'.hom ≫ i.hom ▷ τ) =
      z • (s.hom ≫ W ◁ η' ≫ W ◁ q'.hom ≫ i.hom ▷ τ) := by
    calc
      _ = (η ≫ p'.hom) ▷ W' ≫ (z • p'.inv ▷ W' ≫ s₁.hom ≫ W ◁ q'.hom ≫ i.hom ▷ τ) := by simp
      _ = p.hom ▷ W' ≫ (σ ◁ i'.hom ≫ (P.cross b σ g).hom) ≫ F.line a ◁ ξ := by
        rw [← h', hη, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, h₁,
          Category.assoc]
      _ = z • (s.hom ≫ W ◁ (q.hom ≫ ξ) ≫ i.hom ▷ τ) := by
        rw [h]
        simp [whisker_exchange, whisker_exchange_assoc]
      _ = _ := by
        rw [← hη', MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h₃ := smul_right_injective _ hz h₂
  simpa [Slides, ← cancel_mono (W ◁ q'.hom), ← cancel_mono (i.hom ▷ τ)] using h₃

/-- Isomorphic objects pass lines by the same multiple of a crossing. -/
theorem of_slides [MonoidalPreadditive M] (h : P.HasCrossing b p q i' i s z)
    {s₁ : U' ⊗ W' ≅ W ⊗ V'} {η : U ≅ U'} {η' : V ≅ V'} (hs : Slides η.hom η'.hom s s₁) {ξ : σ ≅ τ}
    (hη : η.hom ≫ p'.hom = p.hom ≫ ξ.hom) (hη' : η'.hom ≫ q'.hom = q.hom ≫ ξ.hom) :
    P.HasCrossing b p' q' i' i s₁ z := by
  obtain ⟨g, h⟩ := h
  have g' : F.Carries b τ a' a := by
    obtain hz | ⟨e, he, h₀⟩ := g
    · exact .inl (hz.of_iso ξ.symm)
    · exact .inr ⟨e, he.of_retract (.ofIso ξ.symm), h₀⟩
  have h₁ : ξ.hom ▷ F.line a' ≫ (P.cross b τ g').hom = (P.cross b σ g).hom ≫ F.line a ◁ ξ.hom :=
    P.cross_natural ξ.hom g g'
  refine ⟨g', ?_⟩
  unfold Scales Slides at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
    at h ⊢
  have h₂ : ξ.hom ≫ p'.inv = p.inv ≫ η.hom := by
    rw [← cancel_mono p'.hom, Category.assoc, Category.assoc, hη]
    simp
  rw [← cancel_epi (ξ.hom ▷ W'), ← whisker_exchange_assoc, h₁, reassoc_of% h, Linear.comp_smul,
    ← comp_whiskerRight_assoc, h₂, comp_whiskerRight_assoc, reassoc_of% hs,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hη']
  simp [whisker_exchange, whisker_exchange_assoc]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- Copies of two objects pass lines, one after the other. -/
theorem tensor (h : P.HasCrossing b p q i' i s z) (h' : P.HasCrossing b p' q' i'' i' s' z') :
    P.HasCrossing b (p ⊗ᵢ p') (q ⊗ᵢ q') i'' i (crossTensor s s') (z * z') := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', h'⟩ := h'
  have h₁ : F.Carries b (σ ⊗ τ) a'' a := by
    obtain hz | ⟨e, he, h₀⟩ := g
    · exact .inl (isZero_tensor_left hz _)
    obtain hz | ⟨e', he', h₀'⟩ := g'
    · exact .inl (isZero_tensor_right _ hz)
    exact .inr ⟨e + e', he.tensor he', by rw [h₀', h₀]; ring⟩
  refine ⟨h₁, ?_⟩
  rw [P.cross_tensor g g', ← crossTensor_whiskerIso]
  exact h.tensor h'

/-- An isomorphism of lines is a multiple of a crossing. -/
theorem of_value {d d' : ZMod 2} {t : σ ≅ F.line e} {l : U ≅ F.line d} {r : V ≅ F.line d'}
    (hp : F.HasValue l t p.hom 1) (hq : F.HasValue r t q.hom 1)
    (hs : F.HasValue (F.prodIso l i') (F.prodIso i r) s.hom y)
    (hz : z * y = sign (b * e) * sign (e * a)) : P.HasCrossing b p q i' i s z := by
  have ha : a' = a := by
    obtain ⟨h₁, -⟩ := hp
    obtain ⟨h₂, -⟩ := hq
    obtain ⟨h₃, -⟩ := hs
    linear_combination h₃ - h₁ + h₂
  have hσ : F.Carries b σ a' a :=
    ((F.hasCharge_line e).of_retract (.ofIso t)).carries (by rw [ha]; ring)
  have hi {W : M} {a : ZMod 2} (i : W ≅ F.line a) : F.HasValue i (Iso.refl (F.line a)) i.hom 1 :=
    ⟨rfl, by simp⟩
  have h₁ := ((((hp.inv (one_mul 1)).whiskerRight i').comp (hs.comp (hq.whiskerLeft i))).comp
    ((hi i).whiskerRight t)).smul z
  rw [one_mul, mul_one, mul_one, hz, ← one_mul (sign _ * sign _)] at h₁
  refine ⟨hσ, (((hi i').whiskerLeft t).comp (.cross P t hσ ha)).eq ?_⟩
  simpa using h₁

/-- An object passes a line by the braiding, beside a copy of another object. -/
theorem tensor_left {X : M} (hX : P.HasCrossing b (Iso.refl X) (Iso.refl X) i i (β_ X W) y)
    (h : P.HasCrossing b p q i' i s z) :
    P.HasCrossing b (Iso.refl X ⊗ᵢ p) (Iso.refl X ⊗ᵢ q) (F.prodIso F.unit i') (F.prodIso F.unit i)
      (squareTensor (ρ_ X ≪≫ (λ_ X).symm) s) (y * z) := by
  have h₁ := (hX.tensor h).of_scales (Scales.squareTensor_left s X) (.leftUnitor i') (.leftUnitor i)
  rwa [one_mul] at h₁

/-- An object passes a line by the inverse braiding, beside a copy of another object. -/
theorem tensor_right {X : M} (h : P.HasCrossing b p q i' i s z)
    (hX : P.HasCrossing b (Iso.refl X) (Iso.refl X) i' i' (β_ W' X).symm y) :
    P.HasCrossing b (p ⊗ᵢ Iso.refl X) (q ⊗ᵢ Iso.refl X) (F.prodIso i' F.unit) (F.prodIso i F.unit)
      (squareTensor s (ρ_ X ≪≫ (λ_ X).symm)) (z * y) := by
  have h₁ := (h.tensor hX).of_scales (Scales.squareTensor_right s X) (.rightUnitor i')
    (.rightUnitor i)
  rwa [one_mul] at h₁

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
/-- What is read as a comparison of two copies of an object is its braiding with a line. -/
theorem of_reads {l' : 𝟙_ M ≅ W'} {l : 𝟙_ M ≅ W} {w : U ≅ V} (h : Reads l' l s w)
    (hl' : F.HasValue F.unit i' l'.hom 1) (hl : F.HasValue F.unit i l.hom 1)
    (hσ : F.HasCharge e σ) (hp : p = w ≪≫ q) : P.HasCrossing 0 p q i' i s 1 := by
  subst hp
  obtain ⟨rfl, hl'⟩ := hl'
  obtain ⟨rfl, hl⟩ := hl
  refine ⟨hσ.carries (by ring), ?_⟩
  rw [P.cross_zero]
  unfold Reads Scales at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    eqToHom_refl, Category.comp_id, one_smul, Iso.trans_inv, thread] at h hl hl' ⊢
  rw [← cancel_epi (σ ◁ l'.hom), ← MonoidalCategory.whiskerLeft_comp_assoc, hl',
    BraidedCategory.braiding_naturality_right, ← hl, whisker_exchange_assoc, reassoc_of% h]
  simp [← whisker_exchange_assoc]

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
/-- An object passes lines by the braiding. -/
theorem braiding (hσ : F.HasCharge e σ) (i : W ≅ F.line a) :
    P.HasCrossing 0 (Iso.refl σ) (Iso.refl σ) i i (β_ σ W) 1 := by
  refine ⟨hσ.carries (by ring), ?_⟩
  rw [P.cross_zero]
  simp [Scales]

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
/-- An object passes lines by the inverse braiding up to the sign of its charge. -/
theorem braiding_symm (hσ : F.HasCharge e σ) (i : W ≅ F.line a) :
    P.HasCrossing 0 (Iso.refl σ) (Iso.refl σ) i i (β_ W σ).symm (sign (e * a)) := by
  refine ⟨hσ.carries (by ring), ?_⟩
  rw [P.cross_zero]
  simp [Scales, hσ.braiding_hom]

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
variable (P b) in
/-- The unit passes lines by any crossing. -/
theorem braiding_unit (i : W ≅ F.line a) :
    P.HasCrossing b (Iso.refl (𝟙_ M)) (Iso.refl (𝟙_ M)) i i (β_ (𝟙_ M) W) 1 := by
  refine ⟨F.hasCharge_unit.carries (by ring), ?_⟩
  rw [P.cross_unit]
  simp [Scales]

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
/-- The unit passes lines by any crossing, also inversely. -/
theorem braiding_unit_symm (P : LineCrossing F) (b : ZMod 2) (i : W ≅ F.line a) :
    P.HasCrossing b (Iso.refl (𝟙_ M)) (Iso.refl (𝟙_ M)) i i (β_ W (𝟙_ M)).symm 1 := by
  refine ⟨F.hasCharge_unit.carries (by ring), ?_⟩
  rw [P.cross_unit]
  simp [Scales]

end LineCrossing.HasCrossing

end FurtherProofs.EmergentFermions
