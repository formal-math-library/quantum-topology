import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Value

/-!
# Objects that pass a fermion

Let a square of lines be natural when an object passes it. If one of its lines is a fermion and the
object passes it on one side by the braiding and on the other side by the inverse braiding, then the
scalar of the square changes by a sign when the object has charge one.

## Main results

* `FurtherProofs.EmergentFermions.eq_sign_mul_of_natural`
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M}

/-- Crossings that agree along an isomorphism of the objects have the same scalar. -/
theorem Scales.eq_of_natural {X Y W W' T : M} {z z' : ℂ} {γ' : W' ⟶ T} {γ : W ⟶ T} [IsIso γ]
    {s : X ⊗ W' ≅ W ⊗ X} {t : Y ⊗ W' ≅ W ⊗ Y} (hs : Scales z γ' γ s (β_ X T))
    (ht : Scales z' γ' γ t (β_ Y T)) (e : X ≅ Y) (h : e.hom ▷ W' ≫ t.hom = s.hom ≫ W ◁ e.hom)
    (hX : ¬ IsZero (X ⊗ W')) : z = z' := by
  let i := s ≪≫ MonoidalCategory.whiskerRightIso (asIso γ) X ≪≫ whiskerLeftIso T e
  have hi : i.hom ≠ 0 := fun hi => hX ((IsZero.iff_id_eq_zero _).2 (by
    rw [← i.hom_inv_id, hi, zero_comp]))
  refine smul_left_injective ℂ hi ?_
  calc
    z • i.hom = (X ◁ γ' ≫ (β_ X T).hom) ≫ T ◁ e.hom := by
      rw [hs]
      simp [i]
    _ = e.hom ▷ W' ≫ Y ◁ γ' ≫ (β_ Y T).hom := by
      rw [Category.assoc, ← BraidedCategory.braiding_naturality_left, whisker_exchange_assoc]
    _ = z' • i.hom := by
      rw [ht, Linear.comp_smul, reassoc_of% h]
      simp [i, whisker_exchange]

/-- The inverse braiding with a line differs from the braiding by the sign of the charge. -/
theorem Scales.inverse_braiding_iso {X L : M} {e a : ZMod 2} (hX : F.HasCharge e X)
    (p : L ≅ F.line a) : Scales (sign (e * a)) p.hom p.hom (β_ L X).symm (β_ X (F.line a)) := by
  have h : Scales 1 p.hom p.hom (β_ L X).symm (β_ (F.line a) X).symm := by
    unfold Scales
    simp
  simpa using h.comp (Scales.inverse_braiding hX a)

namespace LineCrossing

variable (P : LineCrossing F) {b a' a a₀ : ZMod 2} (h' : a' = a₀) (h : a = a₀)

/-- Without a twist an object crosses a line by the braiding. -/
theorem scales_zero {X : M} (hb : b = 0) (hX : F.Carries b X a' a) :
    Scales 1 (eqToHom (congrArg F.line h')) (eqToHom (congrArg F.line h)) (P.cross b X hX)
      (β_ X (F.line a₀)) := by
  subst hb h h'
  rw [P.cross_zero]
  exact Scales.braiding X _

/-- The unit crosses a line by the braiding. -/
theorem scales_unit (hX : F.Carries b (𝟙_ M) a' a) :
    Scales 1 (eqToHom (congrArg F.line h')) (eqToHom (congrArg F.line h)) (P.cross b (𝟙_ M) hX)
      (β_ (𝟙_ M) (F.line a₀)) := by
  subst h h'
  rw [P.cross_unit]
  unfold Scales
  simp

end LineCrossing

namespace FermionLines.HasValue

theorem self {X : M} {a : ZMod 2} (p : X ≅ F.line a) : F.HasValue p (Iso.refl _) p.hom 1 :=
  ⟨rfl, by simp⟩

theorem eqToHom {a a' : ZMod 2} (h : a = a') : F.HasValue (Iso.refl (F.line a))
    (Iso.refl (F.line a')) (eqToHom (congrArg F.line h)) 1 := by
  subst h
  exact .id _

end FermionLines.HasValue

variable {G E : M} {δ ε a₁ a₂ a₃ a₄ a₀ : ZMod 2} (p : E ≅ F.line ε) (h₁ : a₁ = a₀) (h₂ : a₂ = a₀)
  {i : 𝟙_ M ⊗ E ≅ E ⊗ 𝟙_ M} (hi : i.hom = (λ_ E).hom ≫ (ρ_ E).inv)

include hi in
theorem scales_braiding_unit : Scales 1 p.hom p.hom i (β_ (𝟙_ M) (F.line ε)) := by
  unfold Scales
  simp [hi]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

include hi in
/-- In the second factor the object passes the line by the inverse braiding. -/
theorem scales_squareTensor_right (hG : F.HasCharge δ G)
    {s : (𝟙_ M ⊗ G) ⊗ F.line a₂ ≅ F.line a₁ ⊗ (𝟙_ M ⊗ G)}
    (hs : Scales 1 (eqToHom (congrArg F.line h₂)) (eqToHom (congrArg F.line h₁)) s
      (β_ (𝟙_ M ⊗ G) (F.line a₀))) :
    Scales (sign (δ * ε)) (((ρ_ E).hom ≫ p.hom) ⊗ₘ eqToHom (congrArg F.line h₂))
      (((ρ_ E).hom ≫ p.hom) ⊗ₘ eqToHom (congrArg F.line h₁))
      (crossPair (squareTensor i (ρ_ G ≪≫ (λ_ G).symm)) s)
      (β_ (𝟙_ M ⊗ G) (F.line ε ⊗ F.line a₀)) := by
  have h := ((Scales.squareTensor_right i G).comp
    ((scales_braiding_unit p hi).tensor (Scales.inverse_braiding_iso hG p))).pair hs
  rw [← braiding_tensor_left, crossPair_braiding] at h
  simpa using h

include hi in
/-- In the first factor the object passes the line by the braiding. -/
theorem scales_squareTensor_left {s : (G ⊗ 𝟙_ M) ⊗ F.line a₂ ≅ F.line a₁ ⊗ (G ⊗ 𝟙_ M)}
    (hs : Scales 1 (eqToHom (congrArg F.line h₂)) (eqToHom (congrArg F.line h₁)) s
      (β_ (G ⊗ 𝟙_ M) (F.line a₀))) :
    Scales 1 (((λ_ E).hom ≫ p.hom) ⊗ₘ eqToHom (congrArg F.line h₂))
      (((λ_ E).hom ≫ p.hom) ⊗ₘ eqToHom (congrArg F.line h₁))
      (crossPair (squareTensor (ρ_ G ≪≫ (λ_ G).symm) i) s)
      (β_ (G ⊗ 𝟙_ M) (F.line ε ⊗ F.line a₀)) := by
  have h := ((Scales.squareTensor_left i G).comp
    ((Scales.braiding G p.hom).tensor (scales_braiding_unit p hi))).pair hs
  rw [← braiding_tensor_left, crossPair_braiding] at h
  simpa using h

/-- A square of lines as a crossing of the unit. -/
theorem scales_of_hasValue {t : 𝟙_ M ⊗ ((𝟙_ M ⊗ E) ⊗ F.line a₂) ≅ ((E ⊗ 𝟙_ M) ⊗ F.line a₁) ⊗ 𝟙_ M}
    {z z' : ℂ} (ht : F.HasValue (F.prodIso F.unit (F.prodIso (F.prodIso F.unit p) (Iso.refl _)))
      (F.prodIso (F.prodIso (F.prodIso p F.unit) (Iso.refl _)) F.unit) t.hom z) (hz : z' * z = 1) :
    Scales z' (((λ_ E).hom ≫ p.hom) ⊗ₘ eqToHom (congrArg F.line h₂))
      (((ρ_ E).hom ≫ p.hom) ⊗ₘ eqToHom (congrArg F.line h₁)) t
      (β_ (𝟙_ M) (F.line ε ⊗ F.line a₀)) := by
  have e₁ := ((((FermionLines.HasValue.leftUnitor p).comp (.self p)).tensor
    (.eqToHom h₂)).whiskerLeft F.unit).comp (FermionLines.HasValue.braiding F.unit _)
  have e₂ := (ht.comp ((((FermionLines.HasValue.rightUnitor p).comp (.self p)).tensor
    (.eqToHom h₁)).whiskerRight F.unit)).smul z'
  simp only [mul_one, zero_mul, sign_zero, hz] at e₁ e₂
  exact e₁.eq e₂

include hi in
/-- **The scalar of a square along a fermion changes its sign when an object of charge one passes.**
-/
theorem eq_sign_mul_of_natural (hG : F.HasCharge δ G) (hG₀ : ¬ IsZero (G ⊗ E ⊗ F.line a₄))
    (h₃ : a₃ = a₀) (h₄ : a₄ = a₀) {s : (𝟙_ M ⊗ G) ⊗ F.line a₂ ≅ F.line a₁ ⊗ (𝟙_ M ⊗ G)}
    (hs : Scales 1 (eqToHom (congrArg F.line h₂)) (eqToHom (congrArg F.line h₁)) s
      (β_ (𝟙_ M ⊗ G) (F.line a₀)))
    {s' : (G ⊗ 𝟙_ M) ⊗ F.line a₄ ≅ F.line a₃ ⊗ (G ⊗ 𝟙_ M)}
    (hs' : Scales 1 (eqToHom (congrArg F.line h₄)) (eqToHom (congrArg F.line h₃)) s'
      (β_ (G ⊗ 𝟙_ M) (F.line a₀)))
    {t : 𝟙_ M ⊗ ((𝟙_ M ⊗ E) ⊗ F.line a₃) ≅ ((E ⊗ 𝟙_ M) ⊗ F.line a₁) ⊗ 𝟙_ M} {z : ℂˣ}
    (ht : F.HasValue (F.prodIso F.unit (F.prodIso (F.prodIso F.unit p) (Iso.refl _)))
      (F.prodIso (F.prodIso (F.prodIso p F.unit) (Iso.refl _)) F.unit) t.hom z)
    {t' : 𝟙_ M ⊗ ((𝟙_ M ⊗ E) ⊗ F.line a₄) ≅ ((E ⊗ 𝟙_ M) ⊗ F.line a₂) ⊗ 𝟙_ M} {z' : ℂˣ}
    (ht' : F.HasValue (F.prodIso F.unit (F.prodIso (F.prodIso F.unit p) (Iso.refl _)))
      (F.prodIso (F.prodIso (F.prodIso p F.unit) (Iso.refl _)) F.unit) t'.hom z')
    (h : (α_ (𝟙_ M) G (𝟙_ M)).hom ▷ _ ≫
        (crossTensor t (crossPair (squareTensor (ρ_ G ≪≫ (λ_ G).symm) i) s')).hom =
      (crossTensor (crossPair (squareTensor i (ρ_ G ≪≫ (λ_ G).symm)) s) t').hom ≫
        _ ◁ (α_ (𝟙_ M) G (𝟙_ M)).hom) : (z' : ℂ) = sign (δ * ε) * z := by
  have e₁ := (scales_squareTensor_right p h₁ h₂ hi hG hs).tensor
    (scales_of_hasValue p h₂ h₄ ht' z'.inv_mul)
  have e₂ := (scales_of_hasValue p h₁ h₃ ht z.inv_mul).tensor
    (scales_squareTensor_left p h₃ h₄ hi hs')
  rw [← braiding_tensor_left] at e₁ e₂
  have e₃ := Scales.eq_of_natural e₁ e₂ (α_ (𝟙_ M) G (𝟙_ M)) h fun hz => hG₀ (hz.of_iso
    (((λ_ G).symm ≪≫ (ρ_ _).symm) ⊗ᵢ whiskerRightIso (λ_ E).symm _))
  rw [mul_one, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val] at e₃
  field_simp at e₃
  exact e₃.symm

end FurtherProofs.EmergentFermions
