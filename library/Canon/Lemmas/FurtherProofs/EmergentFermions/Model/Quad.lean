import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Word

/-!
# Four objects crossing the words of a pentagon

Both sides of a pentagon are words of lines that four objects cross. Each word is compared with a
single line, up to a scalar.

## Main definitions

* `FurtherProofs.EmergentFermions.crossQuad`: four objects cross a line.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- Four objects cross a line, the first two by the braiding. -/
def crossQuad (X Y : M) {Z V A A' A'' : M} (s : Z ⊗ A' ≅ A ⊗ Z) (t : V ⊗ A'' ≅ A' ⊗ V) :
    (X ⊗ (Y ⊗ (Z ⊗ V))) ⊗ A'' ≅ A ⊗ (X ⊗ (Y ⊗ (Z ⊗ V))) :=
  crossTensor (β_ X A) (crossTensor (β_ Y A) (crossTensor s t))

omit [Preadditive M] [Linear ℂ M] in
theorem crossPair_crossQuad (X Y : M) {Z V A A' A'' B B' B'' : M} (s : Z ⊗ A' ≅ A ⊗ Z)
    (t : V ⊗ A'' ≅ A' ⊗ V) (s' : Z ⊗ B' ≅ B ⊗ Z) (t' : V ⊗ B'' ≅ B' ⊗ V) :
    crossPair (crossQuad X Y s t) (crossQuad X Y s' t') =
      crossQuad X Y (crossPair s s') (crossPair t t') := by
  simp only [crossQuad, crossPair_crossTensor, crossPair_braiding]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

theorem Scales.quad (X Y : M) {Z V A A' A'' B B' B'' : M} {z z' : ℂ} {γ : A ⟶ B} {γ' : A' ⟶ B'}
    {γ'' : A'' ⟶ B''} {s : Z ⊗ A' ≅ A ⊗ Z} {t : V ⊗ A'' ≅ A' ⊗ V} {s' : Z ⊗ B' ≅ B ⊗ Z}
    {t' : V ⊗ B'' ≅ B' ⊗ V} (h : Scales z γ' γ s s') (h' : Scales z' γ'' γ' t t') :
    Scales (z * z') γ'' γ (crossQuad X Y s t) (crossQuad X Y s' t') := by
  have h₀ := (Scales.braiding X γ).tensor ((Scales.braiding Y γ).tensor (h.tensor h'))
  rwa [one_mul, one_mul] at h₀

variable {F : FermionLines M} (P : LineCrossing F) {X : M} {e : ZMod 2}

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
theorem LineCrossing.scales_braiding_cross (hX : F.HasCharge e X) {a b c' c s' s : ZMod 2}
    (hc : F.Carries b X c' c) (h : F.Carries b X s' s) (h' : a + c' = s') (h'' : a + c = s) :
    Scales (sign (e * a * b)) (F.mul h').hom (F.mul h'').hom
      (crossPair (β_ X (F.line a)) (P.cross b X hc)) (P.cross b X h) := by
  have h₀ := P.scales_pair hX (zero_add b) (hX.carries (a' := a) (a := a) (by simp)) hc h h' h''
  rwa [P.cross_zero, pairScalar, mul_zero, zero_mul, if_pos rfl, mul_one] at h₀

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
theorem LineCrossing.scales_cross_braiding (hX : F.HasCharge e X) {a' a b c s' s : ZMod 2}
    (ha : F.Carries b X a' a) (h : F.Carries b X s' s) (h' : a' + c = s') (h'' : a + c = s) :
    Scales 1 (F.mul h').hom (F.mul h'').hom
      (crossPair (P.cross b X ha) (β_ X (F.line c))) (P.cross b X h) := by
  have h₀ := P.scales_pair hX (add_zero b) ha (hX.carries (a' := c) (a := c) (by simp)) h h' h''
  rwa [P.cross_zero, pairScalar, mul_zero, mul_zero, sign_zero, if_pos rfl, mul_one] at h₀

variable {f g h k : M} {e' : ZMod 2}

/-- Four objects cross the product of two lines. -/
theorem LineCrossing.scales_two (hh : F.HasCharge e h) (hk : F.HasCharge e' k)
    {b₁ b₂ b a₄' a₄ a₅' m₅ a₅ s' m s : ZMod 2} (hb : b₁ + b₂ = b)
    (h₄ : F.Carries b₁ k a₄' a₄) (h₅ : F.Carries b₂ k a₅' m₅) (h₅' : F.Carries b₂ h m₅ a₅)
    (hd : F.Carries b k s' m) (hd' : F.Carries b₂ h m s) (hs' : a₄' + a₅' = s')
    (hm : a₄ + m₅ = m) (hs : a₄ + a₅ = s) :
    Scales (sign (e * a₄ * b₂) * pairScalar e' a₄ b₁ b₂) (F.mul hs').hom (F.mul hs).hom
      (crossPair (crossQuad f g (β_ h (F.line a₄)) (P.cross b₁ k h₄))
        (crossQuad f g (P.cross b₂ h h₅') (P.cross b₂ k h₅)))
      (crossQuad f g (P.cross b₂ h hd') (P.cross b k hd)) := by
  rw [crossPair_crossQuad]
  exact (P.scales_braiding_cross hh h₅' hd' hm hs).quad f g (P.scales_pair hk hb h₄ h₅ hd hs' hm)

/-- Two objects cross the product of three lines, the second one crossing the first line by the
inverse braiding. -/
theorem LineCrossing.scales_three_pair (hh : F.HasCharge e h) (hk : F.HasCharge e' k)
    {b₂ b₃ b₄ b a₁' a₁ a₂' a₂ a₃' a₃ t' t s' m s : ZMod 2} (hb : b₃ + b₄ = b)
    (h₁ : F.Carries b₂ h a₁' a₁) (h₂ : F.Carries b₃ k a₂' a₂) (h₃ : F.Carries b₄ k a₃' a₃)
    (hd : F.Carries b k s' m) (hd' : F.Carries b₂ h m s) (ht' : a₂' + a₃' = t') (ht : a₂ + a₃ = t)
    (hs' : a₁' + t' = s') (hm : a₁' + t = m) (hs : a₁ + t = s) :
    Scales (sign (e' * a₁') * pairScalar e' a₂ b₃ b₄ * sign (e' * a₁' * b))
      (F.line a₁' ◁ (F.mul ht').hom ≫ (F.mul hs').hom)
      (F.line a₁ ◁ (F.mul ht).hom ≫ (F.mul hs).hom)
      (crossTensor (crossPair (P.cross b₂ h h₁) (β_ h (F.line a₂ ⊗ F.line a₃)))
        (crossPair (β_ (F.line a₁') k).symm (crossPair (P.cross b₃ k h₂) (P.cross b₄ k h₃))))
      (crossTensor (P.cross b₂ h hd') (P.cross b k hd)) := by
  have hc : F.Carries b k t' t := by
    obtain hk' | ⟨e'', hk', h'⟩ := hd
    · exact .inl hk'
    · refine .inr ⟨e'', hk', ?_⟩
      rw [← hs', ← hm] at h'
      linear_combination h'
  have e₁ := ((Scales.id (P.cross b₂ h h₁)).pair (Scales.braiding h (F.mul ht).hom)).comp
    (P.scales_cross_braiding hh h₁ hd' hm hs)
  have e₂ := ((Scales.inverse_braiding hk a₁').pair (P.scales_pair hk hb h₂ h₃ hc ht' ht)).comp
    (P.scales_braiding_cross hk hc hd hs' hm)
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at e₁ e₂
  have e₃ := e₁.tensor e₂
  rwa [one_mul, one_mul, one_mul] at e₃

/-- Four objects cross the product of three lines, the last one crossing the first line by the
inverse braiding. -/
theorem LineCrossing.scales_three (hh : F.HasCharge e h) (hk : F.HasCharge e' k)
    {b₂ b₃ b₄ b a₁' a₁ a₂' a₂ a₃' a₃ t' t s' m s : ZMod 2} (hb : b₃ + b₄ = b)
    (h₁ : F.Carries b₂ h a₁' a₁) (h₂ : F.Carries b₃ k a₂' a₂) (h₃ : F.Carries b₄ k a₃' a₃)
    (hd : F.Carries b k s' m) (hd' : F.Carries b₂ h m s) (ht' : a₂' + a₃' = t') (ht : a₂ + a₃ = t)
    (hs' : a₁' + t' = s') (hm : a₁' + t = m) (hs : a₁ + t = s) :
    Scales (sign (e' * a₁') * pairScalar e' a₂ b₃ b₄ * sign (e' * a₁' * b))
      (F.line a₁' ◁ (F.mul ht').hom ≫ (F.mul hs').hom)
      (F.line a₁ ◁ (F.mul ht).hom ≫ (F.mul hs).hom)
      (crossPair (crossQuad f g (P.cross b₂ h h₁) (β_ (F.line a₁') k).symm)
        (crossPair (crossQuad f g (β_ h (F.line a₂)) (P.cross b₃ k h₂))
          (crossQuad f g (β_ h (F.line a₃)) (P.cross b₄ k h₃))))
      (crossQuad f g (P.cross b₂ h hd') (P.cross b k hd)) := by
  rw [crossPair_crossQuad, crossPair_crossQuad, crossPair_braiding]
  have e₀ := (Scales.braiding f _).tensor ((Scales.braiding g _).tensor
    (P.scales_three_pair hh hk hb h₁ h₂ h₃ hd hd' ht' ht hs' hm hs))
  rwa [one_mul, one_mul] at e₀

end FurtherProofs.EmergentFermions
