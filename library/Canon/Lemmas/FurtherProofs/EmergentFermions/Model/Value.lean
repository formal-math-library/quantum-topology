import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Pentagonator

/-!
# Values of morphisms between words of lines

A product of lines of a fermion is a line. Morphisms between such products are multiples of one
isomorphism, and we compute with the factors.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionLines.HasValue`: a morphism between two lines is a
  multiple of the identity.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

theorem FermionLines.not_isZero_line {F : FermionLines M} [MonoidalPreadditive M]
    (h₀ : ¬ IsZero (𝟙_ M)) (a : ZMod 2) : ¬ IsZero (F.line a) := fun h =>
  h₀ ((isZero_tensor_left h (F.line a)).of_iso
    (F.unit ≪≫ (F.mul (CharTwo.add_self_eq_zero a)).symm))

/-- A product of lines is a line. -/
def FermionLines.prodIso (F : FermionLines M) {X Y : M} {a b : ZMod 2} (p : X ≅ F.line a)
    (q : Y ≅ F.line b) : X ⊗ Y ≅ F.line (a + b) :=
  (p ⊗ᵢ q) ≪≫ F.mul rfl

/-- A morphism between two objects that are lines is a multiple of the identity. -/
def FermionLines.HasValue (F : FermionLines M) {X Y : M} {a b : ZMod 2} (p : X ≅ F.line a)
    (q : Y ≅ F.line b) (f : X ⟶ Y) (z : ℂ) : Prop :=
  ∃ h : a = b, f ≫ q.hom = z • p.hom ≫ eqToHom (congrArg F.line h)

namespace FermionLines.HasValue

variable {F : FermionLines M} {X Y Z X' Y' : M} {a b c a' b' : ZMod 2} {p : X ≅ F.line a}
  {q : Y ≅ F.line b} {r : Z ≅ F.line c} {p' : X' ≅ F.line a'} {q' : Y' ≅ F.line b'} {f : X ⟶ Y}
  {g : Y ⟶ Z} {f' : X' ⟶ Y'} {z z' : ℂ}

theorem id (p : X ≅ F.line a) : F.HasValue p p (𝟙 X) 1 :=
  ⟨rfl, by simp⟩

theorem comp (h : F.HasValue p q f z) (h' : F.HasValue q r g z') :
    F.HasValue p r (f ≫ g) (z * z') := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_⟩
  rw [Category.assoc, h', Linear.comp_smul, ← Category.assoc, h]
  simp [smul_smul, mul_comm]

theorem inv {f : X ≅ Y} (h : F.HasValue p q f.hom z) (h' : z * z' = 1) :
    F.HasValue q p f.inv z' := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.comp_id] at h
  rw [Iso.inv_comp_eq, eqToHom_refl, Category.comp_id, Linear.comp_smul, h, smul_smul, mul_comm, h',
    one_smul]

theorem eq {f g : X ⟶ Y} (h : F.HasValue p q f z) (h' : F.HasValue p q g z) : f = g := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  rw [← cancel_mono q.hom, h, h']

theorem smul (h : F.HasValue p q f z) (t : ℂ) : F.HasValue p q (t • f) (t * z) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, by rw [Linear.smul_comp, h, smul_smul]⟩

theorem unique [MonoidalPreadditive M] (h₀ : ¬ IsZero (𝟙_ M)) (h : F.HasValue p q f z)
    (h' : F.HasValue p q f z') : z = z' := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  rw [h', eqToHom_refl, Category.comp_id] at h
  by_contra hz
  have hp : (z' - z) • p.hom = 0 := by rw [sub_smul, h, sub_self]
  rw [smul_eq_zero_iff_right (sub_ne_zero.mpr (Ne.symm hz))] at hp
  exact FermionLines.not_isZero_line h₀ a ((IsZero.iff_id_eq_zero _).mpr
    (by rw [← p.inv_hom_id, hp, comp_zero]))

theorem mul_comp {a b c c' : ZMod 2} (h : a + b = c) (h' : c = c') :
    (F.mul h).hom ≫ eqToHom (congrArg F.line h') = (F.mul (h.trans h')).hom := by
  subst h'
  simp

theorem mul (h : a + b = c) :
    F.HasValue (F.prodIso (Iso.refl (F.line a)) (Iso.refl (F.line b))) (Iso.refl (F.line c))
      (F.mul h).hom 1 := by
  subst h
  exact ⟨rfl, by simp [prodIso]⟩

theorem braiding (p : X ≅ F.line a) (q : Y ≅ F.line b) :
    F.HasValue (F.prodIso p q) (F.prodIso q p) (β_ X Y).hom (sign (a * b)) := by
  refine ⟨add_comm a b, ?_⟩
  simp only [prodIso, Iso.trans_hom, tensorIso_hom, Category.assoc, mul_comp rfl (add_comm a b)]
  rw [← BraidedCategory.braiding_naturality_assoc, F.braiding (add_comm a b) rfl, Linear.comp_smul]

theorem associator (p : X ≅ F.line a) (q : Y ≅ F.line b) (r : Z ≅ F.line c) :
    F.HasValue (F.prodIso (F.prodIso p q) r) (F.prodIso p (F.prodIso q r)) (α_ X Y Z).hom 1 := by
  refine ⟨add_assoc a b c, ?_⟩
  simp only [prodIso, Iso.trans_hom, tensorIso_hom, one_smul, Category.assoc]
  have h := F.mul_assoc (a := a) (b := b) (c := c) rfl (add_assoc a b c) rfl rfl
  have e₁ : (p.hom ⊗ₘ ((q.hom ⊗ₘ r.hom) ≫ (F.mul rfl).hom)) =
      (p.hom ⊗ₘ (q.hom ⊗ₘ r.hom)) ≫ F.line a ◁ (F.mul (a := b) (b := c) rfl).hom := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id]
  have e₂ : (((p.hom ⊗ₘ q.hom) ≫ (F.mul rfl).hom) ⊗ₘ r.hom) =
      ((p.hom ⊗ₘ q.hom) ⊗ₘ r.hom) ≫ (F.mul (a := a) (b := b) rfl).hom ▷ F.line c := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id]
  rw [e₁, e₂, Category.assoc, Category.assoc, mul_comp rfl (add_assoc a b c), h,
    ← associator_naturality_assoc]

theorem leftUnitor (p : X ≅ F.line a) : F.HasValue (F.prodIso F.unit p) p (λ_ X).hom 1 := by
  refine ⟨zero_add a, ?_⟩
  simp only [prodIso, Iso.trans_hom, tensorIso_hom, one_smul, Category.assoc,
    mul_comp rfl (zero_add a)]
  rw [MonoidalCategory.tensorHom_def', Category.assoc, F.unit_mul, leftUnitor_naturality]

theorem rightUnitor (p : X ≅ F.line a) : F.HasValue (F.prodIso p F.unit) p (ρ_ X).hom 1 := by
  refine ⟨add_zero a, ?_⟩
  simp only [prodIso, Iso.trans_hom, tensorIso_hom, one_smul, Category.assoc,
    mul_comp rfl (add_zero a)]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, F.mul_unit, rightUnitor_naturality]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

theorem tensor (h : F.HasValue p q f z) (h' : F.HasValue p' q' f' z') :
    F.HasValue (F.prodIso p p') (F.prodIso q q') (f ⊗ₘ f') (z * z') := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_⟩
  have e : (f ⊗ₘ f') ≫ (q.hom ⊗ₘ q'.hom) = (z * z') • (p.hom ⊗ₘ p'.hom) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, h, h']
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [prodIso, prodIso, Iso.trans_hom, tensorIso_hom, reassoc_of% e]
  simp

theorem whiskerLeft (p : X ≅ F.line a) (h : F.HasValue p' q' f' z') :
    F.HasValue (F.prodIso p p') (F.prodIso p q') (X ◁ f') z' := by
  simpa using (HasValue.id p).tensor h

theorem whiskerRight (h : F.HasValue p q f z) (p' : X' ≅ F.line a') :
    F.HasValue (F.prodIso p p') (F.prodIso q p') (f ▷ X') z := by
  simpa using h.tensor (HasValue.id p')

theorem tensorμ (p : X ≅ F.line a) (q : Y ≅ F.line b) (p' : X' ≅ F.line a') (q' : Y' ≅ F.line b') :
    F.HasValue (F.prodIso (F.prodIso p q) (F.prodIso p' q'))
      (F.prodIso (F.prodIso p p') (F.prodIso q q')) (tensorμ X Y X' Y') (sign (b * a')) := by
  have h := (associator p q (F.prodIso p' q')).comp
    (((((associator q p' q').inv (one_mul 1)).comp
      (((braiding q p').whiskerRight q').comp (associator p' q q'))).whiskerLeft p).comp
      ((associator p p' (F.prodIso q q')).inv (one_mul 1)))
  simpa [MonoidalCategory.tensorμ] using h

variable {A A' A'' : M} {d d' d'' e : ZMod 2}

theorem crossTensor {p : X ≅ F.line a}
    {p' : X' ≅ F.line a'} {q : Y ≅ F.line b} {q' : Y' ≅ F.line b'} {r : A ≅ F.line d}
    {r' : A' ≅ F.line d'} {r'' : A'' ≅ F.line d''} {s : X ⊗ A' ≅ A ⊗ X'} {t : Y ⊗ A'' ≅ A' ⊗ Y'}
    (hs : F.HasValue (F.prodIso p r') (F.prodIso r p') s.hom z)
    (ht : F.HasValue (F.prodIso q r'') (F.prodIso r' q') t.hom z') :
    F.HasValue (F.prodIso (F.prodIso p q) r'') (F.prodIso r (F.prodIso p' q'))
      (crossTensor s t).hom (z * z') := by
  have h := (associator p q r'').comp ((ht.whiskerLeft p).comp
    (((associator p r' q').inv (one_mul 1)).comp ((hs.whiskerRight q').comp (associator r p' q'))))
  simpa [mul_comm] using h

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
theorem cross (P : LineCrossing F) (p : X ≅ F.line e) (h : F.Carries b X a' a) (ha : a' = a) :
    F.HasValue (F.prodIso p (Iso.refl _)) (F.prodIso (Iso.refl _) p) (P.cross b X h).hom
      (sign (b * e) * sign (e * a)) := by
  subst ha
  have h' : F.Carries b (F.line e) a' a' := .inr ⟨0, F.hasCharge_line e, by simp⟩
  have h₁ : p.hom ▷ F.line a' ≫ (P.cross b (F.line e) h').hom =
      (P.cross b X h).hom ≫ F.line a' ◁ p.hom := P.cross_natural p.hom h h'
  refine ⟨add_comm e a', ?_⟩
  rw [P.cross_line] at h₁
  simp only [prodIso, Iso.trans_hom, tensorIso_hom, Category.assoc, mul_comp rfl (add_comm e a'),
    Iso.refl_hom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  rw [← reassoc_of% h₁, Linear.smul_comp, F.braiding (add_comm e a') rfl, Linear.comp_smul,
    Linear.comp_smul, smul_smul]

omit [MonoidalLinear ℂ M] in
theorem _root_.FurtherProofs.EmergentFermions.FermionLines.HasCharge.eq_zero
    (h₀ : ¬ IsZero (𝟙_ M)) (h : F.HasCharge e X) (p : X ≅ F.line a) : e = 0 := by
  obtain rfl | rfl := bit_cases e
  · rfl
  have h₁ := (braiding p (Iso.refl (F.line 1))).comp (braiding (Iso.refl (F.line 1)) p)
  rw [h, mul_comm a, sign_mul_self] at h₁
  have h₂ := h₁.unique h₀ ((HasValue.id _).smul _)
  norm_num at h₂

end FermionLines.HasValue

end FurtherProofs.EmergentFermions
