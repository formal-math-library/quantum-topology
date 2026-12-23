import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PentagonSquare

/-!
# The pentagonator

The associators of a charge that is a cocycle have pentagonators. Their components compare the
products of the lines of the charge on the two sides of a pentagon, up to scalars. The scalars may
be any that change in the right way when the involution moves one of the four elements.

## Main definitions

* `FurtherProofs.EmergentFermions.AssociatorCochain.IsCocycle`: the charge is a cocycle.
* `FurtherProofs.EmergentFermions.FermionDelooping.IsPentagonScalar`: the condition on the
  scalars.
* `FurtherProofs.EmergentFermions.FermionDelooping.pentagonator`: the pentagonator.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]

/-- The multiple of an isomorphism. -/
@[simps]
def scaleIso (z : ℂˣ) {X Y : M} (e : X ≅ Y) : X ≅ Y where
  hom := (z : ℂ) • e.hom
  inv := ((z⁻¹ : ℂˣ) : ℂ) • e.inv
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

variable [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- When two crossings are multiples of a third one, a multiple of the comparison of their lines
commutes with them exactly if its scalars fit. -/
theorem Scales.natural_iff {X Y W W' V V' T T' : M} {z z' : ℂ} {γ' : W' ≅ T'} {γ : W ≅ T}
    {δ' : V' ≅ T'} {δ : V ≅ T} {s : X ⊗ W' ≅ W ⊗ Y} {t : X ⊗ V' ≅ V ⊗ Y} {d : X ⊗ T' ≅ T ⊗ Y}
    (h : Scales z γ'.hom γ.hom s d) (h' : Scales z' δ'.hom δ.hom t d) (hz : z' ≠ 0)
    (hX : ¬ IsZero (X ⊗ W')) {a a' : ℂˣ} :
    X ◁ (scaleIso a' (γ' ≪≫ δ'.symm)).hom ≫ t.hom =
      s.hom ≫ (scaleIso a (γ ≪≫ δ.symm)).hom ▷ Y ↔ a' * z = a * z' := by
  unfold Scales at *
  have e : z' • (X ◁ δ'.inv ≫ t.hom) = d.hom ≫ δ.inv ▷ Y := by
    rw [← cancel_mono (δ.hom ▷ Y), Linear.smul_comp, Category.assoc, Category.assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id, ← Linear.comp_smul,
      ← h', ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  let i := s ≪≫ MonoidalCategory.whiskerRightIso (γ ≪≫ δ.symm) Y
  have hi : i.hom ≠ 0 := fun hi => hX ((IsZero.iff_id_eq_zero _).2 (by
    rw [← i.hom_inv_id, hi, zero_comp]))
  have e₁ : z' • (X ◁ (scaleIso a' (γ' ≪≫ δ'.symm)).hom ≫ t.hom) = (a' * z) • i.hom := by
    simp only [i, scaleIso_hom, Iso.trans_hom, Iso.symm_hom, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, comp_whiskerRight, whiskerRightIso_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [smul_comm z', ← Linear.comp_smul, e, reassoc_of% h, Linear.smul_comp, smul_smul,
      Category.assoc]
  have e₂ : z' • (s.hom ≫ (scaleIso a (γ ≪≫ δ.symm)).hom ▷ Y) = (a * z') • i.hom := by
    simp only [i, scaleIso_hom, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, smul_smul,
      Iso.trans_hom, whiskerRightIso_hom, mul_comm z']
  rw [← (smul_right_injective _ hz).eq_iff, e₁, e₂, (smul_left_injective ℂ hi).eq_iff]

variable [BraidedCategory M]

omit [MonoidalLinear ℂ M] in
theorem FermionLines.isZero_of_tensor_line (F : FermionLines M) {X : M} {a : ZMod 2}
    (h : IsZero (X ⊗ F.line a)) : IsZero X :=
  (isZero_tensor_left h (F.line a)).of_iso ((ρ_ X).symm ≪≫
    whiskerLeftIso X (F.unit ≪≫ (F.mul (CharTwo.add_self_eq_zero a)).symm) ≪≫ (α_ _ _ _).symm)

/-- The product of three lines and two units as a product of two lines. -/
def FermionLines.pentagonIso (F : FermionLines M) {a₁ a₂ a₃ a₄ a₅ : ZMod 2}
    (h : a₁ + (a₂ + a₃) = a₄ + a₅) :
    (F.line a₁ ⊗ 𝟙_ M) ⊗ (F.line a₂ ⊗ (𝟙_ M ⊗ F.line a₃)) ≅ F.line a₄ ⊗ F.line a₅ :=
  ((ρ_ (F.line a₁) ⊗ᵢ whiskerLeftIso (F.line a₂) (λ_ (F.line a₃))) ≪≫
    whiskerLeftIso (F.line a₁) (F.mul rfl) ≪≫ F.mul h) ≪≫ (F.mul rfl).symm

end

/-- The charge is a cocycle. -/
def AssociatorCochain.IsCocycle {K : Type w} [Group K] {c : CentralInvolution K}
    (x : AssociatorCochain c) : Prop :=
  ∀ k l m p : K, x.charge k l m + (x.charge k (l * m) p + x.charge l m p) =
    x.charge (k * l) m p + x.charge k l (m * p)

theorem AssociatorCochain.IsCocycle.twist {K : Type w} [Group K] {c : CentralInvolution K}
    {x : AssociatorCochain c} (hx : x.IsCocycle) (k l m : K) :
    x.twist k (l * m) + x.twist l m = x.twist (k * l) m + x.twist k l := by
  have h₁ := hx k l m 1
  have h₂ := hx k l m (c.shift 1 1)
  have h (k l m : K) : x.charge k l (c.shift 1 m) = x.charge k l m + x.twist k l := by
    simpa using x.charge_shift 0 0 1 k l m
  have h' : m * c.shift 1 1 = c.shift 1 (m * 1) := by
    simpa using c.shift_mul_shift 0 1 m 1
  rw [h', h, h, h, h] at h₂
  linear_combination h₂ - h₁

namespace FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F) (x : AssociatorCochain c)

/-- The tensor product of 1-morphisms. -/
abbrev tensorStep {k k' l l' : FermionDelooping F c} (f : Hom k k') (g : Hom l l') :
    Hom (⟨k.elt * l.elt⟩ : FermionDelooping F c) ⟨k'.elt * l'.elt⟩ :=
  ⟨f.obj ⊗ g.obj, (F.steps c).tensor f.isStep g.isStep⟩

variable {A B C D A' B' C' D' : FermionDelooping F c} (f : Hom A A') (g : Hom B B') (h : Hom C C')
  (k : Hom D D')

theorem assocSquare_of_not_isZero (hz : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ h.obj)) :
    assocSquare P x f g h = whiskerRightIso (α_ f.obj g.obj h.obj) _ ≪≫
      crossTensor (β_ f.obj _) (crossTensor (β_ g.obj _)
        (P.cross (x.twist A.elt B.elt) h.obj (carries x f g h hz))) :=
  dif_neg hz

/-- The scalars of a pentagonator change by the signs and powers of `-i` that make it natural. -/
def IsPentagonScalar (L : K → K → K → K → ℂˣ) : Prop :=
  ∀ (e₁ e₂ e₃ e₄ : ZMod 2) (k l m p : K),
    (L (c.shift e₁ k) (c.shift e₂ l) (c.shift e₃ m) (c.shift e₄ p) : ℂ) *
        (sign (e₄ * (x.charge k l m + x.twist k l * e₃)) *
          pairScalar e₄ (x.charge k (l * m) p) (x.twist k (l * m)) (x.twist l m) *
          sign (e₄ * (x.charge k l m + x.twist k l * e₃) * (x.twist k (l * m) + x.twist l m))) =
      L k l m p * (sign (e₃ * x.charge (k * l) m p * x.twist k l) *
        pairScalar e₄ (x.charge (k * l) m p) (x.twist (k * l) m) (x.twist k l))

/-- Multiples of the comparisons of lines are natural at four 1-morphisms exactly if the scalars
change in the right way. -/
theorem pentagon_natural_iff (hx : x.IsCocycle)
    (hz : ¬ IsZero (((f.obj ⊗ g.obj) ⊗ h.obj) ⊗ k.obj)) {e₁ e₂ e₃ e₄ : ZMod 2}
    (hA : A'.elt = c.shift e₁ A.elt) (hB : B'.elt = c.shift e₂ B.elt) (hh : F.HasCharge e₃ h.obj)
    (hC : C'.elt = c.shift e₃ C.elt) (hk : F.HasCharge e₄ k.obj) (hD : D'.elt = c.shift e₄ D.elt)
    {a a' : ℂˣ} :
    (((f.obj ⊗ g.obj) ⊗ h.obj) ⊗ k.obj) ◁ (scaleIso a'
        (F.pentagonIso (hx A'.elt B'.elt C'.elt D'.elt))).hom ≫
        (crossPair (assocSquare P x (tensorStep f g) h k)
          (assocSquare P x f g (tensorStep h k))).hom =
      (crossPair (squareTensor (assocSquare P x f g h) (ρ_ k.obj ≪≫ (λ_ k.obj).symm))
        (crossPair (assocSquare P x f (tensorStep g h) k)
          (squareTensor (ρ_ f.obj ≪≫ (λ_ f.obj).symm) (assocSquare P x g h k)))).hom ≫
        (scaleIso a (F.pentagonIso (hx A.elt B.elt C.elt D.elt))).hom ▷
          (f.obj ⊗ (g.obj ⊗ (h.obj ⊗ k.obj))) ↔
    (a' : ℂ) * (sign (e₄ * (x.charge A.elt B.elt C.elt + x.twist A.elt B.elt * e₃)) *
          pairScalar e₄ (x.charge A.elt (B.elt * C.elt) D.elt) (x.twist A.elt (B.elt * C.elt))
            (x.twist B.elt C.elt) *
          sign (e₄ * (x.charge A.elt B.elt C.elt + x.twist A.elt B.elt * e₃) *
            (x.twist A.elt (B.elt * C.elt) + x.twist B.elt C.elt))) =
      a * (sign (e₃ * x.charge (A.elt * B.elt) C.elt D.elt * x.twist A.elt B.elt) *
        pairScalar e₄ (x.charge (A.elt * B.elt) C.elt D.elt) (x.twist (A.elt * B.elt) C.elt)
          (x.twist A.elt B.elt)) := by
  have hfgh : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ h.obj) := fun hf => hz (isZero_tensor_left hf _)
  have hghk : ¬ IsZero ((g.obj ⊗ h.obj) ⊗ k.obj) := fun hg =>
    hz ((isZero_tensor_right f.obj hg).of_iso
      (whiskerRightIso (α_ _ _ _) _ ≪≫ α_ _ _ _))
  have hfg : ¬ IsZero ((f.obj ⊗ (g.obj ⊗ h.obj)) ⊗ k.obj) := fun hf =>
    hz (hf.of_iso (whiskerRightIso (α_ _ _ _) _))
  have hhk : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ (h.obj ⊗ k.obj)) := fun hf =>
    hz (hf.of_iso (α_ _ _ _))
  rw [assocSquare_of_not_isZero P x f g h hfgh, assocSquare_of_not_isZero P x g h k hghk,
    assocSquare_of_not_isZero P x f (tensorStep g h) k hfg,
    assocSquare_of_not_isZero P x (tensorStep f g) h k hz,
    assocSquare_of_not_isZero P x f g (tensorStep h k) hhk]
  have hb := hx.twist A.elt B.elt C.elt
  have ha₁ : x.charge A'.elt B'.elt C'.elt =
      x.charge A.elt B.elt C.elt + x.twist A.elt B.elt * e₃ := by
    rw [hA, hB, hC, x.charge_shift]
  have ha₂ : x.charge A'.elt (B'.elt * C'.elt) D'.elt = x.charge A.elt (B.elt * C.elt) D.elt +
      x.twist A.elt (B.elt * C.elt) * e₄ := by
    rw [hA, hB, hC, hD, c.shift_mul_shift, x.charge_shift]
  have ha₃ : x.charge B'.elt C'.elt D'.elt =
      x.charge B.elt C.elt D.elt + x.twist B.elt C.elt * e₄ := by
    rw [hB, hC, hD, x.charge_shift]
  have ha₄ : x.charge (A'.elt * B'.elt) C'.elt D'.elt = x.charge (A.elt * B.elt) C.elt D.elt +
      x.twist (A.elt * B.elt) C.elt * e₄ := by
    rw [hA, hB, hC, hD, c.shift_mul_shift, x.charge_shift]
  have ha₅ : x.charge A'.elt B'.elt (C'.elt * D'.elt) = x.charge A.elt B.elt (C.elt * D.elt) +
      x.twist A.elt B.elt * e₃ + x.twist A.elt B.elt * e₄ := by
    rw [hA, hB, hC, hD, c.shift_mul_shift, x.charge_shift]
    ring
  rw [P.cross_tensor (hh.carries (a := x.charge A.elt B.elt (C.elt * D.elt)) rfl)
    (hk.carries ha₅), crossPair_target]
  have hd : x.charge (A'.elt * B'.elt) C'.elt D'.elt + x.charge A'.elt B'.elt (C'.elt * D'.elt) =
      x.charge (A.elt * B.elt) C.elt D.elt +
        (x.charge A.elt B.elt (C.elt * D.elt) + x.twist A.elt B.elt * e₃) +
        (x.twist (A.elt * B.elt) C.elt + x.twist A.elt B.elt) * e₄ := by
    rw [ha₄, ha₅]
    ring
  have hd' : x.charge (A.elt * B.elt) C.elt D.elt +
      (x.charge A.elt B.elt (C.elt * D.elt) + x.twist A.elt B.elt * e₃) =
      x.charge (A.elt * B.elt) C.elt D.elt + x.charge A.elt B.elt (C.elt * D.elt) +
        x.twist A.elt B.elt * e₃ := by
    ring
  have hm : x.charge A'.elt B'.elt C'.elt + (x.charge A.elt (B.elt * C.elt) D.elt +
      x.charge B.elt C.elt D.elt) = x.charge (A.elt * B.elt) C.elt D.elt +
      (x.charge A.elt B.elt (C.elt * D.elt) + x.twist A.elt B.elt * e₃) := by
    rw [ha₁]
    linear_combination hx A.elt B.elt C.elt D.elt
  have T := (P.scales_two (f := f.obj) (g := g.obj) hh hk rfl (hk.carries ha₄) (hk.carries ha₅)
    (hh.carries rfl) (hk.carries hd) (hh.carries hd') rfl rfl rfl).whiskerRightIso
      (α_ (f.obj ⊗ g.obj) h.obj k.obj ≪≫ α_ f.obj g.obj (h.obj ⊗ k.obj))
  have S := (P.scales_three (f := f.obj) (g := g.obj) hh hk hb (hh.carries ha₁) (hk.carries ha₂)
    (hk.carries ha₃) (hk.carries hd) (hh.carries hd') rfl rfl (hx _ _ _ _) hm
    (hx _ _ _ _)).whiskerRightIso
      (α_ (f.obj ⊗ g.obj) h.obj k.obj ≪≫ α_ f.obj g.obj (h.obj ⊗ k.obj))
  unfold crossQuad at S
  rw [← crossPair_source] at S
  have S' := ((Scales.squareTensor_right _ k.obj).pair
    ((Scales.id _).pair (Scales.squareTensor_left _ f.obj))).comp S
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at S'
  refine (Scales.natural_iff S' T (mul_ne_zero (sign_ne_zero _) (pairScalar_ne_zero _ _ _ _))
    ?_).trans ?_
  · exact fun h₀ => hz (F.isZero_of_tensor_line (h₀.of_iso (whiskerLeftIso _
      (F.pentagonIso (hx A'.elt B'.elt C'.elt D'.elt) ≪≫ F.mul rfl).symm)))
  · rw [← ha₁, hb, one_mul, one_mul, one_mul]

theorem pentagon_natural {L : K → K → K → K → ℂˣ} (hL : IsPentagonScalar x L)
    (hx : x.IsCocycle) :
    (((f.obj ⊗ g.obj) ⊗ h.obj) ⊗ k.obj) ◁ (scaleIso (L A'.elt B'.elt C'.elt D'.elt)
        (F.pentagonIso (hx A'.elt B'.elt C'.elt D'.elt))).hom ≫
        (crossPair (assocSquare P x (tensorStep f g) h k)
          (assocSquare P x f g (tensorStep h k))).hom =
      (crossPair (squareTensor (assocSquare P x f g h) (ρ_ k.obj ≪≫ (λ_ k.obj).symm))
        (crossPair (assocSquare P x f (tensorStep g h) k)
          (squareTensor (ρ_ f.obj ≪≫ (λ_ f.obj).symm) (assocSquare P x g h k)))).hom ≫
        (scaleIso (L A.elt B.elt C.elt D.elt)
          (F.pentagonIso (hx A.elt B.elt C.elt D.elt))).hom ▷
          (f.obj ⊗ (g.obj ⊗ (h.obj ⊗ k.obj))) := by
  by_cases hz : IsZero (((f.obj ⊗ g.obj) ⊗ h.obj) ⊗ k.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  have hfgh : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ h.obj) := fun hf => hz (isZero_tensor_left hf _)
  obtain hf | ⟨e₁, -, hA⟩ := f.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_left hf _) _) hfgh
  obtain hg | ⟨e₂, -, hB⟩ := g.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_right _ hg) _) hfgh
  obtain hh | ⟨e₃, hh, hC⟩ := h.isStep
  · exact absurd (isZero_tensor_right _ hh) hfgh
  obtain hk | ⟨e₄, hk, hD⟩ := k.isStep
  · exact absurd (isZero_tensor_right _ hk) hz
  refine (pentagon_natural_iff P x f g h k hx hz hA hB hh hC hk hD).2 ?_
  have h₀ := hL e₁ e₂ e₃ e₄ A.elt B.elt C.elt D.elt
  rwa [← hA, ← hB, ← hC, ← hD] at h₀

/-- The pentagonator of a family of scalars. -/
noncomputable def pentagonator {L : K → K → K → K → ℂˣ} (hL : IsPentagonScalar x L)
    (hx : x.IsCocycle) :
    Bicategory.Pentagonator (tensorAssociator P x) where
  app A B C D := homIso (scaleIso (L A.elt B.elt C.elt D.elt)
    (F.pentagonIso (hx A.elt B.elt C.elt D.elt)))
  naturality f g h k := pentagon_natural P x f g h k hL hx

end FermionDelooping

end FurtherProofs.EmergentFermions
