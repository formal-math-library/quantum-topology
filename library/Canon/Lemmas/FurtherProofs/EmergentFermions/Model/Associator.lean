import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineCrossing
import Canon.StatementNotions.PseudonaturalEquivalence

/-!
# The associator of a charge

Let `charge` assign a bit to three elements of a group with a central involution. The involution may
change it only in the third variable, there by a function `twist` of the two others. Then the
delooping of a fermion over the group has an associator. Its components are the lines of the
charge. Three 1-morphisms cross them by the braiding, and the third one absorbs fermions with the
twist.

## Main definitions

* `FurtherProofs.EmergentFermions.AssociatorCochain`: the charge with its twist.
* `FurtherProofs.EmergentFermions.FermionDelooping`: the delooping.
* `FurtherProofs.EmergentFermions.FermionDelooping.tensorAssociator`: its tensor product with the
  associator.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

/-- The cochains of an associator: the charges of its components and the twists, by which the third
variable changes them. -/
structure AssociatorCochain {K : Type w} [Group K] (c : CentralInvolution K) where
  /-- The twist. -/
  twist : K → K → ZMod 2
  /-- The charge. -/
  charge : K → K → K → ZMod 2
  twist_shift (e e' : ZMod 2) (k l : K) : twist (c.shift e k) (c.shift e' l) = twist k l
  charge_shift (e e' e'' : ZMod 2) (k l m : K) :
    charge (c.shift e k) (c.shift e' l) (c.shift e'' m) = charge k l m + twist k l * e''

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

/-- The delooping of a fermion over a group with a central involution. -/
abbrev FermionDelooping (F : FermionLines M) (c : CentralInvolution K) := StepDelooping (F.steps c)

namespace FermionDelooping

open StepDelooping

theorem isStep_line {k l : K} (h : l = k) (e : ZMod 2) : (F.steps c).IsStep k l (F.line e) :=
  Or.inr ⟨0, F.hasCharge_line e, h.trans (c.shift_zero _).symm⟩

theorem carries {k k' l l' m m' : FermionDelooping F c} (x : AssociatorCochain c) (f : Hom k k')
    (g : Hom l l') (h : Hom m m') (hz : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ h.obj)) :
    F.Carries (x.twist k.elt l.elt) h.obj (x.charge k'.elt l'.elt m'.elt)
      (x.charge k.elt l.elt m.elt) := by
  obtain hf | ⟨e, -, hf⟩ := f.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_left hf _) _) hz
  obtain hg | ⟨e', -, hg⟩ := g.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_right _ hg) _) hz
  obtain hh | ⟨e'', h₁, hh⟩ := h.isStep
  · exact .inl hh
  · exact .inr ⟨e'', h₁, by rw [hf, hg, hh, x.charge_shift]⟩

theorem twist_eq {k k' l l' m m' : FermionDelooping F c} (x : AssociatorCochain c) (f : Hom k k')
    (g : Hom l l') (h : Hom m m') (hz : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ h.obj)) :
    x.twist k'.elt l'.elt = x.twist k.elt l.elt := by
  obtain hf | ⟨e, -, hf⟩ := f.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_left hf _) _) hz
  obtain hg | ⟨e', -, hg⟩ := g.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_right _ hg) _) hz
  rw [hf, hg, x.twist_shift]

variable (P : LineCrossing F) (x : AssociatorCochain c)

/-- Three objects cross a line, the third one with a twist. -/
def crossTriple {b a' a : ZMod 2} (X Y Z : M) (h : F.Carries b Z a' a) :
    (X ⊗ (Y ⊗ Z)) ⊗ F.line a' ≅ F.line a ⊗ (X ⊗ (Y ⊗ Z)) :=
  crossTensor (β_ X (F.line a)) (crossTensor (β_ Y (F.line a)) (P.cross b Z h))

open Classical in
/-- The naturality of the associator. -/
noncomputable def assocSquare {k k' l l' m m' : FermionDelooping F c} (f : Hom k k') (g : Hom l l')
    (h : Hom m m') :
    ((f.obj ⊗ g.obj) ⊗ h.obj) ⊗ F.line (x.charge k'.elt l'.elt m'.elt) ≅
      F.line (x.charge k.elt l.elt m.elt) ⊗ (f.obj ⊗ (g.obj ⊗ h.obj)) :=
  if hz : IsZero ((f.obj ⊗ g.obj) ⊗ h.obj) then
    (isZero_tensor_left hz _).iso (isZero_tensor_right _ (hz.of_iso (α_ _ _ _).symm))
  else whiskerRightIso (α_ _ _ _) _ ≪≫ crossTriple P _ _ _ (carries x f g h hz)

theorem assocSquare_natural {k k' l l' m m' : FermionDelooping F c} {f f' : Hom k k'}
    {g g' : Hom l l'} {h h' : Hom m m'} (η : f.obj ⟶ f'.obj) (θ : g.obj ⟶ g'.obj)
    (ζ : h.obj ⟶ h'.obj) :
    Slides ((η ⊗ₘ θ) ⊗ₘ ζ) (η ⊗ₘ (θ ⊗ₘ ζ)) (assocSquare P x f g h) (assocSquare P x f' g' h') := by
  by_cases hz : IsZero ((f.obj ⊗ g.obj) ⊗ h.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  by_cases hz' : IsZero ((f'.obj ⊗ g'.obj) ⊗ h'.obj)
  · exact (isZero_tensor_right _ (hz'.of_iso (α_ _ _ _).symm)).eq_of_tgt _ _
  rw [assocSquare, assocSquare, dif_neg hz, dif_neg hz']
  have hβ {X Y : M} (ξ : X ⟶ Y) (A : M) : Slides ξ ξ (β_ X A) (β_ Y A) :=
    BraidedCategory.braiding_naturality_left ξ A
  exact Slides.conj ((hβ η _).tensor ((hβ θ _).tensor (P.cross_natural ζ _ _)))
    (associator_naturality η θ ζ)

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
theorem crossTriple_interchange {b a'' a' a : ZMod 2} {X X' Y Y' Z Z' : M}
    (hZ : F.Carries b Z a' a) (hZ' : F.Carries b Z' a'' a') (h : F.Carries b (Z ⊗ Z') a'' a) :
    Slides ((𝟙 (X ⊗ X') ⊗ₘ tensorμ Y Y' Z Z') ≫ tensorμ X X' (Y ⊗ Z) (Y' ⊗ Z'))
      ((𝟙 (X ⊗ X') ⊗ₘ tensorμ Y Y' Z Z') ≫ tensorμ X X' (Y ⊗ Z) (Y' ⊗ Z'))
      (crossTriple P (X ⊗ X') (Y ⊗ Y') (Z ⊗ Z') h)
      (crossTensor (crossTriple P X Y Z hZ) (crossTriple P X' Y' Z' hZ')) := by
  unfold crossTriple
  rw [braiding_tensor_left, braiding_tensor_left, P.cross_tensor hZ hZ']
  exact ((Slides.id _).tensor (Slides.tensorμ Y')).comp (Slides.tensorμ X')

theorem assocSquare_comp {k k' k'' l l' l'' m m' m'' : FermionDelooping F c} (f : Hom k k')
    (f' : Hom k' k'') (g : Hom l l') (g' : Hom l' l'') (h : Hom m m') (h' : Hom m' m'') :
    Slides ((tensorμ f.obj f'.obj g.obj g'.obj ⊗ₘ 𝟙 (h.obj ⊗ h'.obj)) ≫
        tensorμ (f.obj ⊗ g.obj) (f'.obj ⊗ g'.obj) h.obj h'.obj)
      ((𝟙 (f.obj ⊗ f'.obj) ⊗ₘ tensorμ g.obj g'.obj h.obj h'.obj) ≫
        tensorμ f.obj f'.obj (g.obj ⊗ h.obj) (g'.obj ⊗ h'.obj))
      (assocSquare P x ⟨f.obj ⊗ f'.obj, (F.steps c).comp f.isStep f'.isStep⟩
        ⟨g.obj ⊗ g'.obj, (F.steps c).comp g.isStep g'.isStep⟩
        ⟨h.obj ⊗ h'.obj, (F.steps c).comp h.isStep h'.isStep⟩)
      (crossTensor (assocSquare P x f g h) (assocSquare P x f' g' h')) := by
  by_cases hz : IsZero (((f.obj ⊗ f'.obj) ⊗ (g.obj ⊗ g'.obj)) ⊗ (h.obj ⊗ h'.obj))
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  have e : ((f.obj ⊗ f'.obj) ⊗ (g.obj ⊗ g'.obj)) ⊗ (h.obj ⊗ h'.obj) ≅
      ((f.obj ⊗ g.obj) ⊗ h.obj) ⊗ ((f'.obj ⊗ g'.obj) ⊗ h'.obj) :=
    whiskerRightIso (interchange _ _ _ _) _ ≪≫ interchange _ _ _ _
  have hf : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ h.obj) := fun hf =>
    hz ((isZero_tensor_left hf _).of_iso e)
  have hf' : ¬ IsZero ((f'.obj ⊗ g'.obj) ⊗ h'.obj) := fun hf' =>
    hz ((isZero_tensor_right _ hf').of_iso e)
  rw [assocSquare, assocSquare, assocSquare, dif_neg hz, dif_neg hf, dif_neg hf',
    crossTensor_whiskerRight]
  refine Slides.conj (ξ := (𝟙 (f.obj ⊗ f'.obj) ⊗ₘ tensorμ g.obj g'.obj h.obj h'.obj) ≫
        tensorμ f.obj f'.obj (g.obj ⊗ h.obj) (g'.obj ⊗ h'.obj)) ?_ ?_
  · have hb := twist_eq x f g h hf
    have hc := carries x f' g' h' hf'
    rw [crossTriple, crossTriple, crossTriple, P.cross_congr hb hc (hb ▸ hc)]
    exact crossTriple_interchange P _ _ _
  · simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, tensorIso_hom,
        Category.assoc]
    exact (tensor_associativity f.obj f'.obj g.obj g'.obj h.obj h'.obj)

theorem assocSquare_id (k l m : FermionDelooping F c) :
    Slides (((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom)
      ((𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (λ_ (𝟙_ M)).hom)
      (assocSquare P x ⟨𝟙_ M, (F.steps c).unit k.elt⟩ ⟨𝟙_ M, (F.steps c).unit l.elt⟩
        ⟨𝟙_ M, (F.steps c).unit m.elt⟩) (λ_ _ ≪≫ (ρ_ _).symm) := by
  by_cases hz : IsZero ((𝟙_ M ⊗ 𝟙_ M) ⊗ 𝟙_ M)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  rw [assocSquare, dif_neg hz, crossTriple, P.cross_unit]
  unfold Slides
  simp only [Iso.trans_hom, crossTensor_hom, braiding_tensorUnit_left, Iso.symm_hom,
    whiskerRightIso_hom]
  monoidal

/-- The associator: its components are the lines of the charge. -/
noncomputable def associatorTrans :
    Bicategory.tensorLeftAssoc (tensor (F.steps c)) ⟶
      Bicategory.tensorRightAssoc (tensor (F.steps c)) where
  app k := (⟨F.line (x.charge k.1.1.elt k.1.2.elt k.2.elt),
    isStep_line (mul_assoc k.1.1.elt k.1.2.elt k.2.elt).symm _⟩ : Hom _ _)
  naturality f := homIso (assocSquare P x f.1.1 f.1.2 f.2)
  naturality_naturality η := assocSquare_natural P x η.1.1 η.1.2 η.2
  naturality_id k := by
    refine Eq.trans (congrArg (fun z => (assocSquare P x ⟨𝟙_ M, (F.steps c).unit k.1.1.elt⟩
      ⟨𝟙_ M, (F.steps c).unit k.1.2.elt⟩ ⟨𝟙_ M, (F.steps c).unit k.2.elt⟩).hom ≫ _ ◁ z) ?_)
      ((assocSquare_id P x k.1.1 k.1.2 k.2).symm.trans (congrArg (· ▷ _ ≫ _) ?_))
    · change (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
        (λ_ (𝟙_ M)).hom = _
      simp
    · rfl
  naturality_comp {k k' k''} f g := by
    have h := assocSquare_comp P x f.1.1 g.1.1 f.1.2 g.1.2 f.2 g.2
    unfold Slides at h
    rw [crossTensor_hom] at h
    refine Eq.trans ?_ h.symm
    change _ ≫ _ ◁ ((𝟙 (Hom.obj f.1.1 ⊗ Hom.obj g.1.1) ⊗ₘ (𝟙 (Hom.obj f.1.2 ⊗ Hom.obj g.1.2) ⊗ₘ
        𝟙 (Hom.obj f.2 ⊗ Hom.obj g.2))) ≫ _) = _
    rw [id_tensorHom_id, id_tensorHom_id]
    exact congrArg (fun z => (assocSquare P x ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩).hom ≫ F.line _ ◁ z)
      (Category.id_comp (obj := M) _)

theorem isPseudonaturalEquivalence_associatorTrans :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (associatorTrans P x) := by
  intro k
  let e := x.charge k.1.1.elt k.1.2.elt k.2.elt
  let i : F.line e ⊗ F.line e ≅ 𝟙_ M := F.mul (CharTwo.add_self_eq_zero e) ≪≫ F.unit.symm
  exact ⟨.mkOfAdjointifyCounit
    (g := (⟨F.line e, isStep_line (mul_assoc k.1.1.elt k.1.2.elt k.2.elt) e⟩ : Hom _ _))
    (homIso i.symm) (homIso i), rfl⟩

/-- The tensor product with the associator of a charge. -/
noncomputable def tensorAssociator : Bicategory.TensorAssociator (FermionDelooping F c) where
  tensor := tensor (F.steps c)
  associator := StatementNotions.equivalenceOfTrans (associatorTrans P x)
    (isPseudonaturalEquivalence_associatorTrans P x)

end FermionDelooping

end FurtherProofs.EmergentFermions
