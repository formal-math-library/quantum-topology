import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.FrobeniusSchur.Exponent
import Canon.Other.Proofs.Category.FSIndicator

/-!
# Frobenius–Schur indicators and the Frobenius–Schur exponent

The proofs define the indicator of an object of a pivotal category as the trace of
`Canon.rotateHom` on the morphisms from the unit to a tensor power. This is the official rotation,
so the indicators agree for every pivotal category; the two forms of a pivotal structure correspond
by `SharedLemmasB.Spherical.pivotalEquiv`. The Frobenius–Schur exponents compare the indicators of the
simple objects with their dimensions, the proof's with the right ones and the official one with the
left ones. They agree for spherical categories, for which the notion is defined in the literature.

## Main results

* `fsIndicator_eq`: the indicators agree.
* `fsExponent_eq`: the exponents agree in a spherical category.
* `fsExponent_eq_sInf`: the proof's exponent in any pivotal category.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.FSExponent

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The two recursions for the tensor powers of an object give the same objects. -/
def tensorPowIso (V : C) : (n : ℕ) → (Canon.tensorPow V n ≅ BraidRep.tensorPow V n)
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso V (tensorPowIso V n)

/-- A step in the comparison of two rebracketing isomorphisms. -/
theorem shift_succ {V T T' : C} {s : T ⊗ V ⟶ V ⊗ T} {s' : T' ⊗ V ⟶ V ⊗ T'} {e : T ⟶ T'}
    (h : s ≫ V ◁ e = e ▷ V ≫ s') :
    ((α_ V T V).hom ≫ V ◁ s) ≫ V ◁ V ◁ e = (V ◁ e) ▷ V ≫ (α_ V T' V).hom ≫ V ◁ s' := by
  rw [Category.assoc, ← whiskerLeft_comp, h]
  simp

/-- The rebracketing isomorphisms of tensor powers agree. -/
theorem tensorPowSuccIso_hom (V : C) : ∀ n : ℕ,
    (Canon.tensorPowSuccIso V n).hom ≫ V ◁ (tensorPowIso V n).hom =
      (tensorPowIso V n).hom ▷ V ≫ (FrobeniusSchur.tensorPowShift V n).hom
  | 0 => by
    change ((λ_ V).hom ≫ (ρ_ V).inv) ≫ V ◁ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv
    simp
  | n + 1 => shift_succ (tensorPowSuccIso_hom V n)

section

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The rotation of the first tensor factor to the last place is the same. -/
theorem rotateHom_eq {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    letI := PivotalCategoryB.toOther C
    Canon.rotateHom f = FrobeniusSchur.rotate f := by
  simp only [Canon.rotateHom]
  rw [FrobeniusSchur.rotate, whisker_exchange]
  change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ W ◁ (PivotalCategoryB.pivotalIso V).inv = _
  monoidal

/-- Rotation is natural in the factors that stay. -/
theorem rotate_comp {V W W' : C} (f : 𝟙_ C ⟶ V ⊗ W) (g : W ⟶ W') :
    FrobeniusSchur.rotate (f ≫ V ◁ g) = FrobeniusSchur.rotate f ≫ g ▷ V := by
  simp only [FrobeniusSchur.rotate, Category.assoc, ← comp_whiskerRight]
  congr 4
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

end

section

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The rotation operators on the morphisms from the unit to a tensor power agree. -/
theorem fsEndo_comp (V : C) : ∀ (n : ℕ) (f : 𝟙_ C ⟶ Canon.tensorPow V n),
    letI := PivotalCategoryB.toOther C
    Canon.fsEndo k V n f ≫ (tensorPowIso V n).hom =
      FrobeniusSchur.rotation k V n (f ≫ (tensorPowIso V n).hom)
  | 0, _ => rfl
  | n + 1, (f : 𝟙_ C ⟶ V ⊗ Canon.tensorPow V n) => by
    let := PivotalCategoryB.toOther C
    have h₁ : Canon.rotateHom f ≫ (Canon.tensorPowSuccIso V n).hom ≫ V ◁ (tensorPowIso V n).hom =
        FrobeniusSchur.rotate (f ≫ V ◁ (tensorPowIso V n).hom) ≫
          (FrobeniusSchur.tensorPowShift V n).hom := by
      rw [rotate_comp, rotateHom_eq, tensorPowSuccIso_hom, Category.assoc]
    exact (Category.assoc _ _ _).trans h₁

/-- **The indicators agree** on every object of a pivotal category. -/
theorem fsIndicator_eq (V : C) (n : ℕ) :
    letI := PivotalCategoryB.toOther C
    Canon.fsIndicator k V n = FrobeniusSchur.indicator k n V := by
  let := PivotalCategoryB.toOther C
  let e := Linear.homCongr k (Iso.refl (𝟙_ C)) (tensorPowIso V n)
  have he (f : 𝟙_ C ⟶ Canon.tensorPow V n) : e f = f ≫ (tensorPowIso V n).hom :=
    congrArg (· ≫ (tensorPowIso V n).hom) (Category.id_comp f)
  have h : e.conj (Canon.fsEndo k V n) = FrobeniusSchur.rotation k V n := by
    refine LinearMap.ext fun g => ?_
    obtain ⟨f, rfl⟩ := e.surjective g
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, he, he, fsEndo_comp]
  exact (LinearMap.trace_conj' _ e).symm.trans (congrArg _ h)

/-- For every pivotal category the proof's exponent is the least positive `n` at which the official
indicator of every simple object is its right dimension. -/
theorem fsExponent_eq_sInf :
    letI := PivotalCategoryB.toOther C
    Canon.fsExponent k C = sInf {n : ℕ | 0 < n ∧ ∀ V : C, Simple V →
      FrobeniusSchur.indicator k n V • 𝟙 (𝟙_ C) = PivotalCategoryB.rightTrace (𝟙 V)} := by
  simp only [Canon.fsExponent, fsIndicator_eq, PivotalCategoryB.rightTrace, Category.id_comp]
  rfl

/-- **The exponents agree** in every spherical category. -/
theorem fsExponent_eq [IsSpherical C] :
    letI := PivotalCategoryB.toOther C
    Canon.fsExponent k C = FrobeniusSchur.fsExp k C := by
  simp only [fsExponent_eq_sInf, FrobeniusSchur.fsExp, PivotalCategoryB.dim,
    IsSpherical.leftTrace_eq_rightTrace]

end

end Published3.Links.FSExponent
