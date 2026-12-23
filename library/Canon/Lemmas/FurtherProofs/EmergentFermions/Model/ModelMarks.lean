import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Involutive
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LoopValues
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.ModelSigns

/-!
# Marks of the model

An object of the delooping of a fermion has two involutive cells over the fermion, which differ by a
sign. They are numbered by bits: a 1-morphism commutes with two of them when its charge is the sum
of their bits, and the bits of a tensor product add up to the twist of the associator.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.isInvolutive_loopCell`
* `FurtherProofs.EmergentFermions.FermionDelooping.cellsCommute_loopCell_iff`
* `FurtherProofs.EmergentFermions.FermionDelooping.cellsPaste_loopCell`
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M}

/-- Scalars agree on the morphisms from the fermion to the lines if they agree at the fermion. -/
theorem FermionLines.forall_smul_eq_iff [TensorCat.IsFusion ℂ M] {s t : ZMod 2 → ℂ} :
    (∀ {b} (ξ : F.line 1 ⟶ F.line b), s b • ξ = t b • ξ) ↔ s 1 = t 1 := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have := F.simple_line 1
  refine ⟨fun h => smul_left_injective ℂ (id_nonzero (F.line 1)) (h (𝟙 _)), fun h b ξ => ?_⟩
  obtain rfl | rfl := bit_cases b
  · rw [F.eq_zero_of_ne one_ne_zero ξ, smul_zero, smul_zero]
  · rw [h]

namespace FermionDelooping

open StepDelooping

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {P : LineCrossing F} {K : Type w} [Group K]
  {c : CentralInvolution K} {x : AssociatorCochain c} {u : K} (hu : x.IsTrivialAt u)
  {a b : K → ZMod 2}

/-- The cells of the fermion are involutive. -/
theorem isInvolutive_loopCell (μ : loop F (⟨u⟩ : FermionDelooping F c) ≫ loop F ⟨u⟩ ≅ 𝟙 _)
    (k : FermionDelooping F c) : IsInvolutive μ (loopCell P hu b k) := by
  have e : (sign (b k.elt) • 𝟙 (F.line 1)) ⊗ₘ (sign (b k.elt) • 𝟙 (F.line 1)) =
      𝟙 (F.line 1 ⊗ F.line 1) := by
    simp [MonoidalCategory.tensorHom_def, smul_smul, sign_mul_self]
  exact ((twists_compCell (twists_loopCell hu b k) (twists_loopCell hu b k)).comm_iff
    (twists_idCell (h := (strictCells P hu).app) (x := k)) TensorCat.IsInvertible.unit
      (mor μ.hom)).2 ((congrArg (· ≫ mor μ.hom) e).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))

variable [TensorCat.IsFusion ℂ M]

/-- **A 1-morphism commutes with two cells of the fermion** if and only if its charge is the sum of
their bits. -/
theorem cellsCommute_loopCell_iff (hF : F.IsIsing) (hc : c.elt ≠ 1) {k l : FermionDelooping F c}
    {f : k ⟶ l} (hf : ¬ Limits.IsZero (Hom.obj f)) :
    CellsCommute (strictCells P hu).squares (strictCells P hu).squares f (loopCell P hu a k)
        (loopCell P hu b l) ↔ F.HasCharge (a k.elt + b l.elt) (Hom.obj f) := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have h₁ : ¬ Limits.IsZero (𝟙_ M) := Simple.not_isZero _
  obtain ⟨e, he, -⟩ := (Hom.isStep f).resolve_left hf
  refine (cellsCommute_iff_twists hF hc (twists_loopCell hu a k) (twists_loopCell hu b l) he
    (not_isZero_tensor h₁ (not_isZero_tensor hf h₁))).trans ?_
  change (∀ {b₁} (ξ : F.line 1 ⟶ F.line b₁), (sign (b l.elt) • 𝟙 (F.line 1)) ≫ ξ =
    sign (e * b₁) • (sign (a k.elt) • 𝟙 (F.line 1)) ≫ ξ) ↔ _
  simp only [Linear.smul_comp, Category.id_comp, smul_smul]
  refine F.forall_smul_eq_iff.trans ?_
  rw [mul_one, ← sign_add]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rwa [sign_injective h, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  · rw [he.eq h hf, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- **The cells of the fermion at a tensor product** are pasted if their bits add up to the twist of
the associator. -/
theorem cellsPaste_loopCell (hF : F.IsIsing) (hc : c.elt ≠ 1) {b' : K → ZMod 2}
    {k l : FermionDelooping F c}
    (h : b' (k.elt * l.elt) = a k.elt + b l.elt + x.twist k.elt l.elt) :
    CellsPaste (strictCells P hu).monoidality (strictCells P hu).monoidality (loopCell P hu a k)
      (loopCell P hu b l) (loopCell P hu b' ((tensorAssociator P x).tensorObj k l)) := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have h₁ : ¬ Limits.IsZero (𝟙_ M) := Simple.not_isZero _
  have := F.simple_line (x.charge k.elt u l.elt)
  refine (cellsPaste_iff_twists hF hc (associatorSigns_tensorAssociator P x)
    (twists_loopCell hu a k) (twists_loopCell hu b l) (twists_loopCell hu b' _)
    (not_isZero_tensor (not_isZero_tensor h₁ h₁) (not_isZero_tensor
      (Simple.not_isZero (F.line _)) (not_isZero_tensor h₁ h₁)))).2 ?_
  change ∀ {b₁} (ξ : F.line 1 ⟶ F.line b₁), sign (x.twist k.elt l.elt * b₁) •
    (sign (b' (k.elt * l.elt)) • 𝟙 (F.line 1)) ≫ ξ =
      ((sign (a k.elt) • 𝟙 (F.line 1)) ≫ (sign (b l.elt) • 𝟙 (F.line 1))) ≫ ξ
  simp only [Linear.smul_comp, Category.id_comp, smul_smul]
  refine (F.forall_smul_eq_iff (s := fun b₁ => sign (_ * b₁) * _) (t := fun _ => _)).2 ?_
  rw [mul_one, ← sign_add, ← sign_add, h, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

end FermionDelooping

end FurtherProofs.EmergentFermions
