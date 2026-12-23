import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Charge
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Fermion
import Canon.Lemmas.TensorCat.Stability.Bending
import Canon.Lemmas.TensorCat.Suspension.ModHoms

/-!
# Points of the delooping of an Ising category

The delooping of a fermion of a fusion category over a group with a nontrivial involution has finite
semisimple categories of 1-morphisms. When the fusion category is an Ising category, its fermion is
one at every object, and every object is a retract of the chosen object of its class.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.isFiniteSemisimple_hom`,
  `FurtherProofs.EmergentFermions.FermionDelooping.isIdempotentComplete_hom`
* `FurtherProofs.EmergentFermions.FermionDelooping.isFermion_loop`
* `FurtherProofs.EmergentFermions.FermionDelooping.exists_pointRetraction`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory

namespace FurtherProofs.EmergentFermions

/-- Different powers of a nontrivial involution move an element differently. -/
theorem CentralInvolution.eq_of_shift_eq {K : Type*} [Group K] {c : CentralInvolution K}
    (hc : c.elt ≠ 1) {e e' : ZMod 2} {k : K} (h : c.shift e k = c.shift e' k) : e = e' := by
  obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;> simp_all

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]

namespace StepDelooping

variable {K : Type w} [Monoid K] {R : StepRelation M K}

/-- The object under a 1-morphism. -/
def forget (x y : StepDelooping R) : (x ⟶ y) ⥤ M where
  obj := Hom.obj
  map η := η

variable {x y : StepDelooping R}

instance : (forget x y).Full := ⟨fun η => ⟨η, rfl⟩⟩

instance : (forget x y).Faithful := ⟨fun h => h⟩

instance : (forget x y).Additive := ⟨rfl⟩

instance : (forget x y).Linear ℂ := ⟨fun _ _ => rfl⟩

omit [Preadditive M] [Linear ℂ M] in
/-- An exact pairing of objects as an adjunction of 1-morphisms. -/
def adjunctionOfExactPairing (f : x ⟶ y) (g : y ⟶ x) [ExactPairing (Hom.obj f) (Hom.obj g)] :
    f ⊣ g where
  unit := η_ (Hom.obj f) (Hom.obj g)
  counit := ε_ (Hom.obj f) (Hom.obj g)
  left_triangle := by
    have h := ExactPairing.evaluation_coevaluation (Hom.obj f) (Hom.obj g)
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id, Bicategory.id_whiskerRight]
    exact h
  right_triangle := by
    have h := ExactPairing.coevaluation_evaluation (Hom.obj f) (Hom.obj g)
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Category.id_comp,
      Bicategory.id_whiskerRight]
    exact h

end StepDelooping

variable [BraidedCategory M] {F : FermionLines M}

/-- The lines are simple when the unit is. -/
theorem FermionLines.simple_line [Simple (𝟙_ M)] (a : ZMod 2) : Simple (F.line a) :=
  let e := F.mul (CharTwo.add_self_eq_zero a) ≪≫ F.unit.symm
  simple_of_tensorIso_unit e e

/-- The fermion is not isomorphic to the unit. -/
theorem FermionLines.isEmpty_iso [Simple (𝟙_ M)] : IsEmpty (F.line 1 ≅ 𝟙_ M) := by
  refine ⟨fun φ => ?_⟩
  have hβ : (β_ (F.line 1) (F.line 1)).hom = 𝟙 _ := by
    rw [← cancel_mono (φ.hom ⊗ₘ φ.hom), ← BraidedCategory.braiding_naturality]
    simp [← MonoidalCategory.unitors_equal]
  have h := F.braiding (CharTwo.add_self_eq_zero 1) (CharTwo.add_self_eq_zero 1)
  rw [hβ, Category.id_comp, mul_one, sign_one, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ,
    smul_eq_zero] at h
  have := F.simple_line 0
  refine id_nonzero (F.line 0) ?_
  rw [← Iso.inv_hom_id (F.mul (CharTwo.add_self_eq_zero 1)), h.resolve_left two_ne_zero, comp_zero]

/-- A nonzero object has at most one charge. -/
theorem FermionLines.HasCharge.eq [MonoidalPreadditive M] {X : M} {e e' : ZMod 2}
    (h : F.HasCharge e X) (h' : F.HasCharge e' X) (hX : ¬ IsZero X) : e = e' := by
  by_contra he
  refine hX (.of_iso (isZero_tensor_left ((IsZero.iff_id_eq_zero _).2 ?_) (F.line 1))
    ((ρ_ X).symm ≪≫ whiskerLeftIso X (F.unit ≪≫ (F.mul (CharTwo.add_self_eq_zero 1)).symm) ≪≫
      (α_ X _ _).symm))
  have hs := h.symm.trans h'
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at hs
  refine hs.resolve_left ?_
  obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;>
    first | exact absurd rfl he | norm_num

namespace FermionDelooping

open StepDelooping

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {K : Type*} [Group K]
  {c : CentralInvolution K} {x y : FermionDelooping F c}

/-- Objects of one class differ by a power of the involution. -/
theorem exists_shift_of_cls_eq (h : cls x = cls y) : ∃ e, y.elt = c.shift e x.elt := by
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h)
  have hy : y.elt = x.elt * c.elt ^ i := by rw [hi, mul_inv_cancel_left]
  obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
  · exact ⟨0, by rw [hy, zpow_mul, zpow_two, c.mul_self]; simp⟩
  · exact ⟨1, by rw [hy, zpow_add, zpow_mul, zpow_two, c.mul_self]; simp [c.comm]⟩

/-- Retracts of 1-morphisms are 1-morphisms. -/
theorem exists_iso_of_retract (f : x ⟶ y) (Y : M) (r : Retract Y ((forget x y).obj f)) :
    ∃ g : x ⟶ y, Nonempty ((forget x y).obj g ≅ Y) :=
  ⟨⟨Y, (Hom.isStep f).imp (HigherFusion.isZero_of_retract r) fun ⟨e, h, he⟩ =>
    ⟨e, h.of_retract r, he⟩⟩, ⟨Iso.refl _⟩⟩

variable [TensorCat.IsFusion ℂ M]

/-- A 1-morphism is simple when its object is. -/
theorem simple_iff (f : x ⟶ y) : Simple f ↔ Simple (Hom.obj f) :=
  have := (TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian ℂ M).1.toIsPresemisimple
  (HigherFusion.Reduction.simple_iff_of_closed (forget x y) exists_iso_of_retract f).symm

/-- **The categories of 1-morphisms are finite semisimple.** -/
theorem isFiniteSemisimple_hom (hc : c.elt ≠ 1) (x y : FermionDelooping F c) :
    Linear.IsFiniteSemisimple ℂ (x ⟶ y) := by
  have hM := TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian ℂ M
  have := hM.1.toHasFiniteBiproducts
  refine HigherFusion.Reduction.isFiniteSemisimple_of_closed (forget x y) exists_iso_of_retract
    (fun f => ⟨⟨⨁ fun i => Hom.obj (f i), ?_⟩, biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
      ⟨Iso.refl _⟩⟩) hM
  by_cases h : ∀ i, IsZero (Hom.obj (f i))
  · refine .inl ((IsZero.iff_id_eq_zero _).2 ?_)
    exact biproduct.hom_ext _ _ fun i => (h i).eq_of_tgt _ _
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨e, -, he⟩ := (Hom.isStep (f i)).resolve_left hi
    refine .inr ⟨e, .of_sum (s := Finset.univ) (biproduct.π _) (biproduct.ι _) biproduct.total
      fun j _ => ?_, he⟩
    obtain hj | ⟨e', hj, he'⟩ := Hom.isStep (f j)
    · exact .of_isZero hj
    · exact c.eq_of_shift_eq hc (he'.symm.trans he) ▸ hj

/-- **Idempotent 2-morphisms split.** -/
theorem isIdempotentComplete_hom (hc : c.elt ≠ 1) (x y : FermionDelooping F c) :
    IsIdempotentComplete (x ⟶ y) :=
  (isFiniteSemisimple_hom hc x y).1.toIsIdempotentComplete

/-- **The fermion of an Ising category is one at every object.** -/
theorem isFermion_loop (hF : F.IsIsing) (hc : c.elt ≠ 1) (x : FermionDelooping F c) :
    IsFermion (loop F x) where
  simple_id := (simple_iff _).2 (TensorCat.simple_unit_of_isSemisimple ℂ)
  simple := by
    have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
    exact (simple_iff _).2 (F.simple_line 1)
  isEmpty_iso := by
    have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
    exact ⟨fun e => F.isEmpty_iso.false ((forget x x).mapIso e)⟩
  square := ⟨homIso (F.mul (CharTwo.add_self_eq_zero 1) ≪≫ F.unit.symm)⟩
  iso_of_simple f hf := by
    have := (simple_iff f).1 hf
    obtain ⟨e, he, h⟩ := (Hom.isStep f).resolve_left (Simple.not_isZero _)
    obtain rfl : e = 0 := c.eq_of_shift_eq hc (h.symm.trans (c.shift_zero _).symm)
    obtain ⟨σ, hσ, hσ₁, h⟩ := hF
    obtain ⟨a, ⟨i⟩⟩ | ⟨⟨i⟩⟩ := h _ this
    · obtain rfl | rfl := bit_cases a
      · exact .inl ⟨homIso (i ≪≫ F.unit.symm)⟩
      · exact .inr ⟨homIso i⟩
    · exact absurd (he.eq (hσ₁.of_retract (.ofIso i)) (Simple.not_isZero _)) zero_ne_one

/-- **Every object is a retract of the point of its class.** -/
theorem exists_pointRetraction (hF : F.IsIsing) (x : FermionDelooping F c) :
    ∃ (r : PointRetraction (point F (cls x)) x) (adj : r.point ⊣ r.back), adj.counit = r.ret := by
  have h₁ := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  let _ := TensorCat.IsMultitensor.rigidCategory ℂ M
  obtain ⟨e, he⟩ := exists_shift_of_cls_eq (cls_point (F := F) (cls x))
  obtain ⟨S, _, hS⟩ : ∃ S : M, Simple S ∧ F.HasCharge e S := by
    obtain rfl | rfl := bit_cases e
    · exact ⟨_, h₁, F.hasCharge_unit⟩
    · exact hF.imp fun _ h => ⟨h.1, h.2.1⟩
  let p : point F (cls x) ⟶ x := ⟨S, .inr ⟨e, hS, he⟩⟩
  let b : x ⟶ point F (cls x) := ⟨Sᘁ, .inr ⟨e, hS.of_exactPairing, by
    rw [he, c.shift_shift, CharTwo.add_self_eq_zero, c.shift_zero]⟩⟩
  have hε : ε_ S Sᘁ ≠ 0 := fun h0 => id_nonzero S <| by
    rw [← cancel_epi (λ_ S).hom, ← cancel_mono (ρ_ S).inv]
    simpa [h0] using (ExactPairing.evaluation_coevaluation S Sᘁ).symm
  obtain ⟨s, hs⟩ := TensorCat.exists_section_of_ne_zero_to_simple ℂ hε
  let _ : ExactPairing (Hom.obj p) (Hom.obj b) := inferInstanceAs (ExactPairing S Sᘁ)
  exact ⟨⟨p, b, s, ε_ S Sᘁ, hs⟩, adjunctionOfExactPairing p b, rfl⟩

end FermionDelooping

end FurtherProofs.EmergentFermions
