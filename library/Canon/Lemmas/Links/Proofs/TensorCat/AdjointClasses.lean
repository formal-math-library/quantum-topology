import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.UniversalGrading.AdjointSubcategory

/-!
# The simple objects of the adjoint subcategory of a fusion category

`TensorCat.adjointClasses` is a set of isomorphism classes of simple objects of a fusion category,
given by the fusion rules. `CategoryTheory.MonoidalCategory.adjointSubcategory` is a class of
objects, given by closure properties. The set consists of the classes of the simple objects in the
subcategory, and the subcategory consists of the objects all of whose simple constituents have their
class in the set.

## Main results

* `Published.Links.AdjointClasses.mem_adjointClasses_iff`: the simple objects in the adjoint
  subcategory.
* `Published.Links.AdjointClasses.adjointSubcategory_iff`: all objects in the adjoint subcategory.
-/

open CategoryTheory hiding SimpleClass
open CategoryTheory.Limits CategoryTheory.Semisimple MonoidalCategory Module TensorCat

universe w v u

namespace Published.Links.AdjointClasses

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- In a semisimple category there is a nonzero morphism from `B` to `A` if there is one from `A` to
`B`. -/
theorem finrank_hom_ne_zero_symm [IsLocallyFinite k C] [IsSemisimple C] {A B : C}
    (h : finrank k (A ⟶ B) ≠ 0) : finrank k (B ⟶ A) ≠ 0 := by
  have := IsLocallyFinite.finite_hom (k := k) A B
  have := IsLocallyFinite.finite_hom (k := k) B A
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨f, hf⟩ := finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h)
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  obtain ⟨E⟩ := nonempty_decomposition_out k B
  obtain ⟨i, hi⟩ : ∃ i, D.ι i ≫ f ≠ 0 := by
    by_contra! h0
    exact hf (by rw [← D.total_comp f, Finset.sum_eq_zero fun i _ => by rw [h0, comp_zero]])
  obtain ⟨j, hj⟩ : ∃ j, (D.ι i ≫ f) ≫ E.π j ≠ 0 := by
    by_contra! h0
    exact hi (by rw [← E.comp_total (D.ι i ≫ f),
      Finset.sum_eq_zero fun i _ => by rw [h0, zero_comp]])
  have := isIso_of_hom_simple hj
  obtain ⟨g, hg⟩ : ∃ g, ((D.ι i ≫ f) ≫ E.π j) ≫ g = 𝟙 _ := ⟨inv _, IsIso.hom_inv_id _⟩
  refine (finrank_pos_iff_exists_ne_zero.2
    ⟨E.π j ≫ g ≫ D.ι i, fun h0 => id_nonzero (D.idx i).out ?_⟩).ne'
  have h1 := congrArg (fun h => (D.ι i ≫ f) ≫ h ≫ D.π i) h0
  simp only [Category.assoc, D.ι_π, zero_comp, comp_zero] at h1
  rw [← hg]
  simpa using h1

variable [MonoidalCategory C] [IsFusion k C]

/-- Right duals reverse the fusion rules. -/
theorem finrank_hom_dual_ne_zero {A A' B B' Z Z' : C} [ExactPairing A A'] [ExactPairing B B']
    [ExactPairing Z Z'] (h : finrank k (Z ⟶ A ⊗ B) ≠ 0) : finrank k (Z' ⟶ B' ⊗ A') ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h₁ : finrank k (Z' ⊗ (A ⊗ B) ⟶ 𝟙_ C) = finrank k (Z' ⟶ B' ⊗ A') :=
    (tensorRightHomLinearEquiv (k := k) Z' (A ⊗ B) (B' ⊗ A') (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl Z') (λ_ (B' ⊗ A'))).finrank_eq
  have h₂ : finrank k (Z' ⊗ (A ⊗ B) ⟶ 𝟙_ C) = finrank k (A ⊗ B ⟶ Z) :=
    (tensorLeftHomLinearEquiv (k := k) (A ⊗ B) Z Z' (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl _) (ρ_ Z)).finrank_eq
  rw [← h₁, h₂]
  exact finrank_hom_ne_zero_symm k h

/-- The dual of an adjoint class is an adjoint class. -/
theorem dual_mem_adjointClasses {a : SimpleClass C} (ha : a ∈ adjointClasses k C) :
    SimpleClass.dual k a ∈ adjointClasses k C := by
  have key (x y z : SimpleClass C) (h : fusionCoeff k x.out y.out z.out ≠ 0) :
      fusionCoeff k (SimpleClass.dual k y).out (SimpleClass.dual k x).out
        (SimpleClass.dual k z).out ≠ 0 := by
    obtain ⟨_⟩ := SimpleClass.nonempty_exactPairing_out_dual k x
    obtain ⟨_⟩ := SimpleClass.nonempty_exactPairing_out_dual k y
    obtain ⟨_⟩ := SimpleClass.nonempty_exactPairing_out_dual k z
    exact finrank_hom_dual_ne_zero k h
  change FusionClosure.IsAdjointLabel _ _ a at ha
  induction ha with
  | base h =>
    have h' := key _ _ _ h
    rw [SimpleClass.dual_dual] at h'
    exact .base h'
  | mul _ _ h ha hb => exact .mul hb ha (key _ _ _ h)

/-- The objects all of whose simple constituents have an adjoint class form a fusion subcategory. -/
theorem isThickMonoidal_adjointPart : IsThickMonoidal (adjointPart k C) := by
  have := IsFusion.simple_unit k C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  let i := e ≪≫ (λ_ (𝟙_ C)).symm
  have hi : i.hom ≠ 0 := fun h =>
    SimpleClass.id_out_ne_zero _ (by rw [← i.hom_inv_id, h, zero_comp])
  exact isThickMonoidal_ofSimpleClasses k _
    (adjointPart_tensor_of_exactPairing k (𝟙_ C) (𝟙_ C) _ ⟨i.hom, hi⟩)
    fun _ _ _ hi hj hl => .mul hi hj hl

/-- A right dual of an object all of whose simple constituents have an adjoint class is again such
an object. -/
theorem adjointPart_of_exactPairing {X Y : C} [ExactPairing X Y] (hX : adjointPart k C X) :
    adjointPart k C Y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  intro c hc
  obtain ⟨_⟩ := SimpleClass.nonempty_exactPairing_out_dual k c
  have h₁ : finrank k (c.out ⊗ X ⟶ 𝟙_ C) = finrank k (c.out ⟶ Y) :=
    (tensorRightHomLinearEquiv (k := k) c.out X Y (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl c.out) (λ_ Y)).finrank_eq
  have h₂ : finrank k ((SimpleClass.dual k c).out ⟶ X) = finrank k (𝟙_ C ⟶ c.out ⊗ X) :=
    (Linear.homCongr k (ρ_ _).symm (Iso.refl X)).finrank_eq.trans
      (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) c.out (SimpleClass.dual k c).out X).finrank_eq
  have h := dual_mem_adjointClasses k (hX (SimpleClass.dual k c) ((exists_hom_ne_zero_iff k _ X).2
    (h₂ ▸ finrank_hom_ne_zero_symm k (h₁ ▸ (exists_hom_ne_zero_iff k c Y).1 hc))))
  rwa [SimpleClass.dual_dual] at h

variable [RightRigidCategory C] [HasBinaryBiproducts C]

/-- **The adjoint subcategory.** An object of a fusion category over any field lies in
`CategoryTheory.MonoidalCategory.adjointSubcategory` if and only if the class of each simple object
with a nonzero morphism to it lies in `TensorCat.adjointClasses`. -/
theorem adjointSubcategory_iff (X : C) : adjointSubcategory C X ↔
    ∀ a : SimpleClass C, (∃ f : a.out ⟶ X, f ≠ 0) → a ∈ adjointClasses k C := by
  have hT := isThickMonoidal_adjointPart k (C := C)
  have := IsLocallyFinite.hasKernels k C
  constructor
  · intro hX
    refine hX (adjointPart k C) (ObjectProperty.prop_unit _)
      (fun hY hZ => (adjointPart k C).prop_tensor hY hZ)
      (fun {Y} hY => adjointPart_of_exactPairing k hY) ?_ ?_
      (fun hY hZ => hT.prop_biprod _ (BinaryBiproduct.isBilimit _ _) hY hZ)
      fun Y _ => adjointPart_tensor_of_exactPairing k Y Yᘁ
    · rintro Y Z f _ hZ a ⟨g, hg⟩
      exact hZ a ⟨g ≫ f, fun h0 => hg (by rw [← cancel_mono f, h0, zero_comp])⟩
    · intro Y Z f _ hY
      have := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k f
      exact (adjointPart k C).prop_of_retract ⟨section_ f, f, IsSplitEpi.id f⟩ hY
  · intro hX P h1 htensor _ hmono _ hsum hgen
    obtain ⟨hret, hbi⟩ := prop_closed_of_mono_epi P hmono hsum
    have : IsThickMonoidal P :=
      { prop_unit := h1
        prop_tensor := fun _ _ hY hZ => htensor hY hZ
        of_retract := hret.of_retract
        prop_biprod := hbi }
    have hP {c : SimpleClass C} {Z : C} (hZ : P Z) (h : finrank k (c.out ⟶ Z) ≠ 0) : P c.out := by
      obtain ⟨f, hf⟩ := (exists_hom_ne_zero_iff k c Z).2 h
      have := mono_of_nonzero_from_simple hf
      exact hmono f hZ
    refine IsThickMonoidal.prop_of_forall_out k P fun a ha => ?_
    refine FusionClosure.IsAdjointLabel.induction_le (D := fun l : SimpleClass C => P l.out)
      (fun i l hl => hP ?_ hl) (fun a b l ha hb hl => hP (htensor ha hb) hl)
      (hX a ((exists_hom_ne_zero_iff k a X).2 ha))
    obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k i (i.out)ᘁ
    exact hmono (whiskerLeftIso i.out e).hom (hgen i.out inferInstance)

/-- **The simple objects of the adjoint subcategory.** In a fusion category over any field the class
of a simple object `X` lies in `TensorCat.adjointClasses` if and only if `X` lies in
`CategoryTheory.MonoidalCategory.adjointSubcategory`. -/
theorem mem_adjointClasses_iff (X : C) [Simple X] :
    SimpleClass.mk X ∈ adjointClasses k C ↔ adjointSubcategory C X := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [adjointSubcategory_iff k]
  refine ⟨fun h a ⟨f, hf⟩ => ?_, fun h => h _ ⟨e.hom, fun h0 => ?_⟩⟩
  · have := isIso_of_hom_simple hf
    rwa [← SimpleClass.mk_out a, (SimpleClass.mk_eq_mk_iff a.out X).2 ⟨asIso f⟩]
  · exact SimpleClass.id_out_ne_zero _ (by rw [← e.hom_inv_id, h0, zero_comp])

end Published.Links.AdjointClasses
