/-
The simple graded objects over an Ising category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.CoverImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.GradedLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Labelling
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.IsingPair

/-!
# The simple graded objects over an Ising category

Let the endomorphisms of the unit of a fusion 2-category be an Ising category, with its charges as
steps between the elements of a group `K` with a central involution. The simple objects that are
graded by `K` are the units labelled in `K`.

* `FurtherProofs.EmergentFermions.labels_eq`: there are no 2-morphisms between different labels.
* `FurtherProofs.EmergentFermions.exists_equivalence_labelled`: the simple graded objects.
-/

universe w w₁ v u v' u'

open CategoryTheory Bicategory Limits HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Labels

variable {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]
  {F : FermionLines E} {K : Type w} [Group K] {c : CentralInvolution K}
  {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M} [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear ℂ (a ⟶ b)]
  {Φ : E ⥤ EndMonoidal MC.tensorUnit.unit} [Φ.Monoidal] [Φ.Additive] [Φ.IsEquivalence]

omit [∀ a b : M, Linear ℂ (a ⟶ b)] in
/-- A nonzero step to a label starts at one label only. -/
theorem label_eq_of_isStep {k k' l : K} {S : EndMonoidal MC.tensorUnit.unit} (hS : ¬IsZero S)
    (h : ((F.steps c).map Φ).IsStep k l S) (h' : ((F.steps c).map Φ).IsStep k' l S) : k = k' := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := h
  obtain ⟨Z', hZ', ⟨e'⟩⟩ := h'
  have hZ₀ : ¬IsZero Z := fun h0 => hS ((Φ.map_isZero h0).of_iso e.symm)
  have hZ₀' : ¬IsZero Z' := fun h0 => hS ((Φ.map_isZero h0).of_iso e'.symm)
  obtain ⟨a, ha, hl⟩ := hZ.resolve_left hZ₀
  obtain ⟨b, hb, hl'⟩ := hZ'.resolve_left hZ₀'
  obtain rfl := ha.eq (hb.of_retract (.ofIso (Φ.preimageIso (e ≪≫ e'.symm)))) hZ₀
  rw [← c.shift_zero k, ← CharTwo.add_self_eq_zero a, ← c.shift_shift, ← hl, hl', c.shift_shift,
    CharTwo.add_self_eq_zero, c.shift_zero]

open MonoidalCategory in
omit [∀ a b : M, Linear ℂ (a ⟶ b)] [Φ.Additive] in
/-- The fermion and the object of charge one as 1-endomorphisms of the unit. -/
theorem exists_isIsingPair [TensorCat.IsFusion ℂ E] (hF : F.IsIsing) :
    ∃ σ : E, F.HasCharge 1 σ ∧ IsIsingPair (B := M) (Φ.obj (F.line 1)) (Φ.obj σ) := by
  obtain ⟨σ, hσ, hσ₁, h⟩ := hF
  have hE := TensorCat.simple_unit_of_isSemisimple ℂ (C := E)
  have hp := F.simple_line 1
  have e : F.line 1 ⊗ F.line 1 ≅ 𝟙_ E := F.mul (CharTwo.add_self_eq_zero 1) ≪≫ F.unit.symm
  refine ⟨σ, hσ₁, ⟨⟨?_⟩, ⟨fun f => ?_⟩, ?_, ?_, ?_, fun f hf => ?_⟩⟩
  · exact Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso e ≪≫ (Functor.Monoidal.εIso Φ).symm
  · exact F.isEmpty_iso.false (Φ.preimageIso (f ≪≫ Functor.Monoidal.εIso Φ))
  · exact simple_obj Φ (F.line 1)
  · exact simple_obj Φ σ
  · have := isEquivalence_tensorLeft_of_tensorIso e e
    have hs : Simple (F.line 1 ⊗ σ) := simple_obj (tensorLeft (F.line 1)) σ
    obtain ⟨a, ⟨i⟩⟩ | ⟨⟨i⟩⟩ := h _ hs
    · refine absurd (((F.hasCharge_line 1).tensor hσ₁).eq
        ((F.hasCharge_line a).of_retract (.ofIso i)) (Simple.not_isZero _)) (by simp)
    · exact ⟨Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (β_ σ (F.line 1) ≪≫ i)⟩
  · have : Simple (Φ.objPreimage f) := by
      have : Simple (Φ.obj (Φ.objPreimage f)) := Simple.of_iso (Φ.objObjPreimageIso f)
      exact (simple_obj_iff Φ _).1 this
    obtain ⟨a, ⟨i⟩⟩ | ⟨⟨i⟩⟩ := h _ this
    · obtain rfl | rfl := bit_cases a
      · exact .inl ⟨(Φ.objObjPreimageIso f).symm ≪≫ Φ.mapIso (i ≪≫ F.unit.symm) ≪≫
          (Functor.Monoidal.εIso Φ).symm⟩
      · exact .inr (.inl ⟨(Φ.objObjPreimageIso f).symm ≪≫ Φ.mapIso i⟩)
    · exact .inr (.inr ⟨(Φ.objObjPreimageIso f).symm ≪≫ Φ.mapIso i⟩)

omit [∀ a b : M, Linear ℂ (a ⟶ b)] [Φ.Additive] in
/-- Simple 1-endomorphisms of the unit are steps to every label. -/
theorem exists_isStep_of_simple (hF : F.IsIsing) (k : K) (S : EndMonoidal MC.tensorUnit.unit)
    [Simple S] : ∃ k', ((F.steps c).map Φ).IsStep k' k S := by
  have : Simple (Φ.obj (Φ.objPreimage S)) := Simple.of_iso (Φ.objObjPreimageIso S)
  obtain ⟨e, he⟩ : ∃ e, F.HasCharge e (Φ.objPreimage S) := by
    obtain ⟨σ, -, hσ, h⟩ := hF
    obtain ⟨a, ⟨i⟩⟩ | ⟨⟨i⟩⟩ := h _ ((simple_obj_iff Φ _).1 this)
    · exact ⟨0, (F.hasCharge_line a).of_retract (.ofIso i)⟩
    · exact ⟨1, hσ.of_retract (.ofIso i)⟩
  exact ⟨c.shift e k, _, .inr ⟨e, he, by
    rw [c.shift_shift, CharTwo.add_self_eq_zero, c.shift_zero]⟩, ⟨Φ.objObjPreimageIso S⟩⟩

variable [((F.steps c).map Φ).IsAdditive] (hC : IsFusionTwoCategory ℂ MC)
  {X : (graded ((F.steps c).map Φ) hC.isLinear).Obj}

include hC in
/-- 1-morphisms from units with different labels have no nonzero 2-morphisms. -/
theorem labels_eq {k k' : K} {u u' : MC.tensorUnit.unit ⟶ X.obj}
    (hu : GradedMark.Mem (GradedMark.unit _ k) X.mark u)
    (hu' : GradedMark.Mem (GradedMark.unit _ k') X.mark u') {t : u ⟶ u'} (ht : t ≠ 0) : k = k' := by
  have := hC.isLinear.toLocallyLinear
  have (a b : M) : IsSemisimpleCategory (a ⟶ b) :=
    (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1
  obtain ⟨adj, σ, hσ⟩ := X.mark.exists_adjunctions
  let d : ObjectCover (fun _ : Unit => MC.tensorUnit.unit) X.obj :=
    { index := X.mark.index
      fintype := X.mark.fintype
      obj := fun _ => ()
      point := X.mark.point
      back := X.mark.back
      sec := σ
      ret := fun i => (adj i).counit }
  obtain ⟨j, hj⟩ : ∃ j, t ▷ X.mark.back j ≠ 0 := by
    by_contra hc
    push Not at hc
    refine ht (d.hom_ext_back (k := ℂ) hσ fun i => (hc i).trans ?_)
    have := HigherFusion.postcomp_additive ℂ MC.tensorUnit.unit (X.mark.back i)
    exact ((postcomp MC.tensorUnit.unit (X.mark.back i)).map_zero u u').symm
  obtain ⟨S, hS, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero hj
  have hι₀ : ι ≠ 0 := fun h => hι (by rw [h, zero_comp])
  obtain ⟨r, hr⟩ := exists_retraction_of_simple hι₀
  obtain ⟨r', hr'⟩ := exists_retraction_of_simple hι
  exact label_eq_of_isStep (Simple.not_isZero S)
    (GradedMark.isStep_of_retract
      ((⟨ι, r, hr⟩ : Retract S _).trans (.ofIso (λ_ _).symm)) (hu () j))
    (GradedMark.isStep_of_retract
      ((⟨_, r', hr'⟩ : Retract S _).trans (.ofIso (λ_ _).symm)) (hu' () j))

omit [Φ.Additive] [Φ.IsEquivalence] in
include hC in
/-- Retracts of 1-morphisms that are read as steps are read as steps. -/
theorem mem_of_retract {a b : M} {s : GradedMark ((F.steps c).map Φ) a}
    {t : GradedMark ((F.steps c).map Φ) b} {f g : a ⟶ b} (r : Retract g f)
    (h : GradedMark.Mem s t f) : GradedMark.Mem s t g :=
  GradedMark.mem_of_sum hC.isLinear (J := Unit) (fun _ => r.i) (fun _ => r.r) (by simp) fun _ => h

omit [Φ.Additive] [Φ.IsEquivalence] in
include hC in
/-- Composites with steps are read as steps from other labels. -/
theorem step_mem {k k' : K} {S : EndMonoidal MC.tensorUnit.unit} {u : MC.tensorUnit.unit ⟶ X.obj}
    (hS : ((F.steps c).map Φ).IsStep k' k S) (hu : GradedMark.Mem (GradedMark.unit _ k) X.mark u) :
    GradedMark.Mem (GradedMark.unit _ k') X.mark
      ((show MC.tensorUnit.unit ⟶ MC.tensorUnit.unit from S) ≫ u) :=
  GradedMark.comp_mem hC.isLinear (s := GradedMark.unit _ k') (t := GradedMark.unit _ k)
    (fun _ _ => GradedMark.isStep_of_homMk_eq hS (Ho.homMk_congr (λ_ _ ≪≫ ρ_ _))) hu

/-- An equivalence from a labelled unit below is one of graded objects. -/
theorem nonempty_equivalence_labelled [TensorCat.IsFusion ℂ E] (hF : F.IsIsing) {k : K}
    {v : MC.tensorUnit.unit ⟶ X.obj} (hv : GradedMark.Mem (GradedMark.unit _ k) X.mark v)
    (he : IsEquivalence v) :
    Nonempty (Bicategory.Equivalence X (labelled hC.isLinear (F.steps c) Φ k)) := by
  have := hC.isLinear.toLocallyLinear
  have hB := hC.isFiniteSemisimpleTwoCategory
  have (a b : M) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have := hC.simple_unit
  obtain ⟨w, ⟨η⟩, ⟨ε⟩⟩ := he
  have hw : GradedMark.Mem X.mark (GradedMark.unit _ k) w := fun j _ => by
    refine GradedMark.isStep_of_homMk_eq (p := X.mark.point j ≫ w) ?_
      (Ho.homMk_congr (whiskerLeftIso _ (ρ_ w)))
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (X.mark.point j ≫ w)
    refine StepRelation.IsAdditive.of_sum (Y := S) (fun i => e.inv ≫ b.π i)
      (fun i => b.ι i ≫ e.hom) ?_ fun i => ?_
    · have key := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key
    · have := hS i
      obtain ⟨k', hk'⟩ : ∃ k', ((F.steps c).map Φ).IsStep k' k (S i) :=
        exists_isStep_of_simple hF k (S i)
      let r : Retract (S i) (X.mark.point j ≫ w) := ⟨b.ι i ≫ e.hom, e.inv ≫ b.π i, by simp⟩
      let r' : Retract (S i ≫ v) (X.mark.point j) :=
        (r.map (postcomp MC.tensorUnit.unit v)).trans
          (.ofIso (α_ _ _ _ ≪≫ whiskerLeftIso _ ε ≪≫ ρ_ _))
      have hv₀ : ¬IsZero v := fun h =>
        Simple.not_isZero (𝟙 MC.tensorUnit.unit) ((isZero_comp_left ℂ h w).of_iso η)
      have hne := not_isZero_comp hB (Simple.not_isZero (S i)) hv₀
      obtain rfl := labels_eq hC (step_mem hC hk' hv) (gradedPoint hC.isLinear X j).mem (t := r'.i)
        fun h0 => hne ((IsZero.iff_id_eq_zero _).2 (by
          rw [← r'.retract, h0]; exact zero_comp))
      exact hk'
  exact ⟨.mkOfAdjointifyCounit (f := (⟨w, hw⟩ : X ⟶ labelled hC.isLinear (F.steps c) Φ k))
    (g := (⟨v, hv⟩ : labelled hC.isLinear (F.steps c) Φ k ⟶ X))
    (Restriction.iso ε.symm) (Restriction.iso η.symm)⟩

end Labels

variable {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [TensorCat.IsFusion ℂ E]
  (F : FermionLines E) {K : Type w} [Group K] (c : CentralInvolution K)
  {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M} [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear ℂ (a ⟶ b)] (hC : IsFusionTwoCategory ℂ MC)
  (Φ : E ⥤ EndMonoidal MC.tensorUnit.unit) [Φ.Monoidal] [Φ.Additive] [Φ.IsEquivalence]
  [((F.steps c).map Φ).IsAdditive]

/-- **Over an Ising category the simple graded objects are the labelled units.** -/
theorem exists_equivalence_labelled (hF : F.IsIsing) (hc : c.elt ≠ 1)
    (X : (graded ((F.steps c).map Φ) hC.isLinear).Obj) (hX : Simple (𝟙 X)) :
    ∃ x : K, Nonempty (Bicategory.Equivalence X (labelled hC.isLinear (F.steps c) Φ x)) := by
  have := hC.isLinear.toLocallyLinear
  have hB := hC.isFiniteSemisimpleTwoCategory
  have (a b : M) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have hX' : Simple (𝟙 X.obj) := (HigherFusion.Reduction.simple_iff_of_closed
    (Restriction.homForget X X) (fun f g r => ⟨⟨g, mem_of_retract hC r f.mem⟩, ⟨Iso.refl _⟩⟩)
      (𝟙 X)).2 hX
  have := hC.simple_unit
  obtain ⟨i, hi⟩ : ∃ i, ¬IsZero (X.mark.point i) := by
    by_contra hc
    push Not at hc
    obtain ⟨adj, σ, hσ⟩ := X.mark.exists_adjunctions
    refine id_nonzero (𝟙 X.obj) (hσ.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    rw [(isZero_comp_right ℂ (X.mark.back i) (hc i)).eq_of_tgt (σ i) 0, zero_comp]
  obtain ⟨u, hu, ⟨R⟩⟩ := exists_simple_retract hi
  have hu' : GradedMark.Mem (GradedMark.unit _ (X.mark.label i)) X.mark u :=
    mem_of_retract hC R (gradedPoint hC.isLinear X i).mem
  obtain ⟨σ, hσ, h⟩ := exists_isIsingPair (Φ := Φ) hF
  have hs (k : K) : ((F.steps c).map Φ).IsStep (c.elt * k) k (Φ.obj σ) :=
    ⟨σ, .inr ⟨1, hσ, by rw [c.shift_one, ← mul_assoc, c.mul_self, one_mul]⟩, ⟨Iso.refl _⟩⟩
  have hne (k : K) : c.elt * k ≠ k := fun h => hc (mul_eq_right.1 h)
  obtain he | ⟨v, he, ⟨R'⟩⟩ := h.exists_isEquivalence hB u
    (fun t => by_contra fun ht => hne _ (labels_eq hC (step_mem hC (hs _) hu') hu' ht))
    (fun t => by_contra fun ht => hne _ (labels_eq hC
      (step_mem hC (hs _) (step_mem hC (hs _) hu')) (step_mem hC (hs _) hu') ht))
  · exact ⟨_, nonempty_equivalence_labelled hC hF hu' he⟩
  · exact ⟨_, nonempty_equivalence_labelled hC hF
      (mem_of_retract hC R' (step_mem hC (hs _) hu')) he⟩

end FurtherProofs.EmergentFermions
