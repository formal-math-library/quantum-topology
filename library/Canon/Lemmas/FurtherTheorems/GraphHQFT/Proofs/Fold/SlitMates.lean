/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightImage
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.BentMate
import Canon.Lemmas.TensorCat.GCentre.SegmentUnit

/-!
# Crossed morphisms of a slit at a cut

The colour of a slit is an induced object, and a cut of the slit is a part of the crossed object.
The mates of crossed morphisms from and to the colour of a slit are given on these parts by the
crossing and by the morphism at the middle of the arc.

## Main results

* `FurtherTheorems.GraphHQFT.rightMate_comp_cutPi`: morphisms from the colour of a slit.
* `FurtherTheorems.GraphHQFT.cutIota_comp_rightMate`: morphisms to the colour of a slit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison
open CategoryTheory.PivotalCategoryB (scalarDim leftDualPairing)
open _root_.StateSum (cutObj cutIota cutBlock)
open _root_.StateSum.Graded (IsLabelFamily Covers labelDeg isLabelFamily_label covers_label)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {E : Finset G}

/-- The objects of the labels of finitely many degrees. -/
abbrev finObj (R : Reps k γ) {E : Finset G} : R.FinLabel E → C :=
  _root_.StateSum.Graded.label R.S E

theorem finTraceDual_exactPairing (j : R.FinLabel E) :
    (R.finTraceDual j).exactPairing = HasRightDual.exact := by
  have key : ∀ {X Y : C} {p q : ExactPairing X Y},
      @ExactPairing.evaluation _ _ _ X Y p = @ExactPairing.evaluation _ _ _ X Y q →
        @ExactPairing.coevaluation _ _ _ X Y p = @ExactPairing.coevaluation _ _ _ X Y q →
          p = q := by
    intro X Y p q h h'
    cases p
    cases q
    cases h
    cases h'
    rfl
  refine key ?_ ?_
  · change (𝟙 _) ▷ _ ≫ _ = _
    simp
  · change _ ≫ _ ◁ (𝟙 _) = _
    simp

section Pi

variable {J : Type*} [Fintype J] {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, _root_.StateSum.TraceDual tr (S j) (S' j)) {deg : J → G} (hL : IsLabelFamily k γ deg S)
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

open scoped Classical in
/-- The projection onto a block is the map that the inclusions of blocks determine. -/
theorem cutPi_eq_of_comp (t : G × J × J) (hg : Covers γ deg S t.1) {j : J} (hj : deg j = t.1)
    {f : cutObj S S' R.S t ⟶ cutBlock S S' t.2.1 t.2.2 j}
    (h : ∀ i, deg i = t.1 → i ≠ j → cutIota S S' D R.isRepresentative hL.mem t i ≫ f = 0)
    (h' : cutIota S S' D R.isRepresentative hL.mem t j ≫ f = 𝟙 _) :
    cutPi S S' D R.isRepresentative hL.mem t j = f := by
  have hr : _root_.StateSum.IsResolution (Finset.univ.filter fun j => deg j = t.1)
      (fun j => cutIota S S' D R.isRepresentative hL.mem t j) :=
    _root_.StateSum.isResolution_cutIota D hL R.isRepresentative t hg
  rw [cutPi, dif_pos hr, if_pos hj]
  refine Eq.symm ((Category.id_comp f).symm.trans
    ((congrArg (· ≫ f) hr.choose_spec.2.2.symm).trans ?_))
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, h', Category.comp_id]
  · intro i hi hij
    rw [Category.assoc, h i (Finset.mem_filter.1 hi).2 hij, comp_zero]
  · exact fun hj' => (hj' (by simpa using hj)).elim

end Pi

variable [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

open scoped Classical in
/-- The inclusion of the block of a label. -/
theorem cutIota_label (j hi lo : R.FinLabel E) :
    cutIota (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) R.isRepresentative
      (deg := labelDeg E) (isLabelFamily_label R.isRepresentative E).mem (j.1.1, hi, lo) j =
        inj (R.S j.1) (duals (R.S j.1)) _ j.2 := by
  rw [cutIota, dif_pos rfl, finTraceDual_exactPairing]
  exact segIota_family _ _ _

open scoped Classical in
/-- The projection onto the block of a label. -/
theorem cutPi_label (j hi lo : R.FinLabel E) :
    cutPi (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) R.isRepresentative
      (deg := labelDeg E) (isLabelFamily_label R.isRepresentative E).mem (j.1.1, hi, lo) j =
        prj (R.S j.1) (duals (R.S j.1)) _ j.2 := by
  refine cutPi_eq_of_comp R (fun j => R.finTraceDual j) (isLabelFamily_label R.isRepresentative E)
    (j.1.1, hi, lo) (covers_label R.isRepresentative E j.1.2) rfl ?_ ?_
  · rintro ⟨⟨g, hg⟩, i⟩ h hij
    obtain ⟨⟨g', hg'⟩, j⟩ := j
    obtain rfl : g = g' := h
    rw [cutIota_label R ⟨⟨g, hg⟩, i⟩]
    exact biproduct.ι_π_ne _ fun h : i = j => hij (h ▸ rfl)
  · rw [cutIota_label]
    exact biproduct.ι_π_self _ _

variable {ι : Type} (hi lo : ι → R.FinLabel E) (hγ : γ.IsGFusion k)

/-- The object of a slit. -/
abbrev finColour (a : ι) : C :=
  finObj R (lo a) ⊗ (finObj R (hi a))ᘁ

/-- The pairing of the induced object of a slit with that of the slit read backwards. -/
abbrev finInducedPairing (g : G) (a : ι) :=
  inducedPairing (R := R.S) (fun j => R.finTraceDual (F := E) j) hi lo
    (scalarDim_reps_ne_zero hγ R) g a

open scoped Classical in
/-- The projection onto the block at a cut is a weighted mate. -/
theorem cutPi_eq_smul_rightMate (a : ι) {g : G} (j : R.FinLabel E) (e : j.1.1 = g) :
    letI := colourPairing (fun j => R.finTraceDual (F := E) j) hi lo a
    letI := finInducedPairing R hi lo hγ g a
    cutPi (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) R.isRepresentative
        (deg := labelDeg E) (isLabelFamily_label R.isRepresentative E).mem (g, hi a, lo a) j =
      scalarDim k (finObj R j) •
        rightMate _ _ (indObj (R.S g) (duals (R.S g)) (finColour R hi lo a))
          (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (g, hi a, lo a))
          (segIota (R.isRepresentative g) (finColour R hi lo a) (finObj R j)
            (e ▸ (isLabelFamily_label R.isRepresentative E).mem j) (finObj R j)ᘁ) := by
  subst e
  let _ := colourPairing (fun j => R.finTraceDual (F := E) j) hi lo a
  let _ := finInducedPairing R hi lo hγ j.1.1 a
  rw [cutPi_label R j (hi a) (lo a)]
  refine Eq.trans ?_ (congrArg (fun f => _ • rightMate _ _ _ _ f) (segIota_family _ _ _).symm)
  refine Eq.trans ?_ (congrArg (_ • ·) (rightMate_biproduct_ι
    (summand (R.S j.1) (duals (R.S j.1)) (finObj R (lo a) ⊗ (finObj R (hi a))ᘁ))
    (summand (R.S j.1) (duals (R.S j.1)) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ))
    (fun i => (scalarDim k (R.S j.1 i))⁻¹) rfl j.2).symm)
  rw [smul_smul, mul_inv_cancel₀ (scalarDim_reps_ne_zero hγ R _ _), one_smul]

section Strand

variable (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

/-- The pairing of a strand with the induced object of its slit. -/
abbrev finStrandPairing (s : G × ι) :=
  strandPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual (F := E) j) hi lo
    (scalarDim_reps_ne_zero hγ R) s

variable {hi lo} {g : G} {a : ι} {V : γ.GCentre}

open scoped Classical in
/-- **A crossed morphism from the colour of a slit, on the block at a cut.** -/
theorem rightMate_comp_cutPi {q : finSlit R E hi lo a ⟶ V}
    {h : (cr g (finSlit R E hi lo a)).pt ⟶ (cr g V).pt}
    (H : (cr g (finSlit R E hi lo a)).IsOver (cr g V) q h) (N N₁ : C)
    [ExactPairing (cr g V).pt.1 N] [ExactPairing V.1 N₁] (j : R.FinLabel E) (e : j.1.1 = g⁻¹)
    (hj : γ.component g (finObj R j)ᘁ) :
    letI := colourPairing (fun j => R.finTraceDual (F := E) j) hi lo a
    letI := finStrandPairing R hi lo hγ cr (g, a)
    rightMate (cr g (finSlit R E hi lo a)).pt.1
          (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a)))
          (cr g V).pt.1 N h.f ≫
        cutPi (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) R.isRepresentative
          (deg := labelDeg E) (isLabelFamily_label R.isRepresentative E).mem
          (dualSlit hi lo (g, a)) j =
      scalarDim k (finObj R j) • ((λ_ N).inv ≫ η_ (finObj R j)ᘁ (finObj R j) ▷ N ≫ (α_ _ _ _).hom ≫
        (finObj R j)ᘁ ◁ (rightMate ((finObj R j)ᘁ ⊗ V.1) (N₁ ⊗ finObj R j)
            ((cr g V).pt.1 ⊗ (finObj R j)ᘁ) (finObj R j ⊗ N) ((cr g V).e _ hj).hom ≫
          rightMate (finColour R hi lo a) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ) V.1 N₁
            (indUnit (R.isRepresentative 1) _ ≫ q.f) ▷ finObj R j)) := by
  let _ := colourPairing (fun j => R.finTraceDual (F := E) j) hi lo a
  let _ := finStrandPairing R hi lo hγ cr (g, a)
  let _ := finInducedPairing R hi lo hγ g⁻¹ a
  have h₁ := cutPi_eq_smul_rightMate R hi lo hγ a j e
  have h₂ := segIota_comp_of_isOver R.isRepresentative hγ.anchor cr _ H (finObj R j) (finObj R j)ᘁ
    (e ▸ (isLabelFamily_label R.isRepresentative E).mem j) hj
  have h₃ := rightMate_inducedCrossingIso R.isRepresentative hγ.anchor cr
    (fun j => R.finTraceDual (F := E) j) hi lo (scalarDim_reps_ne_zero hγ R) (g, a)
  refine (congrArg (_ ≫ ·) h₁).trans ?_
  rw [Linear.comp_smul]
  refine congrArg (_ • ·) ?_
  set Φ := inducedCrossingIso R.isRepresentative hγ.anchor cr g (finColour R hi lo a)
  have h₄ : rightMate (cr g (finSlit R E hi lo a)).pt.1
      (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a))) (cr g V).pt.1 N h.f =
      rightMate (indObj (R.S g⁻¹) (duals (R.S g⁻¹)) (finColour R hi lo a))
        (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a))) (cr g V).pt.1 N
        (Φ.inv ≫ h.f) := by
    refine (congrArg (rightMate _ _ _ _) (Iso.hom_inv_id_assoc Φ h.f).symm).trans ?_
    exact (rightMate_comp
      (Y' := cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a)))
      Φ.hom (Φ.inv ≫ h.f)).trans ((congrArg (_ ≫ ·) h₃).trans (Category.comp_id _))
  rw [h₄]
  refine (rightMate_comp _ _).symm.trans ((congrArg (rightMate _ _ _ _) h₂).trans ?_)
  refine Eq.trans ?_ ((rightMate_summand_bent (finColour R hi lo a)
    (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ) (cr g V).pt.1 N (finObj R j) (finObj R j)ᘁ
    ((finObj R j)ᘁ ◁ (indUnit (R.isRepresentative 1) _ ≫ q.f) ≫ ((cr g V).e _ hj).hom)).trans ?_)
  · refine congrArg (rightMate _ _ _ _) ?_
    simp only [monoidalComp]
    monoidal
  · rw [rightMate_comp (Y' := N₁ ⊗ finObj R j), rightMate_whiskerLeft]

open scoped Classical in
/-- **A crossed morphism to the colour of a slit, on the block at a cut.** -/
theorem cutIota_comp_rightMate {p : V ⟶ finSlit R E hi lo a}
    {h : (cr g V).pt ⟶ (cr g (finSlit R E hi lo a)).pt}
    (H : (cr g V).IsOver (cr g (finSlit R E hi lo a)) p h) (N N₁ : C)
    [ExactPairing (cr g V).pt.1 N] [ExactPairing V.1 N₁] (j : R.FinLabel E) (e : j.1.1 = g⁻¹)
    (hj : γ.component g (finObj R j)ᘁ) :
    letI := finStrandPairing R hi lo hγ cr (g, a)
    letI := finInducedPairing R hi lo hγ 1 a
    cutIota (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) R.isRepresentative
          (deg := labelDeg E) (isLabelFamily_label R.isRepresentative E).mem
          (dualSlit hi lo (g, a)) j ≫
        rightMate (cr g V).pt.1 N (cr g (finSlit R E hi lo a)).pt.1
          (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a))) h.f =
      (finObj R j)ᘁ ◁ ((indUnit (R.isRepresentative 1) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ) ≫
          rightMate V.1 N₁ (indObj (R.S 1) (duals (R.S 1)) (finColour R hi lo a))
            (indObj (R.S 1) (duals (R.S 1)) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ)) p.f) ▷
              finObj R j ≫
          rightMate ((cr g V).pt.1 ⊗ (finObj R j)ᘁ) (finObj R j ⊗ N) ((finObj R j)ᘁ ⊗ V.1)
            (N₁ ⊗ finObj R j) ((cr g V).e _ hj).inv) ≫
        (α_ _ _ _).inv ≫ ε_ (finObj R j) (finObj R j)ᘁ ▷ N ≫ (λ_ N).hom := by
  let _ := colourPairing (fun j => R.finTraceDual (F := E) j) hi lo a
  let _ := finStrandPairing R hi lo hγ cr (g, a)
  let _ := finInducedPairing R hi lo hγ 1 a
  let _ := finInducedPairing R hi lo hγ g⁻¹ a
  have h₂ := segIota_comp_rightMate R.isRepresentative hγ.anchor cr (finColour R hi lo a)
    (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ) (d := fun g i => scalarDim k (R.S g i))
    (fun g i => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end _)
    (scalarDim_reps_ne_zero hγ R) H N₁ N (finObj R j)ᘁ (finObj R j) (finObj R j)ᘁ hj
    (e ▸ (isLabelFamily_label R.isRepresentative E).mem j)
  have h₃ := rightMate_inducedCrossingIso R.isRepresentative hγ.anchor cr
    (fun j => R.finTraceDual (F := E) j) hi lo (scalarDim_reps_ne_zero hγ R) (g, a)
  set Φ := inducedCrossingIso R.isRepresentative hγ.anchor cr g (finColour R hi lo a)
  have h₄ : rightMate (cr g V).pt.1 N (cr g (finSlit R E hi lo a)).pt.1
      (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a))) h.f =
      rightMate (cr g V).pt.1 N (indObj (R.S g⁻¹) (duals (R.S g⁻¹)) (finColour R hi lo a))
        (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a))) (h.f ≫ Φ.hom) :=
    ((rightMate_comp (Y' := cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a)))
      h.f Φ.hom).trans ((congrArg (· ≫ _) h₃).trans (Category.id_comp _))).symm
  rw [h₄, cutIota, dif_pos e, finTraceDual_exactPairing]
  refine h₂.trans ?_
  simp only [monoidalComp]
  monoidal

end Strand

end FurtherTheorems.GraphHQFT

end
