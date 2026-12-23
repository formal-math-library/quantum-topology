/-
The loop coloured by the image of a Kirby colour.
-/
import Canon.Lemmas.HandleCalculus.Dichromatic.ImageSliding
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalFunctorDim
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.TwistPivotalDim
import Canon.QuantumInvariant.Dichromatic

/-!
# The loop coloured by the image of a Kirby colour

Let `F : C ⥤ D` be a linear pivotal functor from a spherical fusion category to a ribbon fusion
category. The loop coloured by `FΩ_C` around an object of `D` absorbs the double braiding with
every image `F X`; so around a simple object it is `dim Ω_C` if the object centralizes the image
of `F` and zero otherwise. This is the encirclement lemma of Bärenz and Barrett.

## Main results

* `HandleCalculus.rightPartialTrace_map_eq`: partial traces over the image of an object do not
  see whether its duals are carried by a pivotal functor or chosen in `D`.
* `HandleCalculus.imageLoop_whiskerRight_comp_monodromy`: the loop absorbs images.
* `HandleCalculus.imageLoop_eq_of_centralizer`, `HandleCalculus.imageLoop_eq_zero`: its values.
* `HandleCalculus.sum_scalarDim_mul_sPairing_obj`: the Hopf link with `FΩ_C`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits CategoryTheory.Semisimple TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

noncomputable section

namespace HandleCalculus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 D ≅ 𝟭 D} {hθ : IsTwist θ} {F : C ⥤ D} [F.Monoidal]

/-- For a pivotal functor, the duals carried from `C` and the duals of `D` twisted by `θ` give
the same partial traces over the image of an object. -/
theorem rightPartialTrace_map_eq (hF : letI : PivotalCategoryB D := twistPivotal θ hθ; IsPivotalFunctor F)
    (X : C) {V W : D} (g : V ⊗ F.obj X ⟶ W ⊗ F.obj X) :
    letI := PivotalCategoryB.leftDualPairing X
    letI := Functor.Monoidal.mapExactPairing F X (Xᘁ : C)
    letI := Functor.Monoidal.mapExactPairing F (Xᘁ : C) X
    Pivotal.rightPartialTrace (F.obj X) (F.obj (Xᘁ : C)) g =
      @Pivotal.rightPartialTrace D _ _ (F.obj X) (F.obj X)ᘁ _ (twistedPairing θ (F.obj X)) V W g := by
  let := PivotalCategoryB.leftDualPairing X
  let := Functor.Monoidal.mapExactPairing F X (Xᘁ : C)
  let := Functor.Monoidal.mapExactPairing F (Xᘁ : C) X
  let := twistedPairing θ (F.obj X)
  obtain ⟨φ, h₁, h₂⟩ := hF X
  suffices h : Pivotal.MatesAgree (F.obj X) ((F.obj X)ᘁ : D) (F.obj X) (F.obj (Xᘁ : C))
      (𝟙 (F.obj X)) from
    (@Pivotal.rightPartialTrace_eq_of_matesAgree D _ _ (F.obj X) (F.obj X)ᘁ (F.obj (Xᘁ : C))
      inferInstance (twistedPairing θ (F.obj X)) _ _ h _ _ g).symm
  have hr : Pivotal.rightMate (F.obj X) ((F.obj X)ᘁ : D) (F.obj X) (F.obj (Xᘁ : C)) (𝟙 _) = φ :=
    whiskerRight_comp_evaluation_injective <| by
      beta_reduce
      rw [Pivotal.rightMate_evaluation, MonoidalCategory.whiskerLeft_id, Category.id_comp, h₁]
      rfl
  have hl : Pivotal.leftMate (F.obj X) ((F.obj X)ᘁ : D) (F.obj X) (F.obj (Xᘁ : C)) (𝟙 _) = φ := by
    refine Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := F.obj X) ?_
    rw [Pivotal.leftMate_evaluation, id_whiskerRight, Category.id_comp, Pivotal.twistedSwap_evaluation]
    have hD : (letI : PivotalCategoryB D := twistPivotal θ hθ
        (PivotalCategoryB.pivotalIso (F.obj X)).hom) =
          θ.hom.app (F.obj X) ≫ drinfeldMorphism (F.obj X) := rfl
    rw [hD, comp_whiskerRight, Category.assoc] at h₂
    erw [drinfeldMorphism_whiskerRight_comp_evaluation] at h₂
    exact h₂.symm
  exact hr.trans hl.symm

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- The loop coloured by `FΩ_C = ∑ (dim X) FX` around an object of `D`, closed by the duals
twisted by `θ`. -/
def imageLoop (k : Type w) [Field k] [Linear k C] [Linear k D] (θ : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D)
    [Fintype (SimpleClass C)] (V : D) : V ⟶ V :=
  ∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out •
    @Pivotal.encircle D _ _ _ (F.obj b.out) (F.obj b.out)ᘁ _ (twistedPairing θ (F.obj b.out)) V

variable [IsAlgClosed k] [IsFusion k C] [F.Additive] [F.Linear k] [Fintype (SimpleClass C)]

/-- The loop coloured by `FΩ_C` absorbs the double braiding with the image of every object. -/
theorem imageLoop_whiskerRight_comp_monodromy [MonoidalPreadditive D] [MonoidalLinear k D]
    (hF : letI : PivotalCategoryB D := twistPivotal θ hθ; IsPivotalFunctor F) (U : C) (V : D) :
    imageLoop k θ F V ▷ F.obj U ≫ Pivotal.monodromy V (F.obj U) =
      imageLoop k θ F V ▷ F.obj U := by
  classical
  let := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let := fun b : SimpleClass C => PivotalCategoryB.leftDualPairing b.out
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have h := sum_encircle_map_whiskerRight_comp_monodromy F (fun b : SimpleClass C => b.out)
    (fun b => (b.outᘁ : C)) (fun b => PivotalCategoryB.scalarDim k b.out)
    (fun b => PivotalCategoryB.leftTrace_leftDualPairing_id k IsTensor.unit_end b.out)
    SimpleClass.homOrthogonal_out
    (fun b => exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k b.out).2)
    SimpleClass.id_out_ne_zero ⟨_, SimpleClass.nonempty_out_mk_iso (𝟙_ C)⟩
    (nonempty_decomposition_out k) U V
  have henc : ∀ b : SimpleClass C,
      (letI := Functor.Monoidal.mapExactPairing F b.out (b.outᘁ : C)
       letI := Functor.Monoidal.mapExactPairing F (b.outᘁ : C) b.out
       Pivotal.encircle (F.obj b.out) (F.obj (b.outᘁ : C)) V) =
      @Pivotal.encircle D _ _ _ (F.obj b.out) (F.obj b.out)ᘁ _
        (twistedPairing θ (F.obj b.out)) V :=
    fun b => rightPartialTrace_map_eq hF b.out _
  simp only [henc] at h
  exact h

variable [IsFusion k D]

omit [IsAlgClosed k] in
/-- Around an object that centralizes the image of `F` the loop coloured by `FΩ_C` is
`dim Ω_C`. -/
theorem imageLoop_eq_of_centralizer (hR : IsRibbon θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hR.1; IsPivotalFunctor F) {V : D}
    (hV : centralizer F.essImage V) :
    imageLoop k θ F V = Dichromatic.kirbyDim k C • 𝟙 V := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  rw [Dichromatic.kirbyDim, finsum_eq_sum_of_fintype, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  let := twistedPairing θ (F.obj b.out)
  have hm : Pivotal.monodromy V (F.obj b.out) = 𝟙 _ := hV _ (F.obj_mem_essImage b.out)
  let : PivotalCategoryB D := twistPivotal θ hR.1
  have hd : ribbonDim θ (F.obj b.out) = PivotalCategoryB.scalarDim k b.out • 𝟙 (𝟙_ D) := by
    rw [← hF.scalarDim_obj k IsTensor.unit_end
        (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := D))),
      hR.scalarDim_twistPivotal k]
    exact (endScalar_smul_id_eq IsTensor.unit_end _).symm
  have hr : Pivotal.encircle (F.obj b.out) ((F.obj b.out)ᘁ : D) V =
      PivotalCategoryB.scalarDim k b.out • 𝟙 V := by
    have ht : Pivotal.rightPartialTrace (F.obj b.out) ((F.obj b.out)ᘁ : D)
        (𝟙 (V ⊗ F.obj b.out)) =
          (ρ_ V).inv ≫ V ◁ Pivotal.rightTrace (F.obj b.out) ((F.obj b.out)ᘁ : D) (𝟙 _) ≫
            (ρ_ V).hom := by
      simp [Pivotal.rightPartialTrace, Pivotal.rightTrace]
    rw [Pivotal.encircle, hm, ht, ← ribbonTrace_eq_rightTrace, ← ribbonDim, hd]
    simp
  rw [hr, smul_smul, sq]

/-- Around a simple object that does not centralize the image of `F` the loop coloured by `FΩ_C`
vanishes. -/
theorem imageLoop_eq_zero (hF : letI : PivotalCategoryB D := twistPivotal θ hθ; IsPivotalFunctor F)
    {V : D} [Simple V] (hV : ¬ centralizer F.essImage V) : imageLoop k θ F V = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨r, hr⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsLocallyFinite.bijective_algebraMap_end k V).2 (imageLoop k θ F V)
  by_contra hne
  have hr0 : r ≠ 0 := fun h => hne (by rw [hr, h, zero_smul])
  refine hV fun Y hY => ?_
  obtain ⟨U, ⟨e⟩⟩ := hY
  refine Centralize.of_iso_right e ?_
  have h := imageLoop_whiskerRight_comp_monodromy (k := k) hF U V
  rw [hr, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp] at h
  exact smul_right_injective _ hr0 h

open Classical in
/-- The Hopf link with the colour `FΩ_C` on one component and a simple object on the other has
value `dim Ω_C` times the dimension of the object if the object centralizes the image, and zero
otherwise. -/
theorem sum_scalarDim_mul_sPairing_obj (hR : IsRibbon θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hR.1; IsPivotalFunctor F) (V : D) [Simple V] :
    ∑ b : SimpleClass C,
        PivotalCategoryB.scalarDim k b.out * endScalar k (sPairing θ V (F.obj b.out)) =
      if centralizer F.essImage V then Dichromatic.kirbyDim k C * ribbonScalarDim k θ V else 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  have key : ∑ b : SimpleClass C,
      PivotalCategoryB.scalarDim k b.out * endScalar k (sPairing θ V (F.obj b.out)) =
        endScalar k (ribbonTrace θ (imageLoop k θ F V)) := by
    rw [imageLoop, ribbonTrace_sum, endScalar_sum hu]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ribbonTrace_smul, endScalar_smul hu, ← sPairing_eq_ribbonTrace_encircle hR.1]
  rw [key]
  split_ifs with h
  · rw [imageLoop_eq_of_centralizer hR hF h, ribbonTrace_smul, endScalar_smul hu]
    rfl
  · rw [imageLoop_eq_zero hF h, ribbonTrace_zero, endScalar_zero]

end HandleCalculus

end
