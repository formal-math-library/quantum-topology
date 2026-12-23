/-
The Drinfeld centre of a fusion category, unit not necessarily simple, and its transparent objects.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.DrinfeldCenter.MultifusionCentre
import Canon.Lemmas.DrinfeldCenter.MultifusionRegular
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreTransparent
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# The centre of a fusion category and its transparent objects

* `HigherFusion.IsCentreOf.isMultifusion`, `HigherFusion.IsCentreOf.not_isZero_unit`: a centre of a
  fusion category in the sense of Freed and Teleman is multifusion and not zero.
* `HigherFusion.IsCentreOf.exists_ne_zero_of_transparent`: its transparent simple objects occur in
  the unit object.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace HigherFusion.IsCentreOf

open TensorCat

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- The centre of a fusion category, unit not necessarily simple, is multifusion. -/
theorem isMultifusion (h : IsCentreOf B Φ) (hΦ : IsFusionCat Φ) : IsMultifusion ℂ B := by
  have := hΦ.1
  obtain ⟨F, _, hF, hE⟩ := h
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Φ.carrier)
  exact IsTensorEquivalent.isMultifusion (IsTensorEquivalent.symm ⟨F, inferInstance, hF, hE⟩)

/-- The centre of a fusion category, unit not necessarily simple, is not zero. -/
theorem not_isZero_unit (h : IsCentreOf B Φ) (hΦ : IsFusionCat Φ) : ¬ IsZero (𝟙_ B) := fun hz => by
  obtain ⟨F, _, hF, -⟩ := h
  have := hF.1
  have hz' := (F.map_isZero hz).of_iso (Functor.Monoidal.εIso F)
  exact hΦ.2 ((IsZero.iff_id_eq_zero _).2 (((DrinfeldCenter.forget _).map_id _).symm.trans
    ((congrArg _ (hz'.eq_of_src (𝟙 _) 0)).trans (DrinfeldCenter.forget_map_zero _ _))))

/-- A transparent simple object in the centre of a fusion category, unit not necessarily simple,
occurs in the unit object. -/
theorem exists_ne_zero_of_transparent (h : IsCentreOf B Φ) (hΦ : IsFusionCat Φ) (X : B)
    (hX : Simple X) (hM : mugerCenter B X) : ∃ f : X ⟶ 𝟙_ B, f ≠ 0 := by
  have := hΦ.1
  obtain ⟨F, _, hF, hE⟩ := h
  have := hF.1
  have hFX : Simple (F.obj X) := (BraidRep.simple_map_iff F X).2 hX
  obtain ⟨f, hf⟩ := TensorCat.exists_hom_unit_ne_zero_of_mugerCenter ℂ
    (mugerCenter_map_of_essSurj F hM) (Simple.not_isZero _)
  refine ⟨F.preimage (f ≫ (Functor.Monoidal.εIso F).hom), fun h0 => hf ?_⟩
  have h1 := congrArg F.map h0
  rw [F.map_preimage, F.map_zero] at h1
  rwa [← cancel_mono (Functor.Monoidal.εIso F).hom, zero_comp]

end HigherFusion.IsCentreOf
