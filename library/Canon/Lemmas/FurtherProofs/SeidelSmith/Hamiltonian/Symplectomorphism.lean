/-
Composites and inverses of exact symplectomorphisms.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.AmbientHamiltonian

/-!
# Exact symplectomorphisms of a submanifold

The exact symplectomorphisms of a symplectic submanifold can be composed and inverted, and only
their values on the submanifold matter.

## Main results

* `EmbeddedKahler.fderivWithin_mem_tangent`: derivatives of maps of a subset keep its tangent
  spaces.
* `EmbeddedKahler.IsExactSymplectomorphism.comp`: composites.
* `EmbeddedKahler.IsExactSymplectomorphism.exists_symm`: inverses.
* `EmbeddedKahler.IsExactSymplectomorphism.congr`: maps that agree on the submanifold.
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E} {f g : E → E}

/-- The derivative of a map of a subset to itself carries tangent vectors to tangent vectors. -/
theorem fderivWithin_mem_tangent {y v : E} (hf : DifferentiableWithinAt ℝ f Y y)
    (hY : MapsTo f Y Y) (hv : v ∈ tangent Y y) : fderivWithin ℝ f Y y v ∈ tangent Y (f y) := by
  have h : tangent Y y ≤ (tangent Y (f y)).comap (fderivWithin ℝ f Y y).toLinearMap :=
    Submodule.span_le.2 fun w hw => Submodule.subset_span
      (tangentConeAt_mono hY.image_subset (hf.hasFDerivWithinAt.mapsTo_tangent_cone hw))
  exact h hv

namespace IsExactSymplectomorphism

/-- An exact symplectomorphism has a smooth inverse that maps the submanifold to itself. -/
theorem exists_mapsTo_inverse (hf : IsExactSymplectomorphism Y f) :
    ∃ g : E → E, MapsTo g Y Y ∧ InvOn g f Y Y ∧ ContDiffOn ℝ ∞ g Y := by
  obtain ⟨g, hinv, hg⟩ := hf.exists_inverse
  refine ⟨g, fun z hz => ?_, hinv, hg⟩
  obtain ⟨y, hy, rfl⟩ := hf.bijOn.surjOn hz
  rwa [hinv.1 hy]

/-- Composites of exact symplectomorphisms are exact symplectomorphisms. -/
theorem comp (hg : IsExactSymplectomorphism Y g) (hf : IsExactSymplectomorphism Y f) :
    IsExactSymplectomorphism Y (g ∘ f) := by
  obtain ⟨f', hfY', hf', hfs'⟩ := hf.exists_mapsTo_inverse
  obtain ⟨g', hgY', hg', hgs'⟩ := hg.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  obtain ⟨l, hl, hlg⟩ := hg.exists_primitive
  have hfY := hf.bijOn.mapsTo
  have hfd := hf.contDiffOn.differentiableOn (by simp)
  have hgd := hg.contDiffOn.differentiableOn (by simp)
  have hft : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ f Y y v ∈ tangent Y (f y) :=
    fun y hy v => fderivWithin_mem_tangent (hfd y hy) hfY
  have hd : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ (g ∘ f) Y y v =
      fderivWithin ℝ g Y (f y) (fderivWithin ℝ f Y y v) := fun y hy v hv =>
    fderivWithin_eq_of_mem_tangent
      ((hgd _ (hfY hy)).hasFDerivWithinAt.comp y (hfd y hy).hasFDerivWithinAt hfY) hv
  refine ⟨hf.isSymplecticSubmanifold, hg.contDiffOn.comp hf.contDiffOn hfY,
    ⟨f' ∘ g', hf'.comp hg' hfY hgY', hfs'.comp hgs' hgY'⟩, fun y hy v hv w hw => ?_,
    ⟨fun y => l (f y) + k y, (hl.comp hf.contDiffOn hfY).add hk, fun y hy v hv => ?_⟩,
    hg.bijOn.comp hf.bijOn⟩
  · rw [hd y hy v hv, hd y hy w hw,
      hg.symplecticForm_map _ (hfY hy) _ (hft y hy v hv) _ (hft y hy w hw),
      hf.symplecticForm_map y hy v hv w hw]
  · have h1 := fderivWithin_eq_of_mem_tangent
      (((hl.differentiableOn (by simp) _ (hfY hy)).hasFDerivWithinAt.comp y
        (hfd y hy).hasFDerivWithinAt hfY).add
          (hk.differentiableOn (by simp) y hy).hasFDerivWithinAt) hv
    refine Eq.trans ?_ h1.symm
    rw [add_apply, ContinuousLinearMap.comp_apply, ← hlg _ (hfY hy) _ (hft y hy v hv),
      ← hkf y hy v hv, hd y hy v hv]
    exact (sub_add_sub_cancel _ _ _).symm

/-- The inverse of an exact symplectomorphism is an exact symplectomorphism. -/
theorem exists_symm (hf : IsExactSymplectomorphism Y f) :
    ∃ g : E → E, IsExactSymplectomorphism Y g ∧ InvOn g f Y Y := by
  obtain ⟨g, hgY, hinv, hg⟩ := hf.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  have hgd := hg.differentiableOn (by simp)
  have hgt : ∀ z ∈ Y, ∀ v ∈ tangent Y z, fderivWithin ℝ g Y z v ∈ tangent Y (g z) :=
    fun z hz v => fderivWithin_mem_tangent (hgd z hz) hgY
  have hd : ∀ z ∈ Y, ∀ v ∈ tangent Y z,
      fderivWithin ℝ f Y (g z) (fderivWithin ℝ g Y z v) = v := fun z hz v hv =>
    (fderivWithin_eq_of_mem_tangent ((hf.contDiffOn.differentiableOn (by simp) _
      (hgY hz)).hasFDerivWithinAt.comp z (hgd z hz).hasFDerivWithinAt hgY) hv).symm.trans
        (fderivWithin_eq_of_mem_tangent ((hasFDerivWithinAt_id z Y).congr hinv.2 (hinv.2 hz)) hv)
  refine ⟨g, ⟨hf.isSymplecticSubmanifold, hg, ⟨f, hinv.symm, hf.contDiffOn⟩,
    fun z hz v hv w hw => ?_, ⟨fun z => -k (g z), (hk.comp hg hgY).neg, fun z hz v hv => ?_⟩,
    hinv.symm.bijOn hgY hf.bijOn.mapsTo⟩, hinv⟩
  · rw [← hf.symplecticForm_map _ (hgY hz) _ (hgt z hz v hv) _ (hgt z hz w hw), hd z hz v hv,
      hd z hz w hw]
  · have h1 := hkf _ (hgY hz) _ (hgt z hz v hv)
    rw [hd z hz v hv, hinv.2 hz] at h1
    exact ((neg_sub _ _).symm.trans (congrArg Neg.neg h1)).trans
      (fderivWithin_eq_of_mem_tangent ((hk.differentiableOn (by simp) _
        (hgY hz)).hasFDerivWithinAt.comp z (hgd z hz).hasFDerivWithinAt hgY).neg hv).symm

/-- A map that agrees with an exact symplectomorphism on the submanifold is one. -/
theorem congr (hf : IsExactSymplectomorphism Y f) (h : EqOn f g Y) :
    IsExactSymplectomorphism Y g := by
  obtain ⟨f', hfY', hf', hfs'⟩ := hf.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  have hd : ∀ y ∈ Y, fderivWithin ℝ g Y y = fderivWithin ℝ f Y y := fun y hy =>
    fderivWithin_congr h.symm (h hy).symm
  refine ⟨hf.isSymplecticSubmanifold, hf.contDiffOn.congr h.symm,
    ⟨f', ⟨hf'.1.congr_right h, hf'.2.congr_right hfY' h⟩, hfs'⟩, fun y hy => ?_,
    ⟨k, hk, fun y hy => ?_⟩, hf.bijOn.congr h⟩
  · rw [hd y hy]
    exact hf.symplecticForm_map y hy
  · rw [hd y hy, ← h hy]
    exact hkf y hy

end IsExactSymplectomorphism

end EmbeddedKahler
