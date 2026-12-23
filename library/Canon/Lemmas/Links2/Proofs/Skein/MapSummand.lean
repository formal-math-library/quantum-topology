import Canon.Lemmas.SharedLemmasB.StackedSkeins
import Canon.Lemmas.SharedLemmasB.UnmarkedSkeins
import Canon.Lemmas.Skein.MarkedSummandAlgebra
import Canon.Lemmas.Skein.MullerTransport.BraceletClass

/-!
# The maps of skein algebras induced by a summand of a surface

The inclusion of a summand of an oriented surface induces a map of the skein algebras of
Przytycki and Sikora, for any marked points, and a map of the skein algebras of Muller.  Muller's
algebra without marked points lies in the algebra of Przytycki and Sikora, and is equal to it when
there are no marked points.  The two maps agree there.  An arc that bounds a disc together with a
segment over a marked point is zero in Muller's algebra and not in the other, so that with marked
points the algebras differ (`SharedLemmasB.UnmarkedSkeins.exists_forall_linearMap_ne`).

## Main results

* `Published2.Links.Skein.exists_mullerSkein_linearMap`: the inclusion of Muller's algebra.
* `Published2.Links.Skein.mapSummand_eq_map`: the two maps induced by a summand.
-/

open scoped Manifold ContDiff
open Function Skein

noncomputable section

namespace Published2.Links.Skein

variable {F₁ : Type*} [TopologicalSpace F₁] [ChartedSpace (EuclideanHalfSpace 2) F₁]
  [IsManifold (𝓡∂ 2) ∞ F₁] [T2Space F₁]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
  {o₁ : Manifold.Orientation (𝓡∂ 2) F₁} {o : Manifold.Orientation (𝓡∂ 2) F}
  {j : F₁ → F} {r : F → F₁} (R : Type*) [CommRing R] (A : Rˣ)

/-- **Muller's skein algebra without marked points lies in the skein algebra of Przytycki and
Sikora**, for any marked points.  Without marked points both are equal. -/
theorem exists_mullerSkein_linearMap (o : Manifold.Orientation (𝓡∂ 2) F) (B : Set F) :
    ∃ φ : MullerSkein o (∅ : Set F) R A →ₗ[R] MarkedSkeinModule o B R A,
      Injective φ ∧ (B = ∅ → Surjective φ) ∧
      ∀ (T : MarkedTangle (𝓡∂ 2) (∅ : Set F)) (L : MarkedLink (𝓡∂ 2) B), T.1.1 = L.1 →
        φ (MullerSkein.mk o ∅ R A T) = MarkedSkeinModule.mk o R A L := by
  obtain ⟨e, he⟩ := SharedLemmasB.UnmarkedSkeins.exists_linearEquiv_mullerSkein o R A
  obtain ⟨f, hf, hmk, -⟩ := SharedLemmasB.exists_injective_stackingProduct o B R A
  have h : ∀ (T : MarkedTangle (𝓡∂ 2) (∅ : Set F)) (L : MarkedLink (𝓡∂ 2) B), T.1.1 = L.1 →
      f (e.symm (MullerSkein.mk o ∅ R A T)) = MarkedSkeinModule.mk o R A L := fun T L hT => by
    obtain ⟨K, hK⟩ := SharedLemmasB.UnmarkedSkeins.exists_markedLink_eq T
    rw [← he K.toFramedLink T hK.symm, e.symm_apply_apply]
    exact hmk K.toFramedLink L (hK.trans hT)
  refine ⟨f ∘ₗ e.symm.toLinearMap, hf.comp e.symm.injective, ?_, h⟩
  rintro rfl
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← MarkedSkeinModule.span_range_mk o R A,
    Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  exact ⟨e (SkeinModule.mk _ R A L.toFramedLink),
    (congrArg f (e.symm_apply_apply _)).trans (hmk L.toFramedLink L rfl)⟩

omit [T2Space F₁] [T2Space F] in
/-- Without marked points the inclusion of a summand is an inclusion of marked surfaces. -/
theorem isMarkedInclusion_of_isSummand (h : IsSummand o₁ o j r) :
    IsMarkedInclusion o₁ o ∅ ∅ j :=
  ⟨h.contMDiff, h.injective, h.preserves, fun _ hx => hx.elim, fun _ hx => hx.elim,
    fun _ hx => hx.elim⟩

/-- **The two maps induced by the inclusion of a summand agree** on Muller's skein algebra without
marked points, which lies in the skein algebra of Przytycki and Sikora for any marked points and is
equal to it without marked points. -/
theorem mapSummand_eq_map (h : IsSummand o₁ o j r) (B : Set F) :
    ∃ (φ₁ : MullerSkein o₁ (∅ : Set F₁) R A →ₗ[R] MarkedSkeinModule o₁ (j ⁻¹' B) R A)
      (φ : MullerSkein o (∅ : Set F) R A →ₗ[R] MarkedSkeinModule o B R A),
      (∀ (T : MarkedTangle _ _) (L : MarkedLink _ _), T.1.1 = L.1 →
        φ₁ (MullerSkein.mk o₁ ∅ R A T) = MarkedSkeinModule.mk o₁ R A L) ∧
      (∀ (T : MarkedTangle _ _) (L : MarkedLink _ _), T.1.1 = L.1 →
        φ (MullerSkein.mk o ∅ R A T) = MarkedSkeinModule.mk o R A L) ∧
      Injective φ₁ ∧ Injective φ ∧ (B = ∅ → Surjective φ₁ ∧ Surjective φ) ∧
      ∀ x, MarkedSkeinModule.mapSummand R A h (φ₁ x) =
        φ (MullerSkein.map (isMarkedInclusion_of_isSummand h) R A x) := by
  obtain ⟨φ₁, hi₁, hs₁, h₁⟩ := exists_mullerSkein_linearMap R A o₁ (j ⁻¹' B)
  obtain ⟨φ, hi, hs, hφ⟩ := exists_mullerSkein_linearMap R A o B
  refine ⟨φ₁, φ, h₁, hφ, hi₁, hi, fun hB => ⟨hs₁ (by rw [hB, Set.preimage_empty]), hs hB⟩,
    fun x => ?_⟩
  refine LinearMap.congr_fun (f := (MarkedSkeinModule.mapSummand R A h).toLinearMap ∘ₗ φ₁)
    (g := φ ∘ₗ (MullerSkein.map (isMarkedInclusion_of_isSummand h) R A).toLinearMap)
    (LinearMap.ext_on_range (MullerSkein.span_range_mk o₁ ∅ R A) fun T => ?_) x
  obtain ⟨K, hK⟩ := SharedLemmasB.UnmarkedSkeins.exists_markedLink_eq T
  have hL : T.1.1 = (K.toFramedLink.toMarkedLink (j ⁻¹' B)).1 := hK.symm
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [h₁ T _ hL, MarkedSkeinModule.mapSummand_mk, MullerSkein.map_apply_mk]
  exact (hφ _ _ (congrArg (Prod.map j id '' ·) hL)).symm

end Published2.Links.Skein
