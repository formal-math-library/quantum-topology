import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Triangulated
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Morphisms on the open part of a recollement

Let `L ⊣ I ⊣ S` be the functors of a closed subspace and `R ⊣ J` those of its open complement. A
morphism `R K ⟶ R K'` extends to a morphism `K ⟶ K'` if and only if its image under a linear map to
the morphisms from `L K` to the shift of `S K'` vanishes.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis.IsRecollement

variable {D D₁ D₂ : Type*} [Category* D] [Category* D₁] [Category* D₂]
  [Preadditive D] [HasShift D ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Preadditive D₁] [Preadditive D₂] [HasZeroObject D₁] [HasZeroObject D₂]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
  [Pretriangulated D₁] [Pretriangulated D₂]
  {L : D ⥤ D₁} {I : D₁ ⥤ D} {R : D ⥤ D₂} {J : D₂ ⥤ D} {adj : L ⊣ I} {adj' : R ⊣ J}
  [L.CommShift ℤ] [R.CommShift ℤ] [L.IsTriangulated] [R.IsTriangulated]
  [I.CommShift ℤ] [J.CommShift ℤ] [J.Additive]
  (h : IsRecollement adj adj') {S : D ⥤ D₁} (adj'' : I ⊣ S)

include h adj''

/-- The morphisms between the restrictions to the open subspace that extend are the kernel of a
linear map to the morphisms of degree one on the closed subspace. -/
theorem exists_range_eq_ker (k : Type*) [Ring k] [Linear k D] [Linear k D₁] [Linear k D₂]
    [L.Linear k] [R.Linear k] [J.Linear k] (K K' : D) :
    ∃ δ : (R.obj K ⟶ R.obj K') →ₗ[k] (L.obj K ⟶ (S.obj K')⟦(1 : ℤ)⟧),
      (R.mapLinearMap k : (K ⟶ K') →ₗ[k] (R.obj K ⟶ R.obj K')).range = δ.ker := by
  obtain ⟨c, hc⟩ := h.exists_triangle_unit adj'' K'
  let c' : J.obj (R.obj K') ⟶ I.obj ((S.obj K')⟦(1 : ℤ)⟧) :=
    c ≫ (I.commShiftIso (1 : ℤ)).inv.app (S.obj K')
  let δ : (R.obj K ⟶ R.obj K') →ₗ[k] (L.obj K ⟶ (S.obj K')⟦(1 : ℤ)⟧) :=
    Linear.rightComp k _ (adj.counit.app _) ∘ₗ L.mapLinearMap k ∘ₗ Linear.rightComp k _ c' ∘ₗ
      Linear.leftComp k _ (adj'.unit.app K) ∘ₗ J.mapLinearMap k
  have hδ (φ : R.obj K ⟶ R.obj K') : δ φ = (adj.homEquiv _ _).symm (adj'.homEquiv _ _ φ ≫ c') := by
    simp [δ, Adjunction.homEquiv_counit, Adjunction.homEquiv_unit]
  have h0 : (adj.homEquiv K ((S.obj K')⟦(1 : ℤ)⟧)).symm 0 = 0 := by
    rw [adj.homEquiv_counit, L.map_zero, zero_comp]
  have h1 (φ : R.obj K ⟶ R.obj K') : δ φ = 0 ↔ adj'.homEquiv _ _ φ ≫ c = 0 := by
    rw [hδ, ← h0, (adj.homEquiv _ _).symm.injective.eq_iff, ← Category.assoc,
      ← cancel_mono ((I.commShiftIso (1 : ℤ)).inv.app (S.obj K')), zero_comp]
  have h2 (g : K ⟶ K') : adj'.homEquiv _ _ (R.map g) = g ≫ adj'.unit.app K' := by
    rw [adj'.homEquiv_unit, adj'.unit_naturality]
  refine ⟨δ, Submodule.ext fun φ ↦ Iff.trans ⟨?_, fun hφ ↦ ?_⟩ (h1 φ).symm⟩
  · rintro ⟨g, rfl⟩
    exact (congrArg (· ≫ c) (h2 g)).trans ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₂₃ _ hc)).trans comp_zero))
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hc (adj'.homEquiv _ _ φ) hφ
    exact ⟨g, (adj'.homEquiv _ _).injective ((h2 g).trans hg.symm)⟩

/-- The morphisms between the restrictions to the open subspace extend if there are no morphisms of
degree one on the closed subspace. -/
theorem surjective_map {K K' : D} (h0 : ∀ f : L.obj K ⟶ (S.obj K')⟦(1 : ℤ)⟧, f = 0) :
    Function.Surjective (R.map : (K ⟶ K') → _) := fun φ ↦ by
  obtain ⟨δ, hδ⟩ := h.exists_range_eq_ker adj'' ℤ K K'
  exact (hδ.symm ▸ h0 (δ φ) : φ ∈ (R.mapLinearMap ℤ : (K ⟶ K') →ₗ[ℤ] _).range)

end ComparisonTheorems.GeometricCanonicalBasis.IsRecollement
