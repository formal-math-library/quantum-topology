/-
The spaces of the skein theories of SU(N) are spaces of flat sections of the vacua.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.Cylinders
import Canon.Lemmas.FurtherProofs.LaszloTransport.Unmarked

/-!
# The skein theories of `SU(N)` and flat sections

On a connected surface without marked points the space of a skein theory of `SU(N)` at level `K`,
for either square root of the dimension, is the space of the covariantly constant sections of the
twisted vacua, and the cylinder of a diffeomorphism acts by carrying the curves, up to scalars.

## Main results

* `LaszloTransport.exists_sectionEquiv`.
-/

open BordismB BordismB.MarkedSurface CategoryTheory CFT DefectTQFT DefectTQFT.MappingCylinder DGGPR
  FarTopology.ConformalBlocks LieAlgebra MonoidalCategory QuantisationTheory.SkeinFunctor QuantumGroup
open scoped Manifold ContDiff

noncomputable section

namespace LaszloTransport

/-- **The space of a skein theory is the space of flat sections**, and the cylinder of a
diffeomorphism carries the value at a curve to a multiple of the value at the image of the curve. -/
theorem exists_sectionEquiv {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ (levelTwist N K)) (Z : RTTheory ℂ (levelTwist N K) D)
    {S : DecoratedSurface (LevelCategory N K)} (hS : S.marks = ∅)
    [PreconnectedSpace S.surface.carrier]
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hL : S.surface.IsCupLagrangian L) (l : (unmarked S.surface hL).points → Weight N K) :
    ∃ Φ : Z.obj S ≃ₗ[ℂ] flatSections hN l,
      ∀ (f : Morphism.MarkedDiffeo (unmarked S.surface hL) (unmarked S.surface hL))
        (M : DecoratedCobordism S S), M.IsMappingCylinder f.1 →
        ∀ {m : ℕ} (c c' : PointedCurve (unmarked S.surface hL) m), PointedCurve.IsImage f c c' →
          ∃ a : ℂ, a ≠ 0 ∧ ∀ v, (Φ ((Z.map M).hom v)).1 m c' = a • (Φ v).1 m c := by
  obtain ⟨⟨V, hV, -⟩, -, -, h⟩ := exists_isomorphism_skein_vacua_proved hN hK
  obtain ⟨W, ⟨e', he', -, -⟩, ⟨I⟩⟩ := h V hV
  obtain ⟨obj, map, m, η, hT, δ, e, φ, hmor, -, -⟩ := hV
  let Z' : RTTheory ℂ _ _ := ⟨obj, map, m, η, hT⟩
  obtain ⟨Φ₁, hΦ₁⟩ := exists_theoryEquiv (isModular_levelTwist hN hK) hD
    (sq_positiveRoot_levelTwist hN hK).2 Z Z' S
  let Y : Labeled (LevelLabel hN K) := ⟨unmarked S.surface hL, fun p => isEmptyElim p⟩
  have : IsEmpty Y.toMarkedSurface.points :=
    inferInstanceAs (IsEmpty (unmarked S.surface hL).points)
  obtain rfl : l = labelWeight Y := funext fun p => isEmptyElim p
  let T := decorationOf δ (fun a : LevelLabel hN K => levelColour a) Y
  have hT' : T.marks = ∅ :=
    Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty (α := Y.toMarkedSurface.points) _)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_surfaceEquiv hT.1 hS hT' (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (Morphism.isMarkedDiffeo_refl (unmarked S.surface hL)).1
  let Φ₄ := FGModuleCat.isoToLinearEquiv (I.natIso.app Y)
  refine ⟨Φ₁ ≪≫ₗ Φ₂ ≪≫ₗ (e Y).symm ≪≫ₗ Φ₄ ≪≫ₗ e' Y, fun f M hM m c c' hc => ?_⟩
  let f' : Y ⟶ Y := ⟨⟨Quot.mk _ f, 0⟩, fun _ _ p => isEmptyElim p⟩
  obtain ⟨M', ⟨hM'w, h', hh', hM'⟩, hM'e⟩ := hmor Y Y f'
  have hM'' : DecoratedCobordism.IsMappingCylinder (S := T) (S' := T) f.1 M' := by
    obtain ⟨F, hF, hF0, hF1⟩ := isotopic_of_mk_eq hh'
    have h0 : DecoratedCobordism.IsMappingCylinder (S := T) (S' := T) (F 0).1 M' := by
      obtain ⟨ψ, hψ, hfig, -⟩ := hM'
      exact ⟨ψ, hF0 ▸ hψ, hfig, hM'w⟩
    exact hF1 ▸ of_isotopy (S := T) (T := T) (fun t => (F t).1) h0 hF (by rw [hT', Set.image_empty])
      (fun t p hp => absurd hp (hT' ▸ Set.notMem_empty p))
      (fun t p hp => absurd hp (hT' ▸ Set.notMem_empty p))
  obtain ⟨ε₁, hε₁, h₁⟩ := hΦ₁ M
  obtain ⟨ε₂, hε₂, h₂⟩ := hΦ₂ f.1 f.1 M M' f.2.1 f.2.1 (fun _ => rfl) hM hM''
  set z := ghostFactor (centralCharge N K / 2) f'.toMorphism c'
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  refine ⟨ε₁ * ε₂ * z, mul_ne_zero (mul_ne_zero hε₁ hε₂) hz0, fun v => ?_⟩
  set x := (e Y).symm (Φ₂ (Φ₁ v)) with hx
  have e₁ : (e Y).symm (Φ₂ (Φ₁ ((Z.map M).hom v))) = (ε₁ * ε₂) • V.map f' x := by
    rw [h₁, map_smul, h₂, map_smul, map_smul, smul_smul, (LinearEquiv.symm_apply_eq (e Y)).2]
    rw [hM'e, hx, LinearEquiv.apply_symm_apply]
  have e₂ : Φ₄ (V.map f' x) = W.map f' (Φ₄ x) :=
    ConcreteCategory.congr_hom (I.natIso.hom.naturality f') x
  have e₃ : e' Y (Φ₄ ((e Y).symm (Φ₂ (Φ₁ ((Z.map M).hom v))))) =
      (ε₁ * ε₂) • e' Y (W.map f' (Φ₄ x)) := by
    rw [e₁, map_smul, map_smul, e₂]
  exact (congrArg (fun s : sectionSpace Y => s.1 m c') e₃).trans ((congrArg ((ε₁ * ε₂) • ·)
    (eq_of_isPushforward (he' Y Y f' (Φ₄ x) f rfl m c c' hc))).trans (smul_smul _ _ _))

end LaszloTransport

end
