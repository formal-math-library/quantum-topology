/-
The moduli algebra of a closed surface as an algebra of operators.
-/
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs
import Canon.Lemmas.FurtherTheory.AGS.ModuliStates
import Canon.Lemmas.FurtherTheory.AGS.PureAction

/-!
# The moduli algebra as an algebra of operators

The moduli algebra of a closed surface over a modular category is the algebra of operators on the
space of states.  Its invertible elements are the automorphisms of that space, and the twist about a
smooth curve is given by the inverse ribbon element over the curve.

## Main results

* `FurtherProofs.AlekseevSchomerus.nonempty_algEquiv_end`: the isomorphism with the operators.
* `FurtherProofs.AlekseevSchomerus.exists_moduliAction_comp`: the action of the mapping class
  group without the disc under isomorphisms.
* `FurtherProofs.AlekseevSchomerus.exists_twistElement`: the element of a Dehn twist.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.AGS FactorizationHomology

namespace FurtherProofs.AlekseevSchomerus

section Units

variable {𝔸 V : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [AddCommGroup V] [Module ℂ V]
  (Φ : 𝔸 ≃ₐ[ℂ] Module.End ℂ V)

/-- Conjugation by an invertible element, read in an algebra of operators. -/
theorem map_conj_unit {h : 𝔸ˣ} {u : V ≃ₗ[ℂ] V} (hu : u.toLinearMap = Φ h) (y : 𝔸) :
    Φ (h * y * ↑h⁻¹) = u.conj (Φ y) := by
  have hi : Φ ↑h⁻¹ = u.symm.toLinearMap := by
    have h1 : Φ h * Φ ↑h⁻¹ = 1 := by rw [← map_mul, h.mul_inv, map_one]
    refine LinearMap.ext fun v => u.injective ?_
    have h2 := LinearMap.congr_fun h1 v
    rw [← hu] at h2
    exact h2.trans (u.apply_symm_apply v).symm
  rw [map_mul, map_mul, hi, ← hu]
  rfl

/-- An automorphism of the space comes from an invertible element. -/
theorem exists_unit (u : V ≃ₗ[ℂ] V) : ∃ h : 𝔸ˣ, u.toLinearMap = Φ h :=
  ⟨⟨Φ.symm u.toLinearMap, Φ.symm u.symm.toLinearMap, by
      rw [← map_mul, show u.toLinearMap * u.symm.toLinearMap = 1 from
        LinearMap.ext u.apply_symm_apply, map_one], by
      rw [← map_mul, show u.symm.toLinearMap * u.toLinearMap = 1 from
        LinearMap.ext u.symm_apply_apply, map_one]⟩, (Φ.apply_symm_apply _).symm⟩

/-- An invertible element acts on the space by an automorphism. -/
theorem exists_linearEquiv (h : 𝔸ˣ) : ∃ u : V ≃ₗ[ℂ] V, u.toLinearMap = Φ h :=
  ⟨LinearEquiv.ofLinearMap (Φ h) (Φ ↑h⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, h.mul_inv, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, h.inv_mul, map_one]; rfl), rfl⟩

end Units

variable {Q : Type 1} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [BraidedCategory Q] [RigidCategory Q] [TensorCat.IsFusion ℂ Q] [HasFiniteBiproducts Q]
  [Finite (TensorCat.SimpleClass Q)] {θQ : 𝟭 Q ≅ 𝟭 Q} [∀ X : Q, (tensorLeft X).IsLeftAdjoint]
  {F : BraidedCategory.CoendAlgebra Q} {g : ℕ} {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]
  {π : (𝟙_ Q ⟶ (_root_.AGS.graphAlgebra F g).X) →ₗ[ℂ] 𝔸}

/-- The moduli algebra of a closed surface is the algebra of operators on the space of states. -/
theorem nonempty_algEquiv_end (hπ : IsModuliProjection ℂ θQ F g Fin.elim0 π) :
    Nonempty (𝔸 ≃ₐ[ℂ] Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g)) := by
  obtain ⟨hθ, -, κ, M, hκ, hM, hc, -⟩ := hπ
  obtain ⟨_, hAGS⟩ := _root_.AGS.moduliAlgebra_iso_end_stateSpace_of_isModular hθ F
  obtain ⟨-, -, -, -, -, ⟨-, M₁, hM₁, ⟨-, -, π₀, hπ₀⟩, -⟩, -⟩ := hAGS κ hκ g
  obtain rfl := FurtherTheory.AGS.isBoundaryMonodromy_unique hM hM₁
  exact ⟨(FurtherTheory.AGS.exists_algEquiv_of_isCornerMap hc hπ₀).choose⟩

omit [HasFiniteBiproducts Q] [Finite (TensorCat.SimpleClass Q)] [IsFusion ℂ Q] in
/-- An isomorphism of the moduli algebra with another algebra carries the action of the mapping
class group without the disc along. -/
theorem exists_moduliAction_comp {𝔹 : Type*} [Ring 𝔹] [Algebra ℂ 𝔹]
    (hπ : IsModuliProjection ℂ θQ F g Fin.elim0 π) (Φ : 𝔸 ≃ₐ[ℂ] 𝔹) :
    ∃ h : IsModuliProjection ℂ θQ F g Fin.elim0 (Φ.toLinearMap ∘ₗ π),
      ∀ ρ y, moduliAction h ρ (Φ y) = Φ (moduliAction hπ ρ y) := by
  have h : IsModuliProjection ℂ θQ F g Fin.elim0 (Φ.toLinearMap ∘ₗ π) := by
    obtain ⟨hθ, -, κ, M, hκ, hM, hc, -⟩ := hπ
    exact Supplements.AGS.isModuliProjection hθ hκ hM (FurtherTheory.AGS.isCornerMap_comp hc Φ)
  refine ⟨h, fun ρ y => ?_⟩
  obtain ⟨-, -, κ, M, -, -, ⟨hs, -⟩, -⟩ := id hπ
  obtain ⟨x, rfl⟩ := hs y
  rw [moduliAction_apply]
  exact moduliAction_apply h ρ x

/-- **The element of a twist.**  The twist about a smooth curve acts on the operators of the states
as conjugation by the inverse ribbon element over the curve, taken in the direction in which its
loop leaves the vertex before it returns. -/
theorem exists_twistElement (hθ : IsModular ℂ θQ) (S : DGGPR.DecoratedSurface Q)
    (hS : S.marks = ∅) (hg : Surface.IsOfType S.surface.carrier g 0 0)
    (e : FatGraph (standardPattern g) S.surface.orientation)
    {π : (𝟙_ Q ⟶ (_root_.AGS.graphAlgebra F g).X) →ₗ[ℂ]
      Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g)}
    (hπM : IsModuliProjection ℂ θQ F g Fin.elim0 π)
    {α : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g) ≃ₐ[ℂ]
        Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g))}
    (hα : ∀ f ρ φ, IsLift g 0 e f ρ → FurtherTheory.AGS.IsMonodromyEndomorphism θQ
      (standardPattern g) F ρ.toMonoidHom φ → ∀ x, α (QuotientGroup.mk f) (π x) = π (x ≫ φ.hom))
    {r : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      LinearEquiv.ProjGenLinGroup ℂ (ReshetikhinTuraev.stateSpace ℂ Q g)}
    (hr : ∀ m h, r m = QuotientGroup.mk h ↔ ∀ x, α m x = h.conj x)
    {c : Set S.surface.carrier} {t : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier)}
    (ht : Surface.IsDehnTwist S.surface.orientation ∅ c t) {w : FreeGroup (Fin (2 * g))}
    (hs : IsSimpleLoopWord (standardPattern g) w) (hw : IsCurveWord e c w) (hw1 : w ≠ 1) :
    ∃ x, (x = w ∨ x = w⁻¹) ∧ endWeight (standardPattern g) x = 1 ∧
      ∃ N, IsCurveMonodromy θQ (standardPattern g) F x N ∧
        ∃ h : ReshetikhinTuraev.stateSpace ℂ Q g ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ Q g,
          h.toLinearMap = π (dehnTwistElement ℂ θQ N) ∧ r t = QuotientGroup.mk h := by
  have := Fintype.ofFinite (TensorCat.SimpleClass Q)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Q)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := Q)
  obtain ⟨-, κ, M, hκ, hM, hπ⟩ := isModuliProjection_iff.1 hπM
  obtain ⟨D₀, hD₀⟩ := IsAlgClosed.exists_pow_nat_eq (TensorCat.premodularDim ℂ θQ) two_pos
  obtain ⟨Z₀, -⟩ := RT.exists_rtTheory hθ hD₀
  obtain ⟨W, φ, hφ, -⟩ := exists_rtTwistOperators hθ F hD₀ Z₀ S hS hg e
  obtain ⟨act, ψ, hψ⟩ := exists_loopCoordinates hφ hθ hκ hM hπ
  -- the given action is compatible with the one on the loop algebra
  have hcomp : IsCompatibleAction θQ F S.surface.orientation e.toMap π
      ((projectiveConj ℂ _).comp r) := fun f ρ Φ hf hΦ x => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (r (QuotientGroup.mk f))
    rw [MonoidHom.comp_apply, ← hu, projectiveConj_mk, ← (hr _ u).1 hu.symm]
    exact hα f ρ Φ ((isLift_zero_iff hg e f ρ).2 hf)
      ((FurtherTheory.AGS.isMonodromyEndomorphism_iff θQ ρ hf.1 Φ).2 ⟨hθ.1.2, ⟨κ, hκ⟩, hΦ⟩) x
  obtain ⟨-, hrep⟩ := isCurveWord_dehnTwist hg e ht
  obtain ⟨x, hx, he, hs', hw'⟩ : ∃ x, (x = w ∨ x = w⁻¹) ∧
      endWeight (standardPattern g) x = 1 ∧ IsSimpleLoopWord (standardPattern g) x ∧
        IsCurveWord e c x := by
    rcases FurtherTheory.AGS.endWeight_eq_one_or_neg_one (standardPattern g) hw1 with he | he
    · exact ⟨w, .inl rfl, he, hs, hw⟩
    · exact ⟨w⁻¹, .inr rfl, by rw [FurtherTheory.AGS.endWeight_inv, he]; rfl,
        FurtherTheory.AGS.isSimpleLoopWord_inv hs, FurtherTheory.AGS.isCurveWordAlong_inv hw⟩
  obtain ⟨σ, hσ, τ, w₁, hstd, hww, f, rfl, hf⟩ := hrep x hs' hw'
  obtain ⟨N, h, hN, hh⟩ := exists_twistElement_class hθ hφ hπ.1 hψ hcomp hσ hstd hww hf
  exact ⟨x, hx, he, N, hN, h, hh⟩

end FurtherProofs.AlekseevSchomerus
