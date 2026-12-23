/-
The orbifold of a Reshetikhin–Turaev theory by a commutative algebra is the theory of its local
modules.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs
import Canon.DefectTQFT.Orbifold.CommutativeDatum
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebraDimension
import Canon.Lemmas.FurtherNotions.CommutativeDatum.LocalRibbon
import Canon.Lemmas.FurtherNotions.CommutativeDatum.Proofs.PlainIso

/-!
# The theory of a region labelled by a commutative algebra

Let `A` be a haploid commutative Δ-separable symmetric Frobenius algebra in a modular category.
The orbifold of a Reshetikhin–Turaev theory of the category by the datum of `A` is the
Reshetikhin–Turaev theory of the local modules over `A`.

## Main results

* `FurtherNotions.CommutativeDatum.isSimple_datum`: the datum of a haploid algebra is simple.
* `FurtherNotions.CommutativeDatum.exists_isMonoidallyIsomorphic`: the orbifold of the theory is the
  theory of the local modules.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat
  SpecialOrbifoldDatum Limits

section Datum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C} {k : Type w}
  [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1} {hθ : IsRibbon θ}
  {hs : IsSymmetricAlgebra A θ ε[A]} {hA : Δ[A] ≫ μ[A] = 𝟙 A}

/-- The datum of a haploid algebra is simple. -/
theorem isSimple_datum (h : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    (datum A hk hθ hs hA).IsSimple := by
  have h0 := Walls.one_ne_zero_of_haploid (k := k) h
  refine ⟨fun hz => h0 (hz.eq_of_tgt _ _), fun f hf _ _ => ?_⟩
  change A ⟶ A at f
  replace hf : μ[A] ≫ f = A ◁ f ≫ μ[A] := hf
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 h (η[A] ≫ f)
  refine ⟨c, ?_⟩
  change f = c • 𝟙 A
  have e : A ◁ η[A] ≫ μ[A] ≫ f = c • (ρ_ A).hom := by
    rw [hf, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hc, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, MonObj.mul_one]
  rw [MonObj.mul_one_assoc] at e
  rw [← cancel_epi (ρ_ A).hom, e, Linear.comp_smul, Category.comp_id]

end Datum

section Theory

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [BraidedCategory E] [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E} (hE : IsModular k θ) {A : E}
  [FrobeniusObj A] [IsCommMonObj A] (hA : IsPhaseAlgebra k θ hE.1.2.1 A)

/-- **The theory of a region labelled by an algebra is that of its local modules**: for a phase
algebra `A` of a modular category an orbifold of a Reshetikhin–Turaev theory by the datum of `A`
is a Reshetikhin–Turaev theory of the local modules over `A`. -/
theorem exists_isMonoidallyIsomorphic [HasCoequalizers E]
    [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [RightRigidCategory (LocalMod A)]
    {θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)} (hθA : ∀ N, (θA.hom.app N).1 = θ.hom.app N.X) {r : k}
    (Z : RTTheory k θ r) :
    ∃ (s : k) (Z' : RTTheory k θA s) (O : OrbifoldRTTheory (commutativeDatum hE.1 A hA.2) Z),
      O.IsMonoidallyIsomorphic Z' := by
  have := hE.1.1
  obtain ⟨c⟩ := (inferInstance : IsFusion k E).toIsMultifusion.toIsMultitensor.rigid
  let _ : RigidCategory E :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := c.toLeftRigidCategory }
  obtain ⟨hc, h1⟩ := Walls.isCondensable_and_twist_app_eq_id (k := k) hE.1.2 A hA.2 hA.1
  obtain rfl : θA = LocalMod.twistIso hE.1.2.1 h1 :=
    Iso.ext (NatTrans.ext (funext fun N => LocalMod.hom_ext (hθA N)))
  rw [show commutativeDatum hE.1 A hA.2 = datum A (exists_mulEquiv_end hE.1) hE.1.2
    (Walls.isSymmetricAlgebra_of_isDeltaSeparableSymmetric hE.1.2 hA.2)
    (letI := twistPivotal θ hE.1.2.1; hA.2.comul_mul) from rfl]
  obtain ⟨_, _, _, θ', L, hL, hmod, -, hsq, -, ⟨Z''⟩, key⟩ :=
    orbifold_reshetikhinTuraev_isReshetikhinTuraev_proved θ hE r Z.sq_eq_premodularDim _
      (isSimple_datum hA.1)
  have h := isRibbonEquivalent hL hmod.1.2 h1 (Walls.isModular_twistIso hE hc h1).1.2
  have hd : premodularDim k (LocalMod.twistIso (A := A) hE.1.2.1 h1) = premodularDim k θ' := by
    obtain ⟨-, -, F, _, ⟨_, _, -⟩, _, hF⟩ := id h
    exact premodularDim_map k F hF
  obtain ⟨O⟩ := (key Z Z'').1
  obtain ⟨Z', -⟩ := RT.exists_rtTheory_of_isModular (Walls.isModular_twistIso hE hc h1)
    (hsq.trans hd.symm)
  exact ⟨_, Z', O, isMonoidallyIsomorphic_of_isRibbonEquivalent hmod hsq h ((key Z Z'').2 O).2 Z'⟩

end Theory

end FurtherNotions.CommutativeDatum
