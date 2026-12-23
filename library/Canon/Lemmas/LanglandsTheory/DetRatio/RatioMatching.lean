import Canon.Lemmas.LanglandsTheory.DetRatio.RunExtends
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioExists
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite

/-!
# Ratios on matching stages compose

Between the stages at an exponent of a first and of a composite pair of lattices lies a stage of
the second pair.  Ratios of three maps of values on one square, one the composite of the other
two, compose on quotients by equal submodules.

## Main results

* `LanglandsTheory.exists_middleStage`
* `LanglandsTheory.eq_of_isSquareRatio_comp`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module exteriorPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section MiddleStage

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂]
  [IsScalarTower R B P₂] {J : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)}

/-- The pairs over the second members of the first stage at an exponent are a stage between it and
the stage of the composite. -/
theorem exists_middleStage (hc : RunMul.IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂) {e r : ℕ}
    (h₀₁ : IsStage R J Γ₀₁ (powerStage J Γ₀₁ e) r)
    (hf₀₁ : (powerStage J Γ₀₁ e).map (LinearMap.fst B P₀ P₁) = J ^ e • ⊤)
    (h₀₂ : IsStage R J Γ₀₂ (powerStage J Γ₀₂ e) r)
    (hf₀₂ : (powerStage J Γ₀₂ e).map (LinearMap.fst B P₀ P₂) = J ^ e • ⊤) :
    ∃ T : Submodule B (P₁ × P₂), IsStage R J Γ₁₂ T r ∧
      T.map (LinearMap.fst B P₁ P₂) = (powerStage J Γ₀₁ e).map (LinearMap.snd B P₀ P₁) ∧
      T.map (LinearMap.snd B P₁ P₂) = (powerStage J Γ₀₂ e).map (LinearMap.snd B P₀ P₂) := by
  let T := Γ₁₂ ⊓ ((powerStage J Γ₀₁ e).map (LinearMap.snd B P₀ P₁)).comap (LinearMap.fst B P₁ P₂)
  have hfst : T.map (LinearMap.fst B P₁ P₂) =
      (powerStage J Γ₀₁ e).map (LinearMap.snd B P₀ P₁) := by
    refine le_antisymm (fun v ⟨q, hq, hv⟩ => hv ▸ hq.2) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, hwp⟩ := hf₀₂.ge (hp.2 : p.1 ∈ J ^ e • (⊤ : Submodule B P₀))
    exact ⟨(p.2, w.2), ⟨hc.cancel p hp.1 w hw.1 hwp.symm, ⟨p, hp, rfl⟩⟩, rfl⟩
  have hsnd : T.map (LinearMap.snd B P₁ P₂) =
      (powerStage J Γ₀₂ e).map (LinearMap.snd B P₀ P₂) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨q, ⟨hq, p, hp, hpq⟩, rfl⟩
      exact ⟨(p.1, q.2), ⟨hc.comp p hp.1 q hq hpq, hp.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨p, hp, hpw⟩ := hf₀₁.ge (hw.2 : w.1 ∈ J ^ e • (⊤ : Submodule B P₀))
      exact ⟨(p.2, w.2), ⟨hc.cancel p hp.1 w hw.1 hpw, ⟨p, hp, rfl⟩⟩, rfl⟩
  obtain ⟨-, -, hr₁, a, -, ha⟩ := h₀₁
  obtain ⟨-, -, hr₂, b, -, hb⟩ := h₀₂
  exact ⟨T, ⟨inf_le_left, hfst ▸ hr₁, hsnd ▸ hr₂, max a b,
    hfst ▸ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left a b))).trans ha,
    hsnd ▸ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right a b))).trans hb⟩,
    hfst, hsnd⟩

end MiddleStage

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n₀ n m₀ m₁ m₂ : ChainNode B.chain.operation} (hL : L.Nonempty)
  (h : ChainNode.AgreesOff n n₀ L)
  {Lb : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval Lb U₀ U₁)

variable (k₀ : ChainNode.AgreesOff m₀ n₀ L) (k₁ : ChainNode.AgreesOff m₁ n₀ L)
  (k₂ : ChainNode.AgreesOff m₂ n₀ L) {e : ℕ}

/-- Ratios on quotients by equal submodules compose to the ratio of the composite. -/
theorem eq_of_isSquareRatio_comp
    {S₀ S₀' : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L m₀)}
    {S₁ S₁' : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L m₁)}
    {S₂ S₂' : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L m₂)}
    (e₀ : S₀' = S₀) (e₁ : S₁' = S₁) (e₂ : S₂' = S₂)
    (h₀ : ∀ z, runClass f hL h k₀ e z = 0 ↔ z ∈ S₀)
    (h₁ : ∀ z, runClass f hL h k₁ e z = 0 ↔ z ∈ S₁)
    (h₂ : ∀ z, runClass f hL h k₂ e z = 0 ↔ z ∈ S₂)
    [Module.Finite B.chain.algebra (B.chain.SectionsOn L m₀ ⧸ S₀)]
    [Module.Projective B.chain.algebra (B.chain.SectionsOn L m₀ ⧸ S₀)]
    [Module.Finite B.chain.algebra (B.chain.SectionsOn L m₁ ⧸ S₁)]
    [Module.Projective B.chain.algebra (B.chain.SectionsOn L m₁ ⧸ S₁)]
    [Module.Finite B.chain.algebra (B.chain.SectionsOn L m₂ ⧸ S₂)]
    [Module.Projective B.chain.algebra (B.chain.SectionsOn L m₂ ⧸ S₂)] {l : ℕ}
    (r₀ : ∀ p, rankAtStalk (R := B.chain.algebra) (B.chain.SectionsOn L m₀ ⧸ S₀) p = l)
    (r₁ : ∀ p, rankAtStalk (R := B.chain.algebra) (B.chain.SectionsOn L m₁ ⧸ S₁) p = l)
    (r₂ : ∀ p, rankAtStalk (R := B.chain.algebra) (B.chain.SectionsOn L m₂ ⧸ S₂) p = l)
    {M₀ M₁ M₂ : ℕ}
    {hF : (runSide f hL h).IsLattice (runSide f hL k₀) (adjointComodule k H) e M₀}
    {hG : (runSide f hL h).IsLattice (runSide f hL k₁) (adjointComodule k H) e M₁}
    {hK : (runSide f hL h).IsLattice (runSide f hL k₂) (adjointComodule k H) e M₂}
    {a : Lb.module (sideObj (runSide f hL k₀)) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f hL k₁))}
    {b : Lb.module (sideObj (runSide f hL k₁)) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f hL k₂))}
    {φ : ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₀ ⧸ S₀) →ₗ[B.chain.algebra]
      ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₁ ⧸ S₁)}
    {ψ : ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₁ ⧸ S₁') →ₗ[B.chain.algebra]
      ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₂ ⧸ S₂)}
    {χ : ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₀ ⧸ S₀') →ₗ[B.chain.algebra]
      ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₂ ⧸ S₂')}
    (hφ : IsSquareRatio hcov ev hF hG (classReading f hL h k₀ fun z hz => (h₀ z).2 hz)
      (classReading f hL h k₁ fun z hz => (h₁ z).2 hz) l a φ)
    (hψ : IsSquareRatio hcov ev hG hK (classReading f hL h k₁ fun z hz => (h₁ z).2 (e₁ ▸ hz))
      (classReading f hL h k₂ fun z hz => (h₂ z).2 hz) l b ψ)
    (hχ : IsSquareRatio hcov ev hF hK (classReading f hL h k₀ fun z hz => (h₀ z).2 (e₀ ▸ hz))
      (classReading f hL h k₂ fun z hz => (h₂ z).2 (e₂ ▸ hz)) l (b ∘ₗ a) χ)
    (x : ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₀))
    (y : ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₁))
    (z : ⋀[B.chain.algebra]^l (B.chain.SectionsOn L m₂))
    (hxy : φ (exteriorPower.map l (S₀.mkQ.restrictScalars B.chain.algebra) x) =
      exteriorPower.map l (S₁.mkQ.restrictScalars B.chain.algebra) y)
    (hyz : ψ (exteriorPower.map l (S₁'.mkQ.restrictScalars B.chain.algebra) y) =
      exteriorPower.map l (S₂.mkQ.restrictScalars B.chain.algebra) z) :
    χ (exteriorPower.map l (S₀'.mkQ.restrictScalars B.chain.algebra) x) =
      exteriorPower.map l (S₂'.mkQ.restrictScalars B.chain.algebra) z := by
  subst e₀ e₁ e₂
  have hq₀ := isClassReading_classReading f hL h k₀ h₀
  have hq₁ := isClassReading_classReading f hL h k₁ h₁
  have hq₂ := isClassReading_classReading f hL h k₂ h₂
  have e := IsSquareRatio.eq hcov ev hq₀ hq₂ r₀ r₂ hχ
    (IsSquareRatio.comp hcov ev hq₀ hq₁ hq₂ r₀ r₁ r₂ hφ hψ)
  rw [e, LinearMap.comp_apply, hxy, hyz]

end LanglandsTheory

end
