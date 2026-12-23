/-
The enveloping algebra of a Lie bialgebra is the constant term of a deformed Hopf monoid.
-/
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QUEClassical
import Canon.Lemmas.Quantization.DrinfeldYetter.QuantizedEnveloping

/-!
# Enveloping algebras of Lie bialgebras as constant terms

The enveloping algebra `U(L)` of a Lie bialgebra `L` over a commutative `ℚ`-algebra has a
co-Poisson bracket that extends the cobracket of `L`.  The quantisation of `L` is a Hopf monoid on
`U(L)⟦ħ⟧` that satisfies the laws of the universal deformed Hopf monoid, and the constant terms of
its structure maps are those of `U(L)`.

## Main results

* `FurtherTheorems.EtingofKazhdan.exists_envelopingModel`: existence of such a Hopf monoid.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule)
open FormalHom.SeriesModule (envObj)
open UniversalEnvelopingAlgebra (ι)
open UniversalEnvelopingAlgebra.hopfAlgebra (comul counit antipode)
open scoped TensorProduct Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace FurtherTheorems.EtingofKazhdan

variable {K : Type u} [CommRing K] {L : Type v} [LieRing L] [LieAlgebra K L] (A : QUEAlgebra K L)

/-- The constant term of the antipode of a QUE algebra. -/
theorem queAntipode_zero (a : UniversalEnvelopingAlgebra K L) :
    (queMaps A).antipode.series 0 a = antipode K L a :=
  LinearMap.congr_fun (StandardForms.LieQuantization.antipode_zero A) a

/-- The constant term of the inverse of the antipode of a QUE algebra. -/
theorem queAntipodeInv_zero (a : UniversalEnvelopingAlgebra K L) :
    (queMaps A).antipodeInv.series 0 a = antipode K L a := by
  have h1 := congrArg (fun f => f.series 0) (isIso_queAntipode A).out.choose_spec.1
  dsimp only at h1
  rw [series_comp_zero] at h1
  have h2 := LinearMap.congr_fun h1 (antipode K L a)
  have h3 := queAntipode_zero A (antipode K L a)
  rw [show antipode K L (antipode K L a) = a from antipode_involutive a] at h3
  exact (congrArg _ h3.symm).trans h2

/-- The difference of the opposite comultiplication of a QUE algebra and its comultiplication, in
order one. -/
def queCobracket : UniversalEnvelopingAlgebra K L →ₗ[K]
    UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L :=
  (TensorProduct.comm K _ _).toLinearMap ∘ₗ A.comul 1 - A.comul 1

/-- The constant term of a product of morphisms to the tensor square. -/
theorem series_zero_tensorHom_mul {m : envObj K L ⊗ envObj K L ⟶ envObj K L}
    (hm : m.series 0 = LinearMap.mul' K (UniversalEnvelopingAlgebra K L))
    {f g : envObj K L ⟶ envObj K L ⊗ envObj K L}
    {F G : UniversalEnvelopingAlgebra K L →ₗ[K]
      UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L}
    (hf : f.series 0 = F) (hg : g.series 0 = G) (a b : UniversalEnvelopingAlgebra K L) :
    ((f ⊗ₘ g) ≫ tensorμ _ _ _ _ ≫ (m ⊗ₘ m)).series 0 (a ⊗ₜ[K] b) = F a * G b := by
  rw [series_comp_zero, series_comp_zero, SeriesModule.series_tensorμ, FormalHom.const_zero,
    series_tensorHom_zero, series_tensorHom_zero, hf, hg, hm]
  exact (LinearMap.congr_fun (LinearMap.mul'_tensor (R := K)
    (A := UniversalEnvelopingAlgebra K L) (B := UniversalEnvelopingAlgebra K L)).symm _).trans rfl

/-- The constant term of the measure of the failure of cocommutativity is a derivation along the
comultiplication. -/
theorem queCobracket_mul (a b : UniversalEnvelopingAlgebra K L) :
    queCobracket A (a * b) = queCobracket A a * comul K L b + comul K L a * queCobracket A b := by
  let _ := queHopfObj A
  have h := congrArg (fun f => f.series 0 (a ⊗ₜ[K] b)) (mul_cobracket_of_smul (R := ℤ[X])
    (B := envObj K L) eq_zero_of_polynomial_X_smul (smul_queDefect A))
  dsimp only at h
  have hX : ∀ {Y Z : SeriesModule.{u, v} K} (f : Y ⟶ Z), ((Polynomial.X : ℤ[X]) • f).series 0 = 0 :=
    fun f => by
      have h' := series_X_pow_smul (k₀ := ℤ) 1 0 f
      rwa [pow_one, if_neg (by omega)] at h'
  have hc : (queComul A).series 0 = (comul K L).toLinearMap := (isEnveloping_queMaps A).comul
  rw [Preadditive.add_comp, Preadditive.add_comp, Linear.smul_comp, SeriesModule.series_add,
    SeriesModule.series_add, Pi.add_apply, Pi.add_apply, hX, add_zero, LinearMap.add_apply] at h
  have h₁ := series_zero_tensorHom_mul (m := queMul A) A.mul_zero (f := queDefect A)
    (F := queCobracket A) rfl hc a b
  have h₂ := series_zero_tensorHom_mul (m := queMul A) A.mul_zero (g := queDefect A)
    (G := queCobracket A) hc rfl a b
  refine Eq.trans ?_ (h.trans (congrArg₂ (· + ·) h₁ h₂))
  rw [series_comp_zero]
  exact congrArg (queCobracket A) (LinearMap.congr_fun A.mul_zero (a ⊗ₜ b)).symm

/-- **The enveloping algebra of a Lie bialgebra is a constant term.**  There are structure maps on
`U(L)⟦ħ⟧` that satisfy the laws of the universal deformed Hopf monoid, whose constant terms are the
structure maps of `U(L)` and a derivation along the comultiplication that extends the opposite of
the cobracket. -/
theorem exists_envelopingModel [Algebra ℚ K] (B : LieBialgebra K L) :
    ∃ (M : HopfMaps (envObj K L)) (δ : UniversalEnvelopingAlgebra K L →ₗ[K]
        UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L),
      HopfMaps.IsModel.{max u v} M (RingHom.id ℚ[X]) Polynomial.X ∧ M.IsEnveloping ∧
      (∀ a, M.antipode.series 0 a = antipode K L a) ∧
      (∀ a, M.antipodeInv.series 0 a = antipode K L a) ∧ M.cobracket.series 0 = δ ∧
      (∀ a b, δ (a * b) = δ a * comul K L b + comul K L a * δ b) ∧
      ∀ x, δ (ι K x) = -TensorProduct.map (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap
        (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap (B.cobracket x) := by
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra K
  let A := LieBialgebra.FormalDimod.quantQUE B ⟨Φ, hΦ⟩
  refine ⟨queMaps A, queCobracket A, isModel_queMaps A, isEnveloping_queMaps A, queAntipode_zero A,
    queAntipodeInv_zero A, rfl, queCobracket_mul A, fun x => ?_⟩
  have h := LinearMap.congr_fun (LieBialgebra.FormalDimod.isQuantization_quantQUE B ⟨Φ, hΦ⟩) x
  rw [eq_neg_iff_add_eq_zero]
  refine (congrArg (queCobracket A (ι K x) + ·) h.symm).trans ?_
  simp [queCobracket, QUEAlgebra.cobracket, A]

end FurtherTheorems.EtingofKazhdan
