import Canon.Lemmas.Algebra.Lie.Bialgebra.Affine
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Lie.PrimitiveTensors
import Canon.Lemmas.Quantization.DrinfeldYetter.QuantizedMap
import Canon.Lemmas.Quantization.TwistQUE

/-!
# QUE algebras of the two-dimensional Lie algebra that is not abelian

The Lie algebra `AffineLie` over `ℚ` with `⁅x, y⁆ = y` embeds in its enveloping algebra.  For its
standard cobracket `δ`, with `δ x = 0` and `δ y = x ⊗ y - y ⊗ x`, and for every `q` it has a QUE
algebra with the cobracket `q δ`, and the number `q` can be read off from it.  Every Lie algebra has
the undeformed QUE algebra.
-/

noncomputable section

universe u v

open AffineDerivationExample
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace FurtherTheorems.LieQuantization.Affine

open UniversalEnvelopingAlgebra in
/-- The undeformed QUE algebra, as the twist of `U(g)⟦h⟧` by `1`. -/
theorem exists_comul_eq (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g] :
    ∃ A : QUEAlgebra k g, A.comul = FormalLinearMap.seriesConst Coalgebra.comul := by
  obtain ⟨A, -, -, hA⟩ := exists_queAlgebra_comul (k := k) (g := g) 1 (by simp) (by simp) (by simp)
    (Φ := 1) (fun d => by
      rw [PowerSeries.coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _) (by simp [twistedAssociator, twistPair])
  refine ⟨A, hA.trans (funext fun n => LinearMap.ext fun a => ?_)⟩
  rw [twistComulSeries_apply, twistComulHom_apply]
  rcases n with _ | n
  · simp [FormalLinearMap.seriesConst]
    rfl
  · simp [FormalLinearMap.seriesConst]

/-- The Lie algebra embeds in its enveloping algebra. -/
theorem ι_injective : Function.Injective (UniversalEnvelopingAlgebra.ι ℚ :
    AffineLie → UniversalEnvelopingAlgebra ℚ AffineLie) := by
  refine UniversalEnvelopingAlgebra.ι_injective_of_ker_ad_eq_bot ℚ AffineLie ?_
  refine (LieSubmodule.eq_bot_iff _).2 fun a ha => ?_
  have h (b : AffineLie) : ⁅a, b⁆ = 0 := congr($((LieHom.mem_ker).1 ha) b)
  have hx := congrArg AffineLie.snd (h AffineLie.x)
  have hy := congrArg AffineLie.snd (h AffineLie.y)
  simp only [AffineLie.snd_lie, AffineLie.fst_x, AffineLie.snd_x, AffineLie.fst_y, AffineLie.snd_y,
    AffineLie.snd_zero] at hx hy
  exact AffineLie.ext (by simpa using hy) (by simpa using hx)

/-- The Lie bialgebra with the cobracket `q δ`. -/
def multiple (q : ℚ) : LieBialgebra ℚ AffineLie where
  cobracket := q • AffineLie.standard.cobracket
  cobracket_mem_span x := Submodule.smul_mem _ _ (AffineLie.standard.cobracket_mem_span x)
  coJacobi := by
    simp only [LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.comp_smul,
      LinearMap.smul_comp, ← smul_add]
    exact congrArg (fun f => q • q • f) AffineLie.standard.coJacobi
  cocycle := by rw [map_smul, AffineLie.standard.cocycle, smul_zero]

/-- There is a QUE algebra with the cobracket `q δ`. -/
theorem exists_isQuantization (q : ℚ) :
    ∃ A : QUEAlgebra ℚ AffineLie, A.IsQuantization (q • AffineLie.standard.cobracket) := by
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra ℚ
  exact ⟨_, LieBialgebra.FormalDimod.isQuantization_quantQUE (multiple q) ⟨Φ, hΦ⟩⟩

/-- If a QUE algebra has the cobracket `q δ` and there are `x` and `y ≠ 0` with `⁅x, y⁆ = y` and
`Δ y - Δᵒᵖ y = h (x ⊗ y - y ⊗ x)` modulo `h²`, then `q = 1`. -/
theorem eq_one_of_cobracket_eq {A : QUEAlgebra ℚ AffineLie} {q : ℚ}
    (hA : A.IsQuantization (q • AffineLie.standard.cobracket)) {x y : AffineLie} (hy : y ≠ 0)
    (hxy : ⁅x, y⁆ = y) (h : A.cobracket y =
      UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ UniversalEnvelopingAlgebra.ι ℚ y -
        UniversalEnvelopingAlgebra.ι ℚ y ⊗ₜ UniversalEnvelopingAlgebra.ι ℚ x) : q = 1 := by
  let ι := (UniversalEnvelopingAlgebra.ι ℚ :
    AffineLie →ₗ⁅ℚ⁆ UniversalEnvelopingAlgebra ℚ AffineLie).toLinearMap
  have hι : Function.Injective (TensorProduct.map ι ι) :=
    TensorProduct.map_injective_of_flat_flat _ _ ι_injective ι_injective
  have h₀ : q • AffineLie.standard.cobracket y = x ⊗ₜ[ℚ] y - y ⊗ₜ[ℚ] x := hι (by
    rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact (LinearMap.congr_fun hA y).symm.trans h)
  have hf : y.fst = 0 := by simpa using (congrArg AffineLie.fst hxy).symm
  have hn : y.snd ≠ 0 := fun h => hy (AffineLie.ext hf h)
  have hx : x.fst = 1 := by simpa [hf, hn] using congrArg AffineLie.snd hxy
  -- the coefficient of `x ⊗ y` in both tensors
  have h₁ := congrArg (TensorProduct.lift
    ((LinearMap.lsmul ℚ ℚ).compl₁₂ AffineLie.fstL AffineLie.sndL)) h₀
  simpa [AffineLie.standard_cobracket_apply, AffineLie.wedge, hf, hn, hx] using h₁

end FurtherTheorems.LieQuantization.Affine

end
