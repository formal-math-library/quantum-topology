/-
Gauge transformations keep the signs of pairs of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.HalfTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.QuaternionForms

/-!
# Gauge transformations keep the signs of pairs

Operators on one-forms with imaginary values, which are complex linear on the ends, have complex
signs in pairs.  Gauge transformations keep these signs, since they are squares on forms with values
in all quaternions.

## Main result

* `FurtherProofs.InstantonKnot.IsEndField.pairSigns_carried_conjugate`: **transforms have the same
  signs**.
-/

open scoped Manifold ContDiff Quaternion
open Manifold MeasureTheory
open FurtherProofs.PropertyP (lpSmul coeFn_lpSmul IsAlmostComplex)
open FurtherProofs.InstantonKnot.MetricBundle (pairJets trivial jetValue_pairJets
  jetValue_jetSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

section Turn

variable {g : F.gaugeGroup} {b : Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume ≃L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume}
  (hb : ∀ f, b f =ᵐ[T.volume] fun x => WithLp.toLp 2 fun i => g.1 x * star (f x i))
include hb

private theorem fieldMulL_turn {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hw : (trivial T ℝ).values.IsBounded w) (f : Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume) :
    fieldMulL T.volume _ (hw.memLp (formProduct ℍ[ℝ])) (b f) =
      b (fieldMulL T.volume _ (hw.memLp (formProduct ℍ[ℝ])) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL (hw.memLp (formProduct ℍ[ℝ])) (b f), hb f,
    hb (fieldMulL T.volume _ (hw.memLp (formProduct ℍ[ℝ])) f),
    coeFn_fieldMulL (hw.memLp (formProduct ℍ[ℝ])) f] with x h1 h2 h3 h4
  rw [h1, h3, h2, h4]
  refine PiLp.ext fun i => ?_
  change ∑ k, productMatrix (w x) i k • (g.1 x * star (f x k)) =
    g.1 x * star (∑ k, productMatrix (w x) i k • f x k)
  simp [Finset.mul_sum]

private theorem lpSmul_turn {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ)
    (f : Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume) :
    lpSmul _ hθ (b f) = b (lpSmul _ hθ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hθ (b f), hb f, hb (lpSmul _ hθ f), coeFn_lpSmul hθ f]
    with x h1 h2 h3 h4
  rw [h1, h3, h2, h4]
  refine PiLp.ext fun i => ?_
  change θ x • (g.1 x * star (f x i)) = g.1 x * star (θ x • f x i)
  simp

/-- The square of half of a gauge transformation. -/
private theorem turn_turn
    (f : Lp (ImaginaryForm 4) 2 T.volume × Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :
    b (b (joinLp T f)) = joinLp T (QuaternionBundle.conjugateLp g f.1, f.2) := by
  refine Lp.ext ?_
  filter_upwards [hb (b (joinLp T f)), hb (joinLp T f), coeFn_joinLp f,
    coeFn_joinLp (QuaternionBundle.conjugateLp g f.1, f.2),
    QuaternionBundle.coeFn_conjugateLp g f.1] with x h1 h2 h3 h4 h5
  rw [h1, h4, h2, h3, h5, toForm_conjugate]
  refine PiLp.ext fun i => ?_
  have h6 : star (g.1 x) = (g.1 x)⁻¹ := eq_inv_of_mul_eq_one_right <| by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, g.2.2 x]
    simp
  change g.1 x * star (g.1 x * star (toForm (f.1 x) i + (f.2 x i : ℍ[ℝ]))) =
    g.1 x * toForm (f.1 x) i * (g.1 x)⁻¹ + (f.2 x i : ℍ[ℝ])
  rw [star_mul, star_star, h6, ← mul_assoc, mul_add, add_mul, ← Quaternion.coe_commutes (f.2 x i),
    mul_assoc (f.2 x i : ℍ[ℝ]), mul_inv_cancel₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup g.2 x),
    mul_one]

end Turn

/-- An injective map shows that maps commute. -/
theorem comm_of_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    {a p : X → X} {b q : Y → Y} (ha : ∀ u, f (a u) = b (f u)) (hp : ∀ u, f (p u) = q (f u))
    (h : ∀ y, q (b y) = b (q y)) (u : X) : p (a u) = a (p u) :=
  hf (by rw [hp, ha, ha, hp, h])

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {Φ : κ → T.End J}
  {v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ} {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
  {s : M → ℝ} (h : IsEndField Φ v w s) {p q p' q' r m : ℕ}
  {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
  {S' : F.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q' → ℝ)}
  {R : (trivial T ℝ).forms.jets × (Fin r → ℝ) →L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume × (Fin m → ℝ)}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Gauge transformations keep the signs of pairs**, if some operator on forms with real values is
complex linear on the ends, too. -/
theorem IsEndField.pairSigns_carried_conjugate (hR : R.IsInvertible)
    (hR₀ : (trivial T ℝ).forms.IsLocallyNear
      ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0) (corner R))
    (hRc : IsAlmostComplex (pairJets (trivial T ℝ).isParallelPairing_formProduct h.isBounded)
      (fieldMulL T.volume _ (h.isBounded.memLp (formProduct ℝ))) (corner R))
    (hS : S.IsInvertible) (hS₀ : corner S ∈ h.operators F) (hS' : S'.IsInvertible)
    (hS₀' : corner S' ∈ h.operators F) (g : F.boundedGaugeGroup) :
    pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S
        (carried (QuaternionBundle.conjugateJets g)
          (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv S') =
      pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S S' := by
  obtain ⟨a, b, ha, hb, hab⟩ := QuaternionBundle.exists_halfTurn g
  have hH := h.isEndStructure ℍ[ℝ]
  have hB := F.toMetricBundle.isParallelPairing_formProduct
  have ha' (u) : F.forms.jetValue (a u) = b (F.forms.jetValue u) :=
    Lp.ext ((ha u).trans (hb _).symm)
  have hA := comm_of_injective F.forms.injective_jetValue ha' (jetValue_pairJets hB h.isBounded)
    (fieldMulL_turn hb h.isBounded)
  have hs := comm_of_injective F.forms.injective_jetValue ha' (jetValue_jetSmul h.isBoundedCutoff)
    (lpSmul_turn hb h.isBoundedCutoff)
  have hg := map_join F.forms.injective_jetValue jetValue_joinJets (a := fun u => a (a u))
    (b := fun u => b (b u)) (a₂ := fun u => u) (b₂ := fun u => u)
    (fun u => (ha' _).trans (congrArg b (ha' u))) (QuaternionBundle.jetValue_conjugateJets g)
    (fun _ => rfl) (turn_turn hb)
  exact pairSign_carried_of_square (hH.pairJ_comp_pairJ hB) hH.pairLp_comp_pairLp
    (pairJets_joinJets h.isBounded) (jetSmul_joinJets h.isBoundedCutoff)
    (fieldMulL_joinLp h.isBounded) (lpSmul_joinLp h.isBoundedCutoff) hA hs
    (fieldMulL_turn hb h.isBounded) (lpSmul_turn hb h.isBoundedCutoff) hg (turn_turn hb) hR hRc
    (𝒟 := {L | F.forms.IsLocallyNear (F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0) L}) hab
    (fun L hL L' hL' => hH.isAlmostComplex hH hB hL hL') hS
    ⟨hS₀.2, isLocallyNear_joinJets hS₀.1 hR₀ corner_carried_together⟩ hS'
    ⟨hS₀'.2, isLocallyNear_joinJets hS₀'.1 hR₀ corner_carried_together⟩

end FurtherProofs.InstantonKnot
