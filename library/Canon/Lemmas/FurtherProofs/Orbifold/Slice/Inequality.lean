/-
Connections in a slice satisfy an elliptic inequality.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Divergence
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.FarOut

/-!
# Connections in a slice

Let `A + a` be a connection in the slice of `A`.  Then an operator of Dirac type maps `a` to a
section which is bounded by `1 + ‖a‖ + ‖a‖ ^ 2`, with a constant that only depends on bounds of `A`
and of the difference of the self-dual curvatures.  So `a` tends to zero on cylindrical ends if it
is in `L⁴` and both connections solve the perturbed equation of anti-self-duality there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.norm_sum_valueSymbol_le`: the inequality.
* `FurtherProofs.Orbifold.Perturbation.tendsto_cocompact`: solutions in a slice tend to zero.
-/

open scoped Quaternion Topology
open MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace} {x : M}

/-- **An elliptic inequality for connections in a slice.** -/
theorem QuaternionBundle.norm_sum_valueSymbol_le (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h0 : F.deformation A a x 0 = 0) {K L : ℝ} (hK : ‖A x‖ ≤ K)
    (hL : ‖selfDualForm (F.selfDualCurvature (A + a)) x - selfDualForm (F.selfDualCurvature A) x‖ ≤
      L) : ‖∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i a x)‖ ≤
        (32 * K + 2) * (1 + ‖a x‖ + ‖a x‖ ^ 2) + L := by
  have h1 : F.deformation A a x = selfDualForm (F.selfDualCurvature (A + a)) x -
      selfDualForm (F.selfDualCurvature A) x -
        (1 / 2 : ℝ) • PropertyP.formBracket (a x) (a x) := by
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [h0, selfDualForm, PropertyP.formBracket_apply_zero, Ring.lie_def]
    · have h2 : F.selfDualCurvature (A + a) i x = _ :=
        selfDualCurvature_add (hA.1.isDiffAt x) (ha.1.isDiffAt x) i
      simp only [selfDualForm, PiLp.sub_apply, PiLp.smul_apply, Fin.cons_succ, h2]
      abel
  rw [← sub_eq_iff_eq_add.2 (F.deformation_eq A a x), h1]
  have h2 : ‖PropertyP.formBracket (A x) (a x)‖ ≤ 32 * (K * ‖a x‖) :=
    (PropertyP.norm_formBracket_le _ _).trans (by gcongr)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  refine (norm_sub_le_of_le (norm_sub_le_of_le hL (PropertyP.norm_half_formBracket_self_le _))
    h2).trans ?_
  nlinarith [norm_nonneg (a x), mul_nonneg hK0 (sq_nonneg ‖a x‖), sq_nonneg ‖a x‖]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J} {F' : ∀ k, MetricBundle (Φ k).frame ℍ[ℝ]}

omit [SigmaCompactSpace M] in
/-- **Solutions in a slice tend to zero** on cylindrical ends. -/
theorem Perturbation.tendsto_cocompact (P : Perturbation F) (hτ : IsEndSystem τ Φ)
    (hF : ∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Φ k).map) (hA : F.IsConnection A)
    (hK : ∃ K, ∀ x, ‖A x‖ ≤ K) (hR : ∃ R, ∀ x, R < τ x → P.equation A x = 0)
    (ha : F.IsConnection a) (ha4 : MemLp a 4 T.volume) (h : P.equation (A + a) = 0)
    (hc : F.IsCoclosed A a) : Tendsto a (cocompact M) (𝓝 0) := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨R, hR⟩ := hR
  have hb {B : M → FormSpace} (hB : F.IsConnection B) (x : M) : ‖P.toFun B x‖ ≤ P.bound :=
    NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hB))
  refine hτ.tendsto_cocompact_of_memLp hF ha.1 ha4 (R := R + 1)
    (B := 32 * K + 2 + (P.bound + P.bound)) fun x hx => (QuaternionBundle.norm_sum_valueSymbol_le hA
      ha ((F.isCoclosed_iff hA ha).1 hc x) (hK x) (L := P.bound + P.bound) ?_).trans ?_
  · rw [eq_neg_of_add_eq_zero_left (congrFun h x), eq_neg_of_add_eq_zero_left (hR x (by linarith))]
    exact norm_sub_le_of_le ((norm_neg _).trans_le (hb (hA.add ha) x))
      ((norm_neg _).trans_le (hb hA x))
  · rw [add_mul _ (P.bound + P.bound : ℝ)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
      (by linarith [norm_nonneg (a x), sq_nonneg ‖a x‖]))

end FurtherProofs.Orbifold
