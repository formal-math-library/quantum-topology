/-
Coclosed one-forms with small support for a flat connection over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalForms

/-!
# Coclosed one-forms with small support

For a flat connection over an orbifold of dimension three the exterior derivatives of one-forms are
coclosed.  So over each open set there are coclosed one-forms which are not zero.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_eq_covExtDeriv`: exterior derivatives are
  coclosed.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_covDivergence_eq_zero_of_isOpen`: forms with
  support in an open set.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The curvature near a flat connection. -/
private theorem starCurvature_add (hA : F.IsConnection A) (h0 : F.starCurvature A = 0)
    (hc : F.IsConnection c) (x : X) (i : Fin 3) : F.starCurvature (A + c) x i =
      F.covExtDeriv A c (i + 1) (i + 2) x + ⁅c x (i + 1), c x (i + 2)⁆ := by
  refine (curvature_add (hA.1.isDiffAt x) (hc.1.isDiffAt x) _ _).trans ?_
  rw [show F.curvature A (i + 1) (i + 2) x = 0 from
    congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (congrFun h0 x), zero_add]

/-- The identity of Bianchi for the sum of a connection and a one-form. -/
private theorem covDivergence_starCurvature_add (hA : F.IsConnection A) (hc : F.IsConnection c)
    (x : X) : F.covDivergence A (F.starCurvature (A + c)) x =
      -∑ i, ⁅c x i, F.starCurvature (A + c) x i⁆ := by
  rw [eq_neg_iff_add_eq_zero, ← divergence_starCurvature (hA.add hc) x, covDivergence, add_assoc,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Pi.add_apply, PiLp.add_apply, Ring.lie_def, Ring.lie_def, Ring.lie_def]
  noncomm_ring

/-- **Exterior derivatives are coclosed** for a flat connection. -/
theorem exists_eq_covExtDeriv (hA : F.IsConnection A) (h0 : F.starCurvature A = 0)
    (hc : F.IsConnection c) : ∃ b, F.IsConnection b ∧ F.covDivergence A b = 0 ∧
      ∀ x i, b x i = F.covExtDeriv A c (i + 1) (i + 2) x := by
  have hc' : F.IsConnection (-c) := neg_one_smul ℝ c ▸ hc.const_smul (-1)
  have h1 := isConnection_starCurvature (hA.add hc)
  have h2 := isConnection_starCurvature (hA.add hc')
  have h3 (x : X) (i : Fin 3) : F.starCurvature (A + -c) x i =
      -F.covExtDeriv A c (i + 1) (i + 2) x + ⁅c x (i + 1), c x (i + 2)⁆ := by
    rw [starCurvature_add hA h0 hc', ← neg_one_smul ℝ c, covExtDeriv_smul (hc.1.isDiffAt x)]
    simp [Ring.lie_def]
  refine ⟨(1 / 2 : ℝ) • (F.starCurvature (A + c) - F.starCurvature (A + -c)),
    (h1.sub h2).const_smul _, funext fun x => ?_, fun x i => ?_⟩
  · rw [covDivergence_smul ((h1.sub h2).1.isDiffAt x), covDivergence_sub (h1.1.isDiffAt x)
      (h2.1.isDiffAt x), covDivergence_starCurvature_add hA hc,
      covDivergence_starCurvature_add hA hc']
    refine smul_eq_zero_of_right _ ?_
    simp only [starCurvature_add hA h0 hc, h3, Fin.sum_univ_three, Ring.lie_def, Fin.isValue,
      zero_add, Fin.reduceAdd, Pi.neg_apply, PiLp.neg_apply]
    noncomm_ring
  · show (1 / 2 : ℝ) • (F.starCurvature (A + c) x i - F.starCurvature (A + -c) x i) = _
    rw [starCurvature_add hA h0 hc, h3]
    module

variable [T2Space X]

/-- **Coclosed one-forms with small support**: for a flat connection there are coclosed one-forms
over each open set which is not the whole orbifold. -/
theorem exists_covDivergence_eq_zero_of_isOpen [PreconnectedSpace X] (hA : F.IsConnection A)
    (h0 : F.starCurvature A = 0) {O : Set X} (hO : IsOpen O) (hO' : O.Nonempty) (hO1 : O ≠ univ) :
    ∃ b, F.IsConnection b ∧ F.covDivergence A b = 0 ∧ b ≠ 0 ∧ ∀ x ∉ O, b x = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q ≠ 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, fun h => one_ne_zero (congrArg (fun q : ℍ[ℝ] => q.imI) h)⟩
  obtain ⟨c, hc, hcO, y, i, hy⟩ :=
    F.exists_inner_covExtDeriv_ne_zero A (q := fun _ _ => q) (fun _ _ => hq) hO hO' hO1
  obtain ⟨b, hb, hb0, hbc⟩ := exists_eq_covExtDeriv hA h0 hc
  refine ⟨b, hb, hb0, fun h => hy ?_, fun x hx => PiLp.ext fun i => ?_⟩
  · rw [← hbc, h]
    exact inner_zero_right q
  · rw [hbc, covExtDeriv_eq_zero_of_notMem_tsupport fun h => hx (hcO h)]
    rfl

end FurtherProofs.Orbifold.QuaternionBundle
