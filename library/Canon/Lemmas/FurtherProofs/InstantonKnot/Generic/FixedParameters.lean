/-
Further perturbations do not change the linearised problem where their coefficients vanish.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Universal

/-!
# Parameters without further perturbations

Perturbations whose coefficients depend on the parameter are added to a family of equations.  Where
the coefficients vanish with their derivatives, neither the equation nor the linearised problem
changes.

## Main results

* `FurtherProofs.InstantonKnot.Family.isLinearization_addTerms_iff`: the linearised problem.
* `FurtherProofs.InstantonKnot.Family.isRegularTo_addTerms`: regular families.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {ι : Type} [Fintype ι] [T2Space M]
  (P : Family F Λ) {R : ι → Perturbation F} (hR : ∀ i, (R i).HasCompactDomain)
  {K : Set M} (hK : IsCompact K) (hRK : ∀ i, (R i).support ⊆ K) (hPK : Disjoint P.core K)
  {b : ι → Λ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) {c : Λ → (M → FormSpace) → Φ}
  {l : Λ} {A : M → FormSpace}

/-- **The linearised problem** does not change where the coefficients vanish with their
derivatives. -/
theorem isLinearization_addTerms_iff (hA : F.IsConnection A) (h0 : ∀ i, b i l = 0)
    (h1 : ∀ i, HasFDerivAt (b i) (0 : Λ →L[ℝ] ℝ) l)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ} :
    ((P.addTerms hR hK hRK hPK hb).problem c).IsLinearization (l, A) L ↔
      (P.problem c).IsLinearization (l, A) L := by
  refine forall_congr' fun m => forall_congr' fun J => forall_congr' fun w => forall_congr'
    fun hJ => and_congr (eventually_congr ?_) Iff.rfl
  have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have h2 : eLpNorm (fun x => toForm (w x)) 2 T.volume ≠ ⊤ :=
    (toForm.toContinuousLinearMap.comp_memLp'
      ((memLp_congr_ae hJ.fst_ae_eq).1 (Lp.memLp J.1.fst))).eLpNorm_ne_top
  filter_upwards [ae_all_iff.2 fun i => Perturbation.ae_majorant_ne_top (P := R i) ha.1 h2]
    with x hx
  have h3 (i : ι) : HasDerivAt (fun s : ℝ => b i (l + s • m) •
      (R i).toFun (A + s • fun x => toForm (w x)) x) 0 0 := by
    have h4 : HasDerivAt (fun s : ℝ => l + s • m) m 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add l
    have h5 : HasFDerivAt (b i) (0 : Λ →L[ℝ] ℝ) (l + (0 : ℝ) • m) := by
      rw [zero_smul, add_zero]
      exact h1 i
    refine ((h5.comp_hasDerivAt (0 : ℝ) h4).smul
      (Perturbation.hasDerivAt_toFun hA ha x (hx i))).congr_deriv ?_
    simp [h0]
  have h4 : HasDerivAt (fun s : ℝ => ∑ i, b i (l + s • m) •
      (R i).toFun (A + s • fun x => toForm (w x)) x) 0 0 := by
    simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h3 i
  have h5 (s : ℝ) : ((P.addTerms hR hK hRK hPK hb).problem c).sliceEquation (l, A)
      (s • (m, fun x => toForm (w x))) x = (P.problem c).sliceEquation (l, A)
        (s • (m, fun x => toForm (w x))) x + ∑ i, b i (l + s • m) •
          (R i).toFun (A + s • fun x => toForm (w x)) x := by
    have h6 := congrFun (P.addTerms_term hR hK hRK hPK hb (l + s • m)
      (A + s • fun x => toForm (w x))) x
    rw [Pi.add_apply, Finset.sum_apply] at h6
    refine (congrArg (fun v => F.theory.equation (P.metric (l + s • m))
      (A + s • fun x => toForm (w x)) x + v + F.theory.fixing (P.metric l) A
        (s • fun x => toForm (w x)) x) h6).trans ?_
    rw [← add_assoc, add_right_comm]
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ((h.sub h4).congr_deriv (sub_zero _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact eq_sub_of_add_eq (h5 s).symm
  · exact ((h.add h4).congr_deriv (add_zero _)).congr_of_eventuallyEq (.of_forall h5)

/-- **Regular families.**  The family with further perturbations is regular if it is so where their
coefficients are positive and if the family without them is regular elsewhere. -/
theorem isRegularTo_addTerms {S : Set (Λ × (M → FormSpace))} {k : ℤ} (hb0 : ∀ i l, 0 ≤ b i l)
    (h : (P.problem c).IsRegularTo {z | z ∈ S ∧ ∀ i, b i z.1 = 0} k)
    (h' : ((P.addTerms hR hK hRK hPK hb).problem c).IsRegularTo {z | z ∈ S ∧ ∃ i, b i z.1 ≠ 0} k) :
    ((P.addTerms hR hK hRK hPK hb).problem c).IsRegularTo S k := by
  rintro ⟨l, A⟩ ⟨hz, hzS⟩ L hL
  by_cases h0 : ∀ i, b i l = 0
  swap
  · exact h' (l, A) ⟨hz, hzS, not_forall.1 h0⟩ L hL
  refine h (l, A) ⟨⟨hz.1, ?_, hz.3⟩, hzS, h0⟩ L
    ((P.isLinearization_addTerms_iff hR hK hRK hPK hb hz.1.1 h0 fun i => ?_).1 hL)
  · rw [← hz.2]
    funext x
    have h1 := congrFun (P.addTerms_term hR hK hRK hPK hb l A) x
    simp only [h0, zero_smul, Finset.sum_const_zero, add_zero] at h1
    exact congrArg (F.theory.equation (P.metric l) A x + ·) h1.symm
  · have h1 := ((hb i).differentiable (by simp)).differentiableAt (x := l) |>.hasFDerivAt
    have h2 : IsLocalMin (b i) l := .of_forall fun m => (h0 i).trans_le (hb0 i m)
    rwa [h2.fderiv_eq_zero] at h1

end FurtherProofs.InstantonKnot.Family
