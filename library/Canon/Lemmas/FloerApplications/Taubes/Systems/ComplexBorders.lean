/-
Complex linear equations on a punctured surface become uniquely solvable with complex unknowns.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedSquare
import Canon.Lemmas.FloerApplications.Taubes.Systems.TermOperators
import Canon.Lemmas.FloerApplications.Taubes.Systems.Weighted
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairedBorders

/-!
# Complex linear equations on a punctured surface

A linear equation on a punctured surface which is complex linear becomes uniquely solvable if
finitely many complex unknowns and equations are added, which are given by test functions.  This
holds for the equations with exponential weights, too.

## Main results

* `FarFloer.Taubes.squareVector_I_mul`, `FarFloer.Taubes.squareForm_I_mul`: functions that are
  multiplied by `i`.
* `FarFloer.Taubes.exists_isRegular_double`: **complex linear equations.**
* `FarFloer.Taubes.exists_complexBorder`: equations with exponential weights.
-/

universe u

open Complex EmbeddedContact Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [IsManifold 𝓘(ℂ) ω v.Domain]

section I

variable [T1Space v.Domain] (hY : IsSurfaceField v σ l Y)

private theorem coeFn_squareI (f : SquareField hY) :
    squareI (surfaceMetric hY) f =ᵐ[(surfaceMetric hY).volume] fun z => I * f z := by
  filter_upwards [mulI.coeFn_compLpL f] with p hp
  exact hp.trans (by simp [mulI])

/-- Functions that are multiplied by `i`. -/
theorem squareVector_I_mul (f : v.Domain → ℂ) : squareVector hY (fun z => I * f z) =
    squareI (surfaceMetric hY) (squareVector hY f) := by
  by_cases h : MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume
  · have h' : MemLp (fun z : surface v => I * f z) 2 (surfaceMetric hY).volume := h.const_mul I
    rw [squareVector, squareVector, dif_pos h, dif_pos h']
    refine Lp.ext ?_
    filter_upwards [h.coeFn_toLp, h'.coeFn_toLp, coeFn_squareI hY h.toLp] with p h1 h2 h3
    rw [h2, h3, h1]
  · have h' : ¬MemLp (fun z : surface v => I * f z) 2 (surfaceMetric hY).volume := fun h' =>
      h ((h'.const_mul (-I)).ae_eq (.of_forall fun p => by simp [← mul_assoc]))
    rw [squareVector, squareVector, dif_neg h, dif_neg h', map_zero]

theorem squareForm_I_mul (w : v.Domain → ℂ) : squareForm hY (fun z => I * w z) =
    -(squareForm hY w ∘L jetsI (surfaceMetric hY)) := by
  refine ContinuousLinearMap.ext fun K => ?_
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  change ⟪squareVector hY (fun z => I * w z), F.jetValue K⟫ =
    -⟪squareVector hY w, F.jetValue (jetsI (surfaceMetric hY) K)⟫
  rw [squareVector_I_mul, L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_squareI hY (squareVector hY w),
    MetricBundle.coeFn_jetValue_mapJets (isParallel_mulI (surfaceMetric hY)) K] with z h1 h2
  rw [h1, jetsI, h2, Complex.inner, Complex.inner]
  simp [mulI]
  ring

end I

variable [CompactSpace v.Domain] [T2Space v.Domain] (hY : IsSurfaceField v σ l Y)

/-- Test functions are dense in the square integrable functions. -/
theorem denseRange_squareTest : DenseRange (squareTest hY) := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  refine fun G => closure_minimal (range_subset_iff.2 fun J => ?_) isClosed_closure
    (F.denseRange_jetValue G)
  refine MetricBundle.jets_induction (isClosed_closure.preimage F.jetValue.continuous)
    (fun J u hu hJ => subset_closure ?_) J
  obtain ⟨g, hg, hgu⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hu
  exact ⟨⟨g, hg⟩, Lp.ext ((coeFn_squareTest hY _).trans
    (hJ.fst_ae_eq.trans (.of_eq (funext hgu).symm)).symm)⟩

theorem squareVector_coe (f : surfaceTests v) : squareVector hY f = squareTest hY f :=
  dif_pos (memLp_of_mem_surfaceTests hY f.2)

/-- **Complex linear equations** become uniquely solvable with complex unknowns and equations that
are given by test functions. -/
theorem exists_isRegular_double {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hB : IsBoundedTerm v B)
    (hB' : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    (hA : ∀ p ∈ v.punctures, Ends.IsSymmetricLoop (A p) ∧ IsNondegeneratePotential (A p))
    (hBA : HasEndLoops σ l A B)
    (hBI : ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, B z (I • q) = I * B z q) :
    ∃ b : ValueBorder v.Domain, (∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) ∧
      ∃ κ, SurfaceSystem.IsRegular ⟨B, A, b.double⟩ hY κ := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have h1 := isFredholm_termOperator (hY := hY) hB
    (fun z hz P => (hB' z hz P).trans (by gcongr; norm_num))
      fun p hp => ⟨(hA p hp).1, (hA p hp).2, hBA p hp⟩
  obtain ⟨m, n, u, q, hu, hq, h2⟩ := exists_isInvertible_borderedBy_pairs h1
    (J := jetsI (surfaceMetric hY)) (J' := squareI (surfaceMetric hY))
    (DFunLike.congr_fun (jetsI_comp_jetsI_surface hY)) (DFunLike.congr_fun (compLpL_comp_self
      (ContinuousLinearMap.ext fun z => by simp [mulI, ← mul_assoc])))
    (DFunLike.congr_fun (termOperator_comp_jetsI hY hB hBI)) (denseRange_squareTest hY)
    (W := range fun w : surfaceTests v => squareForm hY w) fun K hK => F.injective_jetValue
      (((denseRange_squareTest hY).eq_zero_of_inner_right ℝ fun w =>
        squareVector_coe hY w ▸ hK _ ⟨w, rfl⟩).trans (map_zero _).symm)
  choose ψ hψ using hu
  choose w hw using hq
  simp only [← hψ, ← hw, ← squareVector_coe] at h2
  have h3 (k : Fin 2) : k = 0 ∨ k = 1 := by lia
  have h4 (k : Fin 2) (f : v.Domain → ℂ) : squareVector hY (fun z => I ^ (k : ℕ) * f z) =
      if k = 0 then squareVector hY f
      else squareI (surfaceMetric hY) (squareVector hY f) := by
    rcases h3 k with rfl | rfl
    · simp
    · simpa using squareVector_I_mul hY f
  have h5 (k : Fin 2) (f : v.Domain → ℂ) : squareForm hY (fun z => I ^ (k : ℕ) * f z) =
      if k = 0 then squareForm hY f else -squareForm hY f ∘L jetsI (surfaceMetric hY) := by
    rcases h3 k with rfl | rfl
    · simp
    · simpa using squareForm_I_mul hY f
  let b : ValueBorder v.Domain := ⟨m, n, fun i => ψ i, fun i => w i⟩
  set S := SurfaceSystem.operator ⟨B, A, b.double⟩ hY hB
  have h6 : S.IsInvertible := (congrArg (fun T : _ →L[ℝ] _ => T.IsInvertible) (congrArg₂
    (fun f g => borderedBy (termOperator hY hB) f g 0) (funext fun j => h4 j.modNat _)
      (funext fun j => h5 j.modNat _))).mpr h2
  refine ⟨b, ?_, (‖S.inverse‖ + 1)⁻¹, hB, fun z P hz => hB' z hz P, fun p hp => (hA p hp).1,
    fun p hp => (hA p hp).2, hBA, even_two.mul_left m, h6, by positivity, fun x => ?_⟩
  · rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(ψ i).2, (w i).2]
  · have h7 := S.inverse.le_opNorm (S x)
    rw [h6.inverse_apply_self] at h7
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h7.trans (by gcongr; simp)

variable {X : v.Domain → ℂ} (hX : IsSurfaceField v σ l X) {r δ : ℝ} {G : v.Domain → ℝ}
  (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ) {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
include hr hrδ

/-- **Complex linear equations with exponential weights** become uniquely solvable with complex
unknowns and equations. -/
theorem exists_complexBorder (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)
    (hTI : ∀ z ∈ v.interior, ∀ w, T z (I * w) = I * T z w) :
    ∃ b : ValueBorder v.Domain, (∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) ∧
      ∃ κ, (weightedSystem hX hG T A b.double).IsRegular hX κ := by
  have h1 : (weightedPotential hX hG T).1 = fun z => T z +
      ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (G z : ℂ)) z) := by
    rw [weightedPotential_eq hX hG hT]
    rfl
  refine exists_isRegular_double hX
    (isBoundedTerm_weightedSystem hX hG hT A ⟨0, 0, Fin.elim0, Fin.elim0⟩)
    (fun z _ P => ?_)
    (fun p hp => ⟨(hT.weighted hX hG).isSymmetricLoop p hp, hA p hp r ⟨hr, hrδ.le⟩⟩)
    (hasEndLoops_weightedSystem hX hG hT ⟨0, 0, Fin.elim0, Fin.elim0⟩) fun z hz q => ?_
  · simp
  · simp [h1, hTI z hz, mul_add, mul_left_comm I]

end FarFloer.Taubes
