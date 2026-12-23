/-
The series of configuration space integrals in degrees zero and one.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Configuration space series in low degree

The terms of degree zero and one of the series of configuration space integrals of a knot and of
the anomaly.

* `Jacobi.knotConfigurationTerm_zero`, `Jacobi.knotConfigurationTerm_one`.
* `Jacobi.bottTaubesAnomalyTerm_zero`, `Jacobi.bottTaubesAnomalyTerm_one`.
* `Jacobi.Diagram.anomalyIntegral_singleChord`: the chord on the line has integral one.
-/

open MeasureTheory
open scoped Manifold

noncomputable section

namespace Jacobi

namespace Diagram

/-- A graph in which every trivalent vertex has its three edges end on at most one leg has a
loop: with one vertex and one leg there is no graph without small loop. -/
theorem not_isLoopFree_one_one (D : Diagram (Fin 1) (Fin 1)) : ¬ D.IsLoopFree := by
  intro h
  have key : ∀ i : Fin 3, D.pair (Sum.inl (0, i)) = Sum.inr 0 := by
    intro i
    rcases hx : D.pair (Sum.inl (0, i)) with ⟨v, j⟩ | l
    · exact absurd (by rw [hx, Subsingleton.elim v 0]; rfl) (h (Sum.inl (0, i)))
    · rw [Subsingleton.elim l 0]
  have := D.pair.injective ((key 0).trans (key 1).symm)
  simp at this

/-- A graph with vertices and no leg has no class on the circle. -/
theorem not_isLegLinked_of_no_leg {t : ℕ} (D : Diagram (Fin (t + 1)) (Fin 0)) :
    ¬ D.IsLegLinked := fun h => (h 0).choose.elim0

/-- The only graph with two legs and no trivalent vertex is one chord. -/
theorem eq_singleChord (D : Diagram (Fin 0) (Fin 2)) : D = singleChord := by
  apply Diagram.ext
  rintro (⟨v, _⟩ | l)
  · exact v.elim0
  · rcases hx : D.pair (Sum.inr l) with ⟨v, _⟩ | m
    · exact v.elim0
    · have hne : m ≠ l := fun e => D.pair_ne (Sum.inr l) (by rw [hx, e])
      fin_cases l <;> fin_cases m <;> first | exact absurd rfl hne | rfl

/-- A chord has no small loop. -/
theorem isLoopFree_singleChord : singleChord.IsLoopFree := by
  unfold IsLoopFree singleChord
  decide

/-- The value of the solid angle form in coordinates. -/
theorem solidAngleForm_det (y u v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.solidAngleForm y ![u, v] = (4 * Real.pi * ‖y‖ ^ 3)⁻¹ *
      (y 0 * (u 1 * v 2 - u 2 * v 1) - u 0 * (y 1 * v 2 - y 2 * v 1) +
        v 0 * (y 1 * u 2 - y 2 * u 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  have h : Manifold.spaceVolume ![y, u, v] = Matrix.det (!![y 0, u 0, v 0; y 1, u 1, v 1;
      y 2, u 2, v 2] : Matrix (Fin 3) (Fin 3) ℝ) := by
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
      (![y, u, v] ∘ Fin.cast rfl) = _
    rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
      Module.Basis.det_apply]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  show (4 * Real.pi * ‖y‖ ^ 3)⁻¹ * Manifold.spaceVolume ![y, u, v] = _
  rw [h]
  congr 1
  simp [Matrix.det_fin_three]
  ring

/-- The spherical coordinates give unit vectors. -/
theorem norm_lineDirection (q : ℝ × ℝ) : ‖lineDirection q‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [lineDirection, Fin.sum_univ_three]
  linear_combination Real.sin q.1 ^ 2 * Real.sin_sq_add_cos_sq q.2 + Real.sin_sq_add_cos_sq q.1

/-- The form of one chord on the lines is the area form of the sphere of directions. -/
theorem anomalyDensity_singleChord
    (c : (ℝ × ℝ) × (Fin 0 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    anomalyDensity (m := 0) singleChord c = Real.sin c.1.1 / (4 * Real.pi) := by
  have hT : edgeTails singleChord = {Sum.inr 0} := by unfold singleChord; decide
  have hu : (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  have hne : (1 : Equiv.Perm (HalfEdge (Fin 0) (Fin 2))) ≠ Equiv.swap (Sum.inr 0) (Sum.inr 1) := by
    decide
  have h1 : lineParameter c.2.1 1 = 1 := by simp [lineParameter, Fin.snoc]
  have h0 : lineParameter c.2.1 0 = 0 := rfl
  rw [anomalyDensity, directionFormValue, hT, hu, Finset.sum_pair hne]
  simp [singleChord, linePosition, lineFrame, vertexOf, h0, h1, solidAngleForm_det,
    norm_lineDirection]
  simp [lineDirection, lineDirectionTheta, lineDirectionPhi]
  have e1 := Real.sin_sq_add_cos_sq c.1.2
  have e2 := Real.sin_sq_add_cos_sq c.1.1
  field_simp
  ring_nf
  linear_combination (norm := ring_nf) (2 * Real.sin c.1.1 * (Real.sin c.1.1 ^ 2 +
    Real.cos c.1.1 ^ 2)) * e1 + 2 * Real.sin c.1.1 * e2

/-- The domain of one chord is the whole chart of the sphere. -/
theorem anomalyDomain_singleChord :
    anomalyDomain (m := 0) singleChord =
      (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) ×ˢ Set.univ := by
  ext c
  simp only [anomalyDomain, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp [lineParameter, Fin.snoc]
  · have h1 : lineParameter c.2.1 1 = 1 := by simp [lineParameter, Fin.snoc]
    have h0 : lineParameter c.2.1 0 = 0 := rfl
    have hn : lineDirection c.1 ≠ 0 := fun e => by simpa [e] using norm_lineDirection c.1
    rintro (v | a) (w | b) e
    · exact v.elim0
    · exact v.elim0
    · exact w.elim0
    · fin_cases a <;> fin_cases b <;>
        simp [linePosition, h0, h1, hn, hn.symm] at e ⊢

/-- The anomaly integral of one chord is the mass one of the sphere. -/
theorem anomalyIntegral_singleChord : anomalyIntegral (m := 0) singleChord = 1 := by
  rw [anomalyIntegral, anomalyDomain_singleChord]
  simp only [anomalyDensity_singleChord]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    MeasureTheory.integral_fun_fst (f := fun q : ℝ × ℝ => Real.sin q.1 / (4 * Real.pi)),
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    MeasureTheory.integral_fun_fst (f := fun a : ℝ => Real.sin a / (4 * Real.pi))]
  have hI : ∫ a in Set.Ioo 0 Real.pi, Real.sin a / (4 * Real.pi) = 2 / (4 * Real.pi) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_div, integral_sin]
    simp; ring
  have hU : ((volume : Measure ((Fin 0 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3)))).real
      Set.univ) = 1 := by
    simp [MeasureTheory.measureReal_def, Measure.volume_eq_prod, volume_pi,
      ← Set.univ_prod_univ, Measure.prod_prod]
  rw [hI, hU]
  simp [MeasureTheory.measureReal_def, Real.pi_pos.le]
  field_simp
  ring

end Diagram

variable (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]

/-- The graphs without vertices and with no small loop form a single one, of integral one, whose
class is one. -/
theorem knotConfigurationTerm_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    knotConfigurationTerm k γ 0 = 1 := by
  simp only [knotConfigurationTerm, Finset.sum_range_one, Nat.mul_zero, Nat.zero_add,
    Nat.sub_zero]
  let E : Diagram (Fin 0) (Fin 0) :=
    { pair := 1
      pair_pair := fun x => rfl
      pair_ne := fun x => by rcases x with ⟨v, _⟩ | l; exacts [v.elim0, l.elim0] }
  have hset : {D : Diagram (Fin 0) (Fin 0) | D.IsLoopFree} = {E} := by
    ext D
    refine ⟨fun _ => Diagram.ext fun x => ?_, fun _ x => ?_⟩ <;>
      rcases x with ⟨v, _⟩ | l <;> first | exact v.elim0 | exact l.elim0
  have hI : E.knotConfigurationIntegral γ = 1 := by
    have hd : E.knotConfigurationDomain γ = Set.univ := by
      ext c
      simp only [Set.mem_univ, iff_true]
      exact ⟨fun l => l.elim0, ⟨[], List.IsRotated.refl _, List.Pairwise.nil⟩,
        fun a => (a.elim (fun v => v.elim0) fun l => l.elim0 : _)⟩
    have hT : ∀ c, E.knotConfigurationDensity E.edgeTails γ c = 1 := by
      intro c
      have : E.edgeTails = ∅ := Finset.eq_empty_of_forall_notMem fun x => by
        rcases x with ⟨v, _⟩ | l
        exacts [v.elim0, l.elim0]
      simp [Diagram.knotConfigurationDensity, Diagram.directionFormValue, this]
    simp only [Diagram.knotConfigurationIntegral, hd, hT]
    simp [MeasureTheory.measureReal_def, Measure.volume_eq_prod, volume_pi,
      ← Set.univ_prod_univ, Measure.prod_prod]
  have hl : E.IsLegLinked := fun v => v.elim0
  have hC : E.closedClass k = 1 := by
    rw [Diagram.closedClass, dif_pos hl, ClosedSpace.one_def]
    refine (TangleSpace.of_iso ⟨Equiv.equivOfIsEmpty (Fin 0) Empty, Equiv.equivOfIsEmpty (Fin 0) Empty, ?_, fun _ => ?_⟩).symm
    · exact Diagram.ext fun x => by
        rcases x with ⟨v, _⟩ | l
        exacts [v.elim, l.elim]
    · exact List.IsRotated.refl _
  rw [hset, finsum_mem_singleton, hI, hC]
  simp [Diagram.circleNamingCount]

/-- The term of degree one is half the Gauss integral times the chord. -/
theorem knotConfigurationTerm_one (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    knotConfigurationTerm k γ 1 =
      algebraMap ℝ k (Diagram.singleChord.knotConfigurationIntegral γ / 2) •
        Diagram.singleChord.closedClass k := by
  simp only [knotConfigurationTerm, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  have h0 : ∑ᶠ D ∈ {D : Diagram (Fin 2) (Fin 0) | D.IsLoopFree},
      algebraMap ℝ k (D.knotConfigurationIntegral γ) • D.closedClass k = 0 :=
    finsum_mem_of_eqOn_zero fun D _ => by
      simp [Diagram.closedClass, D.not_isLegLinked_of_no_leg]
  have h1 : {D : Diagram (Fin 1) (Fin 1) | D.IsLoopFree} = ∅ :=
    Set.eq_empty_of_forall_notMem Diagram.not_isLoopFree_one_one
  have h2 : {D : Diagram (Fin 0) (Fin 2) | D.IsLoopFree} = {Diagram.singleChord} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨Diagram.isLoopFree_singleChord, fun D _ => D.eq_singleChord⟩
  rw [h0, h1, h2, finsum_mem_empty, finsum_mem_singleton, smul_zero, smul_zero, zero_add,
    zero_add, smul_smul, map_div₀, map_ofNat]
  simp [Diagram.circleNamingCount]
  rw [div_eq_inv_mul]

/-- The anomaly has no term of degree zero. -/
theorem bottTaubesAnomalyTerm_zero : bottTaubesAnomalyTerm k 0 = 0 := by
  simp [bottTaubesAnomalyTerm]

/-- The term of degree one of the anomaly is the chord. -/
theorem bottTaubesAnomalyTerm_one :
    bottTaubesAnomalyTerm k 1 = Diagram.singleChord.closedClass k := by
  simp only [bottTaubesAnomalyTerm, anomalyPart, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.reduceSub, Nat.reduceAdd]
  have h2 : {D : Diagram (Fin 0) (Fin 2) | D.IsLoopFree} = {Diagram.singleChord} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨Diagram.isLoopFree_singleChord, fun D _ => D.eq_singleChord⟩
  rw [h2, finsum_mem_singleton, Diagram.anomalyIntegral_singleChord]
  simp [Diagram.lineNamingCount]

end Jacobi
