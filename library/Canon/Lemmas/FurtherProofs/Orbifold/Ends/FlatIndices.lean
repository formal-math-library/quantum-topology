/-
The indices of the linearised equation at flat connections over four-orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SimplyConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeRange

/-!
# Indices at flat connections

Let a four-orbifold with cylindrical ends be the quotient of a simply connected manifold by finitely
many moves, and let the equation of anti-self-duality not be perturbed.  Then closed one-forms are
exact for a flat connection.  So the linearised equation is one-to-one, and its index is not
positive.  If connections with given limits and without charge do not have a negative index, then
the solutions with these limits are regular up to the dimension zero, and those which do not have a
positive dimension are flat.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isCylindrical_of_term_eq_zero`: the equation
  without perturbations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasIndices.eq_zero_of_nonpos`: flat solutions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasIndices.nonpos_of_curvature_eq_zero`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_le_zero_of_curvature_eq_zero`: the index at
  a flat connection.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isRegularTo_zero_of_nonneg`: regular solutions.
-/

open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace}

/-- Closed one-forms with values in a flat bundle are exact over a quotient of a simply connected
manifold. -/
private theorem exists_covForm_eq [SimplyConnectedSpace (Cover I M)] {s : Finset (Move I M)}
    (hs : IsUniformized (univ : Set (Cover I M)) s) (hA : F.IsConnection A)
    (h0 : ∀ i j x, F.curvature A i j x = 0) {b : M → FormSpace} (hb : F.IsConnection b)
    (hd : ∀ i j x, F.covExtDeriv A b i j x = 0) : ∃ f, F.IsSmooth f ∧ F.covForm A f = b := by
  obtain ⟨f, hf, hfb⟩ := MetricBundle.exists_gradient_eq_of_simplyConnected
    (F := (F.recentre hA.1).toMetricBundle) hs (fun i j x => ContinuousLinearMap.ext fun p => by
      rw [curvatureMap_recentre, h0, Ring.lie_def, zero_mul, mul_zero, sub_zero]
      rfl) hb.1 fun i j x => (extDeriv_recentre hA.1 b i j x).trans (hd i j x)
  exact ⟨f, hf, (gradient_recentre hA.1 f).symm.trans hfb⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Anti-self-dual connections whose charge is not positive are flat. -/
private theorem IsSolution.curvature_eq_zero_of_charge_le (hA : F.IsSolution (fun _ => 0) A)
    (hi : Integrable (F.chargeDensity A) T.volume) (h : F.charge A ≤ 0) (i j : Fin 4) (x : M) :
    F.curvature A i j x = 0 := by
  have h1 (x : M) : F.energyDensity A x = 2 * F.chargeDensity A x :=
    (hA.energyDensity_eq x).trans (by simp)
  have h2 : 0 ≤ F.chargeDensity A := fun x =>
    nonneg_of_mul_nonneg_right ((F.energyDensity_nonneg A x).trans_eq (h1 x)) two_pos
  have h3 : ∫ x, F.chargeDensity A x ∂T.volume = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (integral_nonneg h2)
  have h4 := ((continuous_chargeDensity hA.1).ae_eq_iff_eq T.volume continuous_zero).1
    ((integral_eq_zero_iff_of_nonneg h2 hi).1 h3)
  refine norm_le_zero_iff.1 ((F.norm_curvature_le_sqrt A i j x).trans_eq ?_)
  rw [h1, h4, Pi.zero_apply, mul_zero, Real.sqrt_zero]

namespace Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Flat connections do not depend on the time far out, after a gauge transformation. -/
private theorem exists_isConstantAfter (W : F.Ends N ε)
    (hN0 : ∀ k A y, (N k).term.toFun A y = 0) (hA : F.IsConnection A)
    (h0 : ∀ i j x, F.curvature A i j x = 0) : ∃ B, F.IsConnection B ∧ F.IsGaugeEquivalent A B ∧
      (∀ i j x, F.curvature B i j x = 0) ∧ ∃ x : ∀ k, (N k).CriticalClass,
        ∀ k, (W.toEnd k).IsConstantAfter B (x k) (1 / 4) := by
  obtain ⟨g, hg, -, h⟩ := W.exists_gaugeTransform_eq_liftForm hA (s := univ) (R := 0)
    fun k _ p _ i m => h0 i m _
  choose b hb hb0 hgb using fun k => h k (mem_univ k)
  have h1 (k : κ) : (N k).term.IsCritical (b k) :=
    ⟨hb k, fun i y => by rw [hb0, zero_add, hN0]; rfl⟩
  refine ⟨_, hA.gaugeTransform hg, ⟨g, hg, rfl⟩, fun i j x => ?_, fun k => ⟦⟨b k, h1 k⟩⟧,
    fun k => ⟨⟨b k, h1 k⟩, rfl, fun t y ht => hgb k t y (by rwa [max_eq_right (by norm_num)])⟩⟩
  rw [curvature_gaugeTransform (hA.1.isDiffAt x) (hg.1.isSmoothAt x)
    (ne_zero_of_mem_gaugeGroup hg x), h0, mul_zero, zero_mul]

omit [J.Boundaryless] [I.Boundaryless] in
/-- If the slices have no perturbation, then the equation without perturbations is cylindrical. -/
theorem isCylindrical_of_term_eq_zero (W : F.Ends N ε) (hN0 : ∀ k A y, (N k).term.toFun A y = 0) :
    ((0 : Perturbation F).family Unit).IsCylindrical W where
  isStraight _ _ := .one
  isAdapted := ⟨0, fun k _ _ _ _ _ =>
    PiLp.ext (Fin.cases rfl fun i => (congrArg (· i) (hN0 k _ _)).symm)⟩
  exists_isLocalOver := ⟨0, fun _ _ _ _ => rfl, Empty.rec⟩

variable [Finite κ] [T2Space M] {P : Family F Unit} {c : (∀ k, (N k).CriticalClass) → ℝ}
  {x : ∀ k, (N k).CriticalClass}

/-- **Solutions which do not have a positive dimension** are flat, if connections with their limits
and without charge do not have a negative index. -/
theorem HasIndices.eq_zero_of_nonpos [∀ k, ConnectedSpace (N k).Slice] {W : F.Ends N ε}
    (hc : W.HasIndices P.fixedTerm c) (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsCylindrical W)
    (hP1 : P.metric () = 1) (hP0 : ∀ A x, P.term () A x = 0) (hx : 0 ≤ c x)
    (hA : (P.problem fun _ _ => ()).IsSolution ((), A)) (hAx : A ∈ W.withLimits x) {d : ℤ}
    (hd : (P.problem fun _ _ => ()).HasDimension ((), A) d) (h : d ≤ 0) :
    d = 0 ∧ ∀ i j y, F.curvature A i j y = 0 := by
  obtain ⟨_, ⟨L', hL', -, rfl⟩, hd'⟩ := hc.exists_hasDimension hN hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (hP.isStraight ()) hA.isField
    hA.equation_eq_zero hAx
  obtain ⟨L, hL, -, rfl⟩ := hd
  obtain rfl := hL.eq hL'
  have h1 : (L.toLinearMap.index : ℝ) ≤ 0 := by exact_mod_cast h
  rw [add_sub_cancel_right] at hd'
  have h2 := IsSolution.curvature_eq_zero_of_charge_le (Family.isSolution_of_metric_eq_one
    (fun x => by rw [hP1]; rfl) (Q := 0) (funext fun A => funext fun x => (hP0 A x).symm) hA)
    (Ends.integrable_chargeDensity hN hA.isField.1 hAx fun k =>
      hP.isAdapted.exists_isSolutionAfter hA.isField.1 hA.equation_eq_zero k) (by linarith)
  have h3 : F.charge A = 0 := by simp [charge, chargeDensity, h2]
  have h4 : (0 : ℝ) ≤ L.toLinearMap.index := by linarith
  exact ⟨le_antisymm h (by exact_mod_cast h4), h2⟩

section Exact

variable {W : F.Ends N ε} (hN : ∀ k, (N k).term.IsRegular)
  (hN0 : ∀ k A y, (N k).term.toFun A y = 0) (hP1 : P.metric () = 1)
  (hP0 : ∀ A x, P.term () A x = 0) {R : ℝ} (hA : F.IsConnection A)
  (h0 : ∀ i j x, F.curvature A i j x = 0) (hE : ∀ b, F.IsConnection b →
    (∀ i j x, F.covExtDeriv A b i j x = 0) → ∃ f, F.IsSmooth f ∧ F.covForm A f = b)
  (hx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R)
include hN hN0 hP1 hP0 hA h0 hE hx

/-- **The linearised problem at a flat connection** which does not depend on the time far out is
one-to-one if closed one-forms are exact. -/
private theorem injective_linearization
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), A) L) : Function.Injective L := by
  have hb := W.exists_norm_le hA hx
  choose B _ hB using hx
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have h1 : (0 : Perturbation F).sliceDeriv hA hb hC 0 v.2 = valueClass W 0 :=
    (Family.linearization_apply_zero (fun x => by rw [hP1]; rfl)
      (funext fun A => funext fun x => (hP0 A x).symm) hA hL hb hC v.2).symm.trans
        ((congrArg Prod.fst hv).trans (map_zero _).symm)
  obtain ⟨w, hw⟩ := exists_formJet_eq hN
    (fun k a _ t y _ => PiLp.ext (Fin.cases rfl fun i => (congrArg (· i) (hN0 k _ y)).symm))
    (fun k => (B k).2) hA hB hA (by rw [sub_self]; exact zero_mem _) hb hC h1
  have h2 := (equation_iff (P := 0) hA hb hC w.2.1 (isJet_formJet w) 0).2 (hw ▸ h1)
  have h3 : w = 0 := Subtype.ext <| eq_zero_of_deformation_eq_zero hA hb h0 hE w.2
    fun x => (add_zero _).symm.trans (congrFun h2 x)
  exact Prod.ext rfl (hw.symm.trans ((congrArg (formJet W) h3).trans (map_zero _)))

/-- **Flat connections** do not have a positive index if closed one-forms are exact. -/
theorem HasIndices.nonpos_of_curvature_eq_zero (hP : P.IsCylindrical W)
    (hc : W.HasIndices P.fixedTerm c) : c x ≤ 0 := by
  have hb := W.exists_norm_le hA hx
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  have he : (P.problem fun _ _ => ()).equation ((), A) = 0 := funext fun y => by
    refine (congrArg₂ (· + ·) ?_ (hP0 A y)).trans (add_zero 0)
    refine (equation_of_eq_one (fun x => by rw [P.problem_metric, hP1]; rfl)
      (hA.1.isSmoothAt y)).trans ?_
    exact PiLp.ext (Fin.cases rfl fun i => by simp [selfDualCurvature, PropertyP.selfDual, h0])
  obtain ⟨L, hL, -, hi⟩ := W.hasDimension_of_memLp hP.isAdapted hN hA hx hb hC ⟨hA, hb⟩
    (.of_isNear (.refl T A)) (hP.isStraight ())
    (F.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (he ▸ .zero)
  have h1 := hc hA hb hC hx
  have h2 : F.charge A = 0 := by simp [charge, chargeDensity, h0]
  rw [add_sub_cancel_right, LinearMap.index_of_injective (f := L.toLinearMap)
    (injective_linearization hN hN0 hP1 hP0 hA h0 hE hx hL)] at hi
  rw [h2, mul_zero, zero_add, ← hi] at h1
  exact h1.symm.trans_le (by simp)

end Exact

variable [SimplyConnectedSpace (Cover I M)] {s : Finset (Move I M)}
  (hs : IsUniformized (univ : Set (Cover I M)) s) (W : F.Ends N ε)
  (hN : ∀ k, (N k).term.IsRegular) (hN0 : ∀ k A y, (N k).term.toFun A y = 0)
  (hP : P.IsCylindrical W) (hP1 : P.metric () = 1) (hP0 : ∀ A x, P.term () A x = 0)
  (hc : W.HasIndices P.fixedTerm c)
include hs hN hN0 hP1 hP0 hP hc

/-- **Flat connections** do not have a positive index. -/
theorem exists_le_zero_of_curvature_eq_zero (hA : F.IsConnection A)
    (h0 : ∀ i j x, F.curvature A i j x = 0) : ∃ x, c x ≤ 0 := by
  obtain ⟨B, hB, -, hB0, x, hx⟩ := W.exists_isConstantAfter hN0 hA h0
  exact ⟨x, HasIndices.nonpos_of_curvature_eq_zero hN hN0 hP1 hP0 hB hB0
    (fun b hb hd => exists_covForm_eq hs hB hB0 hb hd) hx hP hc⟩

/-- **Solutions which do not have a positive index** are regular. -/
theorem isRegularTo_zero_of_nonneg [∀ k, ConnectedSpace (N k).Slice] (hx : 0 ≤ c x) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 := by
  rintro ⟨⟨⟩, A⟩ ⟨hA, hAx⟩ L hL hF hi
  have hf := F.theory.isCondition_of_subsingleton fun (_ : Unit) (_ : M → FormSpace) => ()
  obtain ⟨h0, h1⟩ := hc.eq_zero_of_nonpos hN hP hP1 hP0 hx hA hAx ⟨L, hL, hF, rfl⟩ hi
  obtain ⟨B, hB, hAB, hB0, y, hy⟩ := W.exists_isConstantAfter hN0 hA.isField.1 h1
  have hB' : F.theory.IsField B := ⟨hB, W.exists_norm_le hB hy⟩
  obtain ⟨D, hD, hDF, hDi⟩ := Problem.HasDimension.of_isGaugeEquivalent
    (P.isGaugeInvariant_problem hf) hA.isField hB' hAB ⟨L, hL, hF, h0⟩
  have h2 := injective_linearization hN hN0 hP1 hP0 hB hB0
    (fun b hb hd => exists_covForm_eq hs hB hB0 hb hd) hy hD
  have h3 : Function.Surjective D := by
    have := hDF.finite_coker
    rw [LinearMap.index_of_injective (f := D.toLinearMap) h2, neg_eq_zero, Int.natCast_eq_zero,
      Module.finrank_zero_iff] at hDi
    exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hDi)
  obtain ⟨L', hL', e, rfl⟩ := Problem.IsRegular.of_isGaugeEquivalent
    (P.isGaugeInvariant_problem hf) hB' hA.isField hAB.symm
    ⟨D, hD, .ofBijective D (LinearMap.ker_eq_bot.2 h2) (LinearMap.range_eq_top.2 h3), rfl⟩
  obtain rfl := hL.eq hL'
  exact e.surjective

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
