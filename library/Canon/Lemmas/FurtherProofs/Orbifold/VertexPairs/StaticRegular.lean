/-
Regular solutions on four-orbifolds with a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticKernel

/-!
# Regular solutions on four-orbifolds with a static part

On a four-orbifold with a static part let flat connections be rigid off this part.  Then the
linearised equation at a solution without curvature in the direction of the time is one-to-one.  So
the solution is regular if the linearised equation has the index zero.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isConstantAfter_of_zero`: such solutions do
  not depend on the time far out.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.injective_linearization`: the
  linearised equation.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.nonpos_of_hasDimension`: the
  dimension.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.isRegular`: regular solutions.
-/

open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {A : M → FormSpace}

omit [T2Space M] in
/-- **Solutions without curvature in the direction of the time** do not depend on the time far out,
after a gauge transformation. -/
theorem exists_isConstantAfter_of_zero (hP : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hA : F.IsSolution P.toFun A) (h0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0) :
    ∃ g ∈ F.gaugeGroup, ∃ x : ∀ k, (N k).CriticalClass,
      ∀ k, (W.toEnd k).IsConstantAfter (F.gaugeTransform g A) (x k) (1 / 4) := by
  obtain ⟨g, hg, -, h1⟩ := W.exists_gaugeTransform_eq_liftForm_of_zero hA.isConnection (s := univ)
    (R := 0) fun k _ p _ i => h0 _ i
  rw [max_eq_right (by norm_num)] at h1
  choose b hb hgb using fun k => h1 k (mem_univ k)
  have h2 (k : κ) : (N k).term.IsCritical (b k) := by
    obtain ⟨R, hR⟩ := hP k
    refine ⟨hb k, fun i y => ?_⟩
    have h3 : max R (1 / 4) < ε k * (ε k * (max R (1 / 4) + 1)) := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact lt_add_one _
    set t := ε k * (max R (1 / 4) + 1)
    have h4 := hR.isSolutionAfter (P.isSolution_gaugeTransform hA hg) t y
      ((le_max_left _ _).trans_lt h3) i
    have h5 (z : (N k).Slice) := hgb k t z ((le_max_right _ _).trans_lt h3)
    have h6 : (W.toEnd k).slice (F.gaugeTransform g A) t = b k := funext fun z =>
      PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) (h5 z).1
    rw [h6] at h4
    have h7 : F.curvature (F.gaugeTransform g A) 0 i.succ ((W.endAt k).map (t, y)) = 0 := by
      rw [curvature_gaugeTransform (hA.isConnection.1.isDiffAt _) (hg.1.isSmoothAt _)
        (ne_zero_of_mem_gaugeGroup hg _), h0, mul_zero, zero_mul]
    rw [← (h5 y).2, ← h4, selfDualCurvature, PropertyP.selfDual]
    exact congrArg (· + _) ((congrArg (· + _) h7).trans (zero_add _)).symm
  exact ⟨g, hg, fun k => ⟦⟨b k, h2 k⟩⟧, fun k => ⟨⟨b k, h2 k⟩, rfl, fun t y ht => (hgb k t y ht).1⟩⟩

namespace HasStaticPart

variable [Finite κ] {Y : SliceDatum J} {j : OpenPartialHomeomorph (ℝ × Y.Slice) M}
  {O K : Set Y.Slice} {e : Bool → κ} {i : ∀ b, Y.Slice → (N (e b)).Slice}
  (h : W.HasStaticPart P.toFun Y j O K e i) {μ : Type*} {Z : μ → Set M} {k : κ}
  (hZ : W.HasRigidParts j K k Z) (hN : ∀ k, (N k).term.IsRegular)
  (hP : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R)
  (h0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0)
include h hZ hN hP h0

/-- **The linearised equation** at a solution which does not depend on the time far out is
one-to-one. -/
theorem injective_linearization (hA : F.IsSolution P.toFun A)
    {x : ∀ k, (N k).CriticalClass} {R : ℝ} (hx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R)
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : P.problem.IsLinearization ((), A) L) : Function.Injective L := by
  have hb := W.exists_norm_le hA.isConnection hx
  have hx' := hx (e true)
  choose B _ hB using hx
  choose R' hR' using hP
  obtain ⟨R₀, hR₀⟩ := Finite.exists_le fun k => max (R' k) R
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have h1 : P.sliceDeriv hA.isConnection hb hC 0 v.2 = valueClass W 0 :=
    (Family.linearization_apply_zero (fun _ => rfl) (P.family_term ()).symm hA.isConnection hL hb hC
      v.2).symm.trans ((congrArg Prod.fst hv).trans (map_zero _).symm)
  obtain ⟨w, hw⟩ := exists_formJet_eq hN (R := R₀)
    (fun k A hA t y ht => hR' k A hA t y (((le_max_left _ _).trans (hR₀ k)).trans_lt ht))
    (fun k => (B k).2) hA.isConnection
    (fun k t y ht => hB k t y (((le_max_right _ _).trans (hR₀ k)).trans_lt ht)) hA.isConnection
    (by rw [sub_self]; exact zero_mem _) hb hC h1
  have h2 := (equation_iff hA.isConnection hb hC w.2.1 (isJet_formJet w) 0).2 (hw ▸ h1)
  have h3 : w = 0 := Subtype.ext
    (h.eq_zero_of_deformation_add_eq_zero hZ hA hb hx' h0 w.2 (congrFun h2))
  exact Prod.ext rfl (hw.symm.trans ((congrArg (formJet W) h3).trans (map_zero _)))

variable (hA : P.problem.IsSolution ((), A))
include hA

/-- The linearised equation at a gauge transform is one-to-one. -/
private theorem exists_isGaugeEquivalent_injective : ∃ B, F.theory.IsField B ∧
    F.IsGaugeEquivalent A B ∧ ∀ L, P.problem.IsLinearization ((), B) L → Function.Injective L := by
  have hs := (Perturbation.equation_problem_eq_zero_iff hA.isField.1).1 hA.equation_eq_zero
  obtain ⟨g, hg, x, hx⟩ := exists_isConstantAfter_of_zero hP hs h0
  have hB := P.isSolution_gaugeTransform hs hg
  exact ⟨_, ⟨hB.isConnection, W.exists_norm_le hB.isConnection hx⟩, ⟨g, hg, rfl⟩, fun L =>
    h.injective_linearization hZ hN hP (fun x l => by
      rw [curvature_gaugeTransform (hs.isConnection.1.isDiffAt x) (hg.1.isSmoothAt x)
        (ne_zero_of_mem_gaugeGroup hg x), h0, mul_zero, zero_mul]) hB hx⟩

/-- **Solutions without curvature in the direction of the time** do not have a positive
dimension. -/
theorem nonpos_of_hasDimension {d : ℤ} (hd : P.problem.HasDimension ((), A) d) : d ≤ 0 := by
  obtain ⟨B, hB, hAB, h1⟩ := h.exists_isGaugeEquivalent_injective hZ hN hP h0 hA
  obtain ⟨D, hD, -, rfl⟩ := Problem.HasDimension.of_isGaugeEquivalent
    ((P.family Unit).isGaugeInvariant_problem (F.theory.isCondition_of_subsingleton _)) hA.isField
      hB hAB hd
  rw [LinearMap.index_of_injective (f := D.toLinearMap) (h1 D hD)]
  simp

/-- **Solutions without curvature in the direction of the time** are regular if they have the
dimension zero. -/
theorem isRegular (hd : P.problem.HasDimension ((), A) 0) : P.problem.IsRegular ((), A) := by
  obtain ⟨B, hB, hAB, h1⟩ := h.exists_isGaugeEquivalent_injective hZ hN hP h0 hA
  have hP' := (P.family Unit).isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton fun (_ : Unit) (_ : M → FormSpace) => ())
  obtain ⟨D, hD, hDF, hDi⟩ := Problem.HasDimension.of_isGaugeEquivalent hP' hA.isField hB hAB hd
  have h2 : Function.Surjective D := by
    have := hDF.finite_coker
    rw [LinearMap.index_of_injective (f := D.toLinearMap) (h1 D hD), neg_eq_zero,
      Int.natCast_eq_zero, Module.finrank_zero_iff] at hDi
    exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hDi)
  exact Problem.IsRegular.of_isGaugeEquivalent hP' hB hA.isField hAB.symm
    ⟨D, hD, .ofBijective D (LinearMap.ker_eq_bot.2 (h1 D hD)) (LinearMap.range_eq_top.2 h2), rfl⟩

end HasStaticPart

end FurtherProofs.Orbifold.QuaternionBundle.Ends
