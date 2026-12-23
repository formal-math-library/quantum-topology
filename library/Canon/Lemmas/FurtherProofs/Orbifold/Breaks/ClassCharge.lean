/-
The charges of solutions with given limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant

/-!
# Charges and limits

The solutions of a family of equations on a four-orbifold with ends solve the equations of the ends
far out.  Their charges are those of the connections in their classes which are constant far out.
The charge of a trajectory with equal limits is an integer.

## Main results

* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isSolutionAfter`: the equations of the
  ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.charge_eq`: the charge.
* `FurtherProofs.Orbifold.SliceDatum.exists_int_charge_eq`: the charges of trajectories.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (pathForm pathVelocity)
open FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup
  E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ →
  SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {A A₀ : M → FormSpace} {R : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [J.Boundaryless] in
/-- **Solutions for a metric and a term which are those of the end** far out solve the equation of
the end. -/
theorem QuaternionBundle.End.IsSliceTermAfter.isSolutionAfter_of_equation {e : F.End J}
    {Q : (M → FormSpace) → M → FormSpace} (hQ : e.IsSliceTermAfter Q R) (hA : F.IsConnection A)
    {G : T.Stretch} (hG : ∀ t y, R < e.toEnd.sign * t → G.toFun (e.toEnd.map (t, y)) = 1)
    (h : F.theory.equation G A + Q A = 0) : e.IsSolutionAfter A R := fun t y ht i => by
  have h1 := congrFun h (e.toEnd.map (t, y))
  rw [Pi.add_apply, hQ A hA t y ht, F.equation_congr (G' := 1) (hA.1.isSmoothAt _) (hG t y ht),
    equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt _)] at h1
  exact congrArg (fun v : FormSpace => v i.succ) h1

section Adapted

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  (hP : P.IsAdapted W)
include hP

omit [I.Boundaryless] [J.Boundaryless] in
/-- **The ends of an adapted family**: from some time on only the terms of the slices are left, for
all parameters. -/
theorem Family.IsAdapted.exists_isSliceTermAfter : ∃ R, 0 ≤ R ∧ (∀ x, R < W.time x → x ∉ P.core) ∧
    ∀ l k, (W.toEnd k).IsSliceTermAfter (P.term l) R := by
  obtain ⟨R, hR⟩ := hP
  obtain ⟨R', hR'⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  have hc (x : M) (hx : max (max R R') 0 < W.time x) : x ∉ P.core := fun h =>
    (hR' (mem_image_of_mem _ h)).not_gt (max_lt_iff.1 (max_lt_iff.1 hx).1).2
  refine ⟨_, le_max_right _ _, hc, fun l k A hA t y ht => ?_⟩
  have h1 : W.time ((W.toEnd k).toEnd.map (t, y)) = ε k * t :=
    W.isEndSystem.apply_map k (t, y) ((MetricFrame.End.mem_source_map _ _).2 (max_lt_iff.1 ht).2)
  exact (P.term_eq_of_notMem _ (hc _ (ht.trans_eq h1.symm))).trans
    (hR k A hA t y (max_lt_iff.1 (max_lt_iff.1 ht).1).1)

omit [J.Boundaryless] in
/-- **The ends of an adapted family and of errors** on a compact set `D`: if the equation holds off
`D`, it holds everywhere with another term, which is that of the slices from some time on. -/
theorem Family.IsAdapted.exists_forall_isSliceTermAfter (C : Λ → (M → FormSpace) → Φ) {D : Set M}
    (hD : IsCompact D) : ∃ R, 0 ≤ R ∧ (∀ x, R < W.time x → x ∉ P.core) ∧
      ∀ z, (∀ x ∉ D, (P.problem C).equation z x = 0) → ∀ k,
        (W.toEnd k).IsSliceTermAfter (fun A => P.term z.1 A - (P.problem C).equation z) R := by
  obtain ⟨R, hR, hc, h⟩ := hP.exists_isSliceTermAfter
  obtain ⟨R', hR'⟩ := (hD.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max R R', le_max_of_le_left hR, fun x hx => hc x (max_lt_iff.1 hx).1,
    fun z hz k A hA t y ht => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
  have h3 : W.time ((W.toEnd k).toEnd.map (t, y)) = ε k * t :=
    W.isEndSystem.apply_map k (t, y) ((MetricFrame.End.mem_source_map _ _).2 (hR.trans_lt h1))
  have h4 := hz ((W.toEnd k).toEnd.map (t, y)) fun h =>
    (hR' (mem_image_of_mem _ h)).not_gt (h2.trans_eq h3.symm)
  exact (congrArg (P.term z.1 A _ - ·) h4).trans ((sub_zero _).trans (h z.1 k A hA t y h1))

omit [J.Boundaryless] in
/-- **Solutions of an adapted family** off a compact set solve the equations of the ends, from a
time on which is the same for all of them. -/
theorem Family.IsAdapted.exists_forall_isSolutionAfter_of_notMem (C : Λ → (M → FormSpace) → Φ)
    {D : Set M} (hD : IsCompact D) : ∃ R, ∀ z : Λ × (M → FormSpace), F.IsConnection z.2 →
      (∀ x ∉ D, (P.problem C).equation z x = 0) → ∀ k, (W.toEnd k).IsSolutionAfter z.2 R := by
  obtain ⟨R, hR, hc, h⟩ := hP.exists_forall_isSliceTermAfter C hD
  refine ⟨R, fun z hz he k => (h z he k).isSolutionAfter_of_equation hz (fun t y ht =>
    P.metric_eq_one z.1 (hc _ ?_)) (funext fun x => (add_sub_assoc _ _ _).symm.trans (sub_self _))⟩
  exact ht.trans_eq (W.isEndSystem.apply_map k (t, y)
    ((MetricFrame.End.mem_source_map _ _).2 (hR.trans_lt ht))).symm

omit [J.Boundaryless] in
/-- **Solutions of an adapted family** solve the equations of the ends, from a time on which is the
same for all of them. -/
theorem Family.IsAdapted.exists_forall_isSolutionAfter (C : Λ → (M → FormSpace) → Φ) :
    ∃ R, ∀ z : Λ × (M → FormSpace), F.IsConnection z.2 → (P.problem C).equation z = 0 →
      ∀ k, (W.toEnd k).IsSolutionAfter z.2 R :=
  (hP.exists_forall_isSolutionAfter_of_notMem C isCompact_empty).imp fun _ hR z hz he =>
    hR z hz fun x _ => congrFun he x

end Adapted

omit [J.Boundaryless] in
/-- **A solution of an adapted family** solves the equations of the ends. -/
theorem Family.IsAdapted.exists_isSolutionAfter {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsAdapted W) {C : Λ → (M → FormSpace) → Φ}
    (hA : F.IsConnection A) {l : Λ} (h : (P.problem C).equation (l, A) = 0) (k : κ) :
    ∃ R, (W.toEnd k).IsSolutionAfter A R :=
  (hP.exists_forall_isSolutionAfter C).imp fun _ hR => hR (l, A) hA h k

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Connections which are constant far out** solve the equation there. -/
theorem QuaternionBundle.End.IsConstantAfter.isSolutionAfter {e : F.End J}
    {x : e.term.CriticalClass} (h : e.IsConstantAfter A x R) (hA : F.IsConnection A) :
    e.IsSolutionAfter A (max R 0) := by
  obtain ⟨B, -, hB⟩ := h
  intro t y ht i
  obtain ⟨hR, h0⟩ := max_lt_iff.1 ht
  have h1 : e.slice A t = B.1 := funext fun z => by
    rw [End.slice, hB t z hR]
    rfl
  have h2 : e.bundle.cylinder.selfDualCurvature (A ∘ e.toEnd.map) i (t, y) =
      e.bundle.cylinder.selfDualCurvature (pathForm fun _ => B.1) i (t, y) := by
    simp only [selfDualCurvature, curvature_congr (e.comp_map_eventuallyEq hB (p := (t, y)) hR)]
  have h3 : pathVelocity (fun _ => B.1) t y = 0 := deriv_const t _
  rw [h1, ← selfDualCurvature_comp (F' := e.bundle.cylinder) e.isIdentification
    ((e.toEnd.mem_source_map _).2 h0) (hA.1.isDiffAt _), h2,
    B.2.1.path.selfDualCurvature_pathForm, h3, PiLp.zero_apply, zero_add]
  exact B.2.2 i y

variable [T2Space M] [SigmaCompactSpace M] [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
  {x : ∀ k, (N k).CriticalClass} (hN : ∀ k, (N k).term.IsRegular)
include hN

omit [SigmaCompactSpace M] in
/-- **The charge of a solution** is that of a connection of its class which is constant far out. -/
theorem QuaternionBundle.Ends.charge_eq (hA₀ : F.IsConnection A₀) (hn : F.InClass A₀ A)
    (h : ∀ k, (W.toEnd k).IsConstantAfter A₀ (x k) R) (hA : F.IsConnection A)
    (hs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) : F.charge A = F.charge A₀ := by
  have hx : A ∈ W.withLimits x := ⟨A₀, R, hA₀, hn, h⟩
  have hx₀ : A₀ ∈ W.withLimits x := ⟨A₀, R, hA₀, .of_isNear (.refl T A₀), h⟩
  have hs₀ (k : κ) : ∃ R, (W.toEnd k).IsSolutionAfter A₀ R := ⟨_, (h k).isSolutionAfter hA₀⟩
  obtain ⟨u, hu, hn⟩ := hn
  have hi := Ends.integrable_chargeDensity hN hA hx hs
  have hd : F.chargeDensity (F.gaugeTransform u A) = F.chargeDensity A := funext fun y =>
    chargeDensity_gaugeTransform (hA.1.isDiffAt y) (hu.1.isSmoothAt y)
      (ne_zero_of_mem_gaugeGroup hu y)
  rw [← charge_gaugeTransform hA hu]
  have h1 := (Ends.hasBoundedEnergy hA hx hs).gaugeTransform hA hu
  have h2 := Ends.hasBoundedEnergy hA₀ hx₀ hs₀
  have h3 := Ends.integrable_chargeDensity hN hA₀ hx₀ hs₀
  rw [← hd] at hi
  exact charge_eq_of_isNear W.isEndSystem.isExhaustion (hA.gaugeTransform hu) hA₀ hn h1 h2 hi h3

end FurtherProofs.Orbifold

namespace FurtherProofs.Orbifold.SliceDatum

open FurtherProofs.InstantonKnot (pathForm)
open FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {B : ℝ × N.Slice → FormSpace}

/-- Constant trajectories have no charge. -/
theorem charge_pathForm {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : N.bundle.IsConnection b) : N.bundle.cylinder.charge (pathForm fun _ => b) = 0 := by
  obtain ⟨K, -, hK⟩ := hb.exists_energyDensity_pathForm_le
  rw [charge, funext fun p => (hK p).1, integral_zero, mul_zero]

/-- The charges of trajectories with equal limits are integers or half integers. -/
theorem exists_int_charge_eq [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    {s : N.CriticalClass}
    (hB : ((N.family Unit).problem fun _ _ => ()).IsSolution ((), B))
    (hx : B ∈ N.cylinder.withLimits (limits s s)) :
    ∃ k : ℤ, 4 * N.bundle.cylinder.charge B = 2 * k := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨b, rfl⟩ := Quotient.exists_rep s
  have hb := isSolution_constant (C := fun (_ : Unit) _ => ()) b.2 ()
  have hb' := constant_mem_withLimits b
  have h1 := (N.isAdapted_family Unit).exists_isSolutionAfter hb.isField.1 hb.equation_eq_zero
  have h2 := (N.isAdapted_family Unit).exists_isSolutionAfter hB.isField.1 hB.equation_eq_zero
  obtain ⟨k, hk⟩ := N.cylinder.exists_int_charge_eq_of_mem_withLimits
    (fun k => SliceDatum.hasIndexStep _) (by norm_num) hb.isField.1 hB.isField.1 hb' hx
    (Ends.hasBoundedEnergy hb.isField.1 hb' h1)
    (Ends.hasBoundedEnergy hB.isField.1 hx h2)
    (Ends.integrable_chargeDensity hN' hb.isField.1 hb' h1)
    (Ends.integrable_chargeDensity hN' hB.isField.1 hx h2)
  rw [charge_pathForm b.2.1, mul_zero, zero_add] at hk
  exact ⟨k, hk⟩

end FurtherProofs.Orbifold.SliceDatum
