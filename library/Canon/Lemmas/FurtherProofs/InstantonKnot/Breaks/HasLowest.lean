/-
Families whose solutions of low energy are known.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.TailEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ParameterChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed

/-!
# Families whose solutions of low energy are known

We consider families of equations on a four-manifold with ends whose solutions up to an energy `e`
are regular, one for each limit in a given set.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLowest`: the solutions up to an energy.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.eventually_energy_le_iff`: the energy up to
  a late time.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsReindexed.limitEnergy_eq`: energies for the
  ends in another order.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLowest.comp`: paths of parameters.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- **The energy up to a late time** is at most `e` if and only if the whole energy is. -/
theorem QuaternionBundle.Ends.eventually_energy_le_iff [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [∀ k, ConnectedSpace (N k).Slice] (hN : ∀ k, (N k).term.IsRegular)
    {A : M → FormSpace} (hA : F.IsConnection A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W.withLimits x) (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) {e : ℝ} :
    (∀ᶠ R in atTop, W.energy A R ≤ e) ↔ W.limitEnergy x (F.charge A) ≤ e := by
  have hi := Ends.integrable_chargeDensity hN hA hx h
  refine ⟨le_of_tendsto (W.tendsto_energy hA hx h hi), fun he => ?_⟩
  choose R hR using h
  obtain ⟨R₀, hR₀⟩ := Finite.exists_le R
  filter_upwards [eventually_gt_atTop (max R₀ 0)] with a ha
  rw [max_lt_iff] at ha
  have h1 := W.limitEnergy_sub hA hx (R := R₀) (fun k t y ht => hR k t y ((hR₀ k).trans_lt ht))
    ha.1 ha.2 hi
  linarith [ENNReal.toReal_nonneg (a := ∫⁻ x in {x | a < W.time x},
    F.endDensity W.time A x ∂T.volume)]

/-- **Energies** for the ends in another order. -/
theorem QuaternionBundle.Ends.IsReindexed.limitEnergy_eq {κ' : Type*} [Fintype κ']
    {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W' : F.Ends N' ε'} {b : κ' ≃ κ}
    (h : W'.IsReindexed W b) (x : ∀ k, (N' k).CriticalClass) (q : ℝ) :
    W'.limitEnergy x q = W.limitEnergy (h.limits x) q := by
  have h2 {N N' : SliceDatum J} (hN : N = N') {s : N.CriticalClass} {s' : N'.CriticalClass}
      (hs : HEq s s') : N.value s = N'.value s' := by
    subst hN
    rw [eq_of_heq hs]
  refine congrArg (_ - ·) (Fintype.sum_equiv b _ _ fun k => ?_)
  rw [h.sign_eq, h2 (h.slice_eq k) (h.heq_limits x k)]

variable {Λ Λ' Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The linearised problem only depends on the terms at connections. -/
theorem Problem.IsLinearization.congr_term {P : Problem F.theory Λ Φ}
    {τ : Λ → (M → FormSpace) → M → FormSpace}
    (h : ∀ l A, F.IsConnection A → P.term l A = τ l A) {z : Λ × (M → FormSpace)}
    (hz : F.IsConnection z.2) {L : Λ × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Φ} (hL : P.IsLinearization z L) :
    ({ P with term := τ } : Problem F.theory Λ Φ).IsLinearization z L := by
  intro l J w hw
  refine ⟨?_, (hL l J w hw).2⟩
  filter_upwards [(hL l J w hw).1] with x hx
  refine hx.congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h1 : F.IsConnection (z.2 + s • fun x => toForm (w x)) :=
    hz.add ((QuaternionBundle.isConnection_toForm hw.isSmooth).const_smul s)
  exact congrArg (· + _) (congrArg (_ + ·) (congrFun (h _ _ h1).symm x))

/-- The solutions of the problem `P` up to the energy `e` have this energy and are regular.  There
is one class of them for the limits in `X`, and there are none for other limits. -/
structure QuaternionBundle.Ends.HasLowest (W : F.Ends N ε) (P : Problem F.theory Λ Unit) (e : ℝ)
    (X : Set (∀ k, (N k).CriticalClass)) : Prop where
  of_le {x : ∀ k, (N k).CriticalClass} {z : Λ × (M → FormSpace)} :
    z ∈ P.solutions {z | z.2 ∈ W.withLimits x} → W.limitEnergy x (F.charge z.2) ≤ e →
      x ∈ X ∧ W.limitEnergy x (F.charge z.2) = e ∧ P.IsRegular z
  exists_le {x : ∀ k, (N k).CriticalClass} : x ∈ X →
    ∃ z ∈ P.solutions {z | z.2 ∈ W.withLimits x}, W.limitEnergy x (F.charge z.2) ≤ e
  eq {x : ∀ k, (N k).CriticalClass} {z z' : Λ × (M → FormSpace)} :
    z ∈ P.solutions {z | z.2 ∈ W.withLimits x} → z' ∈ P.solutions {z | z.2 ∈ W.withLimits x} →
      W.limitEnergy x (F.charge z.2) ≤ e → W.limitEnergy x (F.charge z'.2) ≤ e →
        z.1 = z'.1 ∧ F.IsGaugeEquivalent z.2 z'.2

variable {e : ℝ} {X : Set (∀ k, (N k).CriticalClass)}

namespace QuaternionBundle.Ends.HasLowest

/-- Only the terms at connections matter. -/
theorem congr_term {P : Problem F.theory Λ Unit} (hP : W.HasLowest P e X)
    {τ : Λ → (M → FormSpace) → M → FormSpace}
    (h : ∀ l A, F.IsConnection A → P.term l A = τ l A) :
    W.HasLowest ({ P with term := τ } : Problem F.theory Λ Unit) e X := by
  have h1 {x z} : z ∈ ({ P with term := τ } : Problem F.theory Λ Unit).solutions
      {z | z.2 ∈ W.withLimits x} ↔ z ∈ P.solutions {z | z.2 ∈ W.withLimits x} := by
    refine and_congr_left fun _ => ⟨fun hz => ⟨hz.1, ?_, hz.3⟩, fun hz => ⟨hz.1, ?_, hz.3⟩⟩
    · refine Eq.trans (funext fun x => ?_) hz.2
      exact congrArg (_ + ·) (congrFun (h z.1 z.2 hz.1.1) x)
    · refine Eq.trans (funext fun x => ?_) hz.2
      exact congrArg (_ + ·) (congrFun (h z.1 z.2 hz.1.1).symm x)
  refine ⟨fun hz he => ?_, fun hx => ?_, fun hz hz' => hP.eq (h1.1 hz) (h1.1 hz')⟩
  · obtain ⟨h2, h3, L, hL, hi⟩ := hP.of_le (h1.1 hz) he
    exact ⟨h2, h3, L, hL.congr_term h hz.1.1.1, hi⟩
  · obtain ⟨z, hz, he⟩ := hP.exists_le hx
    exact ⟨z, h1.2 hz, he⟩

/-- **Paths through the parameters** which are affine near the parameters of these solutions. -/
theorem comp {P : Problem F.theory ℝ Unit} (hP : W.HasLowest P e X) {g : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hg : ∀ t ∈ U, g t = t) (hg' : ∀ t, g t ∈ U → t ∈ U)
    (hz : ∀ x, ∀ z ∈ P.solutions {z | z.2 ∈ W.withLimits x},
      W.limitEnergy x (F.charge z.2) ≤ e → z.1 ∈ U) {c : ℝ} (hc : c ≠ 0) (v : ℝ) :
    W.HasLowest (P.comp fun l : Unit × ℝ => g (c * l.2 + v)) e X := by
  let e₀ : (Unit × ℝ) ≃L[ℝ] ℝ :=
    (ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).trans (.unitsEquivAut ℝ (Units.mk0 c hc))
  have he₀ (l : Unit × ℝ) : e₀ l = c * l.2 := mul_comm _ _
  -- near these solutions the path is affine
  have h1 {x z} (h : z ∈ (P.comp fun l : Unit × ℝ => g (c * l.2 + v)).solutions
      {z | z.2 ∈ W.withLimits x}) (he : W.limitEnergy x (F.charge z.2) ≤ e) :
      c * z.1.2 + v ∈ U ∧ (c * z.1.2 + v, z.2) ∈ P.solutions {z | z.2 ∈ W.withLimits x} := by
    have h1 : (g (c * z.1.2 + v), z.2) ∈ P.solutions {z | z.2 ∈ W.withLimits x} :=
      ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩
    have h2 := hg' _ (hz x _ h1 he)
    rw [hg _ h2] at h1
    exact ⟨h2, h1⟩
  refine ⟨fun {x z} h he => ?_, fun {x} hx => ?_, fun {x z z'} h h' he he' => ?_⟩
  · obtain ⟨h2, h3⟩ := h1 h he
    obtain ⟨h4, h5, h6⟩ := hP.of_le h3 he
    refine ⟨h4, h5, ?_⟩
    rw [← he₀, ← Problem.isRegular_comp_iff] at h6
    obtain ⟨L, hL, hi⟩ := h6
    refine ⟨L, Problem.AgreesNear.isLinearization (P := P.comp (e₀ · + v)) ?_ hL, hi⟩
    have h7 : Continuous fun m : Unit × ℝ => c * m.2 + v := by fun_prop
    filter_upwards [(hU.preimage h7).mem_nhds h2] with m hm
    have h8 : e₀ m + v = g (c * m.2 + v) := by rw [he₀, hg _ hm]
    exact ⟨congrArg P.metric h8, congrArg P.term h8, congrArg P.condition h8⟩
  · obtain ⟨z, h, he⟩ := hP.exists_le hx
    have h2 := hz x z h he
    refine ⟨(((), (z.1 - v) / c), z.2), ?_, he⟩
    have h3 : g (c * ((z.1 - v) / c) + v) = z.1 := by
      rw [mul_div_cancel₀ _ hc, sub_add_cancel, hg _ h2]
    have h4 : (g (c * ((z.1 - v) / c) + v), z.2) ∈ P.solutions {z | z.2 ∈ W.withLimits x} := by
      rw [h3]
      exact h
    exact ⟨⟨h4.1.1, h4.1.2, h4.1.3⟩, h4.2⟩
  · obtain ⟨h2, h3⟩ := h1 h he
    obtain ⟨h4, h5⟩ := h1 h' he'
    obtain ⟨h6, h7⟩ := hP.eq h3 h5 he he'
    exact ⟨Prod.ext rfl (mul_left_cancel₀ hc (add_right_cancel h6)), h7⟩

/-- **The ends in another order.** -/
theorem of_isReindexed {P : Problem F.theory Λ Unit} (hP : W.HasLowest P e X) {κ' : Type*}
    [Fintype κ'] {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W' : F.Ends N' ε'} {b : κ' ≃ κ}
    (h : W'.IsReindexed W b) : W'.HasLowest P e {x | h.limits x ∈ X} := by
  have h1 (x) : W'.withLimits x = W.withLimits (h.limits x) := h.withLimits_eq (h.heq_limits x)
  have h2 := h.limitEnergy_eq
  refine ⟨fun {x z} hz he => ?_, fun {x} hx => ?_, fun {x z z'} hz hz' he he' => ?_⟩
  · rw [h1] at hz
    rw [h2] at he ⊢
    exact hP.of_le hz he
  · rw [h1]
    simp only [h2]
    exact hP.exists_le hx
  · rw [h1] at hz hz'
    rw [h2] at he he'
    exact hP.eq hz hz' he he'

end QuaternionBundle.Ends.HasLowest

end FurtherProofs.InstantonKnot
