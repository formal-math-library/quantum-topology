/-
Connections over a four-orbifold which are changed far out on an end.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.NearSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ConnectionLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily

/-!
# Connections which are changed far out on an end

A connection over a four-orbifold tends to connections of the slices on the ends.  Far out on one
end a one-form of the slice is added to it, with a cut-off function of the time.  The new connection
has another limit there.  Its linearised equations split into those of the old connection and those
of a path over the cylinder.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLimits`: connections with given limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOnEnd`: a one-form of a slice, on its end.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLimits.add_late`: the new limit.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLimits.isSplitting_late`: **the linearised
  equations split.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open InstantonKnot (ImaginaryForm IsSplitting pathForm)

/-- The function `ψ` is zero before and one after the time zero, in the direction `e`. -/
structure IsSwitch (e : ℝ) (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  mem (t : ℝ) : ψ t ∈ Icc (0 : ℝ) 1
  eq_zero {t : ℝ} : e * t ≤ -1 → ψ t = 0
  eq_one {t : ℝ} : 1 ≤ e * t → ψ t = 1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The connection `A` tends to the connections `B` of the slices on the ends. -/
def HasLimits (W : F.Ends N ε) (B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (A : M → FormSpace) : Prop :=
  ∃ A₀ R, F.IsConnection A₀ ∧ T.IsNear A A₀ ∧
    ∀ k t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (B k y)

/-- The form `u` is the one-form `b` of the slice on the end `k`, and zero on the other ends. -/
structure IsOnEnd (W : F.Ends N ε) (k : κ) (b : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (u : M → FormSpace) : Prop where
  isField : F.theory.IsField u
  apply_map {t : ℝ} (y : (N k).Slice) : 1 < ε k * t → u ((W.endAt k).map (t, y)) = liftForm (b y)
  eq_zero {j : κ} (hj : j ≠ k) {t : ℝ} (y : (N j).Slice) :
    1 < ε j * t → u ((W.endAt j).map (t, y)) = 0

variable {W : F.Ends N ε} {B B' : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A A' u : M → FormSpace} {k : κ} {b : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {τ : M → ℝ}
  {c : κ → ℝ} {ψ : ℝ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem isField_add (hA : F.theory.IsField A) (hA' : F.theory.IsField A') :
    F.theory.IsField (A + A') := by
  obtain ⟨a, ha⟩ := hA.2
  obtain ⟨b, hb⟩ := hA'.2
  exact ⟨hA.1.add hA'.1, a + b, fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

omit [I.Boundaryless] in
/-- The line through two connections with the same limits. -/
theorem HasLimits.line (h : W.HasLimits B A) (h' : W.HasLimits B A') (s : ℝ) :
    W.HasLimits B (A + s • (A' - A)) := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := h
  obtain ⟨A₀', R', hA₀', hn', h'⟩ := h'
  refine ⟨A₀ + s • (A₀' - A₀), max R R', hA₀.add ((hA₀'.sub hA₀).const_smul s), ?_,
    fun k t y hk => ?_⟩
  · have e (x : M) : (A + s • (A' - A)) x - (A₀ + s • (A₀' - A₀)) x =
        (1 - s) • (A x - A₀ x) + s • (A' x - A₀' x) := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      module
    obtain ⟨C, hC⟩ := hn.exists_norm_le
    obtain ⟨C', hC'⟩ := hn'.exists_norm_le
    refine ⟨?_, |1 - s| * C + |s| * C', fun x => ?_⟩
    · simp only [e]
      exact (hn.memLp_two.const_smul (1 - s)).add (hn'.memLp_two.const_smul s)
    · rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      exacts [mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _),
        mul_le_mul_of_nonneg_left (hC' x) (abs_nonneg _)]
  · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h k t y ((le_max_left _ _).trans_lt hk),
      h' k t y ((le_max_right _ _).trans_lt hk), sub_self, smul_zero, add_zero]

section Late

variable (hτ : W.IsClock τ c) (hψ : IsSwitch (ε k) ψ) (hu : W.IsOnEnd k b u)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
include hτ hψ hu in
/-- The one-form with a cut-off function of the time. -/
theorem IsOnEnd.isField_late (t : ℝ) : F.theory.IsField fun x => ψ (τ x - t) • u x := by
  obtain ⟨K, hK⟩ := hu.isField.2
  refine ⟨hu.isField.1.smul (hψ.contDiff.contMDiff.comp (hτ.contMDiff.sub contMDiff_const)), K,
    fun x => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (hψ.mem _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hψ.mem _).2).trans (hK x)

include hτ hψ hu in
/-- **The new limit.** -/
theorem HasLimits.add_late (h : W.HasLimits B A) (h₁ : B' k = B k + b)
    (h₂ : ∀ j, j ≠ k → B' j = B j) (t : ℝ) :
    W.HasLimits B' (A + fun x => ψ (τ x - t) • u x) := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := h
  have hk := W.sign_mul_self k
  refine ⟨A₀ + fun x => ψ (τ x - t) • u x, max R (1 + |ε k * (t - c k)|),
    hA₀.add (hu.isField_late hτ hψ t).1, ⟨?_, ?_⟩, fun j s y hj => ?_⟩
  · simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hn.memLp_two
  · simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hn.exists_norm_le
  · rw [max_lt_iff] at hj
    have hj' : 1 < ε j * s := (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hj.2
    rw [Pi.add_apply, h j s y hj.1]
    rcases eq_or_ne j k with rfl | hjk
    · rw [hτ.apply_map j (s, y) (one_pos.trans hj'), hu.apply_map y hj', hψ.eq_one, one_smul, h₁]
      · exact PiLp.ext (Fin.cases (add_zero 0) fun i => rfl)
      · have h1 := le_abs_self (ε j * (t - c j))
        linarith
    · rw [hu.eq_zero hjk y hj', smul_zero, add_zero, h₂ j hjk]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
include hτ hψ hu in
/-- The one-form is switched on far out on the end. -/
theorem IsOnEnd.eventually_exists_map_eq : ∀ᶠ t in atTop, ∀ x,
    ψ (τ x - ε k * t) • u x ≠ 0 → ∃ p : ℝ × (N k).Slice, 1 < ε k * p.1 ∧
      (W.endAt k).map p = x ∧ t - 1 - ε k * c k < ε k * p.1 := by
  have hk := W.sign_mul_self k
  obtain ⟨R, hR⟩ := ((W.isEndSystem.isCompact_le 1).image
    (f := fun x => ε k * τ x) (continuous_const.mul hτ.contMDiff.continuous)).bddAbove
  filter_upwards [eventually_gt_atTop (R + 1)] with t ht x hx
  have h1 : t - 1 < ε k * τ x := by
    by_contra h1
    refine hx ?_
    rw [hψ.eq_zero, zero_smul]
    linear_combination (not_lt.1 h1) - t * hk
  have h2 : 1 < W.time x := by
    by_contra h2
    have h3 : ε k * τ x ≤ R := hR (mem_image_of_mem _ (not_lt.1 h2))
    linarith
  obtain ⟨j, p, h3, rfl⟩ : ∃ j, ∃ p : ℝ × (N j).Slice, 1 < ε j * p.1 ∧ (W.endAt j).map p = x := by
    obtain ⟨j, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (one_pos.trans h2)
    rw [W.isEndSystem.apply_map j p hp] at h2
    exact ⟨j, p, h2, rfl⟩
  obtain rfl : j = k := by
    by_contra hj
    exact hx (by rw [hu.eq_zero hj p.2 h3, smul_zero])
  refine ⟨p, h3, rfl, ?_⟩
  rw [hτ.apply_map j p (one_pos.trans h3)] at h1
  linarith

end Late

/-- Connections with the same limits are near. -/
theorem HasLimits.isNear [T2Space M] (h : W.HasLimits B A) (h' : W.HasLimits B A') :
    T.IsNear A A' := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := h
  obtain ⟨A₀', R', hA₀', hn', h'⟩ := h'
  refine hn.trans (.trans ?_ hn'.symm)
  have key (x : M) (hx : max (max R R') 1 < W.time x) : A₀ x - A₀' x = 0 := by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq
      (one_pos.trans ((le_max_right _ _).trans_lt hx))
    rw [W.isEndSystem.apply_map k p hp, max_lt_iff, max_lt_iff] at hx
    exact sub_eq_zero.2 ((h k p.1 p.2 hx.1.1).trans (h' k p.1 p.2 hx.1.2).symm)
  refine W.isNear_of_far hA₀ hA₀' (C := 0) (fun x hx => (norm_eq_zero.2 (key x hx)).le) ?_
  refine (memLp_congr_ae ?_).2 MemLp.zero
  exact (ae_restrict_mem (isOpen_lt continuous_const
      W.isEndSystem.contMDiff.continuous).measurableSet).mono key

variable [J.Boundaryless] [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ}

/-- **The limits of the linearised equations.** -/
theorem HasLimits.operator_mem [Fintype κ] (h : W.HasLimits B A) (hP : P.IsCylindrical W)
    (hl : P.metric l = 1) (hB : ∀ k, (N k).bundle.IsConnection (B k)) (hA : F.theory.IsField A) :
    P.operator l A ∈ W.operators fun k => (N k).term.limitTerm (hB k) := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := h
  exact operator_mem_operators hP hl hB hA hA₀ hn h

/-- **The linearised equations split** if a one-form is switched on late on an end. -/
theorem HasLimits.isSplitting_late [Finite κ] (h : W.HasLimits B A) (hP : P.IsCylindrical W)
    (hl : P.metric l = 1) (hA : F.theory.IsField A) (hτ : W.IsClock τ c) (hψ : IsSwitch (ε k) ψ)
    (hu : W.IsOnEnd k b u)
    (hb : (N k).bundle.cylinder.theory.IsField (pathForm fun t => B k + ψ t • b))
    {S : (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (hS : ((N k).family Unit).operator () (pathForm fun t => B k + ψ t • b) = S) :
    IsSplitting atTop (W.pieces k)
      (fun a => P.operator l (A + fun x => ψ (τ x - (ε k * (2 * a + 3) + c k)) • u x))
      ((P.operator l A).prodMap S) := by
  subst hS
  obtain ⟨A₀, R, hA₀, hn, h⟩ := h
  have hk := W.sign_mul_self k
  refine isSplitting_operator_add hP (fun x => by rw [hl]; rfl) hA hA₀ hn (h k) hb
    (.of_forall fun a => hu.isField_late hτ hψ _) ?_ ?_
  · obtain ⟨t₀, h1⟩ := eventually_atTop.1 (hu.eventually_exists_map_eq hτ hψ)
    filter_upwards [eventually_ge_atTop (⟨max 1 (t₀ - ε k * c k), by simp⟩ : Ioi (0 : ℝ))]
      with a ha x hx
    by_contra h2
    have h3 : t₀ - ε k * c k ≤ a := (le_max_right _ _).trans ha
    have h4 : (0 : ℝ) < a := a.2
    have e : ε k * (2 * a + 3) + c k = ε k * (2 * a + 3 + ε k * c k) := by
      linear_combination -c k * hk
    rw [e] at h2
    obtain ⟨p, h5, h6, h7⟩ := h1 _ (by linarith) x h2
    linarith [hx p (one_pos.trans h5) h6]
  · filter_upwards [eventually_gt_atTop (⟨4, by simp⟩ : Ioi (0 : ℝ))] with a ha p hp
    have h1 : 1 < ε k * p.1 := by
      have h2 : (4 : ℝ) < a := ha
      linarith
    have e : p.1 + c k - (ε k * (2 * a + 3) + c k) = p.1 - ε k * (2 * a + 3) := by ring
    simp only [hτ.apply_map k p (one_pos.trans h1), hu.apply_map p.2 h1, e]
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · simp [InstantonKnot.liftForm, pathForm]
    · exact (add_sub_cancel_left _ _).symm

end FurtherProofs.Orbifold.QuaternionBundle.Ends
