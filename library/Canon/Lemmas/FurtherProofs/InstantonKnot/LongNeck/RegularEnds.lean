/-
Regular families on four-manifolds one end of which is cut off.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Matched
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ShiftedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.LimitParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FrequentGap

/-!
# Regular families and single ends

Families of equations stay regular if the ends of the four-manifold are named or timed in another
way.  Also the equation on a cylinder is regular, with a condition which trajectories satisfy once.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.card_neckSigns`: the signs on a single neck.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsShift.number_signs`: the numbers of
  solutions for ends which begin at other times.
* `FurtherProofs.InstantonKnot.Family.IsRegularOver.of_withLimits`: other ends with the same
  limits.
* `FurtherProofs.InstantonKnot.SliceDatum.IsMorse.isRegularOver`: the cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasParity.eq_of_number_ne_zero`: the parity
  if there are solutions of dimension zero.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot.SliceDatum (limits)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W : F.Ends N ε}

/-- All components of a cylinder have points on the ends. -/
theorem SliceDatum.exists_time_cylinder_pos (N : SliceDatum J) (U : Set (ℝ × N.Slice))
    (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < N.cylinder.time y := by
  obtain ⟨p, hp⟩ := hne
  have h1 := (hU.preimage (.prodMk_left p.2)).eq_univ ⟨p.1, hp⟩
  refine ⟨(2, p.2), h1.ge (mem_univ 2), ?_⟩
  have h2 := N.max_time_cylinder (2, p.2)
  by_contra! h3
  rw [max_eq_left h3] at h2
  norm_num at h2

namespace QuaternionBundle.Ends

/-- All components have points on the ends also if these begin at other times. -/
theorem IsShift.exists_time_pos [Finite κ] {W' : F.Ends N ε} (h : W.IsShift W')
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (U : Set M)
    (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < W'.time y := by
  obtain ⟨c, R, h⟩ := h.symm
  obtain ⟨b, hb⟩ := (finite_range fun k => -c k).bddAbove
  obtain ⟨_, hy, h1⟩ := W.isEndSystem.exists_lt_of_exists hU (hW U hU hne) (max 0 (max R b))
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_left _ _).trans_lt h1)
  have h2 := h1.trans_eq (W.time_map k (((W.endAt k).mem_source_map p).1 hp))
  have h3 : 0 < ε k * (p.1 + ε k * c k) := by
    have h4 : -c k ≤ b := hb (mem_range_self k)
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    linarith [le_max_right 0 (max R b), le_max_right R b]
  refine ⟨_, hy, h3.trans_eq ((congrArg W'.time (h k p ?_)).trans (W'.time_map k h3)).symm⟩
  exact ((le_max_left R b).trans (le_max_right _ _)).trans_lt h2

/-- **The signs on a single neck** are those of the halves. -/
theorem card_neckSigns {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁}
    {η : Type*} [Unique η] {K : η → SliceDatum J}
    (W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W₁ : F₁.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) :
    Nat.card ((η → ℤˣ) ⧸ W.neckSigns W₁) = 1 := by
  refine Subgroup.index_eq_one.2 (eq_top_iff.2 fun ζ _ => ?_)
  exact ⟨1, .const 1, fun _ => ζ default, .const _, fun k _ _ _ =>
    (congrArg ζ (Unique.eq_default k)).trans (one_mul _).symm⟩

end QuaternionBundle.Ends

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {U : Set Λ} {k : ℤ}

/-- **The numbers of solutions** do not change if the ends begin at other times. -/
theorem QuaternionBundle.Ends.IsShift.number_signs [Finite κ] [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Φ] {W' : F.Ends N ε} (h : W.IsShift W')
    {o : ∀ x, P.Signs (W.withLimits x)} {x : ∀ k, (N k).CriticalClass} :
    (P.problem C).number {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ U} (h.signs o x).sgn =
      (P.problem C).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} (o x).sgn := by
  have h1 := h.withLimits_eq x
  have h2 : (h.signs o x).sgn (Ψ := Φ) = (o x).sgn := by
    funext z L
    by_cases hz : z.2 ∈ W'.withLimits x
    · exact Problem.Signs.sgn_mono _ _ hz _
    · rw [Problem.Signs.sgn, Problem.Signs.sgn, dif_neg (by exact hz), dif_neg (by exact h1 ▸ hz)]
  exact congrArg₂ (fun S f => (P.problem C).number {z | z.2 ∈ S ∧ z.1 ∈ U} f) h1 h2

/-- **Regular families** are regular also for other ends with the same limits. -/
theorem Family.IsRegularOver.of_withLimits (h : P.IsRegularOver W C U k) {W' : F.Ends N' ε'}
    (hP : P.IsCylindrical W') (hW : ∀ x', ∃ x, W'.withLimits x' = W.withLimits x) :
    P.IsRegularOver W' C U k where
  isCylindrical := hP
  isCondition := h.isCondition
  isOpen := h.isOpen
  isCompact_closure := h.isCompact_closure
  isRegularTo x' := by
    obtain ⟨x, hx⟩ := hW x'
    exact hx ▸ h.isRegularTo x
  isRegularTo_neg x' := by
    obtain ⟨x, hx⟩ := hW x'
    exact hx ▸ h.isRegularTo_neg x
  notMem_frontier x' z hz := by
    obtain ⟨x, hx⟩ := hW x'
    exact h.notMem_frontier x z ⟨hz.1, hx ▸ hz.2.1, hz.2.2⟩

/-- **The cylinder over a regular slice**, with a condition `c` for which the trajectories are
regular. -/
theorem SliceDatum.IsMorse.isRegularOver [J.Boundaryless] {N : SliceDatum J} (hN : N.IsMorse)
    {W : N.bundle.cylinder.Ends N' ε'} (hW : (N.family Unit).IsCylindrical W)
    (hx : ∀ x, ∃ s t, W.withLimits x = N.cylinder.withLimits (limits s t))
    {c : Unit → (ℝ × N.Slice → FormSpace) → Φ} (hc : N.bundle.cylinder.theory.IsCondition c)
    (h : ∀ s t, ((N.family Unit).problem c).IsRegularTo
      {z | z.2 ∈ N.cylinder.withLimits (limits s t)} 0) :
    (N.family Unit).IsRegularOver W c univ 0 where
  isCylindrical := hW
  isCondition := hc
  isOpen := isOpen_univ
  isCompact_closure := isClosed_closure.isCompact
  isRegularTo x := by
    obtain ⟨s, t, hx⟩ := hx x
    exact (h s t).mono fun z hz => hx ▸ hz.1
  isRegularTo_neg x := by
    obtain ⟨s, t, hx⟩ := hx x
    have h1 : N.cylinder.between (fun _ => s) (fun _ => t) = W.withLimits x := by
      rw [hx]
      refine congrArg N.cylinder.withLimits (funext fun k => ?_)
      rcases k with k | k <;> rfl
    exact fun z hz L hL hF hk => hN.isRegularTo s t z ⟨hz.1, h1.symm.subset hz.2.1⟩ L hL hF
      (hk.trans (by norm_num))
  notMem_frontier _ _ _ := by simp

/-- **The parity of the linearised equation** if some solution of dimension zero has the limits
`x`. -/
theorem QuaternionBundle.Ends.HasParity.eq_of_number_ne_zero [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Φ] {e : (∀ k, (N k).CriticalClass) → ZMod 2} (he : W.HasParity P e)
    {x : ∀ k, (N k).CriticalClass} {K : Set (Λ × (M → FormSpace))}
    (hK : ∀ z ∈ K, z.2 ∈ W.withLimits x) {sgn : Λ × (M → FormSpace) →
      (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ) → ℤ}
    (h : (P.problem C).number K sgn ≠ 0) : e x = ((finrank ℝ Λ + finrank ℝ Φ : ℕ) : ZMod 2) := by
  classical
  obtain ⟨c, hc⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  obtain ⟨L, hL, hi⟩ := of_not_not fun h => hc (if_neg h)
  exact (he (hK _ c.out.2.2) ((corner_bordered L).trans
    (Family.fst_comp_eq_fieldOperator hL c.out.2.1.isField)) (isInvertible_bordered hi)).symm

end FurtherProofs.InstantonKnot
