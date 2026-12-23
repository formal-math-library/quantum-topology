/-
Regular clocks for trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.RegularZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ValueParameter
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderParameter

/-!
# Regular clocks

The trajectories with a clock `h = 0` in a region `b < 0` are counted by the solutions for which the
value of `b` is a further parameter.  If the clock and the border of the region are regular, these
solutions form a regular family.

## Main definition

* `FurtherProofs.MonopoleKnot.CountedDatum.IsClock N h b`: the clock and the border are regular.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.number_withValue`: the number of monopoles with
  a clock in a region.
* `FurtherProofs.MonopoleKnot.CountedDatum.IsClock.isRegularOver`: the regular family.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Number

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {h : (M → PairSpace) → Φ}
  {b : (M → PairSpace) → ℝ}

/-- A clock and a region as conditions with a further parameter. -/
theorem isCondition_withValue (hh : S.theory.IsCondition fun _ : Unit => h)
    (hb : S.theory.IsCondition fun _ : Unit => b) :
    S.theory.IsCondition fun (l : Unit × ℝ) v => (h v, b v - l.2) :=
  (hh.precomp contDiff_fst).prodMk ((hb.precomp contDiff_fst).comp
    (f := fun y : (Unit × ℝ) × ℝ => y.2 - y.1.2) (by fun_prop))

variable [FiniteDimensional ℝ Φ] {K : Set (M → PairSpace)}

section

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : S.Family Λ} {o : P.Signs K}
  {o' : (P.comp (f := Prod.fst) (contDiff_fst (E := Λ) (F := ℝ))).Signs K}
  (ho' : ∀ l t v (hv : ((l, t), v) ∈ (P.comp (f := Prod.fst) contDiff_fst).solutions K)
    (hv' : (l, v) ∈ P.solutions K) {p q : ℕ}
    (A : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
    o'.sign ⟨((l, t), v), hv⟩ A = o.sign ⟨(l, v), hv'⟩ A) {C : Λ → (M → PairSpace) → Φ}
include ho'

/-- The sign of a monopole if the value of a condition is a further parameter. -/
private theorem sgn_withValue {z : Λ × (M → PairSpace)} (hz : (P.problem C).IsSolution z)
    (hK : z.2 ∈ K) {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem C).IsLinearization z L) (hi : L.IsInvertible) (t : ℝ)
    (m : Λ × S.pairs.jets →L[ℝ] ℝ) : o'.sgn (Ψ := Φ × ℝ) ((z.1, t), z.2) (withValue L m) =
      -(lastSign Λ * lastSign Φ) * o.sgn z L := by
  have h0 : z ∈ P.solutions K := ⟨⟨hz.isField, hz.equation_eq_zero, rfl⟩, hK⟩
  have h1 : ((z.1, t), z.2) ∈ (P.comp (f := Prod.fst) (contDiff_fst (F := ℝ))).solutions K :=
    ⟨⟨hz.isField, hz.equation_eq_zero, rfl⟩, hK⟩
  have h2 := SpincBundle.Family.fst_comp_eq_fieldOperator hL hz.isField
  have h3 : o.sgn z L = o.signOf ⟨z, h0⟩ L := dif_pos h0
  rw [h3]
  refine Eq.trans ?_ (o.signOf_withValue (m := m) (z := ⟨z, h0⟩) h2 hi)
  exact (dif_pos h1).trans (ho' _ _ _ h1 h0 _)

/-- **The number of monopoles** if the value of a condition is a further parameter. -/
theorem SpincBundle.Family.number_withParameter [I.Boundaryless] [T2Space M] (ho : o.IsInvariant)
    (hC : S.theory.IsCondition C) {b : Λ → (M → PairSpace) → ℝ} (hb : S.theory.IsCondition b)
    {K₁ : Set (Λ × (M → PairSpace))} (hK₁ : ∀ z ∈ K₁, z.2 ∈ K)
    {K₂ : Set ((Λ × ℝ) × (M → PairSpace))} (hK₂ : ∀ z, ((z.1, b z.1 z.2), z.2) ∈ K₂ ↔ z ∈ K₁) :
    ((P.comp (f := Prod.fst) contDiff_fst).problem fun l v => (C l.1 v, b l.1 v - l.2)).number K₂
      o'.sgn = -(lastSign Λ * lastSign Φ) * (P.problem C).number K₁ o.sgn := by
  have h0 {z} (hz : z ∈ (P.problem C).solutions K₁) : z ∈ P.solutions K :=
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hK₁ z hz.2⟩
  refine Problem.count_withValue (Q := P.problem C) hb (fun z _ => hK₂ z)
    (fun z hz w hw h1 h2 => ho.sgn_eq hC (h0 hz) (h0 hw) h1 h2) fun z hz ⟨L, hL, hi⟩ => ?_
  obtain ⟨m, hm⟩ := hL.exists_withValue hb hz.1.isField
  exact (congrArg _ (hm _).linearization_eq).trans ((sgn_withValue ho' hz.1 (h0 hz).2 hL hi _
    m).trans (congrArg (fun L => _ * o.sgn z L) hL.linearization_eq.symm))

end

/-- **The number of monopoles with a clock in a region** if the value of `b` is a further
parameter. -/
theorem SpincBundle.Family.number_withValue [I.Boundaryless] [T2Space M] {P : S.Family Unit}
    {o : P.Signs K} {o' : (P.constant (Unit × ℝ)).Signs K}
    (ho' : ∀ l v (hv : (l, v) ∈ (P.constant (Unit × ℝ)).solutions K)
      (hv' : ((), v) ∈ P.solutions K) {p q : ℕ}
      (A : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
      o'.sign ⟨(l, v), hv⟩ A = o.sign ⟨((), v), hv'⟩ A) (ho : o.IsInvariant)
    (hh : S.theory.IsCondition fun _ : Unit => h) (hb : S.theory.IsCondition fun _ : Unit => b)
    {U : Set (Unit × ℝ)} (hU : ∀ v, ((), b v) ∈ U ↔ b v < 0) :
    ((P.constant (Unit × ℝ)).problem fun l v => (h v, b v - l.2)).number
      {z | z.2 ∈ K ∧ z.1 ∈ U} o'.sgn =
        -(lastSign Unit * lastSign Φ) *
          (P.problem fun _ => h).number {z | z.2 ∈ K ∧ b z.2 < 0} o.sgn :=
  number_withParameter (fun _ _ _ => ho' _ _) ho hh hb (fun _ hz => hz.1)
    fun z => and_congr_right' (hU z.2)

end Number

/-- The trajectories with the clock `h = 0` are regular up to the dimension one, and those on the
border `b = 0` of a region are so up to the dimension zero.  The function `b` is bounded below. -/
structure CountedDatum.IsClock (N : CountedDatum) (h b : (ℝ × N.Slice → PairSpace) → ℝ) :
    Prop where
  isCondition : N.spinc.theory.IsCondition fun _ : Unit => h
  isCondition_region : N.spinc.theory.IsCondition fun _ : Unit => b
  exists_lt : ∃ r, ∀ v, r < b v
  isRegularTo x : ((N.family Unit).problem fun _ => h).IsRegularTo
    {z | z.2 ∈ withLimits N.cylinder.toEnd x} 1
  isRegularTo_border x : ((N.family Unit).problem fun _ v => (h v, b v)).IsRegularTo
    {z | z.2 ∈ withLimits N.cylinder.toEnd x} 0

/-- A function which is negative between a lower bound of `b` and zero. -/
theorem exists_border (r : ℝ) : ∃ φ : Unit × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ IsCompact {l | φ l ≤ 1} ∧
    ∀ t > r, (φ ((), t) < 0 ↔ t < 0) ∧ (φ ((), t) = 0 → t = 0) := by
  let R := |r| + 1
  have hR : 0 < R := by positivity
  have hφ : ContDiff ℝ ∞ fun l : Unit × ℝ => l.2 * (l.2 + R) := by fun_prop
  refine ⟨_, hφ, (isCompact_univ.prod (isCompact_Icc (a := -(R + 1)) (b := 1))).of_isClosed_subset
    (isClosed_le hφ.continuous continuous_const) fun l (hl : l.2 * (l.2 + R) ≤ 1) =>
      ⟨trivial, by nlinarith, by nlinarith⟩, fun t ht => ?_⟩
  have h1 : 0 < t + R := by linarith [neg_abs_le r]
  exact ⟨⟨fun h => neg_of_mul_neg_left h h1.le, fun h => mul_neg_of_neg_of_pos h h1⟩,
    fun h => (mul_eq_zero.1 h).resolve_right h1.ne'⟩

namespace CountedDatum.IsClock

variable {N : CountedDatum} {h b : (ℝ × N.Slice → PairSpace) → ℝ} (hN : N.IsClock h b)
include hN

/-- On the border of the region the dimension is at least one. -/
theorem mem_solutions_of_eq_zero
    {x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N.toSliceDatum) (fun _ => N.toSliceDatum)
      k).CriticalClass} {z : (Unit × ℝ) × (ℝ × N.Slice → PairSpace)}
    (hz : ((N.family (Unit × ℝ)).problem fun l v => (h v, b v - l.2)).IsSolution z)
    (hzx : z.2 ∈ withLimits N.cylinder.toEnd x) (hz0 : b z.2 = 0) {d : ℤ} (hd1 : d ≤ 1)
    (hd : ((N.family (Unit × ℝ)).problem fun l v => (h v, b v - l.2)).HasDimension z d) :
    d = 1 ∧ ((), z.2) ∈ ((N.family Unit).problem fun _ v => (h v, b v)).solutions
      (N.cylinder.ofDimension ((N.family Unit).problem fun _ v => (h v, b v)) x 0) := by
  have h0 := hN.isRegularTo_border x
  obtain ⟨⟨⟨⟩, r⟩, v⟩ := z
  obtain rfl : r = 0 := (Problem.isSolution_withValue_iff (Q := (N.family Unit).problem fun _ => h)
    (b := fun _ => b)).1 hz |>.2.trans hz0
  have h1 : ((N.family Unit).problem fun _ => h).level (fun _ => b) 0 =
      (N.family Unit).problem fun _ v => (h v, b v) :=
    congrArg (N.family Unit).problem (funext₂ fun _ v => Prod.ext rfl (sub_zero (b v)))
  rw [← h1] at h0 ⊢
  obtain ⟨h2, h3, h4⟩ := h0.eq_one_of_withValue hN.isCondition_region hz hzx hd hd1
  exact ⟨h2, h3.1, h3.2, h4⟩

/-- **Trajectories with a clock in a region** form a regular family. -/
theorem isRegularOver {φ : Unit × ℝ → ℝ} (hφ : Continuous φ) (hφc : IsCompact {l | φ l ≤ 1})
    (hφ0 : ∀ v, φ ((), b v) = 0 → b v = 0) : (N.family (Unit × ℝ)).IsRegularOver N.cylinder
      (fun l v => (h v, b v - l.2)) {l | φ l < 0} 1 := by
  refine ⟨N.isRegular.hasRegularEnds_family (isCondition_withValue hN.isCondition
    hN.isCondition_region),
    isOpen_lt hφ continuous_const, hφc.closure_of_subset fun l (hl : φ l < 0) =>
      hl.le.trans zero_le_one, fun x => (hN.isRegularTo x).withValue hN.isCondition_region
        fun z hz => hz.1, fun x z hz hf => ?_⟩
  have h1 : b z.2 = z.1.2 := sub_eq_zero.1 (congrArg Prod.snd hz.1.condition_eq_zero)
  have h2 : φ ((), b z.2) = 0 := h1 ▸ frontier_lt_subset_eq hφ continuous_const hf
  have h3 := (hN.mem_solutions_of_eq_zero hz.1 hz.2.1 (hφ0 _ h2) zero_le_one hz.2.2).1
  norm_num at h3

/-- The number of trajectories with the value of `b` as a further parameter. -/
theorem number_eq {U : Set (Unit × ℝ)} (hU : ∀ v, ((), b v) ∈ U ↔ b v < 0)
    (s t : N.CriticalClass) :
    ((N.family (Unit × ℝ)).problem fun l v => (h v, b v - l.2)).number
      {z | z.2 ∈ withLimits N.cylinder.toEnd (SliceDatum.limits s t) ∧ z.1 ∈ U}
        (N.normalSigns.signs.withParameter (SliceDatum.limits s t)).sgn =
      -(lastSign Unit * lastSign ℝ) * N.clockEntries h b s t :=
  SpincBundle.Family.number_withValue (P := N.family Unit)
    (o := N.normalSigns.signs (SliceDatum.limits s t))
    (o' := N.normalSigns.signs.withParameter (SliceDatum.limits s t)) (fun _ _ _ _ _ _ _ => rfl)
      (N.isCoherent_normalSigns.isInvariant _) hN.isCondition hN.isCondition_region hU

end CountedDatum.IsClock

end FurtherProofs.MonopoleKnot
