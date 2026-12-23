/-
The monopoles in a region of a cobordism define a chain map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherCoordinates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ChainMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularRegion

/-!
# Chain maps of monopoles in a region

The monopoles of dimension zero in a region `b < 0` are a part of those which the continuation map
counts. Those of dimension one form curves. A curve ends where a monopole breaks or leaves the
region. So if no monopole leaves the region, the numbers of monopoles in the region commute with the
differentials.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion.isRegularOver_withValue`: the
  family with the value of `b` as a parameter is regular.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion.differential_comp_clockEntries`
-/

open scoped Manifold ContDiff
open Manifold Module Set
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
  {V : S.Continuation N N'} {P : S.Family Unit} {b : (M → PairSpace) → ℝ} (hb : V.IsRegion P b)

include hb

/-- On the border of the region the dimension is at least one. -/
theorem mem_solutions_of_eq_zero {x : ∀ k : Unit ⊕ Unit, (slices N N' k).CriticalClass}
    {z : (Unit × ℝ) × (M → PairSpace)}
    (hz : ((P.constant (Unit × ℝ)).problem fun l v => ((), b v - l.2)).IsSolution z)
    (hzx : z.2 ∈ withLimits (Ends.toEnd V) x) (hz0 : b z.2 = 0) {d : ℤ} (hd1 : d ≤ 1)
    (hd : ((P.constant (Unit × ℝ)).problem fun l v => ((), b v - l.2)).HasDimension z d) :
    d = 1 ∧ ((), z.2) ∈ (P.problem fun _ => b).solutions
      (Ends.ofDimension V (P.problem fun _ => b) x 0) := by
  have h0 := (hb.isRegularTo_border x).change (.refl ℝ Unit) (.symm (.uniqueProd ℝ ℝ Unit))
  obtain ⟨⟨⟨⟩, r⟩, v⟩ := z
  obtain rfl : r = 0 := (Problem.isSolution_withValue_iff (Q := P.problem fun _ _ => ())
    (b := fun _ => b)).1 hz |>.2.trans hz0
  have h1 : (P.problem fun _ _ => ()).level (fun _ => b) 0 =
      (P.problem fun _ => b).change (.refl ℝ Unit) (.symm (.uniqueProd ℝ ℝ Unit)) :=
    congrArg P.problem (funext₂ fun _ v => Prod.ext rfl (sub_zero (b v)))
  rw [← h1] at h0
  obtain ⟨h2, h3, h4⟩ := h0.eq_one_of_withValue hb.isCondition hz hzx hd hd1
  rw [h1] at h3 h4
  exact ⟨h2, (Problem.isSolution_change_iff (.refl ℝ Unit) (.symm (.uniqueProd ℝ ℝ Unit))).1 h3.1,
    h3.2, h4.of_change⟩

/-- **Monopoles in a region** form a regular family, with the value of `b` as a parameter. -/
theorem isRegularOver_withValue {φ : Unit × ℝ → ℝ} (hφ : Continuous φ)
    (hφc : IsCompact {l | φ l ≤ 1}) (hφ0 : ∀ v, φ ((), b v) = 0 → b v = 0) :
    (P.constant (Unit × ℝ)).IsRegularOver V (fun l v => ((), b v - l.2)) {l | φ l < 0} 1 := by
  refine ⟨hb.isRegularOver.hasRegularEnds.comp contDiff_const (isCondition_withValue
    (S.theory.isCondition_of_contDiff contDiff_const) hb.isCondition),
    isOpen_lt hφ continuous_const, hφc.closure_of_subset fun l (hl : φ l < 0) =>
      hl.le.trans zero_le_one, fun x => (hb.isRegularOver.isRegularTo x).withValue hb.isCondition
        fun z hz => ⟨hz.1, subset_closure trivial⟩, fun x z hz hf => ?_⟩
  have h1 : b z.2 = z.1.2 := sub_eq_zero.1 (congrArg Prod.snd hz.1.condition_eq_zero)
  have h2 : φ ((), b z.2) = 0 := h1 ▸ frontier_lt_subset_eq hφ continuous_const hf
  have h3 := (hb.mem_solutions_of_eq_zero hz.1 hz.2.1 (hφ0 _ h2) zero_le_one hz.2.2).1
  norm_num at h3

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- **Monopoles in a region** are counted by a chain map, as far as no monopole of dimension one
from `s` to `t` comes to the border of the region. -/
theorem differential_comp_clockEntries (hE : finrank ℝ E = 4) {s : N.CriticalClass}
    {t : N'.CriticalClass} (hst : ∀ z, z ∉ (P.problem fun _ => b).solutions
      (Ends.ofDimension V (P.problem fun _ => b) (limits s t) 0)) :
    let f := mapOfMatrix (V.clockEntries hb.isRegularOver.hasRegularEnds.toIsCylindrical
      (fun _ => ()) b)
    (N'.differential ∘ₗ f) (.single s 1) t = (f ∘ₗ N.differential) (.single s 1) t := by
  intro f
  -- The values of `b` in the region are those at which `φ` is negative.
  obtain ⟨r, hrb⟩ := hb.exists_lt
  obtain ⟨φ, hφ, hφc, hφr⟩ := exists_border r
  have hφ0 (v) : φ ((), b v) = 0 → b v = 0 := (hφr _ (hrb v)).2
  have hU := hb.isRegularOver_withValue hφ.continuous hφc hφ0
  have hP := hU.hasRegularEnds
  -- The monopoles with the value of `b` as a parameter.
  let P' := (P.constant (Unit × ℝ)).problem fun l v => (((), b v - l.2) : Unit × ℝ)
  let x : ∀ k : Unit ⊕ Unit, (slices N N' k).CriticalClass := limits s t
  have hr (x) : P'.IsRegularTo {z | z.2 ∈ withLimits (Ends.toEnd V) x} 1 :=
    (hb.isRegularOver.isRegularTo x).withValue hb.isCondition fun z hz =>
      ⟨hz, subset_closure trivial⟩
  have h2 {z} (hz : P'.IsSolution z) (h2 : φ z.1 = 0) : b z.2 = 0 := by
    have h3 : b z.2 = z.1.2 := sub_eq_zero.1 (congrArg Prod.snd hz.condition_eq_zero)
    exact hφ0 _ (h3 ▸ h2)
  -- Those of dimension one from `s` to `t` stay in the region.
  have hx {z d} (hz : z ∈ (P'.level (fun l _ => φ l) 0).solutions
      {z | z.2 ∈ withLimits (Ends.toEnd V) x}) (hd : d ≤ 0) :
      ¬(P'.level (fun l _ => φ l) 0).HasDimension z d := fun h3 => by
    obtain ⟨h4, h5⟩ := Problem.mem_solutions_level.1 hz
    exact hst _ (hb.mem_solutions_of_eq_zero h4.1 h4.2 (h2 h4.1 h5) (by linarith) h3.of_level).2
  have ho := V.signs.isCoherent hP.toIsCylindrical
  have h3 := Ends.number_level_add_sum_eq_zero hE hP.toHasRegularSlices hφ one_pos
    (hP.breaksAtMostOnce hφc (fun x => (hr x).mono fun z hz => hz.1) x) (ho.isInvariant x)
      (fun U hU => hP.hasSecondSlices x 1 hU) ((hr x).mono fun z hz => hz.1) (fun k s z hz h3 => ?_)
        (fun z hz L hL hF hi => absurd ⟨L, hL, hF, rfl⟩ (hx hz hi)) (hasLoss s t hE hU)
  · have h4 : (P'.level (fun l _ => φ l) 0).number {z | z.2 ∈ withLimits (Ends.toEnd V) x}
        ((V.signs.signs hP.toIsCylindrical x).sgn (Ψ := (Unit × ℝ) × ℝ)) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun c => if_neg fun hr =>
        hx c.out.2 le_rfl hr.hasDimension
    have h5 (a : N.CriticalClass) (c : N'.CriticalClass) : P'.number
        {z | z.2 ∈ withLimits (Ends.toEnd V) (limits a c) ∧ z.1 ∈ {l | φ l < 0}}
          (V.signs.signs hP.toIsCylindrical (limits a c)).sgn = -(lastSign Unit * lastSign Unit) *
            V.clockEntries hb.isRegularOver.hasRegularEnds.toIsCylindrical (fun _ => ()) b a c :=
      Family.number_withValue (P := P) (fun l v hv hv' _ _ A => V.signs.sign_eq _ _
        (P.agreesAt_comp contDiff_const l) _ hv hv' A) ((V.signs.isCoherent _).isInvariant _)
          (S.theory.isCondition_of_contDiff contDiff_const) hb.isCondition
            fun v => (hφr _ (hrb v)).1
    have := N'.isRegular.finite_criticalClass
    have h6 : mapOfMatrix (fun a c => P'.number
        {z | z.2 ∈ withLimits (Ends.toEnd V) (limits a c) ∧ z.1 ∈ {l | φ l < 0}}
          (V.signs.signs hP.toIsCylindrical (limits a c)).sgn) =
            (-(lastSign Unit * lastSign Unit)) • f :=
      Finsupp.lhom_ext fun a r => Finsupp.ext fun c => by
        rw [mapOfMatrix_single_apply, h5, mul_left_comm, LinearMap.smul_apply, Finsupp.smul_apply,
          mapOfMatrix_single_apply, smul_eq_mul]
    rw [h4, zero_add, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, h6] at h3
    have h8 : lastSign Unit ≠ 0 := by
      rcases lastSign_eq Unit with h | h <;> simp [h]
    have h9 : productSign (Unit × ℝ) ℝ ≠ 0 := left_ne_zero_of_mul_eq_one productSign_mul_self
    simp only [finrank_prod, finrank_self, finrank_zero_of_subsingleton, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at h3
    refine sub_eq_zero.1 ((mul_eq_zero.1 (Eq.trans ?_ h3)).resolve_left
      (mul_ne_zero h9 (mul_ne_zero h8 h8)))
    ring
  · have h4 := (hb.mem_solutions_of_eq_zero hz.1 hz.2.1 (h2 hz.1 h3) zero_le_one hz.2.2).1
    norm_num at h4

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion
