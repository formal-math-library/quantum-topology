/-
Singular bundle data from two functions without common zeros.
-/
import Canon.Lemmas.InstantonFloer.HopfSingular.Bundle

/-!
# Singular bundle data from two functions without common zeros

For two continuous complex functions `z₀` and `z₁` without common zeros on a space `Y`, near whose
zeros there are coordinates in which the function that vanishes is a positive multiple of the
second coordinate of `ℝ × ℂ`, the singular flat bundle on the doubled space is the bundle of
singular bundle data on `Y` with the zeros of both functions.  Its reduction, where the absolute
values of the functions differ, consists of the frames whose first axis is the axis of the holonomy
round the zeros of the smaller function.

* `Coordinates.HasCharts`: the coordinates.
* `Coordinates.data`: the singular bundle data.
-/

open Set Topology Filter MulOpposite

noncomputable section

namespace InstantonFloer.HopfSingular.Coordinates

variable {Y : Type} [TopologicalSpace Y] {K : Set Y} (Z : Coordinates K)

/-! ### The reduction -/

/-- The rotations about the first axis preserve it. -/
theorem axisRotation_mem_lineStabilizer (v : Circle) : axisRotation v ∈ lineStabilizer := by
  rw [Subgroup.mem_centralizer_singleton_iff, ← axisRotation_neg_one, ← axisRotation_mul,
    ← axisRotation_mul, mul_comm]

/-- The frames over the zeros of `z i` bring the first axis to the axis of the holonomy round
them. -/
theorem turn_inv_mul_pot_mem {i : Bool} {w : Circle} {y : Y} (h : y ∈ Z.openSet i w) :
    (turn i)⁻¹ * Z.pot i w y ∈ lineStabilizer := by
  have h1 : (turn i)⁻¹ * Z.pot i w y = exchange *
      axisRotation (Z.sheet i w y * (half (phase (Z.z (!i) y)))⁻¹) * exchange *
        axisRotation (half (phase (Z.z i y)))⁻¹ := by
    rw [pot, axisRotation_inv, mul_assoc (turn i), inv_mul_cancel_left]
  rw [h1]
  refine mul_mem ?_ (axisRotation_mem_lineStabilizer _)
  rw [Subgroup.mem_centralizer_singleton_iff, ← axisRotation_neg_one]
  exact exchange_conj_mul_comm (Z.sheet_mul_inv h) (Or.inr rfl)

/-- The reduction: the frames whose first axis is the axis of the holonomy round the zeros of the
function with the smaller absolute value. -/
def reduction : Set Z.potentials.Total :=
  {x | ∃ i, ‖Z.z i x.pt.proj‖ < ‖Z.z (!i) x.pt.proj‖ ∧ (turn i)⁻¹ * x.fr ∈ lineStabilizer}

/-- A frame lies in the reduction exactly when its first axis is the axis of the holonomy round the
zeros of `z i`, where the absolute value of `z i` is the smaller one. -/
theorem mem_reduction_iff {i : Bool} {x : Z.potentials.Total}
    (h : ‖Z.z i x.pt.proj‖ < ‖Z.z (!i) x.pt.proj‖) :
    x ∈ Z.reduction ↔ (turn i)⁻¹ * x.fr ∈ lineStabilizer := by
  refine ⟨fun ⟨j, hj, hx⟩ => ?_, fun hx => ⟨i, h, hx⟩⟩
  cases i <;> cases j
  exacts [hx, absurd hj h.not_gt, absurd hj h.not_gt, hx]

/-- In the frame over the zeros of `z i` the reduction is the stabiliser of the first axis. -/
theorem mk_mem_reduction_iff {i : Bool} {w : Circle} {q : Z.Double}
    (h : ‖Z.z i q.proj‖ < ‖Z.z (!i) q.proj‖) (hw : q.proj ∈ Z.openSet i w) (g : SO3) :
    (⟨q, Z.pot i w q.proj * g⟩ : Z.potentials.Total) ∈ Z.reduction ↔ g ∈ lineStabilizer := by
  rw [Z.mem_reduction_iff (x := ⟨q, Z.pot i w q.proj * g⟩) h, ← mul_assoc]
  exact Subgroup.mul_mem_cancel_left _ (Z.turn_inv_mul_pot_mem hw)

/-- The part of the doubled space where the absolute value of `z i` is smaller than that of `z (!i)`
is open. -/
theorem isOpen_norm_lt (i : Bool) :
    IsOpen {q : Z.Double | ‖Z.z i q.proj‖ < ‖Z.z (!i) q.proj‖} :=
  isOpen_lt ((Z.continuous_z i).comp Z.continuous_proj).norm
    ((Z.continuous_z (!i)).comp Z.continuous_proj).norm

/-! ### The local form -/

/-- Near every zero of one of the functions there are coordinates in `ℝ × ℂ` in which this function
is a positive multiple of the second coordinate and has the smaller absolute value, and the other
function does not take the direction opposite to that at the zero. -/
def HasCharts : Prop :=
  ∀ i y, Z.z i y = 0 → ∃ φ : ℝ × ℂ → Y, IsOpenEmbedding φ ∧ φ 0 = y ∧
    ∀ q, (∃ c : ℝ, 0 < c ∧ Z.z i (φ q) = c * q.2) ∧ ‖Z.z i (φ q)‖ < ‖Z.z (!i) (φ q)‖ ∧
      phase (Z.z (!i) (φ q)) ≠ -phase (Z.z (!i) y)

/-- The side of the square root on the sheet `b`. -/
def side (w : Circle) (b : Bool) : Circle :=
  if b then w else -w

/-- The two sides have the same square. -/
theorem side_sq (w : Circle) (b : Bool) : side w b ^ 2 = w ^ 2 := by
  cases b
  · exact neg_sq w
  · rfl

/-- The part of the space for one of the sides is that for the other. -/
theorem openSet_side (i : Bool) (w : Circle) (b : Bool) :
    Z.openSet i (side w b) = Z.openSet i w := by
  rw [openSet, openSet, side_sq]

/-- The sheet `b` of the double cover over a line of zeros of `z i`. -/
def lineSheet {i : Bool} {w : Circle} {φ : ℝ × ℂ → Y} (hφ : ∀ q, φ q ∈ Z.openSet i w)
    (hz : ∀ t : ℝ, Z.z i (φ (t, 0)) = 0) (b : Bool) (t : ℝ) : Z.CoverSpace :=
  ⟨(⟨φ (t, 0), (Z.mem_iff _).2 ⟨i, hz t⟩⟩, Z.sheet i (side w b) (φ (t, 0))), by
    rw [Z.sheet_sq (Z.openSet_side i w b ▸ hφ _)]
    exact Z.dir_of_eq_zero (hz t)⟩

/-- **The local form.**  The second coordinate of the chart has the direction of one of the two
functions. -/
theorem localForm (hZ : Z.HasCharts) {x : Y} (hx : x ∈ K) : ∃ φ : ℝ × ℂ → Y,
    (∃ i, ∀ q, ∃ c : ℝ, 0 < c ∧ Z.z i (φ q) = c * q.2) ∧
    IsOpenEmbedding φ ∧ φ 0 = x ∧ ∃ hφ : ∀ q, φ q ∈ K ↔ q.2 = 0,
      ∃ s : Bool → ℝ → Z.CoverSpace, (∀ b, Continuous (s b)) ∧ (∀ t, s true t ≠ s false t) ∧
        (∀ b t, (Z.cover (s b t) : Y) = φ (t, 0)) ∧
        ∃ τ : Bool → (ℝ × ℂ) × SO3 → Z.potentials.Total, (∀ b, IsOpenEmbedding (τ b)) ∧
          (∀ b q g, (τ b (q, g)).pt = sheetChart Z.cover φ hφ (s b) q) ∧
          (∀ b q g k, τ b (q, g * k) = op k • τ b (q, g)) ∧
          (∀ b q g, τ b (q, g) ∈ Z.reduction ↔ g ∈ lineStabilizer) ∧
          ∀ q g, q.2 ≠ 0 → τ false (q, g) = τ true (q, clutchingMap q.2 * g) := by
  obtain ⟨i, hi⟩ := (Z.mem_iff x).1 hx
  obtain ⟨φ, hφo, hφ0, h⟩ := hZ i x hi
  set w := half (phase (Z.z (!i) x))
  have hw : w ^ 2 = phase (Z.z (!i) x) := half_sq _
  have hz : ∀ q, Z.z i (φ q) = 0 ↔ q.2 = 0 := fun q => by
    obtain ⟨c, hc, hcq⟩ := (h q).1
    rw [hcq, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 hc.ne')]
  have hz' : ∀ q, Z.z (!i) (φ q) ≠ 0 := fun q =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (h q).2.1)
  have hφw : ∀ q, φ q ∈ Z.openSet i w := fun q => ⟨hz' q, hw ▸ (h q).2.2⟩
  have hφK : ∀ q, φ q ∈ K ↔ q.2 = 0 := fun q =>
    ⟨fun hq => (hz q).1 (Z.eq_zero_of_mem hq (hφw q)), fun hq => (Z.mem_iff _).2 ⟨i, (hz q).2 hq⟩⟩
  have hφb : ∀ b q, φ q ∈ Z.openSet i (side w b) := fun b q => Z.openSet_side i w b ▸ hφw q
  let s := Z.lineSheet hφw fun t => (hz (t, 0)).2 rfl
  have hs : ∀ b, Continuous (s b) := fun b => by
    have h1 : Continuous fun t : ℝ => φ (t, 0) :=
      hφo.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((h1.subtype_mk _).prodMk ((Z.continuousOn_sheet i (side w b)).comp_continuous h1
      fun t => hφb b (t, 0))).subtype_mk _
  have hss : ∀ b t, (Z.cover (s b t) : Y) = φ (t, 0) := fun _ _ => rfl
  have hneg : ∀ q, Z.sheet i (side w false) (φ q) = -Z.sheet i (side w true) (φ q) := fun q =>
    root_neg (hφw q).2
  have hmem : ∀ b q, sheetChart Z.cover φ hφK (s b) q ∈ Z.baseSet i (side w b) := fun b q => by
    by_cases hq : q.2 = 0
    · rw [baseSet, mem_ofPred_eq, sheetChart_toSum_of_eq hq]
      exact ⟨hφb b _, rfl⟩
    · rw [baseSet, mem_ofPred_eq, sheetChart_toSum_of_ne hq]
      exact hφb b q
  refine ⟨φ, ⟨i, fun q => (h q).1⟩, hφo, hφ0, hφK, s, hs, fun t hst => ?_, hss, fun b x =>
    ⟨sheetChart Z.cover φ hφK (s b) x.1,
      Z.pot i (side w b) (sheetChart Z.cover φ hφK (s b) x.1).proj * x.2⟩, fun b => ?_,
    fun b q g => rfl, fun b q g k => ?_, fun b q g => ?_, fun q g hq => ?_⟩
  · have h1 : Z.sheet i (side w true) (φ (t, 0)) = Z.sheet i (side w false) (φ (t, 0)) :=
      congrArg (fun e : Z.CoverSpace => e.1.2) hst
    exact Circle.neg_ne_self _ ((hneg _).symm.trans h1.symm)
  · exact Z.potentials.isOpenEmbedding_chart (i := (i, side w b))
      (isOpenEmbedding_sheetChart Z.isClosed Z.isDoubleCover_cover.isCoveringMap hφo (hs b)
        (hss b)) (hmem b)
  · exact PrincipalBundle.Potentials.Total.ext rfl (mul_assoc _ _ _).symm
  · have hp := proj_sheetChart (hφ := hφK) (hss b) q
    refine Z.mk_mem_reduction_iff ?_ ?_ g
    · rw [hp]
      exact (h q).2.1
    · rw [hp]
      exact hφb b q
  · refine PrincipalBundle.Potentials.Total.ext (NonHausdorffDouble.ext_toSum ?_) ?_
    · rw [sheetChart_toSum_of_ne hq, sheetChart_toSum_of_ne hq]
    · change Z.pot i (side w false) (sheetChart Z.cover φ hφK (s false) q).proj * g =
        Z.pot i (side w true) (sheetChart Z.cover φ hφK (s true) q).proj *
          (clutchingMap q.2 * g)
      obtain ⟨c, hc, hcq⟩ := (h q).1
      have hcl : clutchingMap q.2 = clutchingMap (Z.z i (φ q)) := by
        rw [hcq, clutchingMap_eq_axisRotation_mul, clutchingMap_eq_axisRotation_mul,
          phase_ofReal_mul hc]
      rw [proj_sheetChart (hss _), proj_sheetChart (hss _), hcl,
        ← Z.pot_inv_mul_pot_of_eq_neg (hneg q), ← mul_assoc, mul_inv_cancel_left]

/-- **Singular bundle data from two functions without common zeros.** -/
def data (hZ : Z.HasCharts) : SingularBundleData Y K where
  E := Z.CoverSpace
  cover := Z.cover
  isDoubleCover := Z.isDoubleCover_cover
  bundle := Z.bundle
  reduction := Z.reduction
  isOpen_proj_reduction := by
    have h : (PrincipalBundle.Potentials.Total.pt (A := Z.potentials)) '' Z.reduction =
        ⋃ i, {q : Z.Double | ‖Z.z i q.proj‖ < ‖Z.z (!i) q.proj‖} := by
      ext q
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨x, ⟨i, hi, -⟩, rfl⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨⟨q, turn i⟩, ⟨i, hi, by rw [inv_mul_cancel]; exact one_mem _⟩, rfl⟩
    exact (congrArg IsOpen h).mpr (isOpen_iUnion fun i => Z.isOpen_norm_lt i)
  smul_mem_reduction_iff x hx k := by
    obtain ⟨i, hi, hx⟩ := hx
    refine (Z.mem_reduction_iff (x := op k • x) hi).trans ?_
    change (turn i)⁻¹ * (x.fr * k) ∈ lineStabilizer ↔ _
    rw [← mul_assoc]
    exact Subgroup.mul_mem_cancel_left _ hx
  locallyTrivial_reduction x hx := by
    obtain ⟨i, hi, -⟩ := hx
    obtain ⟨w, hw⟩ := Z.exists_mem_baseSet_of_ne (i := i)
      (norm_pos_iff.1 ((norm_nonneg _).trans_lt hi))
    have ho : IsOpen (Z.baseSet i w ∩ {q : Z.Double | ‖Z.z i q.proj‖ < ‖Z.z (!i) q.proj‖}) :=
      (Z.isOpen_baseSet i w).inter (Z.isOpen_norm_lt i)
    refine ⟨_, ho.mem_nhds ⟨hw, hi⟩, fun x => ⟨x.1, Z.pot i w (x.1 : Z.Double).proj * x.2⟩,
      Z.potentials.isOpenEmbedding_chart (i := (i, w)) ho.isOpenEmbedding_subtypeVal
        fun q => q.2.1, fun _ _ => rfl, fun q g k => ?_, fun y hy => ?_, fun q g => ?_⟩
    · exact PrincipalBundle.Potentials.Total.ext rfl (mul_assoc _ _ _).symm
    · exact ⟨(⟨_, hy⟩, (Z.pot i w (y.pt).proj)⁻¹ * y.fr),
        PrincipalBundle.Potentials.Total.ext rfl (mul_inv_cancel_left _ _)⟩
    · exact Z.mk_mem_reduction_iff q.2.2 (Z.proj_mem_of_mem_baseSet q.2.1) g
  localForm x hx := (Z.localForm hZ hx).imp fun _ h => h.2

end InstantonFloer.HopfSingular.Coordinates
