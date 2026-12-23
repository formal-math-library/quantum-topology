import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Topology.RotationGroup
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Equivariant maps of non-zero tuples of plane vectors into weakly contractible spaces

Let the rotations of the plane act on a space with trivial homotopy groups. On the non-zero
`k`-tuples of plane vectors, turned together, there are continuous equivariant maps into the
space which are constant on half lines and agree when a zero vector is appended. One passes from
`k` to `k + 1` by extending over a ball the map of the sphere given in advance, and turning the
last vector onto a fixed one.

## Main results

* `FusionFieldTheory.Extension.exists_equivariant_tupleMaps`: the maps.
-/

open Set Metric Matrix Topology

noncomputable section

namespace FusionFieldTheory.Extension

variable {k : ℕ}

/-- A rotation turning every vector of a tuple. -/
def turnTuple (g : rotationGroup 2) (z : Fin k → Fin 2 → ℝ) : Fin k → Fin 2 → ℝ :=
  fun i => g.1.1 *ᵥ z i

/-- The transpose of a rotation of the plane is its adjugate. -/
theorem transpose_eq_adjugate (g : rotationGroup 2) : g.1.1ᵀ = g.1.1.adjugate := by
  have h : g.1.1 * g.1.1ᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 g.1.2
  have hd : g.1.1.det = 1 := g.2
  calc g.1.1ᵀ = g.1.1.adjugate * g.1.1 * g.1.1ᵀ := by
        rw [adjugate_mul, hd, one_smul, Matrix.one_mul]
    _ = g.1.1.adjugate := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- The entries of a rotation of the plane. -/
theorem rotation_apply (g : rotationGroup 2) :
    g.1.1 1 1 = g.1.1 0 0 ∧ g.1.1 0 1 = -g.1.1 1 0 := by
  have h := transpose_eq_adjugate g
  rw [adjugate_fin_two] at h
  refine ⟨?_, ?_⟩
  · simpa using (congrFun (congrFun h 0) 0).symm
  · simpa using congrFun (congrFun h 1) 0

/-- A rotation keeps the inner product of plane vectors. -/
theorem dotProduct_turn (g : rotationGroup 2) (v w : Fin 2 → ℝ) :
    (g.1.1 *ᵥ v) ⬝ᵥ (g.1.1 *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    (mem_orthogonalGroup_iff' _ _).1 g.1.2, one_mulVec]

/-- The rotation turning the first unit vector to the direction of a plane vector, as a matrix. -/
def turnMatrix (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (w ⬝ᵥ w))⁻¹ • !![w 0, -w 1; w 1, w 0]

/-- The squared length of a non-zero plane vector is positive. -/
theorem dotProduct_self_pos {w : Fin 2 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
    fun h => hw (dotProduct_self_eq_zero.1 h.symm)

/-- The matrix of a direction is a rotation. -/
theorem turnMatrix_mem {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    ∃ g : rotationGroup 2, g.1.1 = turnMatrix w := by
  have hpos := dotProduct_self_pos hw
  have hs : Real.sqrt (w ⬝ᵥ w) * Real.sqrt (w ⬝ᵥ w) = w 0 * w 0 + w 1 * w 1 := by
    rw [Real.mul_self_sqrt hpos.le]
    simp [dotProduct, Fin.sum_univ_two]
  have key : (Real.sqrt (w ⬝ᵥ w))⁻¹ * (Real.sqrt (w ⬝ᵥ w))⁻¹ * (w 0 * w 0 + w 1 * w 1) = 1 := by
    rw [← mul_inv, ← hs]
    exact inv_mul_cancel₀ (mul_self_pos.2 (Real.sqrt_pos.2 hpos).ne').ne'
  have hM : !![w 0, -w 1; w 1, w 0] * !![w 0, -w 1; w 1, w 0]ᵀ =
      (w 0 * w 0 + w 1 * w 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h : turnMatrix w * (turnMatrix w)ᵀ = 1 := by
    rw [turnMatrix, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, smul_smul,
      key, one_smul]
  refine ⟨⟨⟨turnMatrix w, (mem_orthogonalGroup_iff _ _).2 h⟩, ?_⟩, rfl⟩
  change (turnMatrix w).det = 1
  rw [turnMatrix, det_smul, Fintype.card_fin, det_fin_two_of, sq]
  linear_combination key

open Classical in
/-- The rotation turning the first unit vector to the direction of a plane vector. -/
def turnTo (w : Fin 2 → ℝ) : rotationGroup 2 :=
  if hw : w ≠ 0 then (turnMatrix_mem hw).choose else 1

/-- The matrix of the rotation to a direction. -/
theorem coe_turnTo {w : Fin 2 → ℝ} (hw : w ≠ 0) : (turnTo w).1.1 = turnMatrix w := by
  rw [turnTo, dif_pos hw]
  exact (turnMatrix_mem hw).choose_spec

/-- The rotation to a direction depends continuously on the vector, away from zero. -/
theorem continuousOn_turnTo : ContinuousOn turnTo {w : Fin 2 → ℝ | w ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (IsInducing.subtypeVal.continuous_iff).2 ((IsInducing.subtypeVal.continuous_iff).2 ?_)
  refine Continuous.congr (f := fun w : {w : Fin 2 → ℝ | w ≠ 0} => turnMatrix w.1) ?_
    fun w => (coe_turnTo w.2).symm
  have hx : ∀ i, Continuous fun w : {w : Fin 2 → ℝ | w ≠ 0} => w.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine Continuous.smul (Continuous.inv₀
    (Real.continuous_sqrt.comp (continuous_subtype_val.dotProduct continuous_subtype_val)) fun w =>
      (Real.sqrt_pos.2 (dotProduct_self_pos w.2)).ne') (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j
  exacts [hx 0, (hx 1).neg, hx 1, hx 0]

/-- The rotation to the direction of a turned vector. -/
theorem turnTo_mulVec (g : rotationGroup 2) {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    turnTo (g.1.1 *ᵥ w) = g * turnTo w := by
  have hgw : g.1.1 *ᵥ w ≠ 0 := fun h => hw <| dotProduct_self_eq_zero.1 <| by
    rw [← dotProduct_turn g, h]
    simp
  obtain ⟨h₁, h₂⟩ := rotation_apply g
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_turnTo hgw, show (g * turnTo w).1.1 = g.1.1 * (turnTo w).1.1 from rfl, coe_turnTo hw,
    turnMatrix, turnMatrix, dotProduct_turn, Matrix.mul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₁, h₂]
  all_goals ring

/-- The rotation to a direction does not see the length. -/
theorem turnTo_smul {c : ℝ} (hc : 0 < c) {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    turnTo (c • w) = turnTo w := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_turnTo (smul_ne_zero hc.ne' hw), coe_turnTo hw, turnMatrix, turnMatrix]
  have e : Real.sqrt ((c • w) ⬝ᵥ (c • w)) = c * Real.sqrt (w ⬝ᵥ w) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self hc.le]
  have hm : !![(c • w) 0, -(c • w) 1; (c • w) 1, (c • w) 0] = c • !![w 0, -w 1; w 1, w 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e, hm, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

variable {Q : Type*} [TopologicalSpace Q]

/-- In a space with trivial homotopy groups a map of the non-zero vectors of a space of tuples
agrees outside the unit ball with a continuous map of all vectors. -/
theorem exists_extend_tuples (hne : Nonempty Q)
    (hπ : ∀ (j : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi j Q q))
    (f : (Fin k → Fin 2 → ℝ) → Q) (hf : ContinuousOn f {0}ᶜ) :
    ∃ F : C(Fin k → Fin 2 → ℝ, Q), ∀ z, 1 ≤ ‖z‖ → F z = f z := by
  classical
  obtain ⟨q₀⟩ := hne
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨ContinuousMap.const _ q₀, fun z hz => ?_⟩
    rw [Subsingleton.elim z 0, norm_zero] at hz
    linarith
  let V := Fin k → Fin 2 → ℝ
  let K := closedBall (0 : V) 1
  let B : Set K := {y | (y : V) ∈ frontier K}
  have hfr : ∀ y : V, y ∈ frontier K ↔ ‖y‖ = 1 := fun y => by
    rw [frontier_closedBall (0 : V) one_ne_zero, mem_sphere_zero_iff_norm]
  have hB : ∀ y : B, ‖(y.1 : V)‖ = 1 := fun y => (hfr _).1 y.2
  let fB : C(B, Q) := ⟨fun y => f (y.1 : V),
    hf.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y h => by
      have := hB y
      rw [mem_singleton_iff.1 h, norm_zero] at this
      norm_num at this⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_of_convex_body (E := V) (k := 2 * k - 1)
    (by omega) (by simp [V, Module.finrank_pi_fintype]; omega) (fun q => hπ _ q)
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (by simp)⟩ (Homeomorph.refl K) B (fun _ => Iff.rfl) fB
  let g' : V → Q := fun z => if h : z ∈ K then g ⟨z, h⟩ else q₀
  have hg' : ContinuousOn g' {z : V | ‖z‖ ≤ 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (g.continuous.comp (continuous_subtype_val.subtype_mk
      fun z : {z : V | ‖z‖ ≤ 1} => mem_closedBall_zero_iff.2 z.2)) fun z => Eq.symm ?_
    exact dif_pos (mem_closedBall_zero_iff.2 z.2)
  refine ⟨⟨fun z => if ‖z‖ ≤ 1 then g' z else f z, continuous_if_le continuous_norm
    continuous_const hg' (hf.mono fun z hz h => ?_) fun z hz => ?_⟩, fun z hz => ?_⟩
  · rw [mem_singleton_iff.1 h, mem_ofPred_eq, norm_zero] at hz
    linarith
  · refine (dif_pos (mem_closedBall_zero_iff.2 hz.le)).trans ?_
    exact hg ⟨⟨z, _⟩, (hfr z).2 hz⟩
  · change (if ‖z‖ ≤ 1 then g' z else f z) = f z
    split_ifs with h
    · refine (dif_pos (mem_closedBall_zero_iff.2 h)).trans ?_
      exact hg ⟨⟨z, _⟩, (hfr z).2 (le_antisymm h hz)⟩
    · rfl

/-- The sum of the squared lengths of a tuple. -/
def squareLength (z : Fin k → Fin 2 → ℝ) : ℝ :=
  ∑ i, z i ⬝ᵥ z i

/-- The squared length of a tuple is controlled by its norm. -/
theorem squareLength_le (z : Fin k → Fin 2 → ℝ) : squareLength z ≤ 2 * k * ‖z‖ ^ 2 := by
  have h : ∀ i, z i ⬝ᵥ z i ≤ 2 * ‖z‖ ^ 2 := fun i => by
    have hb : ∀ j, z i j * z i j ≤ ‖z‖ ^ 2 := fun j => by
      rw [← abs_mul_abs_self, sq]
      have : |z i j| ≤ ‖z‖ :=
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (z i) j)).trans (norm_le_pi_norm z i)
      exact mul_le_mul this this (abs_nonneg _) (norm_nonneg _)
    rw [dotProduct, Fin.sum_univ_two]
    linarith [hb 0, hb 1]
  calc squareLength z ≤ ∑ _i : Fin k, 2 * ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = 2 * k * ‖z‖ ^ 2 := by simp; ring

variable [MulAction (rotationGroup 2) Q]

/-- The conditions on a map of the non-zero tuples: continuity, equivariance, constancy on half
lines. -/
def IsTupleMap (f : (Fin k → Fin 2 → ℝ) → Q) : Prop :=
  ContinuousOn f {0}ᶜ ∧ (∀ g z, z ≠ 0 → f (turnTuple g z) = g • f z) ∧
    ∀ (c : ℝ) z, 0 < c → z ≠ 0 → f (c • z) = f z

variable [ContinuousSMul (rotationGroup 2) Q]

/-- Turning the last vector onto a fixed one and scaling it to length one, applying a continuous
map to the other vectors and turning back is continuous where the last vector is not zero. -/
theorem continuousOn_turned (F : C(Fin k → Fin 2 → ℝ, Q)) :
    ContinuousOn (fun z : Fin (k + 1) → Fin 2 → ℝ => turnTo (z (Fin.last k)) •
      F ((Real.sqrt (z (Fin.last k) ⬝ᵥ z (Fin.last k)))⁻¹ •
        turnTuple (turnTo (z (Fin.last k)))⁻¹ (Fin.init z))) {z | z (Fin.last k) ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hw : Continuous fun z : {z : Fin (k + 1) → Fin 2 → ℝ | z (Fin.last k) ≠ 0} =>
      turnTo (z.1 (Fin.last k)) :=
    continuousOn_turnTo.comp_continuous ((continuous_apply _).comp continuous_subtype_val)
      fun z => z.2
  have hl : Continuous fun z : {z : Fin (k + 1) → Fin 2 → ℝ | z (Fin.last k) ≠ 0} =>
      z.1 (Fin.last k) := (continuous_apply _).comp continuous_subtype_val
  refine hw.smul (F.continuous.comp (((Real.continuous_sqrt.comp (hl.dotProduct hl)).inv₀
    fun z => (Real.sqrt_pos.2 (dotProduct_self_pos z.2)).ne').smul (continuous_pi fun i => ?_)))
  exact ((continuous_subtype_val.comp continuous_subtype_val).comp hw.inv).matrix_mulVec
    ((continuous_apply i.castSucc).comp continuous_subtype_val)

/-- **One more vector**: a map of the non-zero tuples extends to the tuples with one more
vector. -/
theorem exists_isTupleMap_succ (hne : Nonempty Q)
    (hπ : ∀ (j : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi j Q q))
    {f : (Fin k → Fin 2 → ℝ) → Q} (hf : IsTupleMap f) :
    ∃ f' : (Fin (k + 1) → Fin 2 → ℝ) → Q, IsTupleMap f' ∧
      ∀ z, z ≠ 0 → f' (Fin.snoc z 0) = f z := by
  classical
  obtain ⟨hfc, hfg, hfs⟩ := hf
  obtain ⟨F, hF⟩ := exists_extend_tuples hne hπ f hfc
  let b : (Fin (k + 1) → Fin 2 → ℝ) → ℝ := fun z =>
    (2 * k + 1) * (z (Fin.last k) ⬝ᵥ z (Fin.last k))
  let s : (Fin (k + 1) → Fin 2 → ℝ) → ℝ := fun z => squareLength (Fin.init z)
  let r : (Fin (k + 1) → Fin 2 → ℝ) → Fin k → Fin 2 → ℝ := fun z =>
    (Real.sqrt (z (Fin.last k) ⬝ᵥ z (Fin.last k)))⁻¹ •
      turnTuple (turnTo (z (Fin.last k)))⁻¹ (Fin.init z)
  let f' : (Fin (k + 1) → Fin 2 → ℝ) → Q := fun z =>
    if b z ≤ s z then f (Fin.init z) else turnTo (z (Fin.last k)) • F (r z)
  have hinit : ∀ {z : Fin (k + 1) → Fin 2 → ℝ}, z ≠ 0 → b z ≤ s z → Fin.init z ≠ 0 :=
    fun {z} hz hle h0 => hz <| by
      have hs : s z = 0 := by simp [s, squareLength, h0]
      have hw : z (Fin.last k) = 0 := by
        by_contra hw
        nlinarith [dotProduct_self_pos hw, Nat.cast_nonneg (α := ℝ) k]
      rw [← Fin.snoc_init_self z, h0, hw]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hlast : ∀ {z : Fin (k + 1) → Fin 2 → ℝ}, z ≠ 0 → s z ≤ b z → z (Fin.last k) ≠ 0 :=
    fun {z} hz hle h0 => hz <| by
      have hs : s z ≤ 0 := by simpa [b, h0] using hle
      have : Fin.init z = 0 := funext fun i => dotProduct_self_eq_zero.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun l _ => mul_self_nonneg (Fin.init z j l)).1
          (le_antisymm hs (Finset.sum_nonneg fun j _ =>
            Finset.sum_nonneg fun l _ => mul_self_nonneg (Fin.init z j l))) i (Finset.mem_univ i)
      rw [← Fin.snoc_init_self z, this, h0]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hsq : ∀ (g : rotationGroup 2) (z : Fin (k + 1) → Fin 2 → ℝ),
      b (turnTuple g z) = b z ∧ s (turnTuple g z) = s z := fun g z =>
    ⟨by simp only [b, turnTuple, dotProduct_turn],
      Finset.sum_congr rfl fun i _ => dotProduct_turn g _ _⟩
  refine ⟨f', ⟨?_, fun g z hz => ?_, fun c z hc hz => ?_⟩, fun z hz => ?_⟩
  · have hwc : Continuous fun z : Fin (k + 1) → Fin 2 → ℝ => z (Fin.last k) := continuous_apply _
    have hic : Continuous (Fin.init : (Fin (k + 1) → Fin 2 → ℝ) → _) :=
      continuous_pi fun i => continuous_apply i.castSucc
    have hbc : Continuous b := continuous_const.mul (hwc.dotProduct hwc)
    have hsc : Continuous s := continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hic).dotProduct ((continuous_apply i).comp hic)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_if_le (hbc.comp continuous_subtype_val) (hsc.comp continuous_subtype_val)
      ?_ ?_ fun z hz => ?_
    · exact hfc.comp (hic.comp continuous_subtype_val).continuousOn fun z hle => hinit z.2 hle
    · exact (continuousOn_turned F).comp continuous_subtype_val.continuousOn fun z hle =>
        hlast z.2 hle
    · have hw := hlast z.2 hz.ge
      have hq : 0 < Real.sqrt (z.1 (Fin.last k) ⬝ᵥ z.1 (Fin.last k)) :=
        Real.sqrt_pos.2 (dotProduct_self_pos hw)
      have hz' := hinit z.2 hz.le
      have e : r z.1 = turnTuple (turnTo (z.1 (Fin.last k)))⁻¹
          ((Real.sqrt (z.1 (Fin.last k) ⬝ᵥ z.1 (Fin.last k)))⁻¹ • Fin.init z.1) :=
        funext fun i => by simp only [r, turnTuple, Pi.smul_apply, Matrix.mulVec_smul]
      have hn : 1 ≤ ‖r z.1‖ := by
        have h1 := squareLength_le (r z.1)
        have h2 : squareLength (r z.1) = 2 * k + 1 := by
          rw [e]
          simp only [squareLength, turnTuple, dotProduct_turn, Pi.smul_apply, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
          rw [← mul_inv, Real.mul_self_sqrt (dotProduct_self_pos hw).le,
            show ∑ i, Fin.init z.1 i ⬝ᵥ Fin.init z.1 i = s z.1 from rfl, ← hz]
          rw [inv_mul_eq_div, div_eq_iff (dotProduct_self_pos hw).ne']
        by_contra hlt
        push Not at hlt
        have : ‖r z.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r z.1)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hF _ hn, e, hfg _ _ (smul_ne_zero (inv_ne_zero hq.ne') hz'), smul_smul, mul_inv_cancel,
        one_smul, hfs _ _ (inv_pos.2 hq) hz']
  · obtain ⟨hb, hs⟩ := hsq g z
    simp only [f', hb, hs]
    split_ifs with h
    · exact hfg g _ (hinit hz h)
    · have hw := hlast hz (not_le.1 h).le
      rw [smul_smul]
      refine congrArg₂ (· • ·) (turnTo_mulVec g hw) (congrArg F ?_)
      simp only [r, turnTuple, dotProduct_turn, turnTo_mulVec g hw]
      refine congrArg _ (funext fun i => ?_)
      change (g * turnTo (z (Fin.last k)))⁻¹.1.1 *ᵥ (g.1.1 *ᵥ Fin.init z i) =
        (turnTo (z (Fin.last k)))⁻¹.1.1 *ᵥ Fin.init z i
      rw [Matrix.mulVec_mulVec,
        show (g * turnTo (z (Fin.last k)))⁻¹.1.1 * g.1.1 =
          ((g * turnTo (z (Fin.last k)))⁻¹ * g).1.1 from rfl,
        _root_.mul_inv_rev, inv_mul_cancel_right]
  · have hb : b (c • z) = c * c * b z := by
      simp only [b, Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hs : s (c • z) = c * c * s z := by
      simp only [s, squareLength, Fin.init, Pi.smul_apply, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp only [f', hb, hs, mul_le_mul_iff_of_pos_left (mul_pos hc hc)]
    split_ifs with h
    · exact hfs c _ hc (hinit hz h)
    · have hw := hlast hz (not_le.1 h).le
      refine congrArg₂ (· • ·) (turnTo_smul hc hw) (congrArg F ?_)
      simp only [r, Pi.smul_apply, turnTo_smul hc hw, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]
      funext i
      simp only [turnTuple, Fin.init, Pi.smul_apply, Matrix.mulVec_smul, smul_smul]
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  · have h : b (Fin.snoc z 0) ≤ s (Fin.snoc z 0) := by
      simp only [b, s, Fin.snoc_last, Fin.init_snoc, zero_dotProduct, mul_zero, squareLength]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => mul_self_nonneg (z j l)
    simp only [f', if_pos h, Fin.init_snoc]

/-- **Compatible equivariant maps of non-zero tuples of plane vectors** into a space with
trivial homotopy groups and an action of the rotations. -/
theorem exists_equivariant_tupleMaps (hne : Nonempty Q)
    (hπ : ∀ (j : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi j Q q)) :
    ∃ f : ∀ k, (Fin k → Fin 2 → ℝ) → Q, (∀ k, IsTupleMap (f k)) ∧
      ∀ k z, z ≠ 0 → f (k + 1) (Fin.snoc z 0) = f k z := by
  obtain ⟨q₀⟩ := hne
  have h0 : IsTupleMap (fun _ : Fin 0 → Fin 2 → ℝ => q₀) :=
    ⟨continuousOn_const, fun _ z hz => absurd (Subsingleton.elim z 0) hz,
      fun _ z _ hz => absurd (Subsingleton.elim z 0) hz⟩
  choose next hnext hsnoc using fun k (f : {f : (Fin k → Fin 2 → ℝ) → Q // IsTupleMap f}) =>
    exists_isTupleMap_succ ⟨q₀⟩ hπ f.2
  let f : ∀ k, {f : (Fin k → Fin 2 → ℝ) → Q // IsTupleMap f} := fun k =>
    Nat.rec (motive := fun k => {f : (Fin k → Fin 2 → ℝ) → Q // IsTupleMap f}) ⟨_, h0⟩
      (fun k f => ⟨next k f, hnext k f⟩) k
  exact ⟨fun k => (f k).1, fun k => (f k).2, fun k z hz => hsnoc k (f k) z hz⟩

end FusionFieldTheory.Extension
