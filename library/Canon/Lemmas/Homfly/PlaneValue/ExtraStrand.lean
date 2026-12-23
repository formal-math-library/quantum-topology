/-
A straight strand beside a closed braid in the skein of the plane.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ShiftedStrand
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink

/-!
# A straight strand beside a closed braid

The closure of a braid with a straight strand after the last one is isotopic in the thickened
plane to the closure of the braid with a circle lifted above it, and a circle in a cube that the
rest of the link avoids is removed by the circle relation.

## Main results

* `Homfly.smul_proj_braidClass_inclSucc`: `z` times the closure with the straight strand is
  `v⁻¹ - v` times the closure of the braid.
-/

noncomputable section

namespace Homfly

open Set Function AnnulusLoop
open Braid (BraidGroup strandPerm strand IsConfLoop ConfHomotopic liftLetter shiftLetter)
open Braid.ClosedBraid (cyl strandPos pagePos isConfLoop_strandPos cycleMin)
open scoped ContDiff Manifold

variable {n : ℕ}

/-- A lifted word is the word moved by `0` places. -/
theorem map_liftLetter_eq_map_shiftLetter (w : List (Fin (n - 1) × Bool)) :
    w.map liftLetter = w.map (shiftLetter 0 (show 0 + n ≤ n + 1 by omega)) :=
  List.map_congr_left fun _ _ => Prod.ext (Fin.ext (Nat.zero_add _).symm) rfl

/-- The permutations of the strands of a lifted word, on the old slots and on the new one. -/
theorem strandPerm_map_liftLetter (w : List (Fin (n - 1) × Bool)) :
    (∀ j : Fin n, strandPerm (w.map liftLetter) (Fin.castSucc j) =
        Fin.castSucc (strandPerm w j)) ∧
      strandPerm (w.map liftLetter) (Fin.last n) = Fin.last n := by
  rw [map_liftLetter_eq_map_shiftLetter]
  exact ⟨fun j => Fin.ext ((Braid.strandPerm_map_shiftLetter_val 0 _ w (a := Fin.castSucc j)
    (j := j) (Nat.zero_add _).symm).trans (Nat.zero_add _)),
    Braid.strandPerm_map_shiftLetter_of_notMem 0 _ w (Or.inr (by simp))⟩

/-- The strands of the closed braid of a lifted word: those of the word one step away from the
axis, and the new one at the distance `1`. -/
theorem strandPos_map_liftLetter (w : List (Fin (n - 1) × Bool)) (θ : ℝ) :
    (∀ j : Fin n, strandPos (w.map liftLetter) (Fin.castSucc j) θ =
        ((strandPos w j θ).1 + 1, (strandPos w j θ).2)) ∧
      strandPos (w.map liftLetter) (Fin.last n) θ = (1, 0) := by
  obtain ⟨h1, h2⟩ := strandPerm_map_liftLetter w
  have hz : ∀ (k : ℤ) (j : Fin n), (strandPerm (w.map liftLetter) ^ k) (Fin.castSucc j) =
      Fin.castSucc ((strandPerm w ^ k) j) := fun k => by
    induction k using Int.induction_on with
    | zero => intro j; simp
    | succ i ih => intro j; simp only [zpow_add_one, Equiv.Perm.mul_apply, h1, ih]
    | pred i ih =>
      intro j
      have e : (strandPerm (w.map liftLetter))⁻¹ (Fin.castSucc j) =
          Fin.castSucc ((strandPerm w)⁻¹ j) := by
        rw [Equiv.Perm.inv_eq_iff_eq, h1]
        simp
      simp only [zpow_sub_one, Equiv.Perm.mul_apply, e, ih]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [strandPos, List.length_map, hz]
    rw [map_liftLetter_eq_map_shiftLetter w,
      Braid.strand_map_shiftLetter 0 _ w
        (a := Fin.castSucc ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) j))
        (j := (strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) j) (Nat.zero_add _).symm]
    simp only [pagePos, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
    exact Prod.ext (by ring) rfl
  · simp only [strandPos, List.length_map, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h2]
    rw [map_liftLetter_eq_map_shiftLetter w,
      Braid.strand_map_shiftLetter_of_notMem 0 _ w (Or.inr (by simp))]
    simp [pagePos]

/-- The strands of a closed braid keep the height within `1 / 2`. -/
theorem abs_strandPos_snd_le (w : List (Fin (n - 1) × Bool)) (j : Fin n) (θ : ℝ) :
    |(strandPos w j θ).2| ≤ 1 / 2 := by
  simp only [strandPos, pagePos, abs_neg]
  exact Braid.strand_abs_im_le _ _ _

/-- The radii of the strands with the new strand at distance `1`. -/
def liftedR (w : List (Fin (n - 1) × Bool)) (a : Fin (n + 1)) (θ : ℝ) : ℝ :=
  Fin.lastCases 1 (fun j => (strandPos w j θ).1) a

/-- The heights of the strands with the new strand at the height `10`. -/
def liftedZ (w : List (Fin (n - 1) × Bool)) (a : Fin (n + 1)) (θ : ℝ) : ℝ :=
  Fin.lastCases 10 (fun j => (strandPos w j θ).2) a

/-- The closed braid of a lifted word is homotopic to the loop with the new strand lifted. -/
theorem confHomotopic_lifted (w : List (Fin (n - 1) × Bool)) :
    ConfHomotopic (strandPerm (w.map liftLetter))
      (fun a θ => (strandPos (w.map liftLetter) a θ).1)
      (fun a θ => (strandPos (w.map liftLetter) a θ).2) (liftedR w) (liftedZ w) := by
  have hW := isConfLoop_strandPos (w.map liftLetter)
  have hw := isConfLoop_strandPos w
  obtain ⟨h1, h2⟩ := strandPerm_map_liftLetter w
  have hp := fun θ => strandPos_map_liftLetter w θ
  have hr : ∀ a, ContDiff ℝ ∞ (liftedR w a) := fun a => by
    induction a using Fin.lastCases with
    | last => unfold liftedR; simpa using contDiff_const
    | cast j => unfold liftedR; simpa using hw.contDiff_r j
  have hz : ∀ a, ContDiff ℝ ∞ (liftedZ w a) := fun a => by
    induction a using Fin.lastCases with
    | last => unfold liftedZ; simpa using contDiff_const
    | cast j => unfold liftedZ; simpa using hw.contDiff_z j
  have hsz : ∀ a θ, liftedZ w a (θ + 2 * Real.pi) =
      liftedZ w (strandPerm (w.map liftLetter) a) θ := fun a θ => by
    induction a using Fin.lastCases with
    | last => simp [liftedZ, h2]
    | cast j => simp [liftedZ, h1, hw.shift_z]
  have hge : ∀ j θ, 1 ≤ (strandPos w j θ).1 := Braid.ClosedBraid.one_le_strandPos_fst w
  have hsmall : ∀ j θ, (strandPos w j θ).2 < 10 := fun j θ => by
    linarith [(abs_le.1 (abs_strandPos_snd_le w j θ)).2]
  have hpair : ∀ θ j j', j ≠ j' →
      0 < ((strandPos w j θ).1 - (strandPos w j' θ).1) *
          ((strandPos w j θ).1 - (strandPos w j' θ).1) ∨
        0 < ((strandPos w j θ).2 - (strandPos w j' θ).2) *
          ((strandPos w j θ).2 - (strandPos w j' θ).2) := fun θ j j' hne =>
    (hw.ne_or_ne θ hne).imp (fun h => mul_self_pos.2 (sub_ne_zero.2 h))
      fun h => mul_self_pos.2 (sub_ne_zero.2 h)
  have H1 : ConfHomotopic (strandPerm (w.map liftLetter))
      (fun a θ => (strandPos (w.map liftLetter) a θ).1)
      (fun a θ => (strandPos (w.map liftLetter) a θ).2)
      (fun a θ => (strandPos (w.map liftLetter) a θ).1) (liftedZ w) := by
    refine ConfHomotopic.of_pattern hW hW.contDiff_r hz hW.pos hW.shift_r hsz fun θ a b hab => ?_
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact absurd rfl hab
      | cast j =>
        refine Or.inl (mul_self_pos.2 ?_)
        simp only [(hp θ).1, (hp θ).2]
        linarith [hge j θ]
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        refine Or.inl (mul_self_pos.2 ?_)
        simp only [(hp θ).1, (hp θ).2]
        linarith [hge i θ]
      | cast j =>
        simp only [(hp θ).1, liftedZ, Fin.lastCases_castSucc, add_sub_add_right_eq_sub]
        exact hpair θ i j fun e => hab (by rw [e])
  refine H1.trans (ConfHomotopic.of_pattern H1.isConfLoop_right hr hz (fun a θ => ?_)
    (fun a θ => ?_) hsz fun θ a b hab => ?_)
  · induction a using Fin.lastCases with
    | last => simp [liftedR]
    | cast j => simpa [liftedR] using hw.pos j θ
  · induction a using Fin.lastCases with
    | last => simp [liftedR, h2]
    | cast j => simp [liftedR, h1, hw.shift_r]
  · induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact absurd rfl hab
      | cast j =>
        refine Or.inr (mul_self_pos.2 ?_)
        simp only [liftedZ, Fin.lastCases_castSucc, Fin.lastCases_last]
        linarith [hsmall j θ]
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        refine Or.inr (mul_self_pos.2 ?_)
        simp only [liftedZ, Fin.lastCases_castSucc, Fin.lastCases_last]
        linarith [hsmall i θ]
      | cast j =>
        simp only [(hp θ).1, liftedR, liftedZ, Fin.lastCases_castSucc, add_sub_add_right_eq_sub]
        exact hpair θ i j fun e => hab (by rw [e])

/-- The map that carries the standard cube to the cube of half-width `9 / 2` about the point
`(0, 0, 10)`. -/
def highChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 10] + (3 / 2 : ℝ) • p

/-- Its differential is the scaling. -/
theorem fderiv_highChart (p q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ highChart p q = (3 / 2 : ℝ) • q := by
  have h : HasFDerivAt highChart
      ((3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
    ((hasFDerivAt_id p).const_smul (3 / 2 : ℝ)).const_add _
  rw [h.fderiv]
  rfl

/-- It is a coordinate cube of space. -/
theorem isChartIn_highChart : IsChartIn (thickening (univ : Set ℂ)) highChart := by
  refine ⟨⟨(contDiff_const.add (contDiff_id.const_smul _)).contMDiff,
    fun p => preservesAt_euclidean_of_det_pos ?_, fun p _ q _ h => ?_⟩,
    fun p _ => by simp [thickening]⟩
  · have e : fderiv ℝ highChart p =
        (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ContinuousLinearMap.ext fun q => by rw [fderiv_highChart]; rfl
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp
  · exact (smul_right_inj (show (3 / 2 : ℝ) ≠ 0 by norm_num)).1 (add_left_cancel h)

/-- The framed points of the circle of radius `3 / 2` at the height `10`. -/
def highCircle :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  framedPointsOn (fun θ => cyl ((3 / 2, 10) : ℝ × ℝ) θ) (fun _ => vertical) univ

/-- The chart shows the trivial circle as this circle. -/
theorem pushPoints_highChart_trivialCircle :
    pushPoints highChart '' trivialCircle = highCircle := by
  have hg : (fun θ => cyl ((3 / 2, 10) : ℝ × ℝ) θ) = highChart ∘ (Knot.unknot 0) := by
    funext θ
    show cyl _ θ = highChart (Knot.unknotCurve θ)
    ext i
    fin_cases i <;> simp [cyl, highChart, Knot.unknotCurve]
  have hd : ∀ θ, deriv (highChart ∘ (Knot.unknot 0)) θ =
      (3 / 2 : ℝ) • deriv (Knot.unknot 0) θ := fun θ => by
    have h1 : DifferentiableAt ℝ (Knot.unknot 0) θ :=
      ((Knot.unknot.contDiff 0).differentiable (by simp)) θ
    show deriv (fun s => !₂[0, 0, 10] + (3 / 2 : ℝ) • (Knot.unknot 0) s) θ = _
    rw [deriv_const_add, deriv_fun_const_smul _ h1]
  rw [trivialCircle, highCircle, hg]
  ext q
  constructor
  · rintro ⟨_, ⟨θ, -, a, e, b, ha, he, rfl⟩, rfl⟩
    refine ⟨θ, mem_univ _, a, e * (3 / 2), b, ha, by positivity, ?_⟩
    simp [pushPoints, hd, fderiv_highChart, smul_smul, mul_comm]
  · rintro ⟨θ, -, a, e, b, ha, he, rfl⟩
    refine ⟨_, ⟨θ, mem_univ _, a, e / (3 / 2), b, ha, by positivity, rfl⟩, ?_⟩
    simp [pushPoints, hd, fderiv_highChart, smul_smul, mul_comm]
    congr 1
    field_simp

/-- The framed points of the lifted loop: those of the old strands and the circle. -/
theorem loopPoints_lifted (w : List (Fin (n - 1) × Bool)) :
    loopPoints (liftedR w) (liftedZ w) =
      loopPoints (fun a θ => (strandPos w a θ).1) (fun a θ => (strandPos w a θ).2) ∪
        highCircle := by
  have hl : squashPos (liftedR w) (liftedZ w) (Fin.last n) = fun _ => ((3 / 2, 10) : ℝ × ℝ) := by
    funext θ
    simp [squashPos, squash, liftedR, liftedZ]
    norm_num
  have hc : ∀ j : Fin n, squashPos (liftedR w) (liftedZ w) (Fin.castSucc j) =
      squashPos (fun a θ => (strandPos w a θ).1) (fun a θ => (strandPos w a θ).2) j := fun j => by
    funext θ
    simp [squashPos, liftedR, liftedZ]
  ext q
  simp only [loopPoints, mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    induction a using Fin.lastCases with
    | last => exact Or.inr (by rw [hl] at ha; exact ha)
    | cast j => exact Or.inl ⟨j, by rw [hc] at ha; exact ha⟩
  · rintro (⟨j, hj⟩ | h)
    · exact ⟨Fin.castSucc j, by rw [hc]; exact hj⟩
    · exact ⟨Fin.last n, by rw [hl]; exact h⟩

/-- **A straight strand beside a closed braid** is the trivial circle beside it. -/
theorem smul_proj_braidClass_inclSucc {R : Type*} [CommRing R] (x v : Rˣ) (z : R)
    (β : BraidGroup n) :
    z • ClosedSkein.proj univ x v z
        (Finsupp.single (braidClass mem_interior_univ (BraidGroup.inclSucc n β)) 1) =
      ((↑v⁻¹ : R) - v) • ClosedSkein.proj univ x v z
        (Finsupp.single (braidClass mem_interior_univ β) 1) := by
  obtain ⟨w, rfl⟩ := exists_word β
  rw [← BraidGroup.mk_map_liftLetter, braidClass_mk, braidClass_mk]
  have hW := isConfLoop_strandPos (w.map liftLetter)
  have hw := isConfLoop_strandPos w
  have hh := confHomotopic_lifted w
  let T : ClosedLink univ := ⟨_, isSurfaceTangle_curves mem_interior_univ hw
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)⟩
  let T' : ClosedLink univ := ⟨_, isSurfaceTangle_curves mem_interior_univ hh.isConfLoop_right
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)⟩
  have hT : T.1.points =
      loopPoints (fun a θ => (strandPos w a θ).1) (fun a θ => (strandPos w a θ).2) :=
    points_curves hw (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)
  have hT' : T'.1.points = loopPoints (fun a θ => (strandPos w a θ).1)
      (fun a θ => (strandPos w a θ).2) ∪ highCircle :=
    (points_curves hh.isConfLoop_right
      (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)).trans (loopPoints_lifted w)
  have hlow : ∀ q ∈ loopPoints (fun a θ => (strandPos w a θ).1) (fun a θ => (strandPos w a θ).2),
      q.1 ∉ highChart '' Skein.standardBall := fun q hq => by
    obtain ⟨a, θ, -, c, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    rintro ⟨p, hp, hpe⟩
    have e2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hpe
    simp [highChart, squashPos, Braid.ClosedBraid.cyl] at e2
    linarith [(abs_le.1 (abs_strandPos_snd_le w a θ)).2, (abs_le.1 (hp 2)).1]
  have hball : ∀ q ∈ trivialCircle, q.1 ∈ Skein.standardBall := fun q hq => by
    obtain ⟨t, -, a, e, b, -, -, rfl⟩ := hq
    intro k
    show |Knot.unknotCurve t k| ≤ 3
    fin_cases k <;> simp [Knot.unknotCurve] <;>
      linarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t]
  have hin : ∀ q ∈ highCircle, q.1 ∈ highChart '' Skein.standardBall := fun q hq => by
    rw [← pushPoints_highChart_trivialCircle] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p.1, hball p hp, rfl⟩
  have hmem : Finsupp.single (Quot.mk _ T) ((↑v⁻¹ : R) - v) - Finsupp.single (Quot.mk _ T') z ∈
      circleRelators (univ : Set ℂ) v z := by
    refine ⟨highChart, T, T', isChartIn_highChart, ?_, ?_, ?_, rfl⟩
    · show _ ∩ _ = _
      rw [hT, empty_inter, image_empty]
      exact eq_empty_of_forall_notMem fun q hq => hlow q hq.1 hq.2
    · show _ ∩ _ = pushPoints highChart '' _
      rw [hT', inter_eq_left.2 (show trivialCircle ⊆ Prod.fst ⁻¹' Skein.standardBall from hball),
        pushPoints_highChart_trivialCircle, union_inter_distrib_right,
        inter_eq_left.2 (show highCircle ⊆ Prod.fst ⁻¹' (highChart '' Skein.standardBall) from hin)]
      refine union_eq_right.2 ?_
      rintro q ⟨hq, hq'⟩
      exact absurd hq' (hlow q hq)
    · show _ \ _ = _ \ _
      rw [hT, hT', union_sdiff_distrib,
        sdiff_eq_empty.2 (show highCircle ⊆ Prod.fst ⁻¹' (highChart '' Skein.standardBall) from hin),
        union_empty]
  have e : wordClass mem_interior_univ (w.map liftLetter) = Quot.mk _ T' :=
    loopClass_eq_of_confHomotopic hh hW hh.isConfLoop_right
  rw [e]
  refine (Eq.trans ?_ (ClosedSkein.proj_eq_proj_iff.2 (Submodule.subset_span (Or.inr hmem))).symm).trans
    ?_
  · rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

end Homfly
