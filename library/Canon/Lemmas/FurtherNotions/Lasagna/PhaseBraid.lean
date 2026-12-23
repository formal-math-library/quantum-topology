/-
A pure braid that acts non-trivially in the lasagna algebra of phases.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringBraids
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDiagram
import Canon.Lemmas.FurtherNotions.Lasagna.PhaseTheory

/-!
# A braid action that does not factor through permutations

Take three parallels of the great circle in its untwisted tube and the phase that is `0` on the
first one and otherwise the direction from it: it is `1` on the two others.  The pure braid that
turns the second parallel once around the first one changes the winding of this phase along the
arcs from the second parallel to the third.  So it moves the class of the phase, and in the
lasagna algebra of phases the braid action does not factor through permutations.

## Main results

* `FurtherNotions.PhaseTheory.log_eq_of_homotopy`: logarithms along homotopic closed paths.
* `FurtherNotions.PhaseTheory.not_factorsThroughSymmetricGroups`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherNotions.PhaseTheory

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Set E4 := sphere 0 1

/-- **Winding is kept by homotopies**: in a family of paths without zeros from `1` to `1`, the
logarithms along two of the paths that start at `0` end at the same value. -/
theorem log_eq_of_homotopy {G : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hG : ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hne : ∀ r ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1, G r s ≠ 0) (h0 : ∀ r ∈ Icc a b, G r 0 = 1)
    (h1 : ∀ r ∈ Icc a b, G r 1 = 1) {l m : ℝ → ℂ} (hl : ContinuousOn l (Icc 0 1))
    (hm : ContinuousOn m (Icc 0 1)) (hl0 : l 0 = 0) (hm0 : m 0 = 0)
    (hlG : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (l s) = G a s)
    (hmG : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (m s) = G b s) : l 1 = m 1 := by
  let H : C(unitInterval × Icc a b, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨G q.2 q.1, hne _ q.2.2 _ q.1.2⟩, (hG.comp_continuous
      (f := fun q : unitInterval × Icc a b => ((q.2 : ℝ), (q.1 : ℝ)))
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)) fun q => ⟨q.2.2, q.1.2⟩).subtype_mk _⟩
  have H0 : ∀ r, H (0, r) = ⟨Complex.exp ((0 : C(Icc a b, ℂ)) r), Complex.exp_ne_zero _⟩ :=
    fun r => Subtype.ext (by simpa [H] using h0 r r.2)
  let M := Complex.isCoveringMap_exp.liftHomotopy H 0 H0
  have hM : ∀ q, Complex.exp (M q) = G q.2 q.1 := fun q =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H 0 H0) q)
  have hM0 : ∀ r, M (0, r) = 0 := Complex.isCoveringMap_exp.liftHomotopy_zero H 0 H0
  have key : ∀ (r : Icc a b) {l : ℝ → ℂ}, ContinuousOn l (Icc 0 1) → l 0 = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (l s) = G r s) → l 1 = M (1, r) := fun r l hl hl0 hlG =>
    congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s : unitInterval => l s)
      (g₂ := fun s => M (s, r)) (hl.comp_continuous continuous_subtype_val fun s => s.2)
      (M.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun s => Subtype.ext ((hlG s s.2).trans (hM (s, r)).symm)) 0
      (by simp [hl0, hM0])) 1
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  rw [key ⟨a, le_rfl, hab⟩ hl hl0 hlG, key ⟨b, hab, le_rfl⟩ hm hm0 hmG]
  refine Complex.isCoveringMap_exp.const_of_comp (g := fun r => M (1, r))
    (M.continuous.comp (continuous_const.prodMk continuous_id)) (fun r r' => Subtype.ext ?_) _ _
  show Complex.exp (M _) = Complex.exp (M _)
  rw [hM, hM]
  simp [h1 r r.2, h1 r' r'.2]

/-! ### The phase -/

/-- The point of the sphere at the angle `t` and the disc coordinate `w` of the untwisted tube. -/
abbrev tubePoint (t : ℝ) (w : ℂ) : S3 := Knot.SphereTube.tube 0 0 (t, w)

/-- The second complex coordinate less half the modulus of the first: zero on the first parallel
of the great circle alone. -/
def offset (p : E4) : ℂ := ⟨p 2 - √(p 0 ^ 2 + p 1 ^ 2) / 2, p 3⟩

/-- The offset is continuous. -/
theorem continuous_offset : Continuous offset := by
  refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : E4 =>
    (p 2 - √(p 0 ^ 2 + p 1 ^ 2) / 2, p 3)) (by fun_prop)

/-- The coordinates of a point of the tube in `ℝ⁴`. -/
theorem coe_tubePoint (t : ℝ) (w : ℂ) : (tubePoint t w : E4) =
    (√(1 + ‖w‖ ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t, w.re, w.im] := by
  show Knot.SphereTube.tubeFun 0 (t, w) = _
  simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist, Knot.SphereTube.rho]

/-- In the tube the offset is a positive multiple of the offset of the disc coordinate. -/
theorem offset_tubePoint (t : ℝ) (w : ℂ) :
    offset (tubePoint t w) = ((√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) * (w - 1 / 2) := by
  have hr : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hp := coe_tubePoint t w
  set r := (√(1 + ‖w‖ ^ 2))⁻¹
  have hsq : √((r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2) = r := by
    rw [show (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t, Real.sqrt_sq hr.le]
  rw [offset, hp]
  apply Complex.ext
  · simp [hsq]
    ring
  · simp

/-- The offset has no other zeros on the sphere. -/
theorem exists_tubePoint_eq {p : S3} (h : offset p = 0) : ∃ t, tubePoint t (1 / 2) = p := by
  obtain ⟨p, hp⟩ := p
  have h3 : p 3 = 0 := congrArg Complex.im h
  have h2 : p 2 = √(p 0 ^ 2 + p 1 ^ 2) / 2 := sub_eq_zero.1 (congrArg Complex.re h)
  have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq p
    rw [mem_sphere_zero_iff_norm.1 hp] at this
    simpa [Fin.sum_univ_four] using this.symm
  set a := √(p 0 ^ 2 + p 1 ^ 2) with ha
  have ha2 : a ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = a := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hr : (√(1 + ‖(1 / 2 : ℂ)‖ ^ 2))⁻¹ = a := by
    have : a ^ 2 = 4 / 5 := by
      rw [h3, h2] at h1
      nlinarith
    rw [inv_eq_iff_eq_inv, Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (inv_nonneg.2 (Real.sqrt_nonneg _)), ← mul_inv, ← pow_two, this]
    norm_num
  refine ⟨(⟨p 0, p 1⟩ : ℂ).arg, Subtype.ext ((coe_tubePoint _ _).trans ?_)⟩
  rw [hr]
  have hc := Complex.norm_mul_cos_arg ⟨p 0, p 1⟩
  have hs := Complex.norm_mul_sin_arg ⟨p 0, p 1⟩
  rw [hn] at hc hs
  ext i
  fin_cases i
  · simpa using hc
  · simpa using hs
  · simp [h2, div_eq_mul_inv]
  · simp [h3]

/-- The direction of the offset, `0` on the first parallel. -/
def turn (p : S3) : ℂ := offset p / ‖offset p‖

/-- In the tube the phase is the direction of `w - 1/2`, where `w` is the disc coordinate. -/
theorem turn_tubePoint (t : ℝ) (w : ℂ) :
    turn (tubePoint t w) = (w - 1 / 2) / ‖w - 1 / 2‖ := by
  have hr : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  rw [turn, offset_tubePoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- The phase and the offset have the same zeros. -/
theorem turn_eq_zero_iff (p : S3) : turn p = 0 ↔ offset p = 0 := by
  simp [turn]

/-- The phase is continuous off its zeros. -/
theorem continuousOn_turn : ContinuousOn turn {p | offset p ≠ 0} :=
  (continuous_offset.comp continuous_subtype_val).continuousOn.div
    (Complex.continuous_ofReal.comp
      (continuous_offset.comp continuous_subtype_val).norm).continuousOn
    fun _ hp => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)

/-- Three parallels of the great circle, all directed like it. -/
abbrev three : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 3, fun _ => 0)

/-- The cable of three parallels in the untwisted tube. -/
abbrev threeCable : SphereLink := cable (Knot.SphereTube.tube 0) three

/-- The disc coordinate of each parallel is one of the first three radii of a cable. -/
theorem exists_point_eq (a : Strand three) : ∃ j : ℕ, j < 3 ∧ a.point = copyRadius j := by
  obtain ⟨i, j | j⟩ := a
  · exact ⟨j, j.2, rfl⟩
  · exact j.elim0

/-- The coordinates are `1/2`, `2/3` and `3/4`. -/
theorem point_cases (a : Strand three) : a.point = 1 / 2 ∨ a.point = 2 / 3 ∨ a.point = 3 / 4 := by
  obtain ⟨j, hj, e⟩ := exists_point_eq a
  rw [e]
  interval_cases j <;> norm_num [copyRadius]

/-- The points of the cable. -/
theorem mem_threeCable_iff (p : S3) :
    p ∈ threeCable.carrier ↔ ∃ (a : Strand three) (t : ℝ), tubePoint t a.point = p := by
  constructor
  · intro hp
    obtain ⟨a, t, e⟩ := FloerLinks.ColouringTheory.exists_strandCurve_eq _ ⟨p, hp⟩
    exact ⟨a, _, (congrArg Subtype.val e).symm⟩
  · rintro ⟨a, t, rfl⟩
    have h := FloerLinks.ColouringTheory.strandCurve_mem (Knot.SphereTube.tube 0) a
      (a.direction * t)
    have hd : a.direction * (a.direction * t) = t := by
      rcases a.direction_eq with e | e <;> simp [e]
    rwa [strandCurve, hd] at h

/-- **The direction from the first parallel is a phase along the cable.** -/
theorem isPhase_turn : IsPhase univ threeCable.carrier turn where
  mem_of_eq_zero p _ h := by
    obtain ⟨t, rfl⟩ := exists_tubePoint_eq ((turn_eq_zero_iff p).1 h)
    exact (mem_threeCable_iff _).2 ⟨⟨0, .inl 0⟩, t, by norm_num [Strand.point, copyRadius]⟩
  eq_zero_or_eq_one p hp := by
    obtain ⟨a, t, rfl⟩ := (mem_threeCable_iff p).1 hp
    rw [turn_tubePoint]
    rcases point_cases a with h | h | h <;> rw [h] <;> norm_num
  continuousOn := by
    have hc : Continuous fun p : S3 => offset p := continuous_offset.comp continuous_subtype_val
    refine continuousOn_of_cover (A := {p : S3 | offset p = 0}) (B := {p | 1 / 12 ≤ (offset p).re})
      (isClosed_eq hc continuous_const) (isClosed_le continuous_const
        (Complex.continuous_re.comp hc)) (fun p hp => ?_)
      (continuousOn_const.congr fun p hp => (turn_eq_zero_iff p).2 hp.2)
      (continuousOn_turn.mono fun p hp h0 => ?_)
    · obtain ⟨a, t, rfl⟩ := (mem_threeCable_iff p).1 hp
      have hn : ‖a.point‖ ≤ 1 := by
        rcases point_cases a with h | h | h <;> rw [h] <;> norm_num
      have hr : 2⁻¹ ≤ (√(1 + ‖a.point‖ ^ 2))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_iff.2 ⟨zero_le_two, by nlinarith [norm_nonneg a.point]⟩)
      rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, offset_tubePoint, Complex.re_ofReal_mul]
      rcases point_cases a with h | h | h
      · exact Or.inl (by simp [h])
      · refine Or.inr (le_trans ?_ (mul_le_mul_of_nonneg_right hr ?_)) <;> norm_num [h]
      · refine Or.inr (le_trans ?_ (mul_le_mul_of_nonneg_right hr ?_)) <;> norm_num [h]
    · have := hp.2
      rw [mem_ofPred_eq, h0] at this
      norm_num at this
  continuousOn_ne := continuousOn_turn.mono fun p hp => fun h => hp.2 ((turn_eq_zero_iff p).2 h)

/-! ### The braid -/

open scoped Classical in
/-- The second parallel turns once, the others rest. -/
def turns (a : Strand three) : ℤ := if a.point = 2 / 3 then 1 else 0

/-- The paths of the parallels: the second one turns once around the first one. -/
def braidPath (a : Strand three) (r : ℝ) : ℂ :=
  1 / 2 + (a.point - 1 / 2) * Complex.exp ((2 * Real.pi * turns a * (2 * r - 1) : ℝ) * Complex.I)

/-- Each parallel keeps its distance from the first one during the braid. -/
theorem norm_braidPath_sub (a : Strand three) (r : ℝ) :
    ‖braidPath a r - 1 / 2‖ = ‖a.point - 1 / 2‖ := by
  rw [braidPath, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The braid starts at the parallels. -/
theorem braidPath_half (a : Strand three) : braidPath a (1 / 2) = a.point := by
  norm_num [braidPath]

/-- The braid ends at the parallels, each at its own place. -/
theorem braidPath_one (a : Strand three) : braidPath a 1 = a.point := by
  rw [braidPath, show ((2 * Real.pi * turns a * (2 * 1 - 1) : ℝ) : ℂ) * Complex.I =
    turns a * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  ring

/-- The paths of the parallels form a geometric braid with the trivial permutation. -/
theorem isBraidPath_braidPath : IsBraidPath (1 : CablePerm three) braidPath := by
  refine ⟨fun a => ?_, fun a => ⟨braidPath_half a, ?_⟩, fun a r _ => ?_, fun a b r _ hi e => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
      contDiff_const).cexp))
  · rw [braidPath_one]
    obtain ⟨i, j | j⟩ := a <;> rfl
  · refine (norm_le_norm_add_norm_sub' (braidPath a r) (1 / 2)).trans_lt ?_
    rw [norm_braidPath_sub]
    rcases point_cases a with h | h | h <;> rw [h] <;> norm_num
  · refine Strand.point_injective hi ?_
    have h := norm_braidPath_sub a r
    rw [e, norm_braidPath_sub b r] at h
    rcases point_cases a with ha | ha | ha <;> rcases point_cases b with hb | hb | hb <;>
      rw [ha, hb] at h ⊢ <;> norm_num at h

/-- The geometric braid, with the trivial permutation. -/
def braid : CableBraid three := ⟨1, braidPath, isBraidPath_braidPath⟩

/-! ### The class that it moves -/

/-- The arc in the disc from the second to the third parallel at a time of the braid. -/
def arc (r s : ℝ) : ℂ :=
  1 / 2 + (1 / 6 + s / 12 : ℝ) *
    Complex.exp ((2 * Real.pi * (2 * r - 1) * (1 - s) : ℝ) * Complex.I)

/-- The arcs depend continuously on the time of the braid and on the parameter. -/
theorem continuous_arc : Continuous fun q : ℝ × ℝ => arc q.1 q.2 := by
  unfold arc
  fun_prop

/-- The distance from the first parallel along the arcs grows from `1/6` to `1/4`. -/
theorem norm_arc_sub (r : ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖arc r s - 1 / 2‖ = 1 / 6 + s / 12 := by
  rw [arc, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The direction from the first parallel along the arcs. -/
theorem turn_arc (t r : ℝ) {s : ℝ} (hs : 0 ≤ s) : turn (tubePoint t (arc r s)) =
    Complex.exp ((2 * Real.pi * (2 * r - 1) * (1 - s) : ℝ) * Complex.I) := by
  have h : ((1 / 6 + s / 12 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [turn_tubePoint, norm_arc_sub r hs, arc, add_sub_cancel_left, mul_div_cancel_left₀ _ h]

/-- The second parallel. -/
def second : Strand three := ⟨0, .inl 1⟩

/-- The third parallel. -/
def third : Strand three := ⟨0, .inl 2⟩

/-- The disc coordinate of the second parallel is `2/3`. -/
theorem point_second : second.point = 2 / 3 := by
  show (copyRadius 1 : ℂ) = 2 / 3
  norm_num [copyRadius]

/-- The disc coordinate of the third parallel is `3/4`. -/
theorem point_third : third.point = 3 / 4 := by
  show (copyRadius 2 : ℂ) = 3 / 4
  norm_num [copyRadius]

/-- The arc starts at the second parallel. -/
theorem arc_zero (r : ℝ) : arc r 0 = braidPath second r := by
  rw [arc, braidPath, turns, if_pos point_second, point_second]
  norm_num

/-- The arc ends at the third parallel. -/
theorem arc_one (r : ℝ) : arc r 1 = braidPath third r := by
  rw [arc, braidPath, turns, if_neg (by rw [point_third]; norm_num), point_third]
  norm_num

/-- The class of the direction from the first parallel. -/
def turnState : State threeCable := ⟦⟨turn, isPhase_turn⟩⟧

/-- **The cobordism of the braid does not relate the class to itself.** -/
theorem not_fits_turnState {E : Lasagna.Diagram (fun _ : Unit => threeCable) threeCable}
    (hE : E.IsBraid (Knot.SphereTube.tube 0) braid) : ¬ Fits E (fun _ => turnState) turnState := by
  rintro ⟨Φ, hi, ho⟩
  obtain ⟨hb, hc, -⟩ := hE
  obtain ⟨h, hh, h0, he⟩ := Quotient.exact (hi ())
  obtain ⟨k, hk, k0, ke⟩ := Quotient.exact ho
  have hhalf : ∀ p, (inner () Φ).1 p = Φ.1 ((1 / 2 : ℝ) • (p : E4)) := fun p =>
    congrArg Φ.1 (hb _ (sphere_subset_closedBall p.2))
  replace he : ∀ p, turn p = Φ.1 ((1 / 2 : ℝ) • (p : E4)) * Complex.exp (h p) := fun p => by
    rw [← hhalf]
    exact he p
  replace ke : ∀ p, turn p = Φ.1 p * Complex.exp (k p) := ke
  have hR : ∀ (p : S3), ∀ r ∈ Icc (1 / 2 : ℝ) 1, r • (p : E4) ∈ diagramRegion E := fun p r hr =>
    (mem_region_iff one_half_pos hb _).2 (by rwa [norm_smul_sphere p (by linarith [hr.1])])
  have hmem : ∀ (a : Strand three) (t : ℝ), ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      r • (tubePoint t (braidPath a r) : E4) ∈ E.surface.carrier := fun a t r hr =>
    hc.symm.subset ⟨a, t, r, hr, rfl⟩
  have htube' : Continuous fun q : ℝ × ℂ => tubePoint q.1 q.2 :=
    ((Knot.SphereTube.tube 0).contMDiff 0).continuous
  have htube : Continuous fun q : ℝ × ℂ => (tubePoint q.1 q.2 : E4) :=
    continuous_subtype_val.comp htube'
  have hcable : ∀ a : Strand three, tubePoint 0 a.point ∈ threeCable.carrier := fun a =>
    (mem_threeCable_iff _).2 ⟨a, 0, rfl⟩
  -- The phase is `1` on the cylinders of the second and third parallel.
  have hone : ∀ (a : Strand three), a.point ≠ 1 / 2 → ∀ (t : ℝ), ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      Φ.1 (r • (tubePoint t (braidPath a r) : E4)) = 1 := fun a ha t r hr => by
    have hpath : Continuous (braidPath a) := (isBraidPath_braidPath.1 a).continuous
    have h1 : Φ.1 (r • (tubePoint t (braidPath a r) : E4)) =
        Φ.1 ((1 / 2 : ℝ) • (tubePoint t (braidPath a (1 / 2)) : E4)) :=
      isPreconnected_Icc.constant_of_mapsTo (T := {0, 1}) (Set.toFinite _).isDiscrete
        (f := fun r : ℝ => Φ.1 (r • (tubePoint t (braidPath a r) : E4)))
        (Φ.2.continuousOn.comp (continuous_id.smul (htube.comp
          (continuous_const.prodMk hpath))).continuousOn fun r hr => hmem a t r hr)
        (fun r hr => Φ.2.eq_zero_or_eq_one _ (hmem a t r hr)) hr ⟨le_rfl, by norm_num⟩
    rw [h1]
    refine (Φ.2.eq_zero_or_eq_one _ (hmem a t _ ⟨le_rfl, by norm_num⟩)).resolve_left fun h2 => ?_
    have h3 := he (tubePoint t (braidPath a (1 / 2)))
    rw [h2, zero_mul, turn_tubePoint, braidPath_half] at h3
    have h4 := sub_ne_zero.2 ha
    exact div_ne_zero h4 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h4)) h3
  -- Along the arcs it has no zeros.
  have hne : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Φ.1 (r • (tubePoint 0 (arc r s) : E4)) ≠ 0 := fun r hr s hs h2 => by
    obtain ⟨a, t, ρ, hρ, e⟩ := hc.subset (Φ.2.mem_of_eq_zero _ (hR _ r hr) h2)
    have hr0 : 0 < r := by linarith [hr.1]
    obtain rfl : r = ρ := by
      have := congrArg norm e
      rwa [norm_smul_sphere _ hr0, norm_smul_sphere _ (by linarith [hρ.1])] at this
    have hw : arc r s = braidPath a r := ((Knot.SphereTube.tube 0).injective
      (i := 0) (j := a.1) (Subtype.ext (smul_right_injective E4 hr0.ne' e))).2.1
    have hn := norm_arc_sub r hs.1
    rw [hw, norm_braidPath_sub] at hn
    rw [e] at h2
    exact zero_ne_one (h2.symm.trans (hone a (fun h => by
      rw [h, sub_self, norm_zero] at hn
      linarith [hs.1]) t r hr))
  have hlog := log_eq_of_homotopy (G := fun r s => Φ.1 (r • (tubePoint 0 (arc r s) : E4)))
    (a := 1 / 2) (b := 1) (by norm_num) (Φ.2.continuousOn_ne.comp (continuous_fst.smul
      (htube.comp (continuous_const.prodMk continuous_arc))).continuousOn
      fun q hq => ⟨hR _ _ hq.1, hne _ hq.1 _ hq.2⟩) hne
    (fun r hr => by
      rw [arc_zero]
      exact hone second (by rw [point_second]; norm_num) 0 r hr)
    (fun r hr => by
      rw [arc_one]
      exact hone third (by rw [point_third]; norm_num) 0 r hr)
    (l := fun s => -h (tubePoint 0 (arc (1 / 2) s)))
    (m := fun s => -(2 * Real.pi * s * Complex.I) - k (tubePoint 0 (arc 1 s)))
    (hh.comp (htube'.comp (continuous_const.prodMk
      (continuous_arc.comp (continuous_const.prodMk continuous_id)))).continuousOn fun s hs => by
        rw [mem_ofPred_eq, hhalf]
        exact hne _ ⟨le_rfl, by norm_num⟩ s hs).neg
    ((by fun_prop : Continuous fun s : ℝ => -(2 * Real.pi * s * Complex.I)).continuousOn.sub
      (hk.comp (htube'.comp (continuous_const.prodMk
        (continuous_arc.comp (continuous_const.prodMk continuous_id)))).continuousOn fun s hs => by
          have := hne 1 ⟨by norm_num, le_rfl⟩ s hs
          rwa [one_smul] at this))
    (by rw [arc_zero, braidPath_half, h0 _ (hcable second), neg_zero])
    (by rw [arc_zero, braidPath_one, k0 _ (hcable second)]; simp)
    (fun s hs => by
      have e := he (tubePoint 0 (arc (1 / 2) s))
      rw [turn_arc _ _ hs.1, show 2 * Real.pi * (2 * (1 / 2) - 1) * (1 - s) = 0 by ring,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero] at e
      rw [Complex.exp_neg, ← mul_one (Complex.exp _)⁻¹, e, mul_comm, mul_assoc,
        mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one])
    (fun s hs => by
      have e := ke (tubePoint 0 (arc 1 s))
      rw [turn_arc _ _ hs.1, show ((2 * Real.pi * (2 * 1 - 1) * (1 - s) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I + -(2 * Real.pi * s * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul] at e
      rw [Complex.exp_sub, e, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), one_smul])
  rw [arc_one, arc_one, braidPath_half, braidPath_one, h0 _ (hcable third), k0 _ (hcable third)]
    at hlog
  simp at hlog

/-- **In the lasagna algebra of phases the braid action does not factor through permutations.** -/
theorem not_factorsThroughSymmetricGroups (R : Type) [CommRing R] [Nontrivial R] :
    ¬ (phaseTheory R).FactorsThroughSymmetricGroups (Knot.SphereTube.tube 0) three := by
  rintro ⟨act, hact⟩
  obtain ⟨E, hE⟩ := braid.isBraidPath.exists_isBraidDiagram (Knot.SphereTube.tube 0)
  have ha : .single (toBoolRing {turnState}) 1 ∈ relations.part R threeCable 0 := by
    rw [StateRelations.part, if_pos rfl]
    exact Submodule.mem_top
  have h := hact braid E hE.isBraid 0 ⟨_, ha⟩
  rw [show braid.perm = 1 from rfl, map_one] at h
  exact not_fits_turnState hE.isBraid
    (StateRelations.fits_of_value_single (StateRelations.coe_eq_of_of_eq h))

end FurtherNotions.PhaseTheory

end
