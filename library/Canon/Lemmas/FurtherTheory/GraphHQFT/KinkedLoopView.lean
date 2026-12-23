/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkedLoop

/-!
# The loop with a kink over a loop in the target

The complement of the loop with a kink maps to a pointed space such that the meridian of the loop
goes to a given loop `p`.  We compute the degree of the arc of the graph, and the elements at the
two ends of the coupon.  The parallel copy of the loop winds around it, so one of them differs from
the neutral element.

## Main definitions

* `FurtherTheory.GraphHQFT.kinkedLoop.xGraph`: the graph with this map.
* `FurtherTheory.GraphHQFT.kinkedLoop.track`: the tracks of the arc and of the coupon.

## Main results

* `FurtherTheory.GraphHQFT.kinkedLoop.degree_track`: the degree of the arc.
* `FurtherTheory.GraphHQFT.kinkedLoop.elem_track_false`, `elem_track_true`: the elements at the ends
  of the coupon.
-/

open Set Braid DefectTQFT RibbonGraphB FieldTheoryResults.SurgeryHQFT FieldTheoryResults.SurgeryHQFT.Exact
open scoped Manifold ContDiff unitInterval Real

universe v' w'

noncomputable section

namespace FurtherTheory.GraphHQFT.kinkedLoop

variable (e : Bool)

/-! ### Angles beside the strands -/

theorem besideAngle_add_two_pi (θ ψ : ℝ) (κ : ℂ) :
    besideAngle e θ (ψ + 2 * π) κ = besideAngle e θ ψ κ + 2 * π := by
  have h₁ : beside e θ (ψ + 2 * π : ℝ) κ = beside e θ ψ κ := by
    have h : -(((ψ + 2 * π : ℝ) : ℂ) * Complex.I) = -(ψ * Complex.I) - 2 * π * Complex.I := by
      push_cast
      ring
    rw [beside, h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, beside]
  have h₂ : across e θ (ψ + 2 * π : ℝ) κ = across e θ ψ κ := by
    have h : (((ψ + 2 * π : ℝ) : ℂ) + turn e θ) * Complex.I =
        (ψ + turn e θ) * Complex.I + 2 * π * Complex.I := by
      push_cast
      ring
    rw [across, h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, across]
  rw [besideAngle, besideAngle, h₁, h₂]
  ring

theorem turn_two_pi : turn e (2 * π) = turnAngle e 1 := by
  have h : 2 * π / π = 2 := mul_div_cancel_right₀ _ Real.pi_ne_zero
  rw [turn, h, turnAngle_of_one_le e (by norm_num : (1 : ℝ) ≤ 2 - 1 / 2),
    turnAngle_of_one_le e (by norm_num : (1 : ℝ) ≤ 2 + 3 / 2), add_sub_cancel_right]

theorem turn_neg_two_pi : turn e (-(2 * π)) = -turnAngle e 1 := by
  have h : -(2 * π) / π = -2 := by
    rw [neg_div, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  rw [turn, h, turnAngle_of_nonpos e (by norm_num : (-2 - 1 / 2 : ℝ) ≤ 0),
    turnAngle_of_nonpos e (by norm_num : (-2 + 3 / 2 : ℝ) ≤ 0), add_zero, zero_sub]

theorem exp_neg_turnAngle_one : Complex.exp (-(turnAngle e 1 * Complex.I)) = -1 := by
  rw [Complex.exp_neg, exp_turnAngle_of_one_le e le_rfl, inv_neg, inv_one]

/-- After two turns along the strand, the angle has changed by a full turn, against the crossing. -/
theorem besideAngle_two_pi (ψ : ℝ) (κ : ℂ) :
    besideAngle e (2 * π) ψ κ = besideAngle e (-(2 * π)) ψ κ - 2 * turnAngle e 1 := by
  have hpi := Real.pi_pos
  have h := exp_turnAngle_of_one_le e le_rfl
  have h' := exp_neg_turnAngle_one e
  have h₁ : drawnPoint (word e) 0 (2 * π) = drawnPoint (word e) 0 (-(2 * π)) := by
    rw [drawnPoint_eq e ⟨by linarith, le_rfl⟩, drawnPoint_eq e ⟨le_rfl, by linarith⟩, turn_two_pi,
      turn_neg_two_pi, h, Complex.ofReal_neg, neg_mul, h']
  have h₂ : across e (2 * π) ψ κ = across e (-(2 * π)) ψ κ := by
    rw [across, across, turn_two_pi, turn_neg_two_pi, add_mul, add_mul, Complex.exp_add,
      Complex.exp_add, h, Complex.ofReal_neg, neg_mul, h']
  rw [besideAngle, besideAngle, h₂, beside, beside, h₁, turn_two_pi, turn_neg_two_pi]
  ring

/-- The points beside a strand at a small distance satisfy the conditions. -/
theorem conditions_of_le {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ ≤ 1 / 4) (θ ψ : ℝ) :
    (ρ : ℂ) ∈ Complex.slitPlane ∧ across e θ ψ ρ ∈ Complex.slitPlane ∧
      ‖beside e θ ψ ρ - 1 / 2‖ ^ 2 ≤ 5 / 4 := by
  refine ⟨.inl (by simpa using h₀), .inl ?_, ?_⟩
  · have h : ‖Complex.I * ρ * Complex.exp ((ψ + turn e θ) * Complex.I)‖ = ρ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h₀.le,
        ← Complex.ofReal_add, Complex.norm_exp_ofReal_mul_I, mul_one]
    have := (abs_le.1 (h ▸ Complex.abs_re_le_norm _)).2
    rw [across, Complex.sub_re, Complex.one_re]
    linarith
  · have h : beside e θ ψ ρ - 1 / 2 =
        chord e θ / 2 - Complex.I * ρ * Complex.exp ((-ψ : ℝ) * Complex.I) := by
      rw [beside, chord, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul]
      ring
    have h' : ‖beside e θ ψ ρ - 1 / 2‖ ≤ 1 / 2 + ρ := by
      rw [h]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_div, norm_chord, norm_mul, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_of_nonneg h₀.le]
      norm_num
    nlinarith [norm_nonneg (beside e θ ψ ρ - 1 / 2)]

/-! ### The complement -/

/-- Near the page of the coupon, the graph consists of the two strands and the coupon. -/
theorem notMem_support {z : ℂ} {θ : ℝ} (hz : z.re < 2) (hθ : |θ| ≤ π / 2) (h₀ : z ≠ 0) (h₁ : z ≠ 1)
    (h : z.im ≠ 0 ∨ π / 4 < |θ|) : spaceSphere (spacePoint 2 z θ) ∉ (graph e).support := by
  have hpi := Real.pi_pos
  rintro (hm | hm)
  · obtain ⟨c, ⟨a, t, b⟩, ⟨ha, ht, hb⟩, he⟩ := mem_iUnion.1 hm
    obtain rfl : b = 0 := hb
    have he : spacePoint 2 _ (π / 4 * (1 - 2 * t)) = spacePoint 2 z θ := spaceSphere_injective he
    obtain ⟨rfl, j, hj⟩ := eq_of_spacePoint_eq (by
      simp
      linarith [ha.2]) hz he
    have hθ' := abs_le.1 hθ
    have ht₀ : 0 ≤ π * t := mul_nonneg hpi.le ht.1
    have ht₁ : π * t ≤ π := mul_le_of_le_one_right hpi.le ht.2
    obtain rfl : j = 0 := by
      have h₁ : (-1 : ℝ) < j := by nlinarith
      have h₂ : (j : ℝ) < 1 := by nlinarith
      have h₁ : -1 < j := by exact_mod_cast h₁
      have h₂ : j < 1 := by exact_mod_cast h₂
      omega
    rcases h with h | h
    · simp at h
    · refine h.not_ge (abs_le.2 ?_)
      rw [Int.cast_zero, zero_mul, add_zero] at hj
      constructor <;> linarith
  · obtain ⟨r, ⟨a, t, b⟩, ⟨ha, ht, hb⟩, he⟩ := mem_iUnion.1 hm
    obtain rfl : b = 0 := hb
    obtain rfl : a = 1 / 2 := ha
    have he : drawnArc (word e) 0 2 (1 / 2, t, 0) = spacePoint 2 z θ := spaceSphere_injective he
    rw [drawnArc_middle] at he
    obtain ⟨rfl, j, hj⟩ := eq_of_spacePoint_eq (by
      have := (drawnPoint_re_mem (word e) 0 (drawnAngle 2 (1 - t))).2
      norm_num at this ⊢
      linarith) hz he
    rw [hj, drawnPoint_add_int_mul, drawnPoint_of_abs_le _ _ hθ] at h₀ h₁
    generalize ((strandPerm (word e) ^ j) 0 : Fin 2) = k at h₀ h₁
    fin_cases k
    · exact h₀ (by simp)
    · exact h₁ (by simp)

/-- The point at the fraction `s` of the straight way from the viewer down to the coupon. -/
def dropPoint (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  drawnCoupon 2 0 1 (1 / 2, 1 / 2, 8 - 7 * s)

theorem dropPoint_eq (s : ℝ) :
    dropPoint s = spacePoint 2 (-((1 - 7 / 8 * s : ℝ) * Complex.I)) 0 := by
  simp only [dropPoint, drawnCoupon]
  congr 1
  · norm_num
    ring
  · ring

theorem dropPoint_notMem (s : I) : spaceSphere (dropPoint s) ∉ (graph e).support := by
  have hs := s.2.2
  have h : (-((1 - 7 / 8 * s : ℝ) * Complex.I)).im ≠ 0 := by
    simp [-Complex.ofReal_sub]
    linarith
  rw [dropPoint_eq]
  refine notMem_support e (by simp) (by simp; positivity) ?_ ?_ (.inl h)
  · exact fun h' => h (by rw [h', Complex.zero_im])
  · exact fun h' => h (by rw [h', Complex.one_im])

/-- The base point, high above the page. -/
def base : sphereBare.W :=
  spaceSphere (dropPoint 0)

theorem base_notMem : base ∉ (graph e).support :=
  dropPoint_notMem e 0

/-- The straight path from the viewer down to the coupon. -/
def drop (c : Fin (graph e).coupons) :
    Path (⟨base, base_notMem e⟩ : ↥(graph e).supportᶜ) ((graph e).copy (.inr c)) where
  toFun s := ⟨spaceSphere (dropPoint s), dropPoint_notMem e s⟩
  continuous_toFun := by
    refine .subtype_mk (contMDiff_spaceSphere.continuous.comp ?_) _
    simp only [dropPoint_eq, spacePoint, ClosedBraid.cyl, ClosedBraid.pagePos]
    fun_prop
  source' := by simp [base]
  target' := by
    refine Subtype.ext (congrArg spaceSphere ?_)
    change drawnCoupon 2 0 1 _ = drawnCoupon 2 0 1 _
    norm_num [RibbonGraph.centre]

/-! ### The map to the target -/

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)

/-- The map of the complement that carries the meridians of the strands to the loop `p` and rests
high above the page. -/
def view : C(↥(graph e).supportᶜ, X) :=
  (angleLoop p).comp (angle e)

theorem angle_of_high {q : EuclideanSpace ℝ (Fin 3)} (hq : 1 ≤ q 2)
    (h : spaceSphere q ∉ (graph e).support) : angle e ⟨spaceSphere q, h⟩ ∈ restAngles :=
  arg_mem_restAngles (field_of_high e hq)

theorem view_of_high {q : EuclideanSpace ℝ (Fin 3)} (hq : 1 ≤ q 2)
    (h : spaceSphere q ∉ (graph e).support) : view e p ⟨spaceSphere q, h⟩ = x :=
  angleLoop_of_mem p (angle_of_high e hq h)

theorem dropPoint_zero : 1 ≤ dropPoint 0 2 := by
  simp [dropPoint_eq, spacePoint_apply_two]

/-- The loop with a kink, with this map. -/
def xGraph : MappedGraph X x where
  space := sphereBare.toCobordism
  graph := graph e
  points := {base}
  point_mem := by
    rintro _ rfl
    exact roundLoop.point_mem_of_mem (base_notMem e) (strand_mem_support e 0)
  existsUnique_point w _ _ := by
    rw [roundLoop.connectedComponent_eq_univ]
    exact ⟨_, ⟨rfl, mem_univ _⟩, fun _ h => h.1⟩
  map := view e p
  map_basepoint := by
    rintro ⟨w, hw'⟩ ((⟨m, -, -⟩ | ⟨m, -, -⟩) | hw)
    · exact m.elim
    · exact m.elim
    · obtain rfl : w = base := hw
      exact view_of_high e p dropPoint_zero _
  mapClass := _
  mk_map := rfl

/-- The base point. -/
def point : (xGraph e p).Point :=
  ⟨⟨base, base_notMem e⟩, .inr rfl⟩

/-! ### The parallel copy -/

theorem drawnAngle_half : drawnAngle 2 (1 / 2) = 2 * π := by
  have h := turnAngle_false_half
  rw [turnAngle, cond_false] at h
  rw [drawnAngle, show (3 * (1 / 2) - 1 : ℝ) = 1 / 2 by norm_num]
  push_cast
  linarith

/-- **The angle along the parallel copy** of the graph. -/
theorem rises_copy {θ : I → ℝ} (hθ : Continuous θ) (hθ' : ∀ s, θ s ∈ Icc (-(2 * π)) (2 * π))
    {v w : ↥(graph e).supportᶜ} {γ : Path v w} (hγ : ∀ s, (γ s).1 = spaceSphere
      (spacePoint 2 (drawnPoint (word e) 0 (θ s) - (1 / 8 : ℝ) * Complex.I) (θ s))) :
    Rises (angle e) γ (besideAngle e (θ 0) 0 (1 / 8 : ℝ)) (besideAngle e (θ 1) 0 (1 / 8 : ℝ)) := by
  have h := fun s => conditions_of_le e (ρ := 1 / 8) (by norm_num) (by norm_num) (θ s) 0
  refine rises_of_beside e hθ continuous_const continuous_const hθ' (fun s => (h s).1)
    (fun s => (h s).2.1) (fun s => (h s).2.2) fun s => ?_
  rw [hγ, beside, Complex.conj_ofReal, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one, mul_comm Complex.I]

/-- The path in the parallel copy of the coupon. -/
theorem copyPath_coupon (c : Fin (graph e).coupons) {n : ℕ} (hn : n = 1) (i : Fin n) (top : Bool)
    (s : I) : ((graph e).copyPath (.inr c) RibbonGraph.centre (RibbonGraph.legPlace i top) s).1 =
      spaceSphere (spacePoint 2
        (drawnPoint (word e) 0 (π / 4 * ((1 - 2 * level top) * s)) - (1 / 8 : ℝ) * Complex.I)
          (π / 4 * ((1 - 2 * level top) * s))) := by
  subst hn
  have h₀ : |π / 4 * ((1 - 2 * level top) * s)| ≤ π / 2 := by
    have hπ := Real.pi_pos
    have h₁ : |(1 - 2 * level top) * (s : ℝ)| ≤ 2 := by
      rw [abs_le]
      cases top <;> norm_num [level] <;> constructor <;> linarith [s.2.1, s.2.2]
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith
  rw [drawnPoint_of_abs_le _ _ h₀]
  change spaceSphere (drawnCoupon 2 0 1 (_, _, 1)) = _
  have h : (AffineMap.lineMap ((1 / 2, 1 / 2) : ℝ × ℝ) (portPlace 1 i (1 / 2), level top)
      (s : ℝ)) = (1 / 2, AffineMap.lineMap (1 / 2) (level top) (s : ℝ)) := by
    refine Prod.ext ?_ rfl
    norm_num [AffineMap.lineMap_apply, portPlace, Fin.val_eq_zero]
  rw [drawnCoupon]
  simp only [RibbonGraph.legPlace, RibbonGraph.centre, h]
  congr 2
  · norm_num
  · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring

/-- The path in the parallel copy of the arc. -/
theorem copyPath_arc (r : Fin (graph e).arcs) (b : Bool) (s : I) :
    ((graph e).copyPath (.inl r) (RibbonGraph.endPlace b) RibbonGraph.centre s).1 =
      spaceSphere (spacePoint 2 (drawnPoint (word e) 0 (drawnAngle 2
        (1 - AffineMap.lineMap (level b) (1 / 2) (s : ℝ))) - (1 / 8 : ℝ) * Complex.I)
          (drawnAngle 2 (1 - AffineMap.lineMap (level b) (1 / 2) (s : ℝ)))) := by
  change spaceSphere (drawnArc (word e) 0 2 (_, _, 1)) = _
  have h : (AffineMap.lineMap ((1 / 2, level b) : ℝ × ℝ) (1 / 2, 1 / 2) (s : ℝ)) =
      (1 / 2, AffineMap.lineMap (level b) (1 / 2) (s : ℝ)) := by
    refine Prod.ext ?_ rfl
    simp [AffineMap.lineMap_apply]
  rw [drawnArc]
  simp only [RibbonGraph.endPlace, RibbonGraph.centre, h]
  rw [sub_self, zero_div, Complex.ofReal_zero, add_zero]

/-- The strand closes after two turns. -/
theorem spacePoint_sub_four_pi (z : ℂ) (θ : ℝ) :
    spacePoint 2 (drawnPoint (word e) 0 (θ - 4 * π) - z) (θ - 4 * π) =
      spacePoint 2 (drawnPoint (word e) 0 θ - z) θ := by
  have h := drawnPoint_add_int_mul (word e) 0 θ (-2)
  have h' := spacePoint_add_int_mul (n := 2) (drawnPoint (word e) 0 θ - z) θ (-2)
  have hθ : θ + ((-2 : ℤ) : ℝ) * (2 * π) = θ - 4 * π := by
    push_cast
    ring
  rw [hθ, strandPerm_word, zpow_neg, zpow_two, Equiv.swap_mul_self, inv_one,
    Equiv.Perm.one_apply] at h
  rw [hθ] at h'
  rw [h, h']

theorem drawnAngle_zero : drawnAngle 2 0 = π / 4 := by
  simp [(drawnAngle_near_ends 2).1 0 (by norm_num)]

theorem drawnAngle_one : drawnAngle 2 1 = 4 * π - π / 4 := by
  rw [(drawnAngle_near_ends 2).2 1 (by norm_num)]
  push_cast
  ring

/-- The angle on the parallel copy over the strand at the angle `θ`. -/
abbrev copyAngle (θ : ℝ) : ℝ :=
  besideAngle e θ 0 (1 / 8 : ℝ)

theorem rises_coupon (c : Fin (graph e).coupons) {n : ℕ} (hn : n = 1) (i : Fin n) (top : Bool) :
    Rises (angle e) ((graph e).copyPath (.inr c) RibbonGraph.centre (RibbonGraph.legPlace i top))
      (copyAngle e 0) (copyAngle e (π / 4 * (1 - 2 * level top))) := by
  have hπ := Real.pi_pos
  have h := rises_copy e (by fun_prop) (fun s => by
    have h : |(1 - 2 * level top) * (s : ℝ)| ≤ 1 := by
      rw [abs_le]
      cases top <;> norm_num [level] <;> constructor <;> linarith [s.2.1, s.2.2]
    rw [abs_le] at h
    constructor <;> nlinarith [h.1, h.2]) (copyPath_coupon e c hn i top)
  simpa only [Icc.coe_zero, Icc.coe_one, mul_zero, mul_one] using h

theorem rises_arc (r : Fin (graph e).arcs) (b : Bool) :
    Rises (angle e) ((graph e).copyPath (.inl r) (RibbonGraph.endPlace b) RibbonGraph.centre)
      (copyAngle e (π / 4 * (2 * level b - 1))) (copyAngle e (2 * π * (2 * level b - 1))) := by
  have hπ := Real.pi_pos
  have hm := (strictMono_drawnAngle two_pos).monotone
  have hc := (contDiff_drawnAngle 2).continuous
  have h₀ : ∀ t : ℝ, 1 - AffineMap.lineMap (level false) (1 / 2) t = 1 - t / 2 := fun t => by
    simp [level, AffineMap.lineMap_apply]
    ring
  have h₁ : ∀ t : ℝ, 1 - AffineMap.lineMap (level true) (1 / 2) t = t / 2 := fun t => by
    simp [level, AffineMap.lineMap_apply]
    ring
  cases b
  · have h := rises_copy e (θ := fun s : I => drawnAngle 2 (1 - (s : ℝ) / 2) - 4 * π)
      (γ := (graph e).copyPath (.inl r) (RibbonGraph.endPlace false) RibbonGraph.centre)
      (by fun_prop) (fun s => by
        have h₂ := hm (show (1 / 2 : ℝ) ≤ 1 - s / 2 by linarith [s.2.2])
        have h₃ := hm (show 1 - (s : ℝ) / 2 ≤ 1 by linarith [s.2.1])
        rw [drawnAngle_half] at h₂
        rw [drawnAngle_one] at h₃
        constructor <;> linarith) fun s => by
          rw [copyPath_arc, h₀, spacePoint_sub_four_pi]
    have e₀ : drawnAngle 2 (1 - ((0 : I) : ℝ) / 2) - 4 * π = π / 4 * (2 * level false - 1) := by
      simp [level, drawnAngle_one]
    have e₁ : drawnAngle 2 (1 - ((1 : I) : ℝ) / 2) - 4 * π = 2 * π * (2 * level false - 1) := by
      rw [Icc.coe_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, drawnAngle_half]
      simp [level]
      ring
    rwa [e₀, e₁] at h
  · have h := rises_copy e (θ := fun s : I => drawnAngle 2 ((s : ℝ) / 2))
      (γ := (graph e).copyPath (.inl r) (RibbonGraph.endPlace true) RibbonGraph.centre)
      (by fun_prop) (fun s => by
        have h₂ := hm (show (0 : ℝ) ≤ s / 2 by linarith [s.2.1])
        have h₃ := hm (show (s : ℝ) / 2 ≤ 1 / 2 by linarith [s.2.2])
        rw [drawnAngle_zero] at h₂
        rw [drawnAngle_half] at h₃
        constructor <;> linarith) fun s => by rw [copyPath_arc, h₁]
    have e₀ : drawnAngle 2 (((0 : I) : ℝ) / 2) = π / 4 * (2 * level true - 1) := by
      norm_num [level, drawnAngle_zero]
    have e₁ : drawnAngle 2 (((1 : I) : ℝ) / 2) = 2 * π * (2 * level true - 1) := by
      rw [Icc.coe_one, drawnAngle_half]
      norm_num [level]
    rwa [e₀, e₁] at h

theorem isUpright : (graph e).IsUpright :=
  ⟨fun r b => ⟨(0 : Fin 1), List.mem_singleton.2
    (Prod.ext (Subsingleton.elim (α := Fin 1) r _) (by simp))⟩, fun _ => ⟨rfl, one_pos⟩⟩

/-- **The angle along the path from the coupon to the arc** on one of its bases. -/
theorem rises_legPath (c : Fin (graph e).coupons) (top : Bool)
    (i : Fin ((graph e).legs c top).length) : Rises (angle e) ((graph e).legPath c top i)
      (copyAngle e 0) (copyAngle e (2 * π * (1 - 2 * level top))) := by
  have hb := (isUpright e).end_eq (List.get_mem ((graph e).legs c top) i)
  have hl : 2 * level (((graph e).legs c top).get i).2 - 1 = 1 - 2 * level top := by
    rw [hb]
    cases top <;> norm_num [level]
  have h₁ := rises_coupon e c rfl i top
  have h₂ := rises_arc e (((graph e).legs c top).get i).1 (((graph e).legs c top).get i).2
  rw [hl] at h₂
  exact h₁.trans_cast _ h₂

/-! ### Tracks -/

/-- The place where the arc starts on the coupon. -/
theorem copyPoint_eq (c : Fin (graph e).coupons) (r : Fin (graph e).arcs) :
    (graph e).copyPoint (.inr c) (RibbonGraph.legPlace (0 : Fin 1) false) =
      (graph e).copyPoint (.inl r) (RibbonGraph.endPlace true) := by
  have h₁ := copyPath_coupon e c rfl (0 : Fin 1) false 1
  have h₂ := copyPath_arc e r true 0
  rw [Path.target] at h₁
  rw [Path.source] at h₂
  refine Subtype.ext (h₁.trans (.trans ?_ h₂.symm))
  have h : drawnAngle 2 (1 - AffineMap.lineMap (level true) (1 / 2) ((0 : I) : ℝ)) =
      π / 4 * ((1 - 2 * level false) * ((1 : I) : ℝ)) := by
    simp [level, drawnAngle_zero]
  rw [h]

/-- The path from the viewer down to the coupon and along the first turn of the arc. -/
def arcPath (r : Fin (graph e).arcs) :
    Path (⟨base, base_notMem e⟩ : ↥(graph e).supportᶜ) ((graph e).copy (.inl r)) :=
  (drop e (0 : Fin 1)).trans (((graph e).copyPath (.inr (0 : Fin 1)) RibbonGraph.centre
    (RibbonGraph.legPlace (0 : Fin 1) false)).trans (((graph e).copyPath (.inl r)
      (RibbonGraph.endPlace true) RibbonGraph.centre).cast (copyPoint_eq e _ r) rfl))

/-- The angles along the tracks of the coupon and of the arc. -/
theorem exists_rises_drop : ∃ a, (∀ c, Rises (angle e) (drop e c) a (copyAngle e 0)) ∧
    ∀ r, Rises (angle e) (arcPath e r) a (copyAngle e (2 * π)) := by
  obtain ⟨u, hu⟩ := rises_coupon e (0 : Fin 1) rfl (0 : Fin 1) false
  have h₀ := hu 0
  rw [Path.source, Path.source] at h₀
  obtain ⟨a, ha⟩ := exists_rises (drop e (0 : Fin 1)).symm h₀
  have ha := ha.symm
  rw [Path.symm_symm] at ha
  refine ⟨a, fun c => ?_, fun r => ?_⟩
  · rw [Subsingleton.elim (α := Fin 1) c 0]
    exact ha
  · have h₁ := rises_coupon e (0 : Fin 1) rfl (0 : Fin 1) false
    have h₂ := rises_arc e r true
    have e₁ : π / 4 * (2 * level true - 1) = π / 4 * (1 - 2 * level false) := by
      norm_num [level]
    have e₂ : 2 * π * (2 * level true - 1) = 2 * π := by
      norm_num [level]
    rw [e₁, e₂] at h₂
    exact ha.trans (h₁.trans_cast _ h₂)

/-- The angle along the meridian of the arc. -/
theorem rises_meridian (r : Fin (graph e).arcs) : Rises (angle e) ((graph e).meridian r)
    (copyAngle e (2 * π)) (copyAngle e (2 * π) + 2 * π) := by
  have hπ := Real.pi_pos
  have hc := fun s : I => conditions_of_le e (ρ := 1 / 8) (by norm_num) (by norm_num) (2 * π)
    (2 * π * (s : ℝ))
  have h := rises_of_beside e (θ := fun _ => 2 * π) (ψ := fun s : I => 2 * π * (s : ℝ))
    (κ := fun _ => ((1 / 8 : ℝ) : ℂ)) (γ := (graph e).meridian r) continuous_const (by fun_prop)
    continuous_const (fun _ => ⟨by linarith, le_rfl⟩) (fun s => (hc s).1) (fun s => (hc s).2.1)
    (fun s => (hc s).2.2) fun s => by
      change spaceSphere (drawnArc (word e) 0 2 _) = _
      rw [drawnArc]
      simp only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, drawnAngle_half]
      congr 2
      rw [beside, Complex.conj_ofReal, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have h₁ := besideAngle_add_two_pi e (2 * π) 0 (1 / 8 : ℝ)
  simp only [Icc.coe_zero, Icc.coe_one, mul_zero, mul_one] at h
  rw [zero_add] at h₁
  rwa [h₁] at h

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The tracks of the coupon and of the arc. -/
def track : ∀ s : (xGraph e p).graph.Stratum, (xGraph e p).Track (point e p) s
  | .inl r => .mk (arcPath e r)
  | .inr c => .mk (drop e c)

theorem angle_point : angle e (point e p).1 ∈ restAngles :=
  angle_of_high e dropPoint_zero _

/-- **The degree of the arc** is the class of the given loop. -/
theorem degree_track (r : Fin (graph e).arcs) :
    GGraph.degree φ (track e p (.inl r)) = φ (FundamentalGroup.Concat.mk p) := by
  obtain ⟨a, -, ha⟩ := exists_rises_drop e
  exact MappedGraph.elem_of_rises φ p (P := xGraph e p) (α := angle e) (q := point e p)
    (γ := (arcPath e r).trans ((graph e).meridian r)) (fun _ => rfl) (angle_point e p)
    ((ha r).trans (rises_meridian e r)) (ha r)

/-- The track of the coupon, prolonged to the arc on one of its bases. -/
theorem rises_leg {a : ℝ} (ha : ∀ c, Rises (angle e) (drop e c) a (copyAngle e 0))
    (c : Fin (graph e).coupons) (top : Bool) (i : Fin ((graph e).legs c top).length) :
    Rises (angle e) ((drop e c).trans ((graph e).legPath c top i)) a
      (copyAngle e (2 * π * (1 - 2 * level top))) :=
  (ha c).trans (rises_legPath e c top i)

/-- On the lower base of the coupon, the tracks of the coupon and of the arc agree. -/
theorem elem_track_false (c : Fin (xGraph e p).graph.coupons)
    (i : Fin ((xGraph e p).graph.legs c false).length) :
    GGraph.elem φ (p := point e p) (q := point e p)
      ((GGraph.leg (track e p (.inr c)) false i).trans (track e p (.inl _)).symm) = 1 := by
  obtain ⟨a, ha, ha'⟩ := exists_rises_drop e
  have h := rises_leg e ha c false i
  rw [show 2 * π * (1 - 2 * level false) = 2 * π by simp [level]] at h
  exact MappedGraph.elem_eq_one_of_rises φ p (P := xGraph e p) (α := angle e) (q := point e p)
    (fun _ => rfl) h (ha' _)

/-- **On the upper base of the coupon**, the tracks of the coupon and of the arc differ by the
degree of the arc or, at a positive crossing, by its inverse: the parallel copy of the loop winds
around the loop once. -/
theorem elem_track_true (c : Fin (xGraph e p).graph.coupons)
    (i : Fin ((xGraph e p).graph.legs c true).length) :
    GGraph.elem φ (p := point e p) (q := point e p)
      ((GGraph.leg (track e p (.inr c)) true i).trans (track e p (.inl _)).symm) =
        bif e then (φ (FundamentalGroup.Concat.mk p))⁻¹ else φ (FundamentalGroup.Concat.mk p) := by
  obtain ⟨a, ha, ha'⟩ := exists_rises_drop e
  have h := rises_leg e ha c true i
  rw [show 2 * π * (1 - 2 * level true) = -(2 * π) by norm_num [level]] at h
  have h₁ := besideAngle_two_pi e 0 (1 / 8 : ℝ)
  cases e
  · rw [turnAngle_false_of_one_le le_rfl, eq_sub_iff_add_eq] at h₁
    rw [copyAngle, ← h₁] at h
    exact MappedGraph.elem_of_rises φ p (P := xGraph false p) (α := angle false)
      (q := point false p) (fun _ => rfl) (angle_point false p) h (ha' _)
  · rw [turnAngle_true_of_one_le le_rfl, mul_neg, sub_neg_eq_add] at h₁
    have h₂ := ha' (((graph true).legs c true).get i).1
    rw [copyAngle, h₁] at h₂
    refine Eq.trans ?_ (congrArg (·⁻¹) (MappedGraph.elem_of_rises φ p (P := xGraph true p)
      (α := angle true) (q := point true p) (fun _ => rfl) (angle_point true p) h₂ h))
    exact (MappedGraph.elem_trans_symm φ _ _).trans
      ((quot_inv φ _ _).symm.trans (congrArg (·⁻¹) (MappedGraph.elem_trans_symm φ _ _).symm))

end FurtherTheory.GraphHQFT.kinkedLoop
