/-
The ends of the axes.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisComponents
import Canon.Lemmas.Hyperbolic.IsometryClassification

/-!
# Ends at axes

A component over the singular set with a turn about it is an end of the developing map: the
holonomy of the turn is the rotation through the cone angle about the line of the component, and
its displacement has both coefficients equal to half the sine of half the angle.

## Main results

* `Hyperbolic.Branched.exists_isEnd`.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

open ConeModel

/-- The reflection changes the sign of the angle of cylindrical coordinates. -/
theorem reflection_fermiPolar (r θ ζ : ℝ) :
    reflection (fermiPolar r θ ζ) = fermiPolar r (-θ) ζ := by
  refine UpperHalfSpace.ext ?_ (by rw [reflection_apply_t, fermiPolar_t, fermiPolar_t])
  rw [reflection_apply_z, fermiPolar_z, fermiPolar_z, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp

/-- The reflection reverses a rotation about the vertical geodesic. -/
theorem reflection_mul_axisRotation (β : ℝ) :
    reflection * moebius (axisRotation β) = moebius (axisRotation (-β)) * reflection := by
  refine IsometryEquiv.ext fun u => ?_
  obtain ⟨r, θ, ζ, -, -, rfl⟩ := exists_fermiPolar_eq u
  simp only [IsometryEquiv.mul_apply, reflection_fermiPolar, moebius_axisRotation_fermiPolar]
  congr 1
  ring

/-- The hyperbolic sine of half the displacement of a rotation about the vertical geodesic. -/
theorem sinh_half_dist_fermiPolar_add {r : ℝ} (hr : 0 ≤ r) (θ ζ β : ℝ) :
    Real.sinh (dist (fermiPolar r θ ζ) (fermiPolar r (θ + β) ζ) / 2) =
      |Real.sin (β / 2)| * Real.sinh r := by
  set d := dist (fermiPolar r θ ζ) (fermiPolar r (θ + β) ζ) with hd
  have h1 : Real.cosh d = cylCosh 0 r r (-β) := by
    rw [hd, cosh_dist_fermiPolar, sub_self, sub_add_cancel_left]
  have h2 : Real.cosh d = 2 * Real.sinh (d / 2) ^ 2 + 1 := by
    conv_lhs => rw [← mul_div_cancel₀ d two_ne_zero]
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  have h3 : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul, mul_div_cancel_left₀ _ two_ne_zero,
      Real.cos_sq']
    ring
  rw [← pow_left_inj₀ (Real.sinh_nonneg_iff.2 (div_nonneg dist_nonneg zero_le_two))
    (mul_nonneg (abs_nonneg _) (Real.sinh_nonneg_iff.2 hr)) two_ne_zero, mul_pow, sq_abs]
  simp only [cylCosh, Real.cos_neg, Real.cosh_zero, one_mul] at h1
  rw [h2, h3] at h1
  linear_combination h1 / 2 + Real.cosh_sq r / 2

/-- A point is at least as far from the vertical geodesic as its first cylindrical coordinate. -/
theorem le_dist_fermiPolar_zero {r : ℝ} (hr : 0 ≤ r) (θ ζ t : ℝ) :
    r ≤ dist (fermiPolar r θ ζ) (fermiPolar 0 0 t) := by
  have h : Real.cosh r ≤ Real.cosh (dist (fermiPolar r θ ζ) (fermiPolar 0 0 t)) := by
    rw [cosh_dist_fermiPolar]
    simp only [cylCosh, Real.cosh_zero, mul_one, Real.sinh_zero, mul_zero, zero_mul, sub_zero]
    exact le_mul_of_one_le_left (Real.cosh_pos _).le (Real.one_le_cosh _)
  rwa [Real.cosh_le_cosh, abs_of_nonneg hr, abs_of_nonneg dist_nonneg] at h

/-- The first cylindrical coordinate is the distance from the vertical geodesic. -/
theorem infDist_fermiPolar {r : ℝ} (hr : 0 ≤ r) (θ ζ : ℝ) :
    infDist (fermiPolar r θ ζ) (range fun t => fermiPolar 0 0 t) = r := by
  refine le_antisymm ?_ ((le_infDist (range_nonempty _)).2 ?_)
  · refine (infDist_le_dist_of_mem (mem_range_self ζ)).trans_eq ?_
    rw [dist_fermiPolar]
    simp [cylCosh, Real.arcosh_cosh hr]
  · rintro _ ⟨t, rfl⟩
    exact le_dist_fermiPolar_zero hr θ ζ t

namespace InfiniteCone

/-- If a rotation moves one point off the axis as far as it moves its image, it so moves all. -/
theorem dist_shift_eq_of_eq {θ : ℝ} {v : InfiniteCone} (hv : 0 < v.rad)
    (he : dist v (shift θ v) = dist (toHalfSpace v) (toHalfSpace (shift θ v)))
    (p : InfiniteCone) :
    dist p (shift θ p) = dist (toHalfSpace p) (toHalfSpace (shift θ p)) := by
  have key : ∀ p : InfiniteCone, 0 < p.rad →
      Real.cosh (dist p (shift θ p)) = Real.cosh p.rad * Real.cosh p.rad -
          Real.sinh p.rad * Real.sinh p.rad * Real.cos (min |θ| Real.pi) ∧
        Real.cosh (dist (toHalfSpace p) (toHalfSpace (shift θ p))) =
          Real.cosh p.rad * Real.cosh p.rad - Real.sinh p.rad * Real.sinh p.rad * Real.cos θ := by
    intro p hp
    constructor
    · rw [cosh_dist, coshDist, rad_shift, height_shift, ang_shift hp.ne', gap,
        sub_add_cancel_left, abs_neg]
      simp [cylCosh]
    · rw [toHalfSpace, toHalfSpace, cosh_dist_fermiPolar, rad_shift, height_shift,
        ang_shift hp.ne', sub_add_cancel_left]
      simp [cylCosh]
  have hcos : Real.cos (min |θ| Real.pi) = Real.cos θ := by
    have h1 := key v hv
    rw [he, h1.2] at h1
    have hs : 0 < Real.sinh v.rad * Real.sinh v.rad :=
      mul_pos (Real.sinh_pos_iff.2 hv) (Real.sinh_pos_iff.2 hv)
    exact mul_left_cancel₀ hs.ne' (by linarith [h1.1])
  rcases p.rad_nonneg.eq_or_lt with hp | hp
  · rw [eq_axisPt hp.symm, shift_axisPt, dist_self, dist_self]
  · obtain ⟨h1, h2⟩ := key p hp
    rw [hcos, ← h2] at h1
    exact Real.cosh_injOn dist_nonneg dist_nonneg h1

/-- An axis point at the height of a point is at the distance of that point from the axis. -/
theorem dist_axisPt_height (p : InfiniteCone) : dist p (axisPt p.height) = p.rad := by
  refine Real.cosh_injOn dist_nonneg p.rad_nonneg ?_
  rw [cosh_dist_axisPt, sub_self, Real.cosh_zero, one_mul]

end InfiniteCone

namespace Branched

open InfiniteCone LiftedSpace HypConvex

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] [CompleteSpace Y] {Sing : Set Y}
  {π : E → Y} {h : IsLiftCover π}

/-- A map equivariant with a rotation on an axis model has the conjugate rotation as holonomy. -/
theorem exists_moebius_eq {X : Type*} [MetricSpace X] {D : X → UpperHalfSpace} {S : Set X}
    {a : X} {Ψ : InfiniteCone → X} {r : ℝ} {g G : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (M : IsAxisModel D S a Ψ r g) {m : X → X} (hm : ∀ z, D (m z) = G (D z)) {β : ℝ}
    (hβ : ∀ p ∈ ball (axisPt 0) r, m (Ψ p) = Ψ (shift β p)) :
    ∃ (A : SL(2, ℂ)) (β' : ℝ), |β'| = |β| ∧ G = moebius (A * axisRotation β' * A⁻¹) ∧
      ∀ t, g (fermiPolar 0 0 t) = moebius A (fermiPolar 0 0 t) := by
  have hG : G * g = g * moebius (axisRotation β) := by
    refine UpperHalfSpace.isometryEquiv_eq_of_eqOn
      (U := toHalfSpace '' ball (axisPt 0) r)
      (by rw [image_toHalfSpace_ball]; exact isOpen_ball)
      ⟨_, mem_image_of_mem _ (mem_ball_self M.pos)⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp' : shift β p ∈ ball (axisPt 0) r := by rw [mem_ball, dist_shift_axisPt]; exact hp
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← toHalfSpace_shift, ← M.map_eq p hp,
      ← hm, hβ p hp, M.map_eq _ hp']
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · refine ⟨A, β, rfl, ?_, fun t => rfl⟩
    rw [map_mul, map_mul, map_inv]
    exact eq_mul_inv_of_mul_eq hG
  · refine ⟨A, -β, abs_neg β, ?_, fun t => ?_⟩
    · rw [map_mul, map_mul, map_inv]
      refine eq_mul_inv_of_mul_eq (mul_right_cancel (b := reflection) ?_)
      rw [mul_assoc G, hG, mul_assoc, reflection_mul_axisRotation, ← mul_assoc]
    · rw [IsometryEquiv.mul_apply, reflection_fermiPolar, neg_zero]

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hrange : range π = Singᶜ)
  (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π)
  {x : Completion (LiftedSpace h)} (hx : x ∈ singularSet h)
include hrange hS hx

/-- **A component with a turn is an end**: an axis about which the developing map turns through
the cone angle. -/
theorem exists_isEnd {C : AxisChart Y Sing (proj x)} (hC : MeridianFree C π)
    (hangle : C.angle ≤ Real.pi) {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q'))
    {τ : deckTransformations π} (hτ : IsTurn h x τ) :
    ∃ hol, IsEnd (extend dev) (singularSet h) ⟨connectedComponentIn (singularSet h) x,
      deckAction h τ, hol, |Real.sin (C.angle / 2)| / 2, |Real.sin (C.angle / 2)| / 2⟩ := by
  have hX := isHypBall_completion (h := h) hrange hS
  have hax := exists_isAxisModel (h := h) hrange hS hdev
  have hcl : IsClosed (singularSet h) := isOpen_range_coe.isClosed_compl
  have hlip := (isDeveloping_extension (h := h) hdev).lipschitz
  set D : Completion (LiftedSpace h) → UpperHalfSpace := extend dev
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := x) rfl
  obtain ⟨g, M⟩ := hb.exists_isAxisModel hrange hdev
  obtain ⟨τ₀, hτ₀, hτ₀Φ⟩ := exists_isTurn_shift hrange hC hb
  have hτx : deckAction h τ x = x := (hτ.mem_zpowers_iff τ).2 (Subgroup.mem_zpowers τ)
  have hτ1 : τ ≠ 1 := fun e => one_ne_zero (hτ.zpow_eq_one 1 (by rw [e, one_zpow]))
  obtain ⟨β, hβ, hβΦ⟩ : ∃ β : ℝ, |β| = C.angle ∧ ∀ p ∈ ball (axisPt 0) (C.radius / 8),
      deckAction h τ (Φ p) = Φ (shift β p) := by
    obtain ⟨k, hk⟩ := (hτ₀.mem_zpowers_iff τ).1 hτx
    obtain ⟨m, hm⟩ := (hτ.mem_zpowers_iff τ₀).1 ((hτ₀.mem_zpowers_iff τ₀).2
      (Subgroup.mem_zpowers τ₀))
    simp only at hk hm
    have h1 : k * m = 1 := sub_eq_zero.1 <| hτ₀.zpow_eq_one _ <| by
      rw [zpow_sub, zpow_one, zpow_mul, hk, hm, mul_inv_cancel]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
    · rw [zpow_one] at hk
      exact ⟨C.angle, abs_of_pos C.angle_pos, hk ▸ hτ₀Φ⟩
    · rw [zpow_neg_one] at hk
      refine ⟨-C.angle, by rw [abs_neg, abs_of_pos C.angle_pos], fun p hp => ?_⟩
      have hp' : shift (-C.angle) p ∈ ball (axisPt 0) (C.radius / 8) := by
        rw [mem_ball, dist_shift_axisPt]; exact hp
      have h2 := hτ₀Φ _ hp'
      rw [show shift C.angle (shift (-C.angle) p) = p from
        (shift C.angle).apply_symm_apply p] at h2
      rw [← h2, ← IsometryEquiv.mul_apply, ← map_mul, ← hk, inv_mul_cancel, map_one,
        IsometryEquiv.coe_one, id]
  obtain ⟨G, hG⟩ := exists_holonomy (h := h) hdev τ.1 fun p => congrFun τ.2 p
  obtain ⟨A, β', hβ', hGA, hline⟩ := exists_moebius_eq M (m := deckAction h τ) hG hβΦ
  set K := connectedComponentIn (singularSet h) x
  set hol := A * axisRotation β' * A⁻¹
  have himg : D '' K = range fun t => moebius A (fermiPolar 0 0 t) := by
    rw [image_component hX hcl hax M]
    exact congrArg range (funext hline)
  have hequiv : ∀ z, D (deckAction h τ z) = hol • D z := fun z => by
    rw [← moebius_apply, ← hGA]; exact hG z
  have habs : |Real.sin (β' / 2)| = |Real.sin (C.angle / 2)| := by
    rcases abs_eq C.angle_pos.le |>.1 (hβ'.trans hβ) with e | e <;> rw [e]
    rw [neg_div, Real.sin_neg, abs_neg]
  have hsin : 0 < Real.sin (C.angle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos C.angle_pos) (by linarith [Real.pi_pos])
  -- the displacement of the holonomy in coordinates about the line
  have hdisp : ∀ u, Real.sinh (dist u (hol • u) / 2) =
      |Real.sin (C.angle / 2)| * Real.sinh (infDist u (D '' K)) := fun u => by
    obtain ⟨r, θ, ζ, hr, -, hu⟩ := exists_fermiPolar_eq ((moebius A)⁻¹ u)
    have hu' : u = moebius A (fermiPolar r θ ζ) := by
      rw [hu, ← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id]
    have hmove : hol • u = moebius A (fermiPolar r (θ + β') ζ) := by
      rw [← moebius_apply, show hol = A * axisRotation β' * A⁻¹ from rfl, map_mul, map_mul,
        map_inv, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← hu,
        moebius_axisRotation_fermiPolar]
    rw [hmove, himg, hu', IsometryEquiv.dist_eq, sinh_half_dist_fermiPolar_add hr, habs,
      range_comp' (moebius A) (fun t => fermiPolar 0 0 t), infDist_image (moebius A).isometry,
      infDist_fermiPolar hr]
  have hfix := fixedPoints_deckAction hrange hS hx hτ1 hτx
  refine ⟨hol, ⟨⟨x, mem_connectedComponentIn hx⟩, isClosed_component hcl x,
    fun hc hp hq => segment_mapsTo_singularComponent hrange hS hp hq hc,
    fun p hp q hq => dist_map_component hX hcl hax hp hq,
    (image_component_deckAction hrange hx τ).trans (by rw [hτx]), hequiv,
    by positivity, le_rfl, half_pos (abs_pos.2 hsin.ne'), ?_, Or.inr rfl,
    fun u _ => ?_, fun u hu => ?_, ?_⟩⟩
  · -- the trace
    have hsq : √(1 - 4 * (|Real.sin (C.angle / 2)| / 2) * (|Real.sin (C.angle / 2)| / 2)) =
        Real.cos (C.angle / 2) := by
      rw [show 1 - 4 * (|Real.sin (C.angle / 2)| / 2) * (|Real.sin (C.angle / 2)| / 2) =
        1 - |Real.sin (C.angle / 2)| ^ 2 by ring, sq_abs, ← Real.cos_sq', Real.sqrt_sq]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [C.angle_pos, Real.pi_pos]) (by linarith)
    rw [show hol = A * axisRotation β' * A⁻¹ from rfl, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel,
      one_mul, coe_axisRotation, Matrix.trace_fin_two_of, hsq, ← neg_mul, ← Complex.two_cos,
      ← Complex.ofReal_cos]
    push_cast
    rcases abs_eq C.angle_pos.le |>.1 (hβ'.trans hβ) with e | e <;> rw [e]
    push_cast
    rw [neg_div, Complex.cos_neg]
  · rw [hdisp, EndData.profile, Real.sinh_eq]; ring
  · rw [hdisp, infDist_zero_of_mem hu, Real.sinh_zero, mul_zero, sub_self]
  -- near the axis
  have hmodel : ∀ a ∈ K, ∃ Ψ r g' θ, IsAxisModel D (singularSet h) a Ψ r g' ∧
      ∀ p ∈ ball (axisPt 0) r, deckAction h τ (Ψ p) = Ψ (shift θ p) := fun a ha => by
    obtain ⟨C', hC'⟩ := hS _ ((mem_singularSet_iff hrange).1 (connectedComponentIn_subset _ _ ha))
    obtain ⟨Ψ, s', hb'⟩ := exists_isAxisBall hrange hC' (x := a) rfl
    obtain ⟨g', M'⟩ := hb'.exists_isAxisModel hrange hdev
    obtain ⟨k, -, hk⟩ := exists_shift_of_fixed hrange hb' (hfix.symm.subset ha)
    exact ⟨Ψ, _, g', _, M', hk⟩
  have hrot : ∀ {a Ψ r g' θ}, IsAxisModel D (singularSet h) a Ψ r g' →
      (∀ p ∈ ball (axisPt 0) r, deckAction h τ (Ψ p) = Ψ (shift θ p)) →
      ∀ p ∈ ball (axisPt 0) r,
        (dist (Ψ p) (deckAction h τ (Ψ p)) = dist (D (Ψ p)) (hol • D (Ψ p)) ↔
          dist p (shift θ p) = dist (toHalfSpace p) (toHalfSpace (shift θ p))) := by
    intro a Ψ r g' θ M' hm p hp
    have hp' : shift θ p ∈ ball (axisPt 0) r := by rw [mem_ball, dist_shift_axisPt]; exact hp
    rw [← hequiv, hm p hp, M'.dist_eq p hp _ hp', M'.map_eq p hp, M'.map_eq _ hp',
      IsometryEquiv.dist_eq]
  have hP : ∀ a ∈ K, ∃ ε > 0, ∀ z ∈ ball a ε,
      dist z (deckAction h τ z) = dist (D z) (hol • D z) := by
    set P : Set K := {a | ∃ ε > 0, ∀ z ∈ ball (a : Completion (LiftedSpace h)) ε,
      dist z (deckAction h τ z) = dist (D z) (hol • D z)}
    have hmem : ∀ a : K, ∀ Ψ r g' θ, IsAxisModel D (singularSet h) a Ψ r g' →
        (∀ p ∈ ball (axisPt 0) r, deckAction h τ (Ψ p) = Ψ (shift θ p)) →
        (∀ p, dist p (shift θ p) = dist (toHalfSpace p) (toHalfSpace (shift θ p))) → a ∈ P :=
      fun a Ψ r g' θ M' hm hd => ⟨r, M'.pos, fun z hz => by
        obtain ⟨p, hp, rfl⟩ := M'.image_eq.symm.subset hz
        exact (hrot M' hm p hp).2 (hd p)⟩
    have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hopen : IsOpen P := Metric.isOpen_iff.2 fun a ⟨ε, hε, he⟩ =>
      ⟨ε / 2, half_pos hε, fun b hb => ⟨ε / 2, half_pos hε, fun z hz => he z <| by
        have hb' : dist (b : Completion (LiftedSpace h)) a < ε / 2 := hb
        rw [mem_ball] at hz ⊢
        linarith [dist_triangle z (b : Completion (LiftedSpace h)) a]⟩⟩
    have hclosed : IsClosed P := isClosed_of_closure_subset fun a ha => by
      obtain ⟨Ψ, r, g', θ, M', hm⟩ := hmodel a a.2
      obtain ⟨b, ⟨ε, hε, he⟩, hab⟩ := Metric.mem_closure_iff.1 ha r M'.pos
      have hb : (b : Completion (LiftedSpace h)) ∈ ball (a : Completion (LiftedSpace h)) r := by
        rw [mem_ball, dist_comm]; exact hab
      obtain ⟨t, ht, htb⟩ := M'.exists_eq_axisPt hb (connectedComponentIn_subset _ _ b.2)
      obtain ⟨v, hv, hvt⟩ := Metric.mem_closure_iff.1
        (mem_closure_punctured (axisPt_mem_ball.2 ht)) ε hε
      refine hmem a Ψ r g' θ M' hm (dist_shift_eq_of_eq hv.2 ((hrot M' hm v hv.1).1 (he _ ?_)))
      rw [mem_ball, ← htb, M'.dist_eq v hv.1 _ (axisPt_mem_ball.2 ht), dist_comm]
      exact hvt
    intro a ha
    refine (((IsClopen.eq_univ ⟨hclosed, hopen⟩ ?_).symm.subset (mem_univ (⟨a, ha⟩ : K))) : _)
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, hmem _ Φ _ g β M hβΦ fun p => by
      rw [toHalfSpace_shift]; exact dist_shift_eq (hβ.trans_le hangle) p⟩
  intro a ha
  obtain ⟨Ψ, r, g', θ, M', -⟩ := hmodel a ha
  obtain ⟨ε, hε, he⟩ := hP a ha
  refine ⟨min ε r, lt_min hε M'.pos, fun z hz => ⟨?_, he z (ball_subset_ball (min_le_left _ _) hz)⟩⟩
  obtain ⟨v, hv, rfl⟩ := M'.image_eq.symm.subset (ball_subset_ball (min_le_right _ _) hz)
  have hKa : K = connectedComponentIn (singularSet h) a := connectedComponentIn_eq ha
  have hh : axisPt v.height ∈ ball (axisPt 0) r := axisPt_mem_ball.2 <| by
    have := abs_height_sub_le_dist v (axisPt 0)
    rw [show (axisPt 0).height = 0 from rfl, sub_zero] at this
    exact this.trans_lt (mem_ball.1 hv)
  have hmemK : Ψ (axisPt v.height) ∈ K := hKa ▸
    M'.mem_component (M'.image_eq.subset ⟨_, hh, rfl⟩) ((M'.mem_sing_iff _ hh).2 rfl)
  have hup : infDist (Ψ v) K ≤ v.rad := by
    refine (infDist_le_dist_of_mem hmemK).trans_eq ?_
    rw [M'.dist_eq v hv _ hh, dist_axisPt_height]
  have hlow : v.rad ≤ infDist (D (Ψ v)) (D '' K) := by
    rw [hKa, image_component hX hcl hax M', M'.map_eq v hv]
    refine (le_infDist (range_nonempty _)).2 ?_
    rintro _ ⟨t, rfl⟩
    rw [IsometryEquiv.dist_eq]
    exact le_dist_fermiPolar_zero v.rad_nonneg _ _ t
  have hmid : infDist (D (Ψ v)) (D '' K) ≤ infDist (Ψ v) K := by
    refine (le_infDist ⟨a, ha⟩).2 fun w hw => ?_
    refine (infDist_le_dist_of_mem (mem_image_of_mem D hw)).trans ?_
    have := hlip.dist_le_mul (Ψ v) w
    rwa [NNReal.coe_one, one_mul] at this
  exact le_antisymm (hup.trans hlow) hmid

end Branched

end Hyperbolic
