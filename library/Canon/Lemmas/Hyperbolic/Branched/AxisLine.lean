/-
The components of the singular set are geodesic lines.
-/
import Canon.Lemmas.Hyperbolic.Branched.Radial
import Canon.Lemmas.Hyperbolic.InfiniteCone.Folding

/-!
# Components of an axial singular set

Let the singular set of a branched developing map of a space of convex balls be, about each of its
points, the axis of a ball of the cone of infinite angle.  Then a component of it is closed and
convex, and the developing map carries it isometrically onto a geodesic line.  An isometry that
turns about every singular point that it fixes fixes one component exactly.

## Main definitions

* `Hyperbolic.Branched.IsAxisModel`.

## Main results

* `Hyperbolic.Branched.segment_mapsTo_component`, `dist_map_component`, `image_component`.
* `Hyperbolic.Branched.fixedPoints_eq_component`.
-/

open Set Metric Filter Topology HypConvex

noncomputable section

namespace Hyperbolic

namespace InfiniteCone

/-- The axis is parametrised by height at unit speed. -/
theorem dist_axisPt_axisPt (s t : ℝ) : dist (axisPt s) (axisPt t) = |s - t| := by
  rw [← Real.arcosh_cosh (dist_nonneg (x := axisPt s) (y := axisPt t)), cosh_dist_axisPt]
  simp only [axisPt, Real.cosh_zero, mul_one]
  rw [← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

/-- An axis point is in the ball about `axisPt 0` exactly when its height is small. -/
theorem axisPt_mem_ball {t r : ℝ} : axisPt t ∈ ball (axisPt 0) r ↔ |t| < r := by
  rw [mem_ball, dist_axisPt_axisPt, sub_zero]

/-- The folding map is isometric on the axis. -/
theorem dist_toHalfSpace_axisPt (s t : ℝ) :
    dist (toHalfSpace (axisPt s)) (toHalfSpace (axisPt t)) = |s - t| := by
  rw [dist_toHalfSpace_of_abs_le (by simp [axisPt, Real.pi_pos.le]), dist_axisPt_axisPt]

end InfiniteCone

namespace Branched

open InfiniteCone

variable {X : Type*} [MetricSpace X] {D : X → UpperHalfSpace} {Sing : Set X}

/-- About `a` the space is a ball of the cone of infinite angle, its axis the singular set and `g`
after the folding map the developing map. -/
structure IsAxisModel (D : X → UpperHalfSpace) (Sing : Set X) (a : X) (Ψ : InfiniteCone → X)
    (r : ℝ) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Prop where
  pos : 0 < r
  map_center : Ψ (axisPt 0) = a
  dist_eq : ∀ p ∈ ball (axisPt 0) r, ∀ q ∈ ball (axisPt 0) r, dist (Ψ p) (Ψ q) = dist p q
  image_eq : Ψ '' ball (axisPt 0) r = ball a r
  mem_sing_iff : ∀ p ∈ ball (axisPt 0) r, (Ψ p ∈ Sing ↔ p.rad = 0)
  map_eq : ∀ p ∈ ball (axisPt 0) r, D (Ψ p) = g (toHalfSpace p)

namespace IsAxisModel

variable {a : X} {Ψ : InfiniteCone → X} {r : ℝ} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
  (M : IsAxisModel D Sing a Ψ r g)
include M

/-- The singular points of the ball are those of the axis. -/
theorem exists_eq_axisPt {x : X} (hx : x ∈ ball a r) (hxS : x ∈ Sing) :
    ∃ t, |t| < r ∧ Ψ (axisPt t) = x := by
  obtain ⟨p, hp, rfl⟩ := M.image_eq.symm.subset hx
  have e := eq_axisPt ((M.mem_sing_iff p hp).1 hxS)
  rw [e] at hp ⊢
  exact ⟨_, axisPt_mem_ball.1 hp, rfl⟩

/-- The axis points are singular. -/
theorem axisPt_mem_sing {t : ℝ} (ht : |t| < r) : Ψ (axisPt t) ∈ Sing :=
  (M.mem_sing_iff _ (axisPt_mem_ball.2 ht)).2 rfl

/-- The distances along the axis. -/
theorem dist_axisPt {s t : ℝ} (hs : |s| < r) (ht : |t| < r) :
    dist (Ψ (axisPt s)) (Ψ (axisPt t)) = |s - t| := by
  rw [M.dist_eq _ (axisPt_mem_ball.2 hs) _ (axisPt_mem_ball.2 ht), dist_axisPt_axisPt]

/-- The developing map is isometric on the singular points of the ball. -/
theorem dist_map {x y : X} (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hxS : x ∈ Sing)
    (hyS : y ∈ Sing) : dist (D x) (D y) = dist x y := by
  obtain ⟨s, hs, rfl⟩ := M.exists_eq_axisPt hx hxS
  obtain ⟨t, ht, rfl⟩ := M.exists_eq_axisPt hy hyS
  rw [M.map_eq _ (axisPt_mem_ball.2 hs), M.map_eq _ (axisPt_mem_ball.2 ht), g.dist_eq,
    dist_toHalfSpace_axisPt, M.dist_axisPt hs ht]

/-- A segment between singular points of the ball is singular. -/
theorem segment_mapsTo (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {c : ℝ → X} {x y : X}
    (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hxS : x ∈ Sing) (hyS : y ∈ Sing)
    (hc : IsSegment c x y) : MapsTo c (Icc 0 1) Sing := by
  obtain ⟨s, hs, rfl⟩ := M.exists_eq_axisPt hx hxS
  obtain ⟨t, ht, rfl⟩ := M.exists_eq_axisPt hy hyS
  intro u hu
  have hb : |s + u * (t - s)| < r := by
    rw [abs_lt] at hs ht ⊢
    rcases hu.1.eq_or_lt with rfl | hu0
    · constructor <;> linarith
    · constructor <;>
        linarith [mul_lt_mul_of_pos_left ht.1 hu0, mul_lt_mul_of_pos_left ht.2 hu0,
          mul_le_mul_of_nonneg_left hs.1.le (sub_nonneg.2 hu.2),
          mul_le_mul_of_nonneg_left hs.2.le (sub_nonneg.2 hu.2)]
  rw [eq_of_dist_eq hX hc hu (u := Ψ (axisPt (s + u * (t - s)))) ?_ ?_]
  · exact M.axisPt_mem_sing hb
  · rw [M.dist_axisPt hs hb, M.dist_axisPt hs ht, sub_add_cancel_left, abs_neg, abs_mul,
      abs_of_nonneg hu.1, abs_sub_comm]
  · rw [M.dist_axisPt hb ht, M.dist_axisPt hs ht,
      show s + u * (t - s) - t = (1 - u) * (s - t) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hu.2)]

/-- The singular points of the ball lie in one component. -/
theorem mem_component {x : X} (hx : x ∈ ball a r) (hxS : x ∈ Sing) :
    x ∈ connectedComponentIn Sing a := by
  obtain ⟨t, ht, rfl⟩ := M.exists_eq_axisPt hx hxS
  have hc : ContinuousOn (fun u => Ψ (axisPt u)) (Ioo (-r) r) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
      rw [M.dist_axisPt (abs_lt.2 hu) (abs_lt.2 hv), Real.dist_eq, NNReal.coe_one,
        one_mul]).continuousOn
  exact (isPreconnected_Ioo.image _ hc).subset_connectedComponentIn
    ⟨0, ⟨neg_lt_zero.2 M.pos, M.pos⟩, M.map_center⟩
    (image_subset_iff.2 fun u hu => M.axisPt_mem_sing (abs_lt.2 hu)) ⟨t, abs_lt.1 ht, rfl⟩

end IsAxisModel

variable (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) (hcl : IsClosed Sing)
  (hax : ∀ a ∈ Sing, ∃ Ψ r g, IsAxisModel D Sing a Ψ r g)
include hX hcl hax

/-- The segments from a singular point to the points of its component are singular. -/
theorem segment_mapsTo_sing {a p : X} (ha : a ∈ Sing) (hp : p ∈ connectedComponentIn Sing a)
    {c : ℝ → X} (hc : IsSegment c a p) : MapsTo c (Icc 0 1) Sing := by
  set K := connectedComponentIn Sing a
  set J : Set K := {x | ∀ c, IsSegment c a (x : X) → MapsTo c (Icc 0 1) Sing}
  have haK : a ∈ K := mem_connectedComponentIn ha
  have hJc : IsClosed J := by
    refine isClosed_of_closure_subset fun x hx c hc t ht => ?_
    rw [← hcl.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨c', hc'⟩ := exists_segment_of_forall hX a (y : X)
    refine ⟨c' t, hy c' hc' ht, ?_⟩
    have h := dist_le_interp_of_forall hX hc hc' ht
    rw [dist_self, mul_zero, zero_add] at h
    exact (h.trans (mul_le_of_le_one_left dist_nonneg ht.2)).trans_lt hxy
  have hJo : IsOpen J := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨Ψ, r, g, M⟩ := hax x (connectedComponentIn_subset _ _ x.2)
    have hr := M.pos
    filter_upwards [ball_mem_nhds x (by positivity : 0 < r / 4)] with y hy c' hc'
    have hy' : dist (y : X) x < r / 4 := hy
    have hyS : (y : X) ∈ Sing := connectedComponentIn_subset _ _ y.2
    have hxS : (x : X) ∈ Sing := connectedComponentIn_subset _ _ x.2
    set L := dist a (x : X) with hL
    rcases lt_or_ge L (r / 2) with hlt | hge
    · exact M.segment_mapsTo hX (mem_ball.2 (by linarith)) (mem_ball.2 (by linarith)) ha hyS hc'
    obtain ⟨c, hc⟩ := exists_segment_of_forall hX a (x : X)
    have hcS := hx c hc
    have hL0 : 0 < L := by linarith
    -- the point at distance `r / 4` before `x`
    set τ := 1 - r / 4 / L with hτdef
    have h4 : r / 4 / L ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hL0).2 (by linarith)⟩
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h4.2], by linarith [h4.1]⟩
    have hu₁ : dist a (c τ) = L - r / 4 := by
      rw [hc.dist_left hτ, ← hL, hτdef, sub_mul, div_mul_cancel₀ _ hL0.ne', one_mul]
    have hu₂ : dist (c τ) (x : X) = r / 4 := by
      rw [hc.dist_right hτ, ← hL, hτdef, sub_sub_cancel, div_mul_cancel₀ _ hL0.ne']
    have hxb : (x : X) ∈ ball (x : X) r := mem_ball_self hr
    obtain ⟨s, hs, hsu⟩ := M.exists_eq_axisPt (x := c τ) (mem_ball.2 (by linarith)) (hcS hτ)
    obtain ⟨t, ht, hty⟩ := M.exists_eq_axisPt (x := (y : X)) (mem_ball.2 (by linarith)) hyS
    have hr0 : |(0 : ℝ)| < r := by rwa [abs_zero]
    have hs0 : |s| = r / 4 := by
      rw [← hu₂, ← hsu]
      conv_rhs => arg 2; rw [← M.map_center]
      rw [M.dist_axisPt hs hr0, sub_zero]
    have ht0 : |t| = dist (x : X) y := by
      rw [← hty]
      conv_rhs => arg 1; rw [← M.map_center]
      rw [M.dist_axisPt hr0 ht, zero_sub, abs_neg]
    have hty' : |t| < r / 4 := by rw [ht0, dist_comm]; exact hy'
    have hsy : dist (c τ) (y : X) = |s - t| := by rw [← hsu, ← hty, M.dist_axisPt hs ht]
    have hbet : dist a (y : X) + dist (y : X) x = L ∨ dist a (x : X) + dist (x : X) y = dist a y := by
      rcases le_or_gt 0 (s * t) with hst | hst
      · left
        have e : |s - t| = |s| - |t| := by
          rcases le_or_gt 0 s with h1 | h1
          · rw [abs_of_nonneg h1] at hs0 ⊢
            have : 0 ≤ t := by nlinarith
            rw [abs_of_nonneg this] at hty' ⊢
            rw [abs_of_nonneg (by linarith)]
          · rw [abs_of_neg h1] at hs0 ⊢
            have : t ≤ 0 := by nlinarith
            rw [abs_of_nonpos this] at hty' ⊢
            rw [abs_of_nonpos (by linarith)]
            ring
        linarith [dist_triangle a (c τ) (y : X), dist_triangle a (y : X) x, dist_comm (x : X) y]
      · right
        have e : |s - t| = |s| + |t| := by
          rcases le_or_gt 0 s with h1 | h1
          · have : t ≤ 0 := by nlinarith
            rw [abs_of_nonneg h1, abs_of_nonpos this, abs_of_nonneg (by linarith)]
            ring
          · have : 0 ≤ t := by nlinarith
            rw [abs_of_neg h1, abs_of_nonneg this, abs_of_nonpos (by linarith)]
            ring
        -- convexity of the distance from `a` along the segment from `c τ` to `y`
        obtain ⟨d, hd⟩ := exists_segment_of_forall hX (c τ) (y : X)
        set S := dist (x : X) y with hS
        have hduy : dist (c τ) (y : X) = r / 4 + S := by rw [hsy, e, hs0, ht0]
        have hpos : 0 < r / 4 + S := by positivity
        set w := r / 4 / (r / 4 + S) with hwdef
        have hw : w ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hpos).2 (by linarith [dist_nonneg (x := (x : X)) (y := y)])⟩
        have hdw : d w = (x : X) := eq_of_dist_eq hX hd hw
          (by rw [hduy, hu₂, hwdef, div_mul_cancel₀ _ hpos.ne'])
          (by rw [hduy, ← hS, hwdef, sub_mul, div_mul_cancel₀ _ hpos.ne']; ring)
        have hb := below_of_forall hX hd a w hw
        rw [hd.zero, hd.one, hdw, hduy, hu₁, ← hL, hwdef, sub_mul,
          div_mul_cancel₀ _ hpos.ne', one_mul, add_sub_cancel_left] at hb
        have key : Real.cosh L * Real.sinh (r / 4 + S) - Real.sinh S * Real.cosh (L - r / 4) =
            Real.sinh (r / 4) * Real.cosh (L + S) := by
          rw [Real.sinh_add, Real.cosh_sub, Real.cosh_add]
          linear_combination
        have hge : Real.cosh (L + S) ≤ Real.cosh (dist a (y : X)) :=
          le_of_mul_le_mul_left (by linarith [key]) (Real.sinh_pos_iff.2 (by positivity : 0 < r / 4))
        rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
          abs_of_nonneg (add_nonneg hL0.le dist_nonneg)] at hge
        exact le_antisymm hge (dist_triangle _ _ _)
    rcases hbet with h | h
    · -- `y` is on the segment from `a` to `x`
      have hle : dist a (y : X) ≤ L := by linarith [dist_nonneg (x := (y : X)) (y := x)]
      have hw : dist a (y : X) / L ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hL0).2 hle⟩
      have hcy : c (dist a (y : X) / L) = y := eq_of_dist_eq hX hc hw
        (by rw [← hL, div_mul_cancel₀ _ hL0.ne'])
        (by rw [← hL, sub_mul, div_mul_cancel₀ _ hL0.ne']; linarith)
      intro u hu
      have hm : dist a (y : X) / L * u ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hw.1 hu.1, mul_le_one₀ hw.2 hu.1 hu.2⟩
      have hpart := hc.part (left_mem_Icc.2 zero_le_one) hw
      have e : c' u = c (dist a (y : X) / L * u) := by
        refine eq_of_dist_eq hX hc' hu ?_ ?_
        · rw [hc.dist_left hm, ← hL, mul_right_comm, div_mul_cancel₀ _ hL0.ne', mul_comm]
        · have e0 := hc.dist_eq _ hm _ hw
          rw [hcy] at e0
          rw [e0, ← hL,
            show dist a (y : X) / L * u - dist a (y : X) / L = -((1 - u) * (dist a (y : X) / L))
              by ring, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hw.1), mul_assoc,
            div_mul_cancel₀ _ hL0.ne']
      rw [e]
      exact hcS hm
    · -- `x` is on the segment from `a` to `y`
      have hD' : 0 < dist a (y : X) := by linarith [dist_nonneg (x := (x : X)) (y := y)]
      set w := L / dist a (y : X) with hwdef
      have hw : w ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hD').2 (by linarith [dist_nonneg (x := (x : X)) (y := y)])⟩
      have hcw : c' w = x := eq_of_dist_eq hX hc' hw
        (by rw [← hL, hwdef, div_mul_cancel₀ _ hD'.ne'])
        (by rw [hwdef, sub_mul, div_mul_cancel₀ _ hD'.ne']; linarith)
      intro u hu
      rcases le_or_gt u w with huw | huw
      · have hm : u / w ∈ Icc (0 : ℝ) 1 := by
          have hw0 : 0 < w := by positivity
          exact ⟨div_nonneg hu.1 hw0.le, (div_le_one hw0).2 huw⟩
        have hmul : u / w * L = u * dist a (y : X) := by
          rw [hwdef]
          field_simp
        have e : c' u = c (u / w) := by
          refine (eq_of_dist_eq hX hc hm ?_ ?_).symm
          · rw [hc'.dist_left hu, ← hL, hmul]
          · have e0 := hc'.dist_eq u hu w hw
            rw [hcw] at e0
            rw [e0, abs_of_nonpos (by linarith), ← hL, sub_mul, one_mul, hmul,
              neg_mul, sub_mul, hwdef, div_mul_cancel₀ _ hD'.ne']
            ring
        rw [e]
        exact hcS hm
      · have hpart := hc'.part hw (right_mem_Icc.2 zero_le_one)
        rw [hcw, hc'.one] at hpart
        have h1w : 0 < 1 - w := by linarith [hu.2]
        have hm : (u - w) / (1 - w) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h1w.le, (div_le_one h1w).2 (by linarith [hu.2])⟩
        have e := M.segment_mapsTo hX hxb (mem_ball.2 (by linarith)) hxS hyS hpart hm
        simp only [div_mul_cancel₀ _ h1w.ne', add_sub_cancel] at e
        exact e
  have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hne : J.Nonempty := ⟨⟨a, haK⟩, fun c hc t ht => by
    rw [← dist_eq_zero.1 (show dist a (c t) = 0 by rw [hc.dist_left ht, dist_self, mul_zero])]
    exact ha⟩
  exact ((IsClopen.eq_univ ⟨hJc, hJo⟩ hne).symm.subset (mem_univ (⟨p, hp⟩ : K)) : (⟨p, hp⟩ : K) ∈ J) c hc

/-- A component of the singular set is convex. -/
theorem segment_mapsTo_component {a p q : X} (hp : p ∈ connectedComponentIn Sing a)
    (hq : q ∈ connectedComponentIn Sing a) {c : ℝ → X} (hc : IsSegment c p q) :
    MapsTo c (Icc 0 1) (connectedComponentIn Sing a) := by
  have hpS := connectedComponentIn_subset _ _ hp
  have h := segment_mapsTo_sing hX hcl hax hpS ((connectedComponentIn_eq hp) ▸ hq) hc
  intro t ht
  rw [connectedComponentIn_eq hp]
  exact (isPreconnected_Icc.image c hc.continuousOn).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, hc.zero⟩ (image_subset_iff.2 h) (mem_image_of_mem c ht)

omit hX hax in
/-- A component of the singular set is closed. -/
theorem isClosed_component (a : X) : IsClosed (connectedComponentIn Sing a) := by
  by_cases ha : a ∈ Sing
  · refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ha))
      ((closure_mono (connectedComponentIn_subset _ _)).trans hcl.closure_eq.subset)
  · rw [connectedComponentIn_eq_empty ha]
    exact isClosed_empty

/-- The developing map is isometric on a component of the singular set. -/
theorem dist_map_component {a p q : X} (hp : p ∈ connectedComponentIn Sing a)
    (hq : q ∈ connectedComponentIn Sing a) : dist (D p) (D q) = dist p q := by
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX p q
  have hm := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) =>
    connectedComponentIn_subset _ _ (segment_mapsTo_component hX hcl hax hp hq hc ht)
  let c' : ℝ → Sing := fun t => ⟨c (projIcc 0 1 zero_le_one t), hm _ (Subtype.coe_prop _)⟩
  have hc' : IsSegment c' ⟨p, connectedComponentIn_subset _ _ hp⟩
      ⟨q, connectedComponentIn_subset _ _ hq⟩ :=
    ⟨Subtype.ext (by simp [c', hc.zero]), Subtype.ext (by simp [c', hc.one]), fun s hs t ht => by
      simp only [Subtype.dist_eq, c', projIcc_of_mem _ hs, projIcc_of_mem _ ht]
      exact hc.dist_eq s hs t ht⟩
  refine (isSegment_comp_of_local isHypBall_upperHalfSpace (f := fun x : Sing => D x) hc'
    fun t _ => ?_).2
  obtain ⟨Ψ, r, g, M⟩ := hax _ (c' t).2
  exact ⟨r, M.pos, fun x hx y hy => M.dist_map hx hy x.2 y.2⟩

/-- **A component develops onto a whole line**, that of the axis of each of its models. -/
theorem image_component [CompleteSpace X] {a : X} {Ψ : InfiniteCone → X} {r : ℝ}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (M : IsAxisModel D Sing a Ψ r g) :
    D '' connectedComponentIn Sing a = range fun t => g (toHalfSpace (axisPt t)) := by
  set K := connectedComponentIn Sing a
  set γ : ℝ → UpperHalfSpace := fun t => g (toHalfSpace (axisPt t))
  have hγ : ∀ s t, dist (γ s) (γ t) = |s - t| := fun s t => by
    rw [g.dist_eq, dist_toHalfSpace_axisPt]
  have hr := M.pos
  have haS : a ∈ Sing := M.map_center ▸ M.axisPt_mem_sing (by rwa [abs_zero])
  have haK : a ∈ K := mem_connectedComponentIn haS
  have hDa : D a = γ 0 := by
    rw [← M.map_center, M.map_eq _ (mem_ball_self hr)]
  have hsub : ∀ p ∈ K, D p ∈ range γ := fun p hp => by
    rcases lt_or_ge (dist a p) r with hlt | hge
    · obtain ⟨t, ht, rfl⟩ := M.exists_eq_axisPt (mem_ball'.2 hlt) (connectedComponentIn_subset _ _ hp)
      exact ⟨t, (M.map_eq _ (axisPt_mem_ball.2 ht)).symm⟩
    · set L := dist a p
      have hL : 0 < L := hr.trans_le hge
      obtain ⟨c, hc⟩ := exists_segment_of_forall hX a p
      have hτ : r / 2 / L ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hL).2 (by linarith)⟩
      have hu := segment_mapsTo_component hX hcl hax haK hp hc hτ
      have hau : dist a (c (r / 2 / L)) = r / 2 := by
        rw [hc.dist_left hτ, div_mul_cancel₀ _ hL.ne']
      obtain ⟨t, ht, htu⟩ := M.exists_eq_axisPt
        (mem_ball'.2 (by linarith : dist a (c (r / 2 / L)) < r)) (connectedComponentIn_subset _ _ hu)
      have htr : |t| = r / 2 := by
        rw [← hau, ← htu]
        conv_rhs => arg 1; rw [← M.map_center]
        rw [M.dist_axisPt (by rwa [abs_zero]) ht, zero_sub, abs_neg]
      have hDu : D (c (r / 2 / L)) = γ t := by
        rw [← htu, M.map_eq _ (axisPt_mem_ball.2 ht)]
      -- the point of the line at the same distances
      set s := t * (L / (r / 2))
      have hs : |s| = L ∧ |t - s| = L - r / 2 := by
        have h2 : 0 < r / 2 := half_pos hr
        refine ⟨?_, ?_⟩
        · rw [abs_mul, htr, abs_of_pos (div_pos hL h2), mul_div_cancel₀ _ h2.ne']
        · rw [show t - s = -(t * (L / (r / 2) - 1)) by simp only [s]; ring, abs_neg, abs_mul, htr,
            abs_of_nonneg (sub_nonneg.2 ((one_le_div h2).2 (by linarith))), mul_sub,
            mul_div_cancel₀ _ h2.ne', mul_one]
      have d1 : dist (D a) (D (c (r / 2 / L))) = r / 2 := by
        rw [dist_map_component hX hcl hax haK hu, hau]
      have d2 : dist (D (c (r / 2 / L))) (D p) = L - r / 2 := by
        rw [dist_map_component hX hcl hax hu hp, hc.dist_right hτ, sub_mul,
          div_mul_cancel₀ _ hL.ne', one_mul]
      have d3 : dist (D a) (D p) = L := dist_map_component hX hcl hax haK hp
      refine ⟨s, UpperHalfSpace.eq_of_between (z := D a) (u := D (c (r / 2 / L))) ?_ ?_ ?_ ?_⟩
      · intro e; rw [e, dist_self] at d1; linarith
      · rw [d1, hDu, hDa, hγ, hγ, hs.2, zero_sub, abs_neg, hs.1]
        ring
      · rw [d1, d2, d3]
        ring
      · rw [d2, hDu, hγ, hs.2]
  refine Subset.antisymm (image_subset_iff.2 hsub) ?_
  have hKc : IsClosed (D '' K) := by
    have : CompleteSpace K := (isClosed_component hcl a).completeSpace_coe
    rw [image_eq_range]
    exact (Isometry.of_dist_eq (f := fun x : K => D x) fun x y =>
      dist_map_component hX hcl hax x.2 y.2).isClosedEmbedding.isClosed_range
  have hγc : Continuous γ := (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [hγ, Real.dist_eq, NNReal.coe_one, one_mul]).continuous
  have hT : γ ⁻¹' (D '' K) = univ := by
    refine IsClopen.eq_univ ⟨hKc.preimage hγc, ?_⟩ ⟨0, a, haK, hDa⟩
    refine isOpen_iff_mem_nhds.2 fun s ⟨p, hp, hps⟩ => ?_
    obtain ⟨Ψ', r', g', M'⟩ := hax p (connectedComponentIn_subset _ _ hp)
    refine Metric.mem_nhds_iff.2 ⟨r', M'.pos, fun u hu => ?_⟩
    have hpK : ∀ w, |w| < r' → Ψ' (axisPt w) ∈ K := fun w hw => by
      rw [show K = connectedComponentIn Sing p from connectedComponentIn_eq hp]
      exact M'.mem_component (M'.image_eq.subset ⟨_, axisPt_mem_ball.2 hw, rfl⟩)
        (M'.axisPt_mem_sing hw)
    set δ := |u - s|
    have hδ : δ < r' := by rwa [mem_ball, Real.dist_eq] at hu
    obtain ⟨s₁, h₁⟩ := hsub _ (hpK δ (by rwa [abs_abs]))
    obtain ⟨s₂, h₂⟩ := hsub _ (hpK (-δ) (by rwa [abs_neg, abs_abs]))
    have hdist : ∀ w, |w| < r' → ∀ w', |w'| < r' →
        dist (D (Ψ' (axisPt w))) (D (Ψ' (axisPt w'))) = |w - w'| := fun w hw w' hw' => by
      rw [dist_map_component hX hcl hax (hpK w hw) (hpK w' hw'), M'.dist_axisPt hw hw']
    have e0 : D (Ψ' (axisPt 0)) = γ s := by rw [M'.map_center, hps]
    have hz : |(0 : ℝ)| < r' := by rw [abs_zero]; exact M'.pos
    have f1 := hdist δ (by rwa [abs_abs]) 0 hz
    have f2 := hdist (-δ) (by rwa [abs_neg, abs_abs]) 0 hz
    have f3 := hdist δ (by rwa [abs_abs]) (-δ) (by rwa [abs_neg, abs_abs])
    rw [e0, ← h₁, hγ] at f1
    rw [e0, ← h₂, hγ] at f2
    rw [← h₁, ← h₂, hγ, sub_neg_eq_add] at f3
    rw [sub_zero] at f1 f2
    rw [abs_abs] at f1
    rw [abs_neg, abs_abs] at f2
    have hδ0 : 0 ≤ δ := abs_nonneg _
    rw [abs_of_nonneg (add_nonneg hδ0 hδ0)] at f3
    rcases abs_eq hδ0 |>.1 f1 with a1 | a1 <;> rcases abs_eq hδ0 |>.1 f2 with a2 | a2 <;>
      rcases le_total s u with hsu | hsu
    all_goals
      rcases eq_or_ne u s with rfl | hne
      · exact ⟨p, hp, hps⟩
      first
      | (refine ⟨_, hpK δ (by rwa [abs_abs]), ?_⟩
         rw [← h₁]; congr 1
         first | (have := abs_of_nonneg (sub_nonneg.2 hsu); linarith) |
           (have := abs_of_nonpos (sub_nonpos.2 hsu); linarith))
      | (refine ⟨_, hpK (-δ) (by rwa [abs_neg, abs_abs]), ?_⟩
         rw [← h₂]; congr 1
         first | (have := abs_of_nonneg (sub_nonneg.2 hsu); linarith) |
           (have := abs_of_nonpos (sub_nonpos.2 hsu); linarith))
      | (exfalso
         rw [show s₁ - s₂ = 0 by linarith, abs_zero] at f3
         exact hne (sub_eq_zero.1 (abs_eq_zero.1 (by linarith : δ = 0))))
  rintro _ ⟨s, rfl⟩
  exact hT.symm.subset (mem_univ s)

omit hax in
/-- **The fixed points of a turn.**  An isometry that turns about every singular point it fixes
fixes exactly the component of each of them. -/
theorem fixedPoints_eq_component (m : X ≃ᵢ X) {a : X} (ha : a ∈ Sing) (hma : m a = a)
    (hturn : ∀ p ∈ Sing, m p = p → ∃ Ψ r g, IsAxisModel D Sing p Ψ r g ∧
      ∃ θ : ℝ, (∀ v, 0 < v.rad → shift θ v ≠ v) ∧
        ∀ v ∈ ball (axisPt 0) r, m (Ψ v) = Ψ (shift θ v)) :
    {x | m x = x} = connectedComponentIn Sing a := by
  set K := connectedComponentIn Sing a
  have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hK : ∀ p ∈ K, m p = p := by
    have hclopen : IsClopen {p : K | m (p : X) = p} := by
      refine ⟨isClosed_eq (m.continuous.comp continuous_subtype_val) continuous_subtype_val,
        isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
      obtain ⟨Ψ, r, g, M, θ, -, hm⟩ := hturn p (connectedComponentIn_subset _ _ p.2) hp
      filter_upwards [ball_mem_nhds p M.pos] with q hq
      obtain ⟨t, ht, hqt⟩ := M.exists_eq_axisPt (x := (q : X)) hq
        (connectedComponentIn_subset _ _ q.2)
      show m (q : X) = q
      rw [← hqt, hm _ (axisPt_mem_ball.2 ht), shift_axisPt]
    intro p hp
    exact ((hclopen.eq_univ ⟨⟨a, mem_connectedComponentIn ha⟩, hma⟩).symm.subset
      (mem_univ ⟨p, hp⟩) : _)
  refine Subset.antisymm (fun x hx => ?_) hK
  have hx : m x = x := hx
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX a x
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, m (c t) = c t := fun t ht => by
    refine (eq_of_dist_eq hX hc ht ?_ ?_).symm
    · conv_lhs => rw [← hma]
      rw [m.dist_eq, hc.dist_left ht]
    · conv_lhs => rw [← hx]
      rw [m.dist_eq, hc.dist_right ht]
  have key : Icc (0 : ℝ) 1 ⊆ c ⁻¹' K := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (show c 0 ∈ K by rw [hc.zero]; exact mem_connectedComponentIn ha) ?_
    · rw [inter_comm]
      exact hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_component hcl a)
    rintro t ⟨htK, ht⟩
    have htS := connectedComponentIn_subset _ _ htK
    obtain ⟨Ψ, r, g, M, θ, hθ, hm⟩ := hturn (c t) htS (hfix t (Ico_subset_Icc_self ht))
    have hcont : ContinuousWithinAt c (Icc 0 1) t := hc.continuousOn t (Ico_subset_Icc_self ht)
    have hnhds : c ⁻¹' ball (c t) r ∈ 𝓝[>] t := by
      have h := nhdsWithin_mono t (show Ioo t 1 ⊆ Icc 0 1 from fun u hu =>
        ⟨ht.1.trans hu.1.le, hu.2.le⟩) (hcont (ball_mem_nhds (c t) M.pos))
      rwa [nhdsWithin_Ioo_eq_nhdsGT ht.2] at h
    filter_upwards [hnhds, Ioo_mem_nhdsGT ht.2] with u hu hu'
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu'.1.le, hu'.2.le⟩
    obtain ⟨v, hv, hvu⟩ := M.image_eq.symm.subset hu
    have h1 := hm v hv
    rw [hvu, hfix u hu01, ← hvu] at h1
    have hv' : shift θ v ∈ ball (axisPt 0) r := by rw [mem_ball, dist_shift_axisPt]; exact hv
    have hd := M.dist_eq _ hv _ hv'
    rw [← h1, dist_self] at hd
    have hrad : v.rad = 0 := by
      by_contra hne
      exact hθ v (lt_of_le_of_ne v.rad_nonneg (Ne.symm hne)) (dist_eq_zero.1 hd.symm).symm
    show c u ∈ K
    rw [← hvu, show K = connectedComponentIn Sing (c t) from connectedComponentIn_eq htK]
    exact M.mem_component (M.image_eq.subset ⟨v, hv, rfl⟩) ((M.mem_sing_iff v hv).2 hrad)
  exact hc.one ▸ key (right_mem_Icc.2 zero_le_one)

end Branched

end Hyperbolic
