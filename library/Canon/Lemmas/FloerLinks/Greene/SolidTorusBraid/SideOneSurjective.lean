/-
The surface off the knot of a one bridge braid carries the group of the first handlebody.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOne
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideTwo

/-!
# The surface off the knot and the first handlebody

The closing piece of the loops over the tunnel is homotopic in the first side to the way through
the middle of the tunnel, so a loop made of a strip and this piece is a seam path.  The strips
give the turns `b`, `b - a` and `b - t` with `q a - n t = 1`, and seam paths of these turns
generate.

## Main results

* `surjective_sideOne`: the surface off the knot carries the fundamental group of the first side.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ} {hw : 0 < w} {hn : 0 < n}

/-! ### Angles and turns along paths of the first side -/

/-- The path `l` gives the angle and the turn along `γ`. -/
def IsLifted {P Q : ↥sideOne} {p q : ℝ × ℝ} (γ : Path P Q) (l : Path p q) : Prop :=
  ∀ t, (γ t).1 = surfacePoint (l t).1 (l t).2

/-- The path stays off the hole except at most at its ends. -/
def IsOffHole {p q : ℝ × ℝ} (l : Path p q) : Prop :=
  ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < holeFn (l t).1 (l t).2

/-- Composite paths have the composite lifts. -/
theorem IsLifted.trans {P Q R : ↥sideOne} {p q r : ℝ × ℝ} {γ : Path P Q} {δ : Path Q R}
    {l : Path p q} {m : Path q r} (h : IsLifted γ l) (h' : IsLifted δ m) :
    IsLifted (γ.trans δ) (l.trans m) := fun t => by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

/-- Reversed paths have the reversed lifts. -/
theorem IsLifted.symm {P Q : ↥sideOne} {p q : ℝ × ℝ} {γ : Path P Q} {l : Path p q}
    (h : IsLifted γ l) : IsLifted γ.symm l.symm := fun _ => h _

/-- Renaming the ends of a lift keeps it a lift. -/
theorem IsLifted.cast {P Q : ↥sideOne} {p q p' q' : ℝ × ℝ} {γ : Path P Q} {l : Path p q}
    (h : IsLifted γ l) (hp : p' = p) (hq : q' = q) : IsLifted γ (l.cast hp hq) := h

/-- A lift moved by whole turns. -/
def moveLift {p q : ℝ × ℝ} (l : Path p q) (N d : ℤ) :
    Path ((p.1 + 2 * Real.pi * N, p.2 + d) : ℝ × ℝ) (q.1 + 2 * Real.pi * N, q.2 + d) where
  toFun t := ((l t).1 + 2 * Real.pi * N, (l t).2 + d)
  continuous_toFun := ((continuous_fst.comp l.continuous).add continuous_const).prodMk
    ((continuous_snd.comp l.continuous).add continuous_const)
  source' := by simp
  target' := by simp

/-- The lift may be moved by whole turns. -/
theorem IsLifted.shift {P Q : ↥sideOne} {p q : ℝ × ℝ} {γ : Path P Q} {l : Path p q}
    (h : IsLifted γ l) (N d : ℤ) : IsLifted γ (moveLift l N d) := fun t => by
  rw [h t]
  show surfacePoint _ _ = surfacePoint ((l t).1 + 2 * Real.pi * N) ((l t).2 + d)
  have hc : Real.cos ((l t).1 + 2 * Real.pi * N) = Real.cos (l t).1 := by
    rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
  refine surfacePoint_eq_iff.2 ⟨?_, hc.symm, -d, by push_cast; ring⟩
  rw [surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, heightFactor_congr hc,
    holeFn_congr hc, mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi]

/-- Renaming the ends keeps a path off the hole. -/
theorem IsOffHole.cast {p q p' q' : ℝ × ℝ} {l : Path p q}
    (h : IsOffHole l) (hp : p' = p) (hq : q' = q) : IsOffHole (l.cast hp hq) := h

/-- A composite is off the hole if its middle point is. -/
theorem IsOffHole.trans {p q r : ℝ × ℝ} {l : Path p q} {m : Path q r} (h : IsOffHole l)
    (h' : IsOffHole m) (hq : 0 < holeFn q.1 q.2) : IsOffHole (l.trans m) := fun t t0 t1 => by
  rw [Path.trans_apply]
  split_ifs with hh
  · rcases hh.lt_or_eq with hlt | he
    · exact h _ (by show 0 < 2 * (t : ℝ); linarith) (by show 2 * (t : ℝ) < 1; linarith)
    · rw [show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (by show 2 * (t : ℝ) = 1; linarith),
        l.target]
      exact hq
  · exact h' _ (by show 0 < 2 * (t : ℝ) - 1; linarith [not_le.1 hh])
      (by show 2 * (t : ℝ) - 1 < 1; linarith)

/-- Moving by whole turns keeps a path off the hole. -/
theorem IsOffHole.shift {p q : ℝ × ℝ} {l : Path p q} (h : IsOffHole l) (N d : ℤ) :
    IsOffHole (moveLift l N d) :=
  fun t t0 t1 => by
    show 0 < holeFn ((l t).1 + 2 * Real.pi * N) ((l t).2 + d)
    rw [holeFn_add_intCast, holeFn_congr (a' := (l t).1) (by
      rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi])]
    exact h t t0 t1

/-- A reversed path is off the hole as well. -/
theorem IsOffHole.symm {p q : ℝ × ℝ} {l : Path p q} (h : IsOffHole l) : IsOffHole l.symm :=
  fun t t0 t1 => h _ (by show 0 < 1 - (t : ℝ); linarith) (by show 1 - (t : ℝ) < 1; linarith)

/-- The class of a loop at the middle of the tunnel lifted off the hole. -/
theorem sideOneHom_of_lift
    {γ : Path (⟨seamPoint, seamPoint_mem⟩ : sideOne) ⟨seamPoint, seamPoint_mem⟩} {N d : ℤ}
    {l : Path ((-seamAngle, 0) : ℝ × ℝ) (seamAngle + 2 * Real.pi * N, (d : ℝ))}
    (hl : IsLifted γ l) (ho : IsOffHole l) :
    sideOneHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = seamWord N := by
  have hpi := Real.two_pi_pos
  have h : IsSeamPath (fun t => (l.extend (t / (2 * Real.pi))).1)
      (fun t => (l.extend (t / (2 * Real.pi))).2) N d := by
    refine ⟨continuous_fst.comp (l.continuous_extend.comp (by fun_prop)),
      continuous_snd.comp (l.continuous_extend.comp (by fun_prop)), by simp,
      by simp, by simp, by simp, fun t ht => ?_⟩
    have hI : t / (2 * Real.pi) ∈ I := ⟨div_nonneg ht.1.le hpi.le, (div_le_one hpi).2 ht.2.le⟩
    rw [Path.extend_apply l hI]
    exact ho _ (div_pos ht.1 hpi) ((div_lt_one hpi).2 ht.2)
  rw [show γ = seamLoop h from Path.ext (funext fun t => Subtype.ext (by
    rw [hl t]
    show _ = surfacePoint (l.extend (2 * Real.pi * t / (2 * Real.pi))).1
      (l.extend (2 * Real.pi * t / (2 * Real.pi))).2
    rw [mul_div_cancel_left₀ _ hpi.ne', Path.extend_apply l t.2]))]
  exact sideOneHom_seamLoop h

/-! ### The pieces on the first side -/

/-- The surface off the knot lies in the first side. -/
theorem frontier_diff_subset_sideOne :
    frontier sideTwo \ (braidKnot hw hn a).carrier ⊆ sideOne := fun _ h =>
  isSmoothHandlebody_sideOne.isCompact.isClosed.frontier_subset (frontier_sideTwo ▸ h.1)

/-- The surface off the knot in the first side. -/
def offInclOne (hw : 0 < w) (hn : 0 < n) (a : ℤ) : C(OffKnot hw hn a, ↥sideOne) :=
  ⟨Set.inclusion frontier_diff_subset_sideOne,
    continuous_inclusion frontier_diff_subset_sideOne⟩

/-- The angle and turn along a curve, as a path. -/
def curveLift (A X : ℝ → ℝ) (hA : Continuous A) (hX : Continuous X) (L : ℝ) :
    Path ((A 0, X 0) : ℝ × ℝ) (A L, X L) where
  toFun t := (A (t * L), X (t * L))
  continuous_toFun := (hA.comp (by fun_prop)).prodMk (hX.comp (by fun_prop))
  source' := by simp
  target' := by simp

/-- A curve given by angle and turn is its own lift. -/
theorem isLifted_offPath {A X : ℝ → ℝ} {hA : Continuous A} {hX : Continuous X} {L : ℝ}
    {hL : 0 ≤ L} {h : ∀ s ∈ Icc 0 L, surfacePoint (A s) (X s) ∈
      frontier sideOne \ (braidKnot hw hn a).carrier} {P Q : OffKnot hw hn a}
    {hP : P.1 = surfacePoint (A 0) (X 0)} {hQ : Q.1 = surfacePoint (A L) (X L)} :
    IsLifted ((offPath A X hA hX hL h hP hQ).map (offInclOne hw hn a).continuous)
      (curveLift A X hA hX L) := fun t => by
  show ((offPath A X hA hX hL h hP hQ) t).1 = _
  rw [offPath, Path.cast_coe, pathOn_apply, mul_zero, zero_add,
    offCurve_apply (⟨mul_nonneg t.2.1 hL, mul_le_of_le_one_left hL t.2.2⟩ : _ ∈ Icc 0 L)]
  rfl

/-- The side arcs are off the hole. -/
theorem holeFn_arc_pos {s : ℝ} {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    0 < holeFn (arcAngle sg s) (arcTurn sg s) := by
  have hX : max 0 (min (1 / 4) (min s (1 - s))) ≤ 1 / 4 :=
    max_le (by norm_num) (min_le_left _ _)
  have hX0 : 0 ≤ max 0 (min (1 / 4) (min s (1 - s))) := le_max_left _ _
  rcases le_or_gt s (1 / 4) with h1 | h1
  · refine holeFn_pos_of_radius (Or.inl (meridRadius_lt_lowEnd ?_)) _
    rw [arcAngle, bend_of_nonpos (by linarith), zero_mul, add_zero]
    rcases hsg with rfl | rfl <;> simpa using cos_lowAngle_lt
  rcases le_or_gt (3 / 4) s with h2 | h2
  · refine holeFn_pos_of_radius (Or.inr (one_lt_outerRadius ?_ 0).1) _
    rw [arcAngle, bend_of_le (by linarith), one_mul, add_sub_cancel]
    rcases hsg with rfl | rfl
    · rw [one_mul]; exact cos_half
    · rw [neg_one_mul, Real.cos_neg]; exact cos_half
  · refine holeFn_pos_of_cos_nonpos (le_of_eq ?_)
    rw [arcTurn, min_eq_left (le_min h1.le (by linarith)), max_eq_right (by norm_num)]
    rcases hsg with rfl | rfl
    · rw [show 2 * Real.pi * (1 * (1 / 4)) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · rw [show 2 * Real.pi * (-1 * (1 / 4)) = -(Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two]

/-- The foot paths leave the seam at once and stay off the hole. -/
theorem foot_mem {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (s : I) :
    0 ≤ holeFn (sg * ((1 - (s : ℝ)) * seamAngle + s * lowAngle)) 0 ∧
      (0 < (s : ℝ) → 0 < holeFn (sg * ((1 - (s : ℝ)) * seamAngle + s * lowAngle)) 0) := by
  have hc : Real.cos (sg * ((1 - (s : ℝ)) * seamAngle + s * lowAngle)) =
      Real.cos ((1 - (s : ℝ)) * seamAngle + s * lowAngle) := by
    rcases hsg with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  rw [holeFn_congr hc]
  obtain ⟨s1, s2⟩ := seamAngle_bounds
  have hpos : 0 < (s : ℝ) → 0 < holeFn ((1 - (s : ℝ)) * seamAngle + s * lowAngle) 0 := fun h0 => by
    refine holeFn_pos_of_radius (Or.inl (meridRadius_lt_lowEnd ?_)) 0
    rw [← cos_seamAngle]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) ?_ ?_ <;>
      nlinarith [s.2.2, lowAngle_bounds.2, show lowAngle = seamAngle + 1 / 8 from rfl]
  refine ⟨?_, hpos⟩
  rcases s.2.1.eq_or_lt with h0 | h0
  · rw [← h0, sub_zero, one_mul, zero_mul, add_zero,
      holeFn_seam ((meridRadius_eq_lowEnd_iff _).2 cos_seamAngle)]
    simp
  · exact (hpos h0).le

/-- The way from the middle of the tunnel to a side of the feet. -/
def footPath (hw : 0 < w) (hn : 0 < n) (a : ℤ) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    Path (⟨seamPoint, seamPoint_mem⟩ : sideOne)
      (offInclOne hw hn a (offPoint hw hn a (sg * lowAngle) (lowEnd_mem hw hn hsg))) where
  toFun s := ⟨surfacePoint (sg * ((1 - (s : ℝ)) * seamAngle + s * lowAngle)) 0,
    surfacePoint_mem_sideOne (foot_mem hsg s).1⟩
  continuous_toFun := (continuous_surfacePoint.comp (f := fun s : I =>
    (sg * ((1 - (s : ℝ)) * seamAngle + s * lowAngle), (0 : ℝ))) (by fun_prop)).subtype_mk _
  source' := Subtype.ext (by
    have e := surfacePoint_seam 0 0
    rw [Int.cast_zero, mul_zero, add_zero, add_zero] at e
    show surfacePoint (sg * ((1 - ((0 : I) : ℝ)) * seamAngle + (0 : I) * lowAngle)) 0 = seamPoint
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rcases hsg with rfl | rfl
    · rw [one_mul]; exact e.2
    · rw [neg_one_mul]; exact e.1)
  target' := Subtype.ext (by
    show surfacePoint (sg * ((1 - ((1 : I) : ℝ)) * seamAngle + (1 : I) * lowAngle)) 0 =
      surfacePoint (sg * lowAngle) 0
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul])

/-- The straight lift of a foot path. -/
def footLift (sg : ℝ) : Path ((sg * seamAngle, 0) : ℝ × ℝ) (sg * lowAngle, 0) where
  toFun s := (sg * ((1 - (s : ℝ)) * seamAngle + s * lowAngle), 0)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A foot path has the straight lift. -/
theorem footPath_lifted {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    IsLifted (footPath hw hn a hsg) (footLift sg) := fun _ => rfl

/-- The lift of a foot path is off the hole. -/
theorem footLift_offHole {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) : IsOffHole (footLift sg) :=
  fun t t0 _ => (foot_mem hsg t).2 t0

/-! ### The closing piece -/

/-- The far end of the hole in the plane of the first side. -/
def rimLevel : ℝ := (surfaceNorm (rimPathAngle 1 1) 0)⁻¹ * axial (rimPathAngle 1 1)

/-- The far end of the hole is on the axis, inside the middle interval. -/
theorem rim_value :
    surfaceHeight (rimPathAngle 1 1) 0 = 0 ∧ -(1 / 2) < rimLevel ∧ rimLevel < 1 / 2 := by
  have hc : Real.cos (rimPathAngle 1 1) = Real.cos rimAngle := by simp [rimPathAngle]
  have hR : meridRadius (rimPathAngle 1 1) = highEnd :=
    (meridRadius_congr hc).trans rimAngle_spec.1
  have hh : surfaceHeight (rimPathAngle 1 1) 0 = 0 := by
    rw [surfaceHeight, holeFn, hR, sub_self, mul_zero, mul_zero, Real.cos_zero, sub_self,
      mul_zero, add_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨c1, c2⟩ := holeCentre_bounds
  obtain ⟨e1, e2⟩ := highEnd_bounds
  obtain ⟨s1, s2⟩ := slope_bounds
  have hax : 0 ≤ axial (rimPathAngle 1 1) ∧ axial (rimPathAngle 1 1) ≤ 9 / 20 := by
    have hd := denom_meridRadius_pos (rimPathAngle 1 1)
    rw [axial, hR]
    rw [hR] at hd
    refine ⟨div_nonneg (by nlinarith) hd.le, ?_⟩
    rw [div_le_iff₀ hd, denom, offset]
    have h1 : highEnd ^ 2 ≤ 7921 / 10000 := by nlinarith
    have h2 : 632 / 1000 ≤ holeCentre ^ 2 := by nlinarith
    have h3 : (2 / 10 : ℝ) * (2 / 10) ≤ -TunnelOne.slope * (1 - highEnd ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hN : 1 ≤ surfaceNorm (rimPathAngle 1 1) 0 := by
    refine Real.one_le_sqrt.2 ?_
    nlinarith [sq_nonneg (surfaceHeight (rimPathAngle 1 1) 0)]
  refine ⟨hh, ?_, ?_⟩ <;> rw [rimLevel, inv_mul_eq_div]
  · have : 0 ≤ axial (rimPathAngle 1 1) / surfaceNorm (rimPathAngle 1 1) 0 :=
      div_nonneg hax.1 (by linarith)
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- A loop through a second path is the product of the two loops it makes. -/
theorem loop_split {Y : Type*} [TopologicalSpace Y] {x y z : Y} (p : Path x y) (X : Path y z)
    (e : Path x z) (C : Path z y) :
    ((p.trans (X.trans C)).trans p.symm).Homotopic
      (((p.trans X).trans e.symm).trans ((e.trans C).trans p.symm)) := by
  refine Path.Homotopic.Quotient.exact ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk e).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable (h : IsBraidData w a n)
include h

/-- The closing piece, from the far side of the feet to the near side. -/
def closing : Path (lowRight h.pos h.period_pos a) (lowLeft h.pos h.period_pos a) :=
  (sideArc h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).trans (tunnelBack h)

/-- **The closing piece is homotopic to the way through the middle of the tunnel.** -/
theorem sideOneHom_closing :
    sideOneHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((footPath h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).trans
        ((closing h).map (offInclOne h.pos h.period_pos a).continuous)).trans
          (footPath h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).symm))) =
      1 := by
  set i := offInclOne h.pos h.period_pos a
  let half : ∀ {sg : ℝ}, (sg = 1 ∨ sg = -1) →
      Path (⟨seamPoint, seamPoint_mem⟩ : sideOne) (i (rimEnd h.pos h.period_pos a)) :=
    fun {sg} hsg => ((footPath h.pos h.period_pos a hsg).trans
      ((sideArc h.pos h.period_pos a hsg).map i.continuous)).trans
        ((rimArc h.pos h.period_pos a hsg).map i.continuous)
  set up := half (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  set down := half (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  have hsplit : (((footPath h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).trans
      ((closing h).map i.continuous)).trans
        (footPath h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).symm).Homotopic
      (up.trans down.symm) := by
    refine Path.Homotopic.Quotient.exact ?_
    simp only [up, down, half, closing, tunnelBack, Path.map_trans, ← Path.map_symm,
      Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  -- The two halves are above and below the real line, and meet it in the middle interval.
  have hsgn : ∀ {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (t : I),
      sideOneMap (half hsg t) ∈ halfPants sg := by
    intro sg hsg t
    have hpt : ∀ {b x : ℝ}, 0 ≤ sg * Real.sin b →
        ∀ hm : surfacePoint b x ∈ sideOne,
          sideOneMap ⟨surfacePoint b x, hm⟩ ∈ halfPants sg := by
      intro b x hb hm
      show 0 ≤ sg * ((surfacePoint b x).1 0)
      rw [(surfacePoint_coords b x).1, surfaceHeight]
      have := (surfaceNorm_pos b x).le
      calc (0 : ℝ) ≤ (surfaceNorm b x)⁻¹ * (√(heightFactor b x) * √(holeFn b x)) *
            (sg * Real.sin b) := by positivity
        _ = _ := by ring
    have hsin : ∀ {e : ℝ}, 0 ≤ e → e ≤ Real.pi → 0 ≤ sg * Real.sin (sg * e) := by
      intro e he0 he1
      have := Real.sin_nonneg_of_nonneg_of_le_pi he0 he1
      rcases hsg with rfl | rfl <;> simpa using this
    obtain ⟨l1, l2⟩ := lowAngle_bounds
    obtain ⟨s1, s2⟩ := seamAngle_bounds
    have hmem : Set.range (half hsg) ⊆ sideOneMap ⁻¹' halfPants sg := by
      simp only [half, Path.trans_range]
      rintro _ ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
      · exact hpt (hsin (by nlinarith [u.2.1, u.2.2]) (by nlinarith [u.2.1, u.2.2])) _
      · have hb := bend_mem (((u : ℝ) * 1 - 1 / 4) / 6)
        have e : (sideArc h.pos h.period_pos a hsg).map i.continuous u =
            ⟨surfacePoint (arcAngle sg (u * 1)) (arcTurn sg (u * 1)),
              surfacePoint_mem_sideOne (holeFn_arc_pos hsg).le⟩ :=
          Subtype.ext (isLifted_offPath u)
        show sideOneMap _ ∈ halfPants sg
        rw [e]
        exact hpt (hsin (by nlinarith [hb.1, hb.2]) (by nlinarith [hb.1, hb.2])) _
      · obtain ⟨r0, r1, r2, -⟩ := rimAngle_spec
        have e : ((rimArc h.pos h.period_pos a hsg).map i.continuous u).1 =
            surfacePoint (rimPathAngle sg (u * 1)) 0 := isLifted_offPath u
        show sideOneMap _ ∈ halfPants sg
        rw [show (rimArc h.pos h.period_pos a hsg).map i.continuous u =
          ⟨surfacePoint (rimPathAngle sg (u * 1)) 0, e ▸ Subtype.coe_prop _⟩ from Subtype.ext e]
        exact hpt (hsin (by nlinarith [u.2.1, u.2.2]) (by nlinarith [u.2.1, u.2.2])) _
    exact hmem ⟨t, rfl⟩
  obtain ⟨rh, r0, r1⟩ := rim_value
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  have hrim : (sideOneMap (i (rimEnd h.pos h.period_pos a)) : ℂ) = planeValue 0 rimLevel := by
    show planeValue ((surfacePoint (rimPathAngle 1 1) 0).1 0)
      ((surfacePoint (rimPathAngle 1 1) 0).1 1) = _
    obtain ⟨e0, e1, -, -⟩ := surfacePoint_coords (rimPathAngle 1 1) 0
    rw [e0, e1, rh, mul_zero, rimLevel]
  have hlevel : ∀ s : I, planeValue 0 ((1 - (s : ℝ)) * seamLevel + s * rimLevel) ∈
      twicePuncturedPlane := fun s => planeValue_mem fun _ => by
    have : -(1 / 2) < (1 - (s : ℝ)) * seamLevel + s * rimLevel ∧
        (1 - (s : ℝ)) * seamLevel + s * rimLevel < 1 / 2 := by
      rcases s.2.1.eq_or_lt with h0 | h0
      · rw [← h0]; constructor <;> linarith
      · constructor <;> nlinarith [s.2.2]
    intro he
    nlinarith
  let mid : Path (sideOneMap ⟨seamPoint, seamPoint_mem⟩)
      (sideOneMap (i (rimEnd h.pos h.period_pos a))) :=
    { toFun := fun s => ⟨_, hlevel s⟩
      continuous_toFun := (continuous_planeValue.comp (f := fun s : I =>
        ((0 : ℝ), (1 - (s : ℝ)) * seamLevel + s * rimLevel)) (by fun_prop)).subtype_mk hlevel
      source' := Subtype.ext (by rw [sideOneMap_seamPoint]; simp [planeValue_seam, pantsBase])
      target' := Subtype.ext (by rw [hrim]; simp) }
  have hmid : ∀ (sg : ℝ) (t : I), mid t ∈ halfPants sg := fun sg t => le_of_eq (mul_zero sg).symm
  have hhalf : ∀ {sg : ℝ} (hsg : sg = 1 ∨ sg = -1),
      ((half hsg).map sideOneMap.continuous).Homotopic mid := fun {sg} hsg => by
    have := simplyConnectedSpace_halfPants (show sg ≠ 0 by rcases hsg with rfl | rfl <;> norm_num)
    exact homotopic_of_mem (S := halfPants sg) _ _ (hsgn hsg) (hmid sg)
  have hnull : ((up.trans down.symm).map sideOneMap.continuous).Homotopic
      (mid.trans mid.symm) := by
    rw [Path.map_trans, ← Path.map_symm]
    exact (hhalf (Or.inl rfl)).hcomp (Path.Homotopic.symm₂ (hhalf (Or.inr rfl)))
  rw [sideOneHom, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    ← map_one pantsEquiv.toMonoidHom]
  refine congrArg pantsEquiv.toMonoidHom ?_
  show (Path.Homotopic.Quotient.mk _).cast _ _ = Path.Homotopic.Quotient.refl _
  rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_refl]
  refine Quotient.sound ((Path.Homotopic.pathCast
    ((hsplit.map sideOneMap).trans (hnull.trans ⟨(Path.Homotopy.reflTransSymm mid).symm⟩))
      _ _).trans ?_)
  convert Path.Homotopic.refl (Path.refl pantsBase) using 2
  exact Path.ext (funext fun _ => sideOneMap_seamPoint)

/-- The class in the first side of a loop at the near side of the feet. -/
def loopWord (γ : Path (lowLeft h.pos h.period_pos a) (lowLeft h.pos h.period_pos a)) :
    FreeGroup (Fin 2) :=
  sideOneHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((footPath h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).trans
      (γ.map (offInclOne h.pos h.period_pos a).continuous)).trans
        (footPath h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).symm)))

/-- A path between the two sides of the feet with a lift gives a loop with the class of its
turns. -/
theorem exists_loop_of_lift
    {X : Path (lowLeft h.pos h.period_pos a) (lowRight h.pos h.period_pos a)} {N d : ℤ}
    {l : Path ((-1 * lowAngle, 0) : ℝ × ℝ) (1 * lowAngle + 2 * Real.pi * N, 0 + (d : ℝ))}
    (hl : IsLifted (X.map (offInclOne h.pos h.period_pos a).continuous) l) (ho : IsOffHole l) :
    ∃ γ, loopWord h γ = seamWord N := by
  refine ⟨X.trans (closing h), ?_⟩
  rw [loopWord, Path.map_trans]
  refine (congrArg (fun c => sideOneHom (FundamentalGroup.fromPath c)) (Quotient.sound
    (loop_split _ _ (footPath h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1))
      _))).trans ?_
  show sideOneHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((footPath h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).trans
        ((closing h).map (offInclOne h.pos h.period_pos a).continuous)).trans
          (footPath h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).symm)) *
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((footPath h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).trans
        (X.map (offInclOne h.pos h.period_pos a).continuous)).trans
          (footPath h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).symm))) = _
  rw [map_mul, sideOneHom_closing h, one_mul]
  refine sideOneHom_of_lift (N := N) (d := d) (l := ((((footLift (-1)).trans l).trans
    (moveLift (footLift 1) N d).symm).cast
      (by simp) (by simp))) ?_ ?_
  · exact ((footPath_lifted (Or.inr rfl)).trans hl).trans
      ((footPath_lifted (Or.inl rfl)).shift N d).symm
  · have hlow : ∀ b : ℝ, Real.cos b = Real.cos lowAngle → ∀ x, 0 < holeFn b x := fun b hb x =>
      holeFn_pos_of_radius (Or.inl (meridRadius_lt_lowEnd (hb ▸ cos_lowAngle_lt))) x
    exact ((footLift_offHole (Or.inr rfl)).trans ho (hlow _ (by simp) _)).trans
      ((footLift_offHole (Or.inl rfl)).shift N d).symm
      (hlow _ (by rw [one_mul, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]) _)

omit h in
/-- A strip is off the hole. -/
theorem offHole_strip {u v c₀ c₁ : ℝ} {m : ℕ} (hs : IsStrip w a n u v m c₀ c₁) :
    IsOffHole (curveLift (stripAngle w a n u v m c₀ c₁) id (continuous_stripAngle _ _ _ _ _)
      continuous_id m) := fun t _ _ =>
  hs.holeFn_pos (mul_nonneg t.2.1 (Nat.cast_nonneg m))
    (mul_le_of_le_one_left (Nat.cast_nonneg m) t.2.2)

omit h in
/-- The end angle of a strip. -/
theorem stripAngle_end {u v c₀ c₁ : ℝ} {m : ℕ} (hs : IsStrip w a n u v m c₀ c₁) {M : ℤ}
    (hM : u + v + m * braidSlope w a n = w * braidSlope w a n + M) :
    stripAngle w a n u v m c₀ c₁ m = -c₁ + 2 * Real.pi * (longitudeTurns w a n + M) := by
  have hL : (1 : ℝ) ≤ m := by exact_mod_cast hs.pos
  obtain ⟨hδ0, hδ1⟩ := endPlace_mem (a := a) hs.pos_width hs.pos_period
  rw [stripAngle, bend_of_le (by linarith), bend_of_le (by linarith),
    parallelAngle_flat (i := (m : ℤ)) (by simp), ← floor_mul_braidSlope hs.pos_width hs.pos_period,
    show u + ((m : ℤ) : ℝ) * braidSlope w a n =
      endPlace w a n - v + ((⌊(w : ℝ) * braidSlope w a n⌋ + M : ℤ) : ℝ) by
      simp only [endPlace, Int.fract]; push_cast; linarith,
    turnAngle_add_int, turnAngle_reflect hδ0 hδ1]
  push_cast
  ring

omit h in
/-- The lift of a strip. -/
def stripLift {u v c₀ c₁ : ℝ} {m : ℕ} (hs : IsStrip w a n u v m c₀ c₁) {M : ℤ}
    (hM : u + v + m * braidSlope w a n = w * braidSlope w a n + M) :
    Path ((c₀, 0) : ℝ × ℝ) (-c₁ + 2 * Real.pi * (longitudeTurns w a n + M), m) :=
  (curveLift (stripAngle w a n u v m c₀ c₁) id (continuous_stripAngle _ _ _ _ _) continuous_id
    m).cast (Prod.ext (offCurve_strip_zero hs).symm rfl)
      (Prod.ext (stripAngle_end hs hM).symm rfl)

omit h in
/-- The lift of a side arc. -/
def arcLift (sg : ℝ) : Path ((sg * lowAngle, 0) : ℝ × ℝ) (sg * (1 / 2), 0) :=
  (curveLift (arcAngle sg) (arcTurn sg) (continuous_arcAngle sg) (continuous_arcTurn sg) 1).cast
    (Prod.ext (arc_ends sg).1.symm (arc_ends sg).2.2.1.symm)
    (Prod.ext (arc_ends sg).2.1.symm (arc_ends sg).2.2.2.symm)

omit h in
/-- The lift of the way below the hole. -/
def bottomLift : Path ((2 * Real.pi - lowAngle, 0) : ℝ × ℝ) (lowAngle, 0) :=
  (curveLift (fun s => (1 - s) * (2 * Real.pi - lowAngle) + s * lowAngle) (fun _ => 0)
    (by fun_prop) continuous_const 1).cast (Prod.ext (by ring) rfl) (Prod.ext (by ring) rfl)

omit h in
/-- A side arc has its lift. -/
theorem isLifted_sideArc {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    IsLifted ((sideArc hw hn a hsg).map (offInclOne hw hn a).continuous) (arcLift sg) := fun t =>
  isLifted_offPath t

omit h in
/-- The way below the hole has its lift. -/
theorem isLifted_bottomArc {hnw : n = w} {hco : IsCoprime a (n : ℤ)} :
    IsLifted ((bottomArc hw hn hnw hco).map (offInclOne hw hn a).continuous) bottomLift := by
  unfold bottomArc
  exact fun t => isLifted_offPath t

omit h in
/-- The lift of a side arc is off the hole. -/
theorem offHole_arc {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) : IsOffHole (arcLift sg) :=
  fun _ _ _ => holeFn_arc_pos hsg

omit h in
/-- The lift of the way below the hole is off the hole. -/
theorem offHole_bottom : IsOffHole bottomLift := fun t t0 t1 => by
  obtain ⟨l1, l2⟩ := lowAngle_bounds
  refine holeFn_pos_of_radius (Or.inl (meridRadius_lt_lowEnd ?_)) _
  show Real.cos ((1 - (t : ℝ) * 1) * (2 * Real.pi - lowAngle) + t * 1 * lowAngle) < seamCos
  refine lt_of_le_of_lt ?_ cos_lowAngle_lt
  rcases le_or_gt ((1 - (t : ℝ) * 1) * (2 * Real.pi - lowAngle) + t * 1 * lowAngle)
    Real.pi with hle | hle
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle (by nlinarith)
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by nlinarith)

/-- A crossing ahead of the start, with its whole turns. -/
theorem exists_ahead : ∃ (q : ℕ) (t : ℤ), q < w ∧ w ≤ q + n ∧ (q : ℤ) * a - 1 = n * t := by
  obtain ⟨x, y, hxy⟩ := h.coprime
  have hn : (n : ℤ) ≠ 0 := by have := h.period_pos; omega
  have hq := h.period_le
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (x - (w - n : ℕ)) hn)
  have hlt := Int.emod_lt_of_pos (x - (w - n : ℕ)) (show (0 : ℤ) < n by omega)
  rw [hj] at hlt
  refine ⟨w - n + j, -(y + a * ((x - (w - n : ℕ)) / n)), by omega, by omega, ?_⟩
  have e := Int.mul_ediv_add_emod (x - (w - n : ℕ)) n
  rw [hj] at e
  push_cast
  linear_combination a * e + hxy

omit h in
/-- A strip path has the lift of its strip. -/
theorem isLifted_stripPath {u v c₀ c₁ : ℝ} {m : ℕ} (hs : IsStrip w a n u v m c₀ c₁) {M : ℤ}
    (hM : u + v + m * braidSlope w a n = w * braidSlope w a n + M)
    {P Q : OffKnot hs.pos_width hs.pos_period a} (hP : P.1 = surfacePoint c₀ 0)
    (hQ : Q.1 = surfacePoint (-c₁) 0) :
    IsLifted ((stripPath hs hP hQ).map (offInclOne hs.pos_width hs.pos_period a).continuous)
      (stripLift hs hM) := by
  unfold stripPath
  exact fun t => isLifted_offPath t

omit h in
/-- The lift of a strip is off the hole. -/
theorem offHole_stripLift {u v c₀ c₁ : ℝ} {m : ℕ} (hs : IsStrip w a n u v m c₀ c₁) {M : ℤ}
    (hM : u + v + m * braidSlope w a n = w * braidSlope w a n + M) :
    IsOffHole (stripLift hs hM) :=
  fun t t0 t1 => offHole_strip hs t t0 t1

omit h in
/-- The far side of the feet is off the hole. -/
theorem holeFn_half (N : ℤ) (x : ℝ) : 0 < holeFn (1 / 2 + 2 * Real.pi * N) x :=
  holeFn_pos_of_radius (Or.inr (one_lt_outerRadius (by
    rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]; exact cos_half) 0).1) x

/-- The loop of the push-off has the turns of the segment. -/
theorem exists_loop_push : ∃ γ, loopWord h γ = seamWord (longitudeTurns w a n) := by
  have hs := isStrip_push h.period_pos h.period_le h.coprime
  have hM : -nearPlace w + nearPlace w + (w : ℝ) * braidSlope w a n =
      w * braidSlope w a n + ((0 : ℤ) : ℝ) := by simp
  have hP : (lowLeft h.pos h.period_pos a).1 = surfacePoint (-lowAngle) 0 := by
    show surfacePoint (-1 * lowAngle) 0 = _; rw [neg_one_mul]
  have hQ : (highRight h.pos h.period_pos a).1 = surfacePoint (-(-(1 / 2))) 0 := by
    show surfacePoint (1 * (1 / 2)) 0 = _; rw [one_mul, neg_neg]
  set N := longitudeTurns w a n
  let l₁ : Path ((-1 * lowAngle, 0) : ℝ × ℝ) (1 * (1 / 2) + 2 * Real.pi * N, 0 + ((w : ℤ) : ℝ)) :=
    (stripLift hs hM).cast (by simp) (by simp [N])
  refine exists_loop_of_lift h (X := (stripPath hs hP hQ).trans
    (sideArc h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).symm)
    (N := N) (d := (w : ℤ)) (l := l₁.trans (moveLift (arcLift 1) N w).symm) ?_ ?_
  · rw [Path.map_trans, ← Path.map_symm]
    exact ((isLifted_stripPath hs hM hP hQ).cast _ _).trans
      ((isLifted_sideArc (Or.inl rfl)).shift N w).symm
  · exact ((offHole_stripLift hs hM).cast _ _).trans
      ((offHole_arc (Or.inl rfl)).shift N w).symm (by simpa using holeFn_half N _)

/-- The loop behind the start has `a` turns fewer. -/
theorem exists_loop_behind : ∃ γ, loopWord h γ = seamWord (longitudeTurns w a n - a) := by
  rcases h.period_le.lt_or_eq with hnw | hnw
  · have hs := isStrip_behind h.period_pos hnw h.coprime
    have hM : -nearPlace w + -nearPlace w + ((w - n : ℕ) : ℝ) * braidSlope w a n =
        w * braidSlope w a n + ((-a : ℤ) : ℝ) := by
      have : (n : ℝ) ≠ 0 := by have := h.period_pos; positivity
      rw [Nat.cast_sub hnw.le, nearPlace, braidSlope]
      push_cast
      field_simp
      ring
    have hP : (lowLeft h.pos h.period_pos a).1 = surfacePoint (-lowAngle) 0 := by
      show surfacePoint (-1 * lowAngle) 0 = _; rw [neg_one_mul]
    have hQ : (lowRight h.pos h.period_pos a).1 = surfacePoint (-(-lowAngle)) 0 := by
      show surfacePoint (1 * lowAngle) 0 = _; rw [one_mul, neg_neg]
    exact exists_loop_of_lift h (X := stripPath hs hP hQ) (d := ((w - n : ℕ) : ℤ))
      (l := (stripLift hs hM).cast (by simp) (by simp [sub_eq_add_neg]))
      ((isLifted_stripPath hs hM hP hQ).cast _ _) ((offHole_stripLift hs hM).cast _ _)
  · have e : longitudeTurns w a n - a = -1 := by
      obtain ⟨hr0, hrn⟩ := residue_mem h.period_pos a w
      have hdvd : (n : ℤ) ∣ (residue a n w : ℤ) := by
        have h' : (n : ℤ) ∣ (w : ℤ) * a := hnw ▸ dvd_mul_right _ _
        simpa using h'.sub (dvd_sub_residue h.period_pos a w)
      have hres : residue a n w = n :=
        le_antisymm hrn (Nat.le_of_dvd hr0 (Int.natCast_dvd_natCast.1 hdvd))
      have hn : (n : ℤ) ≠ 0 := by have := h.period_pos; omega
      rw [longitudeTurns, hres, ← hnw, show (n : ℤ) * a - n = n * (a - 1) by ring,
        Int.mul_ediv_cancel_left _ hn]
      ring
    rw [e]
    exact exists_loop_of_lift h (X := bottomArc h.pos h.period_pos hnw h.coprime) (d := 0)
      (l := (moveLift bottomLift (-1) 0).cast (by simp; ring) (by simp))
      ((IsLifted.shift (l := bottomLift) isLifted_bottomArc (-1) 0).cast _ _)
      ((offHole_bottom.shift (-1) 0).cast _ _)

/-- The loop ahead of the start has `t` turns fewer. -/
theorem exists_loop_ahead {q : ℕ} {t : ℤ} (hqw : q < w) (hwq : w ≤ q + n)
    (hqt : (q : ℤ) * a - 1 = n * t) :
    ∃ γ, loopWord h γ = seamWord (longitudeTurns w a n - t) := by
  have hs := isStrip_ahead h.period_pos h.period_le h.coprime hqw hwq ⟨t, hqt⟩
  have hM : aheadPlace w n q + aheadPlace w n q + ((w - q : ℕ) : ℝ) * braidSlope w a n =
      w * braidSlope w a n + ((-t : ℤ) : ℝ) := by
    have : (n : ℝ) ≠ 0 := by have := h.period_pos; positivity
    have htR : (q : ℝ) * a - 1 = n * t := by exact_mod_cast hqt
    rw [Nat.cast_sub hqw.le, aheadPlace, braidSlope]
    push_cast
    field_simp
    linear_combination -(4 * ((w : ℝ) + 1)) * htR
  have hP : (highLeft h.pos h.period_pos a).1 = surfacePoint (-(1 / 2)) 0 := by
    show surfacePoint (-1 * (1 / 2)) 0 = _; rw [neg_one_mul]
  have hQ : (highRight h.pos h.period_pos a).1 = surfacePoint (-(-(1 / 2))) 0 := by
    show surfacePoint (1 * (1 / 2)) 0 = _; rw [one_mul, neg_neg]
  set N := longitudeTurns w a n - t with hN
  let l₁ : Path ((-1 * (1 / 2), 0) : ℝ × ℝ)
      (1 * (1 / 2) + 2 * Real.pi * N, 0 + (((w - q : ℕ) : ℤ) : ℝ)) :=
    (stripLift hs hM).cast (by simp) (by simp [hN, sub_eq_add_neg])
  refine exists_loop_of_lift h (X := ((sideArc h.pos h.period_pos a
      (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).trans (stripPath hs hP hQ)).trans
    (sideArc h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).symm)
    (N := N) (d := ((w - q : ℕ) : ℤ))
    (l := ((arcLift (-1)).trans l₁).trans (moveLift (arcLift 1) N (w - q : ℕ)).symm) ?_ ?_
  · rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact ((isLifted_sideArc (Or.inr rfl)).trans ((isLifted_stripPath hs hM hP hQ).cast _ _)).trans
      ((isLifted_sideArc (Or.inl rfl)).shift N (w - q : ℕ)).symm
  · exact ((offHole_arc (Or.inr rfl)).trans ((offHole_stripLift hs hM).cast _ _)
      (by
        rw [holeFn_congr (a' := 1 / 2) (by simp)]
        simpa using holeFn_half 0 0)).trans
      ((offHole_arc (Or.inl rfl)).shift N (w - q : ℕ)).symm (by simpa using holeFn_half N _)

/-- **The surface off the knot carries the group of the first handlebody.** -/
theorem surjective_sideOne :
    ∃ (hsub : frontier sideOne \ (braidKnot h.pos h.period_pos a).carrier ⊆ sideOne)
      (x : ↥(frontier sideOne \ (braidKnot h.pos h.period_pos a).carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
          C(↥(frontier sideOne \ (braidKnot h.pos h.period_pos a).carrier), sideOne)) x) := by
  set B := lowLeft h.pos h.period_pos a
  set i := offInclOne h.pos h.period_pos a
  set p := footPath h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  let Θ : FundamentalGroup ↥sideOne (i B) →* FreeGroup (Fin 2) :=
    sideOneHom.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm).toMonoidHom
  have hΘ : ∀ γ : Path B B, Θ (FundamentalGroup.map i B
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = loopWord h γ := by
    intro γ
    show sideOneHom ((Path.Homotopic.Quotient.mk p.symm).symm.trans
      ((Path.Homotopic.Quotient.mk (γ.map i.continuous)).trans
        (Path.Homotopic.Quotient.mk p.symm))) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, loopWord]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rfl
  set F := Θ.comp (FundamentalGroup.map i B)
  -- The turns `b`, `b - a` and `b - t`.
  set b := longitudeTurns w a n
  have hb : seamWord b ∈ F.range := by
    obtain ⟨γ, hγ⟩ := exists_loop_push h
    exact ⟨_, (hΘ γ).trans hγ⟩
  have ha : seamWord (b - a) ∈ F.range := by
    obtain ⟨γ, hγ⟩ := exists_loop_behind h
    exact ⟨_, (hΘ γ).trans hγ⟩
  obtain ⟨q, t, hqw, hwq, hqt⟩ := exists_ahead h
  have ht : seamWord (b - t) ∈ F.range := by
    obtain ⟨γ, hγ⟩ := exists_loop_ahead h hqw hwq hqt
    exact ⟨_, (hΘ γ).trans hγ⟩
  -- They generate.
  set g : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1 with hg
  have hpow : ∀ k : ℤ, seamWord (b - k) ∈ F.range → g ^ k ∈ F.range := fun k hk => by
    have := mul_mem (inv_mem hk) hb
    rwa [seamWord, seamWord, ← hg, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← zpow_neg,
      ← zpow_add, show -(b - k) + b = k by ring] at this
  have hgen : g ∈ F.range := by
    have := mul_mem (zpow_mem (hpow a ha) (q : ℤ)) (zpow_mem (hpow t ht) (-(n : ℤ)))
    rwa [← zpow_mul, ← zpow_mul, ← zpow_add,
      show a * (q : ℤ) + t * -(n : ℤ) = 1 by linear_combination hqt, zpow_one] at this
  have h1 : FreeGroup.of (1 : Fin 2) ∈ F.range := by
    have := mul_mem hb (inv_mem (zpow_mem hgen b))
    rwa [seamWord, ← hg, mul_inv_cancel_right] at this
  have h0 : FreeGroup.of (0 : Fin 2) ∈ F.range := by
    have := mul_mem hgen (inv_mem h1)
    rwa [hg, mul_inv_cancel_right] at this
  have hF : Function.Surjective F := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    exacts [h0, h1]
  have hinj : Function.Injective Θ :=
    sideOneHom_bijective.1.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm).injective
  have hmap : Function.Surjective (FundamentalGroup.map i B) :=
    Function.Surjective.of_comp_left
      (show Function.Surjective (⇑Θ ∘ ⇑(FundamentalGroup.map i B)) from hF) hinj
  refine ⟨sdiff_subset.trans isSmoothHandlebody_sideOne.isCompact.isClosed.frontier_subset,
    ⟨B.1, frontier_sideTwo ▸ B.2⟩, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hmap y
  induction c using Quotient.inductionOn with | _ γ
  exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map (f := fun z =>
    (⟨z.1, frontier_sideTwo ▸ z.2⟩ :
      ↥(frontier sideOne \ (braidKnot h.pos h.period_pos a).carrier)))
      (continuous_subtype_val.subtype_mk _))), hc⟩

end FloerLinks.Greene.SolidTorusBraid

end
