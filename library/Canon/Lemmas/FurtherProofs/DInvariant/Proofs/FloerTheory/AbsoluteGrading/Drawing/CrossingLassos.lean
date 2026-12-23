import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.SideCircle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FundamentalGroup.CollarCrossLoop

/-!
# Lassos at crossings

Let a point of a circle be drawn above the line on a rim.  In the surface the lasso of the disc is
the arc from the base to that point, the circle run once, backwards for a left side and forwards
for a right side, and the arc back.  So the lassos of the two sides of a circle are conjugate, up
to the direction, by the loop that goes down to one side and comes back from the other.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.circleAt`: a circle from one of
  its points.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.lassoHom`: the classes of the
  layout in the surface.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.approach`: the arc from the base
  down to such a point.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.IsUpperPoint`: the points.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.crossing`: the loop across a
  circle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.map_lasso_sideA`,
  `map_lasso_sideB`: the lassos.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.crossing_conj`: the conjugation.
  -/

noncomputable section

open Set FloerAnalysis HeegaardFloer.CurveFamily FundamentalGroup
  FurtherProofs.DInvariant.FundamentalGroup

open Path.Homotopic (Quotient)

open scoped Manifold ContDiff Topology unitInterval Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open LinePlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

/-- A circle as a loop in the surface less the basepoint. -/
def circleOn (i : Fin n) : C(Circle, ↥({z}ᶜ : Set S)) :=
  ⟨fun t => ⟨a i t, fun e => L.base_notMem i ⟨t, e⟩⟩, (L.circle_continuous i).subtype_mk _⟩

/-- A circle run backwards. -/
def circleBack (i : Fin n) : C(Circle, ↥({z}ᶜ : Set S)) :=
  (L.circleOn i).comp ⟨fun t => t⁻¹, continuous_inv⟩

/-- A circle from one of its points. -/
def circleAt (i : Fin n) (τ : ℝ) :
    Path (L.circleOn i (Circle.exp τ)) (L.circleOn i (Circle.exp τ)) where
  toFun t := L.circleOn i (Circle.exp (τ + 2 * π * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Circle.exp_add]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A loop that runs once backwards along a curve, from the angle `τ`, represents the curve run
backwards. -/
theorem representsLoop_backwards {x : ↥({z}ᶜ : Set S)} (γ : C(Circle, ↥({z}ᶜ : Set S))) (τ : ℝ)
    (l : Path x x) (hl : ∀ t : I, l t = γ (Circle.exp (τ + 2 * π * (σ t : ℝ)))) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk l))
      (γ.comp ⟨fun t => t⁻¹, continuous_inv⟩) := by
  refine representsLoop_of_forall_eq_exp (θ := -τ - 2 * π) _ _
    ⟨⟨fun t => -τ - 2 * π + 2 * π * (t : ℝ), by fun_prop⟩, by simp, by simp⟩ fun t => ?_
  rw [hl]
  show γ (Circle.exp (τ + 2 * π * ↑(σ t))) = γ (Circle.exp (-τ - 2 * π + 2 * π * t))⁻¹
  rw [← Circle.exp_neg, unitInterval.coe_symm_eq]
  exact congrArg (fun x => γ (Circle.exp x)) (by ring)

/-- Its reverse represents the circle run backwards. -/
theorem representsLoop_circleAt_symm (i : Fin n) (τ : ℝ) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (L.circleAt i τ).symm)) (L.circleBack i) :=
  representsLoop_backwards (L.circleOn i) τ _ fun _ => rfl

/-- The point of a rim drawn from a point of a circle. -/
def rimPoint (q : Fin (n * 2)) (τ : ℝ) : ↥(holedPlane L.centre L.radius) :=
  ⟨L.sideMap q (L.sideCircle q (Circle.exp τ)), fun p => by
    have h := (L.toCutDrawing.side_rim (L.sideCircle_mem q (Circle.exp τ))).2 (mem_range_self _)
    rcases eq_or_ne p q with rfl | hp
    exacts [h.ge, (L.toCutDrawing.radius_lt_of_rim hp h).le]⟩

/-- It is mapped to the point of the circle. -/
theorem closedMap_rimPoint (q : Fin (n * 2)) (τ : ℝ) :
    (L.closedMap (L.rimPoint q τ) : S) = L.sideCircle q (Circle.exp τ) := by
  exact L.toCutDrawing.glue_sideMap (L.sideCircle_mem q _)
    ((L.toCutDrawing.side_rim (L.sideCircle_mem q _)).2 (mem_range_self _)).ge

/-- The circle of a left side. -/
theorem sideCircle_sideA (i : Fin n) : L.sideCircle (sideA i) = a i := by
  rw [CutDrawing.sideCircle, symm_sideA]

/-- The circle of a right side. -/
theorem sideCircle_sideB (i : Fin n) : L.sideCircle (sideB i) = a i := by
  rw [CutDrawing.sideCircle, symm_sideB]

/-- The rim of a side runs by the angle `θ` as the circle runs once. -/
theorem exists_angle (q : Fin (n * 2)) (τ : ℝ) (hup : 0 < (L.rimPoint q τ : ℂ).im) :
    ∃ θ : C(ℝ, ℝ), θ τ ∈ Icc 0 π ∧
      θ (τ + 2 * π) = θ τ + 2 * π *
        loopTurns (fun t => L.sideMap q (L.sideCircle q t) - L.centre q) ∧
      ∀ x, L.sideMap q (L.sideCircle q (Circle.exp x)) =
        L.centre q + L.radius q * Complex.exp (θ x * Complex.I) := by
  set G : Circle → ℂ := fun t => L.sideMap q (L.sideCircle q t) - L.centre q with hG
  have hc : Continuous G :=
    (L.toCutDrawing.continuous_sideMap_circle L.circle_continuous q).sub continuous_const
  have hn : ∀ t, ‖G t‖ = L.radius q := fun t =>
    (L.toCutDrawing.side_rim (L.sideCircle_mem q t)).2 (mem_range_self t)
  have h0 : ∀ t, G t ≠ 0 := fun t e => by
    have := hn t
    rw [e, norm_zero] at this
    exact (L.radius_pos q).not_ge this.ge
  obtain ⟨Λ, hΛ', hΛe⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_univ (𝕜 := ℝ) (E := ℝ)).starConvex (mem_univ 0)) (mem_univ 0)
    (F := fun x => G (Circle.exp x)) (continuous_angle hc).continuousOn fun x _ => h0 _
  have hΛ : Continuous Λ := continuousOn_univ.1 hΛ'
  have hinc := loopTurns_mul_two_pi hc h0 τ
  rw [FloerAnalysis.Increment.increment_eq hΛ.continuousOn fun x _ => hΛe x (mem_univ x)] at hinc
  set α := Complex.arg (G (Circle.exp τ))
  have hα : α ∈ Icc (0 : ℝ) π := by
    refine ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_le_pi _⟩
    rw [hG, Complex.sub_im, L.centre_im, sub_zero]
    exact hup.le
  refine ⟨⟨fun x => α + ((Λ x).im - (Λ τ).im), by fun_prop⟩, by simpa using hα, ?_, fun x => ?_⟩
  · have := congrArg Complex.im hinc
    simp at this
    simp only [ContinuousMap.coe_mk, sub_self, add_zero]
    linarith
  · have hre : ∀ x, (Λ x).re = Real.log (L.radius q) := fun x => by
      have h := congrArg norm (hΛe x (mem_univ x))
      rw [Complex.norm_exp, hn] at h
      rw [← h, Real.log_exp]
    have e : ∀ x, G (Circle.exp x) = L.radius q * Complex.exp ((Λ x).im * Complex.I) := fun x => by
      conv_lhs => rw [← hΛe x (mem_univ x), ← Complex.re_add_im (Λ x), Complex.exp_add, hre,
        ← Complex.ofReal_exp, Real.exp_log (L.radius_pos q)]
    have hα' : Complex.exp (α * Complex.I) = Complex.exp ((Λ τ).im * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (G (Circle.exp τ))
      rw [hn] at h
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (L.radius_pos q).ne')
        (h.trans (e τ))
    rw [← sub_eq_iff_eq_add', show L.sideMap q _ - L.centre q = G (Circle.exp x) from rfl, e]
    simp only [ContinuousMap.coe_mk]
    push_cast
    rw [add_mul, Complex.exp_add, hα', ← Complex.exp_add]
    ring_nf

variable [NeZero n]

/-- The classes of the widened layout, carried to the surface. -/
def lassoHom : L.Lassos →* FundamentalGroup ↥({z}ᶜ : Set S) L.origin :=
  FundamentalGroup.map L.surfaceMap L.summit

/-- The summit, in the plane less the open discs. -/
def closedSummit : halfPlane L.centre L.radius 1 := pushHalf L.widen (fun _ => rfl) L.summit

/-- Points of a gap between discs span nothing, in the plane less the open discs. -/
theorem closedSpan_eq_one {u v : Axis L.centre L.radius} (huv : (u.1 : ℂ).re ≤ (v.1 : ℂ).re)
    (h : ∀ q, (L.centre q).re + L.radius q ≤ (u.1 : ℂ).re ∨
      (v.1 : ℂ).re ≤ (L.centre q).re - L.radius q) :
    span L.centre_im L.closedSummit u v = 1 := by
  refine span_eq_one_of_segment _ _ fun w ⟨c, d, hc, hd, hcd, e⟩ q => ?_
  have hw : (w - L.centre q).re = c * (u.1 : ℂ).re + d * (v.1 : ℂ).re - (L.centre q).re := by
    simp [← e]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [hw, le_abs]
  rcases h q with h | h
  · exact .inl (by linear_combination h + mul_le_mul_of_nonneg_left huv hd - (u.1 : ℂ).re * hcd)
  · exact .inr (by linear_combination h + mul_le_mul_of_nonneg_left huv hc + (v.1 : ℂ).re * hcd)

/-- The point of a rim on the line at the end `s` of it. -/
def rimEnd (q : Fin (n * 2)) (s : ℝ) (hs : |s| = L.radius q) : Axis L.centre L.radius :=
  ⟨⟨L.centre q + s, fun p => by
    have h : ‖L.centre q + s - L.centre q‖ = L.radius q := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, hs]
    rcases eq_or_ne p q with rfl | hp
    exacts [h.ge, (L.toCutDrawing.radius_lt_of_rim hp h).le]⟩, by simp [L.centre_im]⟩

/-- **A lasso in the plane less the open discs** is the span of its rim. -/
theorem widen_lasso (q : Fin (n * 2)) :
    FundamentalGroup.map L.widen L.summit (L.lasso q) =
      span L.centre_im L.closedSummit
        (L.rimEnd q (-L.radius q) (by rw [abs_neg, abs_of_pos (L.radius_pos q)]))
        (L.rimEnd q (L.radius q) (abs_of_pos (L.radius_pos q))) := by
  rw [lasso, map_span L.centre_im L.summit L.widen (fun _ => rfl)]
  show span L.centre_im L.closedSummit _ _ = _
  set u := L.rimEnd q (-L.radius q) (by rw [abs_neg, abs_of_pos (L.radius_pos q)])
  set v := L.rimEnd q (L.radius q) (abs_of_pos (L.radius_pos q))
  have hr : ∀ p, L.radius p ≤ L.wide p := fun p => by unfold wide; linarith [L.gap_pos]
  have hval : ∀ x : Axis L.centre L.wide,
      ((pushAxis L.widen (fun _ => rfl) x).1 : ℂ) = x.1 := fun _ => rfl
  have h₁ : span L.centre_im L.closedSummit (pushAxis L.widen (fun _ => rfl) (L.left q)) u = 1 := by
    refine L.closedSpan_eq_one ?_ fun p => ?_
    · simp [u, rimEnd, hval, left]
      exact le_sub_iff_add_le.1 (sub_le_sub le_rfl (hr q))
    simp only [u, rimEnd, hval, left, Complex.ofReal_re, Complex.add_re]
    rcases lt_trichotomy (L.centre p).re (L.centre q).re with h | h | h
    · exact .inl ((add_le_add le_rfl (hr p)).trans (L.wide_lt h).le)
    · obtain rfl := L.eq_of_re_eq h
      exact .inr le_rfl
    · exact .inr (by linarith [L.wide_lt h, hr p, L.wide_pos q, L.radius_pos q])
  have h₂ : span L.centre_im L.closedSummit v (pushAxis L.widen (fun _ => rfl) (L.right q)) = 1 := by
    refine L.closedSpan_eq_one ?_ fun p => ?_
    · simp [v, rimEnd, hval, right]
      exact hr q
    simp only [v, rimEnd, hval, right, Complex.ofReal_re, Complex.add_re]
    rcases lt_trichotomy (L.centre p).re (L.centre q).re with h | h | h
    · exact .inl (by linarith [L.wide_lt h, hr p, L.wide_pos q, L.radius_pos q])
    · obtain rfl := L.eq_of_re_eq h
      exact .inl le_rfl
    · exact .inr ((L.wide_lt h).le.trans (sub_le_sub le_rfl (hr p)))
  rw [← span_mul_span L.centre_im L.closedSummit _ v, h₂, one_mul,
    ← span_mul_span L.centre_im L.closedSummit _ u, h₁, mul_one]

/-- The arc from the base down to a point of a circle drawn above the line. -/
def approach (q : Fin (n * 2)) (i : Fin n) (τ : ℝ) (hi : L.sideCircle q = a i)
    (hup : 0 < (L.rimPoint q τ : ℂ).im) :
    Quotient L.origin (L.circleOn i (Circle.exp τ)) :=
  ((arc L.centre_im (.inl rfl) L.closedSummit
    ⟨L.rimPoint q τ, show 0 ≤ 1 * (L.rimPoint q τ : ℂ).im by simpa using hup.le⟩).map L.closedMap).cast rfl
      (Subtype.ext ((L.closedMap_rimPoint q τ).trans (by rw [hi]; rfl)).symm)

/-- A loop from the base, round a loop at the end of an approach and back. -/
private theorem cast_conj {Y : Type*} [TopologicalSpace Y] {x p p' : Y} (h : p' = p)
    (A : Quotient x p) (l : Quotient p p) :
    (A.trans l).trans A.symm =
      ((A.cast rfl h).trans (l.cast h h)).trans (A.cast rfl h).symm := by
  subst h
  simp

/-- **The lasso of a side drawn from above**: the approach, the circle and the way back. -/
theorem map_lasso_eq (q : Fin (n * 2)) (i : Fin n) (τ : ℝ) (hi : L.sideCircle q = a i)
    (hup : 0 < (L.rimPoint q τ : ℂ).im)
    (ℓ : Path (L.circleOn i (Circle.exp τ)) (L.circleOn i (Circle.exp τ)))
    (m : C(I, ℝ)) (hm : ∀ t, (ℓ t : S) = a i (Circle.exp (m t)))
    (hθ : ∀ θ : C(ℝ, ℝ), θ (τ + 2 * π) = θ τ + 2 * π *
      loopTurns (fun t => L.sideMap q (L.sideCircle q t) - L.centre q) →
        θ (m 1) = θ (m 0) + 2 * π ∧ ∃ k : ℤ, θ (m 0) + 2 * π * k = θ τ)
    (hm0 : Circle.exp (m 0) = Circle.exp τ) :
    L.lassoHom (L.lasso q) =
      fromPath (((L.approach q i τ hi hup).trans (Path.Homotopic.Quotient.mk ℓ)).trans
        (L.approach q i τ hi hup).symm) := by
  obtain ⟨θ, hθ0, hθ1, hθe⟩ := L.exists_angle q τ hup
  obtain ⟨hturn, k, hk⟩ := hθ θ hθ1
  let w : halfPlane L.centre L.radius 1 :=
    ⟨L.rimPoint q τ, show 0 ≤ 1 * (L.rimPoint q τ : ℂ).im by simpa using hup.le⟩
  have hrim : ∀ x : ℝ, (L.rimPoint q x : ℂ) =
      ((L.centre q).re : ℂ) + L.radius q * Complex.exp (θ x * Complex.I) := fun x => by
    rw [show ((L.centre q).re : ℂ) = L.centre q from
      Complex.ext (by simp) (by simp [L.centre_im]), ← hθe]
    rfl
  have hper : ∀ x y : ℝ, Circle.exp x = Circle.exp y → L.rimPoint q x = L.rimPoint q y :=
    fun x y e => Subtype.ext (by
      show L.sideMap q (L.sideCircle q _) = L.sideMap q (L.sideCircle q _)
      rw [e])
  have h1 : Circle.exp (m 1) = Circle.exp τ := by
    have := congrArg Subtype.val ℓ.target
    rw [hm] at this
    exact L.circle_attaching.1 i |>.isEmbedding.injective this
  let l : Path (w : ↥(holedPlane L.centre L.radius)) w :=
    { toFun := fun t => L.rimPoint q (m t)
      continuous_toFun := Continuous.subtype_mk (by
        exact (L.toCutDrawing.continuous_sideMap_circle L.circle_continuous q).comp
          (Circle.exp.continuous.comp m.continuous)) _
      source' := hper _ _ hm0
      target' := hper _ _ h1 }
  have hk' : θ (m 0) + 2 * π * k ∈ Icc 0 π := by rw [hk]; exact hθ0
  have hspan := tie_circle_eq_span L.centre_im L.closedSummit (c := (L.centre q).re)
    (L.radius_pos q).le
    (fun x p => ?_) l ⟨fun t => θ (m t) + 2 * π * k, by fun_prop⟩ hk'
    (show θ (m 1) + 2 * π * k = θ (m 0) + 2 * π * k + 2 * π by rw [hturn]; ring)
    (fun t => (hrim (m t)).trans ?_) (u := L.rimEnd q (-L.radius q) (by
      rw [abs_neg, abs_of_pos (L.radius_pos q)]))
    (v := L.rimEnd q (L.radius q) (abs_of_pos (L.radius_pos q))) ?_ ?_
  rotate_left
  · have h : ‖((L.centre q).re : ℂ) + L.radius q * Complex.exp (x * Complex.I) - L.centre q‖ =
        L.radius q := by
      rw [show ((L.centre q).re : ℂ) = L.centre q from
        Complex.ext (by simp) (by simp [L.centre_im]), add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (L.radius_pos q).le]
    rcases eq_or_ne p q with rfl | hp
    exacts [h.ge, (L.toCutDrawing.radius_lt_of_rim hp h).le]
  · show _ = _ + _ * Complex.exp (((θ (m t) + 2 * π * k : ℝ) : ℂ) * Complex.I)
    push_cast
    rw [add_mul, Complex.exp_add,
      show (2 * (π : ℂ) * (k : ℂ)) * Complex.I = (k : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · exact Complex.ext (by simp [rimEnd]; exact rfl) (by simp [rimEnd, L.centre_im])
  · exact Complex.ext (by simp [rimEnd]) (by simp [rimEnd, L.centre_im])
  rw [show L.lassoHom (L.lasso q) = FundamentalGroup.map
      L.closedMap _ (FundamentalGroup.map L.widen L.summit (L.lasso q)) from
    (FundamentalGroup.map_comp_apply L.closedMap L.widen (L.summit : ↥L.widePlane) (L.lasso q)),
    L.widen_lasso, ← hspan]
  have hback : arc L.centre_im (.inl rfl) w L.closedSummit =
      (arc L.centre_im (.inl rfl) L.closedSummit w).symm := by
    have hc := contractibleSpace_halfPlane (P := L.centre) (r := L.radius) L.centre_im
      (ε := 1) (.inl rfl)
    obtain ⟨p⟩ : Nonempty (Path L.closedSummit w) := ⟨PathConnectedSpace.somePath _ _⟩
    rw [← mk_eq_arc L.centre_im (.inl rfl) (p.map continuous_subtype_val) fun t => (p t).2,
      ← Path.Homotopic.Quotient.mk_symm]
    exact (mk_eq_arc L.centre_im (.inl rfl) _ fun t => (p _).2).symm
  have hp' : L.circleOn i (Circle.exp τ) = L.closedMap w :=
    Subtype.ext ((L.closedMap_rimPoint q τ).trans (by rw [hi]; rfl)).symm
  have hl : ((Path.Homotopic.Quotient.mk l).map L.closedMap).cast hp' hp' = Path.Homotopic.Quotient.mk ℓ := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    show (L.closedMap (L.rimPoint q (m t)) : S) = _
    rw [L.closedMap_rimPoint, hi, hm]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (arc L.centre_im (.inl rfl) L.closedSummit w)
  show fromPath ((((arc L.centre_im (.inl rfl) L.closedSummit w).trans
    (Path.Homotopic.Quotient.mk l)).trans (arc L.centre_im (.inl rfl) w L.closedSummit)).map
      L.closedMap) = _
  rw [approach, ← hl, hback, ← hγ]
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  simp only [Path.Homotopic.Quotient.mk_trans]
  exact congrArg fromPath (cast_conj hp' _ _)

/-- A point of a circle that is drawn above the line from both sides. -/
def IsUpperPoint (i : Fin n) (τ : ℝ) : Prop :=
  0 < (L.rimPoint (sideA i) τ : ℂ).im ∧ 0 < (L.rimPoint (sideB i) τ : ℂ).im

variable {L} {i : Fin n} {τ : ℝ} (h : L.IsUpperPoint i τ)

/-- The approach to a point of a circle from its left side. -/
def approachA : Quotient L.origin (L.circleOn i (Circle.exp τ)) :=
  L.approach (sideA i) i τ (L.sideCircle_sideA i) h.1

/-- The approach to a point of a circle from its right side. -/
def approachB : Quotient L.origin (L.circleOn i (Circle.exp τ)) :=
  L.approach (sideB i) i τ (L.sideCircle_sideB i) h.2

/-- **The lasso of a left side**: the approach, the circle backwards and the way back. -/
theorem map_lasso_sideA :
    L.lassoHom (L.lasso (sideA i)) =
      fromPath (((approachA h).trans (Path.Homotopic.Quotient.mk (L.circleAt i τ).symm)).trans
        (approachA h).symm) := by
  refine L.map_lasso_eq _ i τ (L.sideCircle_sideA i) h.1 _
    ⟨fun t => τ + 2 * π * (σ t : ℝ), by fun_prop⟩ (fun t => rfl) (fun θ hθ => ?_)
    (by simp [Circle.exp_add])
  have e : loopTurns (fun t => L.sideMap (sideA i) (L.sideCircle (sideA i) t) -
      L.centre (sideA i)) = -1 := by
    rw [L.sideCircle_sideA]
    exact L.turns_sideA i
  rw [e] at hθ
  simp only [ContinuousMap.coe_mk, unitInterval.symm_zero, unitInterval.symm_one, Icc.coe_one,
    Icc.coe_zero, mul_one, mul_zero, add_zero]
  push_cast at hθ
  exact ⟨by linarith, 1, by push_cast; linarith⟩

/-- **The lasso of a right side**: the approach, the circle and the way back. -/
theorem map_lasso_sideB :
    L.lassoHom (L.lasso (sideB i)) =
      fromPath (((approachB h).trans (Path.Homotopic.Quotient.mk (L.circleAt i τ))).trans
        (approachB h).symm) := by
  refine L.map_lasso_eq _ i τ (L.sideCircle_sideB i) h.2 _
    ⟨fun t => τ + 2 * π * (t : ℝ), by fun_prop⟩ (fun t => rfl) (fun θ hθ => ?_)
    (by simp)
  have e : loopTurns (fun t => L.sideMap (sideB i) (L.sideCircle (sideB i) t) -
      L.centre (sideB i)) = 1 := by
    rw [L.sideCircle_sideB]
    exact L.turns_sideB i
  rw [e] at hθ
  simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, add_zero]
  push_cast at hθ
  exact ⟨by linarith, 0, by simp⟩

/-- **The loop across a circle**, out to the point from the left side and back from the right. -/
def crossing : FundamentalGroup ↥({z}ᶜ : Set S) L.origin :=
  fromPath ((approachA h).trans (approachB h).symm)

/-- **The lassos of the two sides are conjugate up to the direction.** -/
theorem crossing_conj :
    crossing h * (L.lassoHom (L.lasso (sideA i)))⁻¹ *
      (crossing h)⁻¹ = L.lassoHom (L.lasso (sideB i)) := by
  rw [map_lasso_sideA h, map_lasso_sideB h, crossing]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (approachA h)
  obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective (approachB h)
  rw [← hγ, ← hγ']
  simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def, FundamentalGroup.fromPath,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  simp [← Path.Homotopic.Quotient.trans_assoc]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout
