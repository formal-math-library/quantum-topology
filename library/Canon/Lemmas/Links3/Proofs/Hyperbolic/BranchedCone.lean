/-
Cone charts and lifted lengths of branched coverings of cone manifolds.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisChart
import Canon.Lemmas.Hyperbolic.Branched.Cover
import Canon.Published3.Geometry.InducedLength
import Canon.Published3.Hyperbolic.ConeChart

/-!
# Charts and lengths of branched coverings of cone manifolds

The proofs on branched coverings of hyperbolic cone manifolds fold a ball of the cone of infinite
angle onto a ball about a singular point.  In cylindrical coordinates this is the official notion of
a hyperbolic cone.  The lifted distance of a covering is the official distance that a map induces by
the lengths of the images of paths.

## Main results

* `Published3.Links.BranchedCone.isConeChart_iff`: the two kinds of charts agree.
* `Published3.Links.BranchedCone.liftEDist_eq`: the two distances are equal.
-/

namespace Published3.Links.BranchedCone

open Real Set Metric Published3.Hyperbolic _root_.Hyperbolic ConeModel InfiniteCone Branched

/-- **The lifted distance.** -/
theorem liftEDist_eq {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] (f : E → Y) :
    liftEDist f = inducedLengthEDist f :=
  rfl

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} {y : Y} {α ε : ℝ} {P : ℝ × ℝ × ℝ → Y}

/-- The coordinates of the ball of the cone of infinite angle. -/
theorem ofPolar_mem_ball_iff (hε : 0 < ε) {r θ ζ : ℝ} (hr : 0 ≤ r) :
    ofPolar r θ ζ hr ∈ ball (axisPt 0) ε ↔ (r, θ, ζ) ∈ coordinateBall ε := by
  rw [mem_ball_axisPt_iff hε]
  exact ⟨fun h => ⟨hr, by rw [mul_comm]; exact h⟩, fun h => by rw [mul_comm]; exact h.2⟩

/-- On the axis the angle does not matter. -/
theorem conePoint_ofPolar (α : ℝ) {r θ ζ : ℝ} (hr : 0 ≤ r) :
    conePoint α ((ofPolar r θ ζ hr).rad, (ofPolar r θ ζ hr).ang, (ofPolar r θ ζ hr).height) =
      conePoint α (r, θ, ζ) := by
  by_cases h : r = 0
  · subst h
    simp [conePoint, ofPolar]
  · simp [conePoint, ofPolar, h]

/-- A rotation through a multiple of the cone angle does not change the place in the model cone. -/
theorem conePoint_add (hα : α ≠ 0) (r θ ζ : ℝ) (k : ℤ) :
    conePoint α (r, θ + k * α, ζ) = conePoint α (r, θ, ζ) := by
  have h : (2 * π * (θ + k * α) / α : ℝ) = 2 * π * θ / α + k * (2 * π) := by
    field_simp
  simp only [conePoint, h]
  push_cast
  rw [add_mul, Complex.exp_add,
    show (k : ℂ) * (2 * π) * Complex.I = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The distance of the model cone is that of the cone of infinite angle, for angles that differ by
at most half of the cone angle. -/
theorem coneDist_conePoint (hα : 0 < α) {p q : InfiniteCone}
    (h : p.rad = 0 ∨ q.rad = 0 ∨ |p.ang - q.ang| ≤ α / 2) :
    IsConeManifold.coneDist α (conePoint α (p.rad, p.ang, p.height))
      (conePoint α (q.rad, q.ang, q.height)) = dist p q := by
  have h1 := rawDist_conePolar_eq_dist hα h 0
  simp only [zero_add] at h1
  exact h1

/-- Official coordinates take points with the same place in the model cone to the same point. -/
theorem apply_eq_of_conePoint_eq (h : IsConeChart Sing α y ε P) {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ coordinateBall ε) (hq : q ∈ coordinateBall ε) (hpq : conePoint α p = conePoint α q) :
    P p = P q := by
  rw [← dist_eq_zero, h.2.2.2.2.1 p hp q hq, hpq]
  exact rawDist_self α _

/-- A folding of a ball of the cone of infinite angle gives official coordinates. -/
theorem isConeChart_of_axisChart (C : AxisChart Y Sing y)
    (hP : ∀ r θ ζ (hr : 0 ≤ r), ofPolar r θ ζ hr ∈ ball (axisPt 0) C.radius →
      C.fold (ofPolar r θ ζ hr) = P (r, θ, ζ)) :
    IsConeChart Sing C.angle y C.radius P := by
  have hP' : ∀ p (hp : p ∈ coordinateBall C.radius),
      ofPolar p.1 p.2.1 p.2.2 hp.1 ∈ ball (axisPt 0) C.radius ∧
        C.fold (ofPolar p.1 p.2.1 p.2.2 hp.1) = P p := fun p hp =>
    have h := (ofPolar_mem_ball_iff C.radius_pos hp.1).2 hp
    ⟨h, hP _ _ _ _ h⟩
  refine ⟨C.angle_pos, C.radius_pos, ?_, Set.ext fun x => ⟨?_, fun hx => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ?_⟩
  · have h0 : ofPolar 0 0 0 le_rfl = axisPt 0 := InfiniteCone.ext rfl (if_pos rfl) rfl
    rw [← hP 0 0 0 le_rfl (h0 ▸ mem_ball_self C.radius_pos), h0, C.fold_center]
  · rintro ⟨p, hp, rfl⟩
    rw [← (hP' p hp).2]
    exact C.fold_mem_ball (hP' p hp).1
  · obtain ⟨p, hp, rfl, -⟩ := C.exists_fold hx 0
    rw [← ofPolar_rad_ang_height p] at hp ⊢
    exact ⟨_, (ofPolar_mem_ball_iff C.radius_pos p.rad_nonneg).1 hp, (hP _ _ _ _ hp).symm⟩
  · obtain ⟨hp1, hp2⟩ := hP' p hp
    obtain ⟨hq1, hq2⟩ := hP' q hq
    set a := ofPolar p.1 p.2.1 p.2.2 hp.1
    set b := ofPolar q.1 q.2.1 q.2.2 hq.1
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le C.angle_pos a.ang b.ang
    set a' := shift (k * C.angle) a with ha'
    have hab : a'.rad = 0 ∨ b.rad = 0 ∨ |a'.ang - b.ang| ≤ C.angle / 2 := by
      by_cases h0 : a.rad = 0
      · exact Or.inl h0
      · exact Or.inr (Or.inr (by rwa [ha', ang_shift h0]))
    have hball : a' ∈ ball (axisPt 0) C.radius := by
      rw [mem_ball, dist_shift_axisPt]
      exact hp1
    have h1 : conePoint C.angle (a'.rad, a'.ang, a'.height) = conePoint C.angle p := by
      refine (conePoint_ofPolar C.angle a.rad_nonneg).trans ?_
      rw [conePoint_add C.angle_pos.ne']
      exact conePoint_ofPolar C.angle hp.1
    rw [← hp2, ← hq2, ← C.fold_shift_int k a, C.dist_fold hball hq1 hab,
      ← coneDist_conePoint C.angle_pos hab, h1]
    exact congrArg _ (conePoint_ofPolar C.angle hq.1)
  · rw [← (hP' p hp).2]
    exact C.mem_sing_iff (hP' p hp).1

/-- **The charts.**  `P` gives cylindrical coordinates on the ball of radius `ε` about `y`, for the
cone angle `α`, exactly when it is the folding of a chart with this angle and radius, written in
polar coordinates. -/
theorem isConeChart_iff : IsConeChart Sing α y ε P ↔
    ∃ C : AxisChart Y Sing y, C.angle = α ∧ C.radius = ε ∧
      ∀ r θ ζ (hr : 0 ≤ r), ofPolar r θ ζ hr ∈ ball (axisPt 0) ε →
        C.fold (ofPolar r θ ζ hr) = P (r, θ, ζ) := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hα, hε, h0, himg, hd, hS⟩ := id h
    have hmem : ∀ {p : InfiniteCone}, p ∈ ball (axisPt 0) ε →
        (p.rad, p.ang, p.height) ∈ coordinateBall ε := fun {p} hp =>
      (ofPolar_mem_ball_iff hε p.rad_nonneg).1 (by rwa [ofPolar_rad_ang_height])
    let f : InfiniteCone → Y := fun p =>
      if p ∈ ball (axisPt 0) ε then P (p.rad, p.ang, p.height) else y
    have hf : ∀ {p}, p ∈ ball (axisPt 0) ε → f p = P (p.rad, p.ang, p.height) := fun hp => if_pos hp
    have hpolar : ∀ r θ ζ (hr : 0 ≤ r), ofPolar r θ ζ hr ∈ ball (axisPt 0) ε →
        f (ofPolar r θ ζ hr) = P (r, θ, ζ) := fun r θ ζ hr hp =>
      (hf hp).trans (apply_eq_of_conePoint_eq h (hmem hp) ((ofPolar_mem_ball_iff hε hr).1 hp)
        (conePoint_ofPolar α hr))
    refine ⟨⟨α, ε, f, hα, hε, (hf (mem_ball_self hε)).trans h0, fun p => ?_, fun {p} hp => ?_,
      fun {p q} hp hq hpq => ?_, fun {x} hx θ => ?_⟩, rfl, rfl, hpolar⟩
    · have hiff : shift α p ∈ ball (axisPt 0) ε ↔ p ∈ ball (axisPt 0) ε := by
        rw [mem_ball, mem_ball, dist_shift_axisPt]
      by_cases hp : p ∈ ball (axisPt 0) ε
      · rw [hf hp, hf (hiff.2 hp)]
        refine apply_eq_of_conePoint_eq h (hmem (hiff.2 hp)) (hmem hp)
          ((conePoint_ofPolar α p.rad_nonneg).trans ?_)
        simpa using conePoint_add hα.ne' p.rad p.ang p.height 1
      · exact (if_neg (mt hiff.1 hp)).trans (if_neg hp).symm
    · rw [hf hp]
      exact hS _ (hmem hp)
    · rw [hf hp, hf hq, hd _ (hmem hp) _ (hmem hq), coneDist_conePoint hα hpq]
    · obtain ⟨p, hp, rfl⟩ := himg.symm ▸ hx
      obtain ⟨k, hk⟩ := exists_int_abs_sub_le hα p.2.1 θ
      have hq := (ofPolar_mem_ball_iff (θ := p.2.1 + k * α) hε hp.1).2 hp
      refine ⟨_, hq, (hpolar _ _ _ _ hq).trans (apply_eq_of_conePoint_eq h hp hp
        (conePoint_add hα.ne' _ _ _ _)), ?_⟩
      by_cases hr : p.1 = 0
      · exact Or.inl hr
      · exact Or.inr (by simpa [ofPolar, hr] using hk)
  · rintro ⟨C, rfl, rfl, hP⟩
    exact isConeChart_of_axisChart C hP

end Published3.Links.BranchedCone
