/-
Angles along the boundary of discs of the quadric over a thin knot.
-/
import Canon.Lemmas.BranchedCover.Existence
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryPath
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricAngles

/-!
# Boundaries of discs over a thin knot

Over a thin knot the third coordinate of a disc of the quadric is along its boundary the sine of the
angle of the covector, up to an imaginary part that says on which strand the point lies, and the
argument of the quotient of the two others is twice the angle round the axis.  At its chords these
angles are exact.

## Main results

* `KnotContact.Thin.IsSteep.eventually_sin_eq_zero`: the ends of the chords of a thin knot.
* `KnotContact.Thin.IsSteep.exists_torus_angles`: the angles as functions of the coordinates.
* `KnotContact.Thin.IsSteep.exists_boundary_angles`: the angles along the boundary of a disc.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

/-- The inverse of the hyperbolic sine does not increase distances. -/
theorem abs_arsinh_sub_le (a b : ℝ) : |Real.arsinh a - Real.arsinh b| ≤ |a - b| := by
  have h := lipschitzWith_of_nnnorm_deriv_le (C := 1) Real.differentiable_arsinh fun x => by
    rw [(Real.hasDerivAt_arsinh x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), NNReal.coe_one]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x]))
  simpa [Real.dist_eq] using h.dist_le_mul a b

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

theorem sin_eq_zero_of_sub_eq {a b : ℝ} {k : ℤ} (h : a - b = k * (2 * Real.pi))
    (hb : Real.sin (2 * m * b) = 0) : Real.sin (2 * m * a) = 0 := by
  rw [sub_eq_iff_eq_add.1 h, ← hb]
  refine (congrArg Real.sin ?_).trans (Real.sin_add_int_mul_two_pi _ (2 * m * k))
  push_cast
  ring

/-- **The ends of the chords of a thin knot lie at the slices.** -/
theorem IsSteep.eventually_sin_eq_zero (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (i : Fin n), (∀ a, K 0 a = point r z ε i (n * a)) →
      ∀ (c : ReebChord K) (a : ℝ), K 0 a = c.start.1 ∨ K 0 a = c.finish.1 →
        Real.sin (2 * m * (n * a)) = 0 := by
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_slice C]
    with ε (hε : 0 < ε) h1 ρ r z h K i hK c a ha
  obtain ⟨s, s', hs, hs', hne, h0⟩ := c.exists_parameters
  have hi : IsAt r z ε K s i (n * s) := funext fun x => by rw [hK, sub_self, add_zero]
  obtain ⟨j, t, ht, hj⟩ := IsKnot.exists_isAt h.toIsConfLoop ⟨i, hK⟩ s' (n * s - Real.pi / 2)
  obtain ⟨h2, h3⟩ := (chordEquations_eq_zero_iff h.toIsConfLoop hi hj).1 h0
  obtain ⟨rfl, rfl⟩ | ⟨h4, h5⟩ := h1 h i j (n * s) t ⟨ht.1, by linarith [ht.2]⟩ h2 h3
  · exact absurd (hi.apply.trans hj.apply.symm) hne
  have h6 : Real.sin (2 * m * t) = 0 := by
    obtain rfl | rfl := h5
    exacts [h4, (sin_slice_add_pi m _).trans h4]
  obtain ha | ha := ha
  · obtain ⟨-, k, hk⟩ := eq_of_point_eq h.toIsConfLoop hε
      ((hK a).symm.trans (ha.trans (hs.symm.trans (hK s))))
    exact sin_eq_zero_of_sub_eq hk h4
  · obtain ⟨-, k, hk⟩ := eq_of_point_eq h.toIsConfLoop hε
      ((hK a).symm.trans (ha.trans (hs'.symm.trans hj.apply)))
    exact sin_eq_zero_of_sub_eq hk h6

/-- The same for strands without given bounds. -/
theorem IsSliced.eventually_sin_eq_zero (hm : 0 < m) (h : IsSliced m ρ r z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (i : Fin n), (∀ a, K 0 a = point r z ε i (n * a)) →
      ∀ (c : ReebChord K) (a : ℝ), K 0 a = c.start.1 ∨ K 0 a = c.finish.1 →
        Real.sin (2 * m * (n * a)) = 0 := by
  obtain ⟨C, -, h⟩ := h.exists_isTame hm
  exact (IsSteep.eventually_sin_eq_zero C).mono fun ε h' => h' h.toIsSteep

/-- The height of a point near the circle over the line through the origin with the angle `φ`. -/
theorem im_mul_exp (ε r z φ : ℝ) : ((1 + ε * (r + z * Complex.I)) *
    Complex.exp (-φ * Complex.I)).im = ε * z * Real.cos φ - (1 + ε * r) * Real.sin φ := by
  rw [← Complex.ofReal_neg, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

/-- The angles of the covectors of the torus over a thin knot. -/
theorem IsSteep.exists_torus_angles (hm : 0 < m) {C : ℝ} (h : IsSteep m C ρ r z) {ε : ℝ}
    (hε : 0 < ε) (hε' : 1000 * m * C * ε < 1) (K : SpaceKnot) (p : Space) (i : Fin n)
    (hK : ∀ a, K 0 a = point r z ε i (n * a)) : (∀ s, ‖K 0 s‖ ≤ 2) ∧
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∃ (Λ : (Fin 3 → ℝ) → ℂ) (Ψ : (Fin 3 → ℝ) → ℝ), Continuous Λ ∧ Continuous Ψ ∧
        ∀ v w, w = quadricPoint (torusPoint K S.normal (v 0) (v 1)) →
          w 2 = Complex.sin (Λ v) ∧
          ‖Λ v - (Θ v + Real.arsinh ((1 + ε * (r i (n * v 0) + z i (n * v 0) * Complex.I)) *
            Complex.exp (-Θ v * Complex.I)).im * Complex.I)‖ ≤ 15000 * C ^ 2 * ε ^ 2 ∧
          (Real.sin (2 * m * (n * v 0)) = 0 → (Λ v).re = Θ v ∧
            |(Λ v).im - Real.arsinh (-Real.sin (Θ v))| ≤ 2 * C * ε) ∧
          w 0 + w 1 * Complex.I ≠ 0 ∧ w 0 - w 1 * Complex.I ≠ 0 ∧
          w 0 + w 1 * Complex.I = (‖w 0 + w 1 * Complex.I‖ / ‖w 0 - w 1 * Complex.I‖ : ℝ) *
            (w 0 - w 1 * Complex.I) * Complex.exp (2 * Ψ v * Complex.I) ∧
          |Ψ v - n * v 0| ≤ |Real.sin (2 * m * (n * v 0))| / (4 * m) ∧
          (Real.sin (2 * m * (n * v 0)) = 0 →
            ‖w 0 + w 1 * Complex.I‖ = ‖w 0 - w 1 * Complex.I‖) := by
  have hC : 0 < C := (h.pos i 0).trans_le ((le_abs_self _).trans (h.abs_le i 0).1)
  have h1 : C * ε < 1 / 2 := by
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    nlinarith [mul_pos hC hε]
  have hr (θ) : |ε * r i θ| ≤ C * ε := by
    rw [abs_mul, abs_of_pos hε, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.abs_le i θ).1 hε.le
  have hz (θ) : |ε * z i θ| ≤ C * ε := by
    rw [abs_mul, abs_of_pos hε, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.abs_le i θ).2 hε.le
  refine ⟨fun s => ?_, fun S Θ hΘ hΘ' => ?_⟩
  · refine (abs_le_of_sq_le_sq' ?_ zero_le_two).2
    rw [hK, point, BranchedCover.norm_cyl_sq]
    have h6 := abs_le.1 (hr (n * s))
    have h7 := abs_le.1 (hz (n * s))
    nlinarith
  obtain ⟨Λ, Ψ, hΛ, hΨ, key⟩ := h.exists_quadric_angles hm hε hε' i
  refine ⟨fun v => Λ (n * v 0, Θ v), fun v => Ψ (n * v 0, Θ v), by fun_prop, by fun_prop,
    fun v w hw => ?_⟩
  have hd : ⟪deriv (point r z ε i) (n * v 0), (torusPoint K S.normal (v 0) (v 1)).2⟫ = 0 := by
    have h7 := inner_torusPoint_deriv S.isSeifertNormal (v 0) (v 1)
    have h8 : IsAt r z ε K (v 0) i (n * v 0) := funext fun x => by rw [hK, sub_self, add_zero]
    rw [h8.deriv, real_inner_smul_right, real_inner_comm] at h7
    exact (mul_eq_zero.1 h7).resolve_left (Nat.cast_ne_zero.2 i.pos.ne')
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key (n * v 0) (Θ v) _ (hΘ' v) hd w
    (hw.trans (congrArg quadricPoint (Prod.ext (hK (v 0)) rfl)))
  refine ⟨k1, k2.trans ?_, fun h0 => ?_, k3, k4, k5, k6, k7⟩
  · exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · rw [h0, abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at k2
    refine ⟨by simp [k2], ?_⟩
    have h6 := congrArg Complex.im k2
    rw [im_mul_exp, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.I_im, mul_one] at h6
    refine (congrArg (fun a => |a - _|) h6).trans_le ((abs_arsinh_sub_le _ _).trans ?_)
    have h7 := abs_sub (ε * z i (n * v 0) * Real.cos (Θ v)) (ε * r i (n * v 0) * Real.sin (Θ v))
    rw [abs_mul (ε * z i _), abs_mul (ε * r i _)] at h7
    have h8 := mul_le_of_le_one_right (abs_nonneg (ε * z i (n * v 0))) (Real.abs_cos_le_one (Θ v))
    have h9 := mul_le_of_le_one_right (abs_nonneg (ε * r i (n * v 0))) (Real.abs_sin_le_one (Θ v))
    rw [show ε * z i (n * v 0) * Real.cos (Θ v) - (1 + ε * r i (n * v 0)) * Real.sin (Θ v) -
      -Real.sin (Θ v) = ε * z i (n * v 0) * Real.cos (Θ v) - ε * r i (n * v 0) * Real.sin (Θ v)
        by ring]
    linarith [hr (n * v 0), hz (n * v 0)]

/-- **The boundary of a disc of the quadric over a thin knot.**  The arc `j` runs from `s j` to
`t j` in the coordinates of the torus; at the boundary point `y` the angle round the axis is `θ y`
and that of the covector is `φ y`. -/
theorem IsSteep.exists_boundary_angles (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∃ B : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ},
      IsSteep m C ρ r z → ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ∃ (w : ℂ → Fin 3 → ℂ) (θ φ Ψ : ℝ → ℝ) (Λ : ℝ → ℂ) (a b : Fin (k + 1) → ℂ),
        (∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1) ∧ (∀ y : ℂ, 0 < y.im → w y = quadricPoint (u y)) ∧
        IsSineLift (fun y => w y 2) x Λ a b ∧
        IsTurnLift (fun y => w y 0 + w y 1 * Complex.I) (fun y => w y 0 - w y 1 * Complex.I) m x Ψ
          (fun j => n * s j 0) (fun j => n * t j 0) ∧
        (∀ j, (a j).re = Θ (s j) ∧ (b j).re = Θ (t j)) ∧
        (∀ j, |(a j).im - Real.arsinh (-Real.sin (Θ (s j)))| ≤ B * ε ∧
          |(b j).im - Real.arsinh (-Real.sin (Θ (t j)))| ≤ B * ε) ∧
        ∀ y : ℝ, (∀ i, y ≠ x i) →
          |Ψ y - θ y| ≤ |Real.sin (2 * m * θ y)| / (4 * m) ∧
          ‖Λ y - (φ y + Real.arsinh ((1 + ε * (r i₀ (θ y) + z i₀ (θ y) * Complex.I)) *
            Complex.exp (-φ y * Complex.I)).im * Complex.I)‖ ≤ B * ε ^ 2 := by
  have hB : 15000 * C ^ 2 ≤ 15000 * C ^ 2 + 2 * |C| ∧ 2 * C ≤ 15000 * C ^ 2 + 2 * |C| :=
    ⟨by linarith [abs_nonneg C], by linarith [le_abs_self C, sq_nonneg C]⟩
  refine ⟨15000 * C ^ 2 + 2 * |C|, ?_⟩
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_sin_eq_zero C,
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε => 1000 * m * C * ε) (𝓝[>] 0) (𝓝 0)).eventually_lt_const one_pos]
    with ε (hε : 0 < ε) h₂ hε' ρ r z h K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t hs ht
  obtain ⟨hK2, h₁⟩ := h.exists_torus_angles hm hε hε' K p i₀ hK
  obtain ⟨Λ, Ψ, hΛ, hΨ, key⟩ := h₁ S Θ hΘ hΘ'
  obtain ⟨w, lift, hw, hw1, hwu, -⟩ := hu.exists_isBoundaryPath hk hk₀ hK2
    (fun a ha => h1 a (by linarith)) hF hA
  rw [← hs, ← ht] at hw
  have h₃ : ∀ c (l : Fin 3 → ℤ), Real.sin (2 * m * (n * ((F c).right + turns l) 0)) = 0 ∧
      Real.sin (2 * m * (n * ((F c).left + turns l) 0)) = 0 := fun c l => by
    have h₄ := h₂ h K i₀ hK ⟨c.start, c.length, c.length_pos,
      Compactness.mem_unitConormal c.start_mem c.norm_start,
      Compactness.mem_unitConormal c.finish_mem c.norm_start⟩
    exact ⟨h₄ _ (.inl (congrArg Prod.fst ((hF c).torusPoint_eq l).1)),
      h₄ _ (.inr (congrArg Prod.fst ((hF c).torusPoint_eq l).2))⟩
  have h0 : turns 0 = 0 := funext fun j => by simp [turns]
  have hst : ∀ j, Real.sin (2 * m * (n * s j 0)) = 0 ∧ Real.sin (2 * m * (n * t j 0)) = 0 := by
    subst hs ht
    refine fun j => ⟨?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa [h0] using (h₃ c 0).2
      · simpa [h0] using (h₃ (e i) 0).1
    · dsimp only
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using (h₃ c _).1
      · simpa using (h₃ (e i) _).2
  refine ⟨w, fun y => n * lift y 0, fun y => Θ (lift y), fun y => Ψ (lift y), fun y => Λ (lift y),
    fun j => Λ (s j), fun j => Λ (t j), hw1, hwu, hw.isSineLift hΛ fun v => (key v _ rfl).1,
    hw.isTurnLift hm (θ := fun v => n * v 0) hΨ
      (fun v => ⟨(key v _ rfl).2.2.2.1, (key v _ rfl).2.2.2.2.1⟩)
      (fun v => (key v _ rfl).2.2.2.2.2.1) (fun v => (key v _ rfl).2.2.2.2.2.2.1)
      (fun v => (key v _ rfl).2.2.2.2.2.2.2) hst, fun j => ?_, fun j => ?_, fun y hy => ?_⟩
  · exact ⟨((key (s j) _ rfl).2.2.1 (hst j).1).1, ((key (t j) _ rfl).2.2.1 (hst j).2).1⟩
  · exact ⟨((key (s j) _ rfl).2.2.1 (hst j).1).2.trans (mul_le_mul_of_nonneg_right hB.2 hε.le),
      ((key (t j) _ rfl).2.2.1 (hst j).2).2.trans (mul_le_mul_of_nonneg_right hB.2 hε.le)⟩
  · exact ⟨(key (lift y) _ rfl).2.2.2.2.2.2.1,
      (key (lift y) _ rfl).2.1.trans (mul_le_mul_of_nonneg_right hB.1 (sq_nonneg ε))⟩

/-- The same for strands without given bounds. -/
theorem IsSliced.exists_boundary_angles (hm : 0 < m) (h : IsSliced m ρ r z) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∃ B : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ∃ (w : ℂ → Fin 3 → ℂ) (θ φ Ψ : ℝ → ℝ) (Λ : ℝ → ℂ) (a b : Fin (k + 1) → ℂ),
        (∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1) ∧ (∀ y : ℂ, 0 < y.im → w y = quadricPoint (u y)) ∧
        IsSineLift (fun y => w y 2) x Λ a b ∧
        IsTurnLift (fun y => w y 0 + w y 1 * Complex.I) (fun y => w y 0 - w y 1 * Complex.I) m x Ψ
          (fun j => n * s j 0) (fun j => n * t j 0) ∧
        (∀ j, (a j).re = Θ (s j) ∧ (b j).re = Θ (t j)) ∧
        (∀ j, |(a j).im - Real.arsinh (-Real.sin (Θ (s j)))| ≤ B * ε ∧
          |(b j).im - Real.arsinh (-Real.sin (Θ (t j)))| ≤ B * ε) ∧
        ∀ y : ℝ, (∀ i, y ≠ x i) →
          |Ψ y - θ y| ≤ |Real.sin (2 * m * θ y)| / (4 * m) ∧
          ‖Λ y - (φ y + Real.arsinh ((1 + ε * (r i₀ (θ y) + z i₀ (θ y) * Complex.I)) *
            Complex.exp (-φ y * Complex.I)).im * Complex.I)‖ ≤ B * ε ^ 2 := by
  obtain ⟨C, -, h⟩ := h.exists_isTame hm
  obtain ⟨B, hB⟩ := IsSteep.exists_boundary_angles hm C hk hk₀ h1
  exact ⟨B, hB.mono fun ε h' => h' h.toIsSteep⟩

end KnotContact.Thin
