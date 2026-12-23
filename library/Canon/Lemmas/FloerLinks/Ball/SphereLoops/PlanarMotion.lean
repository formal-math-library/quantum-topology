/-
Turning and deforming a planar arc of a link of the sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.ArcReplace
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedPlanar

/-!
# Motions of a planar arc

A planar arc is replaced by a moving one, given by three functions of the time and the parameter
(distance from the axis, height on the axis and last coordinate, up to a positive factor) that
agree with those of the arc outside the open interval; the moving arc is turned about the axis by
a second time.

## Main definitions and results

* `FloerLinks.SphereLoops.turnedVec`: the vector of a turned point.
* `FloerLinks.SphereLoops.IsPlanarArc.exists_motion`: the links.
-/

open scoped Manifold ContDiff Topology Real
open Knot Metric Set Filter

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The vector of distance `r` from the axis, height `z` and last coordinate `w`, turned by `u`
full turns about the axis. -/
def turnedVec (u r z w : ℝ) : E₄ :=
  !₂[r * Real.cos (2 * π * u), r * Real.sin (2 * π * u), z, w]

/-- The coordinates of a turned vector. -/
@[simp] theorem turnedVec_apply_zero (u r z w : ℝ) :
    turnedVec u r z w 0 = r * Real.cos (2 * π * u) := rfl

/-- The coordinates of a turned vector. -/
@[simp] theorem turnedVec_apply_one (u r z w : ℝ) :
    turnedVec u r z w 1 = r * Real.sin (2 * π * u) := rfl

/-- The coordinates of a turned vector. -/
@[simp] theorem turnedVec_apply_two (u r z w : ℝ) : turnedVec u r z w 2 = z := rfl

/-- The coordinates of a turned vector. -/
@[simp] theorem turnedVec_apply_three (u r z w : ℝ) : turnedVec u r z w 3 = w := rfl

/-- Two functions that agree on the left of a point have one derivative there. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → ℝ} {c d x : ℝ} (hcd : c < d) (hx : x ∈ Icc c d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : EqOn f g (Icc c d)) :
    deriv f x = deriv g x :=
  (uniqueDiffOn_Icc hcd x hx).eq_deriv _
    ((hf.hasDerivAt.hasDerivWithinAt).congr (fun _ hy => (h hy).symm) (h hx).symm)
    hg.hasDerivAt.hasDerivWithinAt

variable {n : ℕ} {K : Link (𝓡 3) S₃ n} {i : Fin n} {a b : ℝ} {ξ : ℝ → ℝ} {s : ℝ}

/-- At the ends of a planar arc the last coordinate is not critical. -/
theorem IsPlanarArc.deriv_end_ne_zero (h : IsPlanarArc K i a b ξ s) {c : ℝ} (hc : c = a ∨ c = b) :
    deriv (fun t => (K i t : E₄) 3) c ≠ 0 := by
  intro h3
  have hX : ContDiff ℝ ∞ fun t => (K i t : E₄) :=
    ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff i)).contDiff
  have hd : DifferentiableAt ℝ (fun t => (K i t : E₄)) c := hX.differentiable (by simp) c
  have hk : ∀ m, DifferentiableAt ℝ (fun t => (K i t : E₄) m) c := fun m =>
    (contDiff_euclidean.1 hX m).differentiable (by simp) c
  have hm : ∀ m, deriv (fun t => (K i t : E₄) m) c = deriv (fun t => (K i t : E₄)) c m := fun m =>
    ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt c hd.hasDerivAt).deriv
  have hcI : c ∈ Icc a b := by
    rcases hc with e | e <;> rw [e]
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  have hcend : c ∉ Ioo a b ∧ b - 2 * π ≤ c ∧ c ≤ a + 2 * π ∧ (K i c : E₄) 3 = 0 ∧
      (K i c : E₄) 2 ^ 2 = 1 := by
    rcases hc with e | e <;> rw [e] <;> refine ⟨fun hh => ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_irrefl _ hh.1
    · linarith [h.lt_period]
    · linarith [Real.pi_pos]
    · exact h.start.2
    · rcases h.sign with hs | hs <;> have := h.start.1 <;> rw [hs] at this <;> nlinarith
    · exact lt_irrefl _ hh.2
    · linarith [Real.pi_pos]
    · linarith [h.lt_period]
    · exact h.finish.2
    · rcases h.sign with hs | hs <;> have := h.finish.1 <;> rw [hs] at this <;> nlinarith
  obtain ⟨hnI, hc1, hc2, hc3, hcz⟩ := hcend
  -- coordinate zero is critical, being the smallest
  have d0 : deriv (fun t => (K i t : E₄) 0) c = 0 := by
    rw [deriv_eq_of_eqOn_Icc h.lt hcI (hk 0) (h.smooth.differentiable (by simp) c)
      fun t ht => (h.plane t ht).1]
    refine IsLocalMin.deriv_eq_zero ?_
    have hw : Ioo (b - 2 * π) (a + 2 * π) ∈ 𝓝 c := by
      refine Ioo_mem_nhds ?_ ?_ <;> rcases hc with e | e <;> rw [e] <;>
        linarith [h.lt, h.lt_period, Real.pi_pos]
    filter_upwards [hw] with t ht
    show ξ c ≤ ξ t
    rw [h.zero c hnI hc1 hc2]
    by_cases htI : t ∈ Ioo a b
    · exact (h.pos t htI).1.le
    · rw [h.zero t htI ht.1.le ht.2.le]
  have d1 : deriv (fun t => (K i t : E₄) 1) c = 0 := by
    rw [deriv_eq_of_eqOn_Icc (g := fun _ => (0 : ℝ)) h.lt hcI (hk 1) (differentiableAt_const _)
      fun t ht => (h.plane t ht).2, deriv_const]
  -- coordinate two is critical, being extreme
  have d2 : deriv (fun t => (K i t : E₄) 2) c = 0 := by
    have hle : ∀ t, (K i t : E₄) 2 ^ 2 ≤ 1 := fun t => by
      have := EuclideanSpace.real_norm_sq_eq (K i t : E₄)
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at this
      nlinarith [sq_nonneg ((K i t : E₄) 0), sq_nonneg ((K i t : E₄) 1), sq_nonneg ((K i t : E₄) 3)]
    have hmax : IsLocalMax (fun t => (K i t : E₄) 2 ^ 2) c :=
      Eventually.of_forall fun t => by simpa [hcz] using hle t
    have := hmax.deriv_eq_zero
    rw [((hk 2).hasDerivAt.fun_pow 2).deriv] at this
    have hne : (K i c : E₄) 2 ≠ 0 := fun e => by simp [e] at hcz
    simpa [hne] using this
  refine Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    ((K.contMDiff i).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero i c) ?_
  ext m
  rw [← hm]
  fin_cases m
  exacts [d0, d1, d2, h3]

/-- **Motions of a planar arc.** -/
theorem IsPlanarArc.exists_motion (h : IsPlanarArc K i a b ξ s) {δ : ℝ} (hδ : 0 < δ)
    (hper : b + δ < a - δ + 2 * π) {R Z W : ℝ → ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ (Function.uncurry R) (univ ×ˢ Ioo (a - δ) (b + δ)))
    (hZ : ContDiffOn ℝ ∞ (Function.uncurry Z) (univ ×ˢ Ioo (a - δ) (b + δ)))
    (hW : ContDiffOn ℝ ∞ (Function.uncurry W) (univ ×ˢ Ioo (a - δ) (b + δ)))
    (hout : ∀ x, ∀ θ ∈ Ioo (a - δ) (b + δ), θ ∉ Ioo a b →
      R x θ = 0 ∧ Z x θ = (K i θ : E₄) 2 ∧ W x θ = (K i θ : E₄) 3)
    (hpos : ∀ x, ∀ θ ∈ Ioo a b, 0 < W x θ)
    (hinj : ∀ x, ∀ θ ∈ Ioo a b, ∀ φ ∈ Ioo a b, ∀ d, 0 < d → R x θ = d * R x φ →
      Z x θ = d * Z x φ → W x θ = d * W x φ → θ = φ)
    (himm : ∀ x, ∀ θ ∈ Ioo a b, ∀ A B, A * R x θ + B * deriv (R x) θ = 0 →
      A * Z x θ + B * deriv (Z x) θ = 0 → A * W x θ + B * deriv (W x) θ = 0 → B = 0) :
    ∃ U : ℝ × ℝ → Link (𝓡 3) S₃ n, Link.IsLinkFamily U ∧
      (∀ p j θ, OffArc i a b j θ → U p j θ = K j θ) ∧
      ∀ p : ℝ × ℝ, ∀ θ ∈ Icc a b, (U p i θ : E₄) =
        ‖turnedVec p.2 (R p.1 θ) (Z p.1 θ) (W p.1 θ)‖⁻¹ •
          turnedVec p.2 (R p.1 θ) (Z p.1 θ) (W p.1 θ) := by
  have hX : ContDiff ℝ ∞ fun t => (K i t : E₄) :=
    ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff i)).contDiff
  let Y : ℝ → E₄ := fun θ => !₂[(K i θ : E₄) 0 - ξ θ, (K i θ : E₄) 1, 0, 0]
  have hY : ContDiff ℝ ∞ Y := by
    rw [contDiff_euclidean]
    intro m
    fin_cases m <;> simp [Y]
    · exact (contDiff_euclidean.1 hX 0).sub h.smooth
    · exact contDiff_euclidean.1 hX 1
    · exact contDiff_const
    · exact contDiff_const
  have hY0 : ∀ θ ∈ Icc a b, Y θ = 0 := fun θ hθ => by
    ext m
    fin_cases m <;> simp [Y, h.plane θ hθ]
  let T : (ℝ × ℝ) × ℝ → E₄ := fun z =>
    Y z.2 + turnedVec z.1.2 (R z.1.1 z.2) (Z z.1.1 z.2) (W z.1.1 z.2)
  set S : Set ((ℝ × ℝ) × ℝ) := univ ×ˢ Ioo (a - δ) (b + δ)
  have hT : ContDiffOn ℝ ∞ T S := by
    have hpr : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2)) S :=
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    have hmaps : MapsTo (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2)) S
        (univ ×ˢ Ioo (a - δ) (b + δ)) := fun z hz => ⟨mem_univ _, hz.2⟩
    have hu : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => 2 * π * z.1.2 :=
      contDiff_const.mul (contDiff_snd.comp contDiff_fst)
    refine (hY.comp contDiff_snd).contDiffOn.add ?_
    rw [contDiffOn_euclidean]
    intro m
    fin_cases m
    · exact (hR.comp hpr hmaps).mul (Real.contDiff_cos.comp hu).contDiffOn
    · exact (hR.comp hpr hmaps).mul (Real.contDiff_sin.comp hu).contDiffOn
    · exact hZ.comp hpr hmaps
    · exact hW.comp hpr hmaps
  have hTin : ∀ p : ℝ × ℝ, ∀ θ ∈ Icc a b,
      T (p, θ) = turnedVec p.2 (R p.1 θ) (Z p.1 θ) (W p.1 θ) := fun p θ hθ => by
    simp only [T, hY0 θ hθ, zero_add]
  have hTout : ∀ p : ℝ × ℝ, ∀ θ ∈ Ioo (a - δ) (b + δ), θ ∉ Ioo a b → T (p, θ) = K i θ := by
    intro p θ hθ hn
    obtain ⟨h0, h2, h3⟩ := hout p.1 θ hθ hn
    have hz := h.zero θ hn (by linarith [hθ.1]) (by linarith [hθ.2])
    ext m
    fin_cases m <;> simp [T, Y, h0, h2, h3, hz]
  have hwin : ∀ θ ∈ Icc a b, θ ∈ Ioo (a - δ) (b + δ) := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hTne : ∀ p : ℝ × ℝ, ∀ θ ∈ Ioo (a - δ) (b + δ), T (p, θ) ≠ 0 := fun p θ hθ e => by
    by_cases hi : θ ∈ Ioo a b
    · rw [hTin p θ (Ioo_subset_Icc_self hi)] at e
      have := congrArg (fun v : E₄ => v 3) e
      simp at this
      exact (hpos p.1 θ hi).ne' this
    · rw [hTout p θ hθ hi] at e
      exact ne_zero_of_mem_unit_sphere (K i θ) e
  have hK1 : ∀ θ, ‖(K i θ : E₄)‖ = 1 := fun θ => norm_eq_of_mem_sphere _
  refine (exists_arcLinks K i h.lt hδ hper T hT hTne
    (fun p θ hθ hn => by rw [hTout p θ hθ hn, hK1, inv_one, one_smul])
    (fun p θ hθ => ?_) (fun p θ hθ φ hφ e => ?_) (fun p θ hθ => ?_) h.rest).imp
    fun U hU => ⟨hU.1, hU.2.1, fun p θ hθ => by rw [hU.2.2 p θ hθ, hTin p θ hθ]⟩
  · -- the immersion
    have hTs : ContDiffAt ℝ ∞ (fun t => T (p, t)) θ :=
      (hT.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hwin θ hθ⟩)).comp θ
        (contDiffAt_const.prodMk contDiffAt_id)
    have hTd := hTs.differentiableAt (by simp)
    have hm : ∀ m, deriv (fun t => T (p, t)) θ m = deriv (fun t => T (p, t) m) θ := fun m =>
      (((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt θ hTd.hasDerivAt).deriv).symm
    refine LinearIndependent.pair_iff.2 fun A B e => ?_
    have ec : ∀ m, A * T (p, θ) m + B * deriv (fun t => T (p, t) m) θ = 0 := fun m => by
      rw [← hm]
      simpa using congrArg (fun v : E₄ => v m) e
    suffices hB : B = 0 by
      rw [hB, zero_smul, add_zero, smul_eq_zero] at e
      exact ⟨e.resolve_right (hTne p θ (hwin θ hθ)), hB⟩
    by_cases hi : θ ∈ Ioo a b
    · have he : ∀ m, deriv (fun t => T (p, t) m) θ =
          deriv (fun t => turnedVec p.2 (R p.1 t) (Z p.1 t) (W p.1 t) m) θ := fun m =>
        EventuallyEq.deriv_eq (by
          filter_upwards [isOpen_Ioo.mem_nhds hi] with t ht
          rw [hTin p t (Ioo_subset_Icc_self ht)])
      have hd : ∀ {G : ℝ → ℝ → ℝ},
          ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ Ioo (a - δ) (b + δ)) →
            DifferentiableAt ℝ (G p.1) θ := fun hG =>
        (((hG.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, hwin θ hθ⟩)).comp θ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
            (by simp))
      have e0 := ec 0
      have e1 := ec 1
      have e2 := ec 2
      have e3 := ec 3
      rw [he, hTin p θ hθ] at e0 e1 e2 e3
      simp only [turnedVec_apply_zero, turnedVec_apply_one, turnedVec_apply_two,
        turnedVec_apply_three, deriv_mul_const (hd hR)] at e0 e1 e2 e3
      refine himm p.1 θ hi A B ?_ e2 e3
      linear_combination Real.cos (2 * π * p.2) * e0 + Real.sin (2 * π * p.2) * e1 -
        (A * R p.1 θ + B * deriv (R p.1) θ) * Real.sin_sq_add_cos_sq (2 * π * p.2)
    · have hend : θ = a ∨ θ = b := by
        rcases hθ.1.eq_or_lt with e' | e'
        · exact Or.inl e'.symm
        · exact Or.inr (le_antisymm hθ.2 (not_lt.1 fun h' => hi ⟨e', h'⟩))
      have h3 : T (p, θ) 3 = 0 := by
        rw [hTout p θ (hwin θ hθ) hi]
        rcases hend with rfl | rfl
        exacts [h.start.2, h.finish.2]
      have hd3 : deriv (fun t => T (p, t) 3) θ = deriv (fun t => (K i t : E₄) 3) θ := by
        have hk : DifferentiableAt ℝ (fun t => (K i t : E₄) 3) θ :=
          (contDiff_euclidean.1 hX 3).differentiable (by simp) θ
        have ht : DifferentiableAt ℝ (fun t => T (p, t) 3) θ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).differentiableAt.comp θ hTd)
        rcases hend with rfl | rfl
        · exact deriv_eq_of_eqOn_Icc (c := θ - δ / 2) (by linarith)
            (right_mem_Icc.2 (by linarith)) ht hk fun t ht' => by
              rw [hTout p t ⟨by linarith [ht'.1], by linarith [ht'.2, h.lt]⟩
                fun hh => by linarith [hh.1, ht'.2]]
        · exact deriv_eq_of_eqOn_Icc (d := θ + δ / 2) (by linarith)
            (left_mem_Icc.2 (by linarith)) ht hk fun t ht' => by
              rw [hTout p t ⟨by linarith [ht'.1, h.lt], by linarith [ht'.2]⟩
                fun hh => by linarith [hh.2, ht'.1]]
      have e3 := ec 3
      rw [h3, hd3, mul_zero, zero_add] at e3
      exact (mul_eq_zero.1 e3).resolve_right (h.deriv_end_ne_zero hend)
  · -- one point, one parameter
    have hne := fun t (ht : t ∈ Ioo a b) => norm_pos_iff.2 (hTne p t (hwin t (Ioo_subset_Icc_self ht)))
    set d := ‖T (p, θ)‖ * ‖T (p, φ)‖⁻¹
    have hd : T (p, θ) = d • T (p, φ) := by
      have := congrArg (‖T (p, θ)‖ • ·) e
      simpa [smul_smul, (hne θ hθ).ne'] using this
    rw [hTin p θ (Ioo_subset_Icc_self hθ), hTin p φ (Ioo_subset_Icc_self hφ)] at hd
    have c : ∀ m, turnedVec p.2 (R p.1 θ) (Z p.1 θ) (W p.1 θ) m =
        d * turnedVec p.2 (R p.1 φ) (Z p.1 φ) (W p.1 φ) m := fun m => by rw [hd]; rfl
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
    simp only [turnedVec_apply_zero, turnedVec_apply_one, turnedVec_apply_two,
      turnedVec_apply_three] at c0 c1 c2 c3
    refine hinj p.1 θ hθ φ hφ d (by have := hne θ hθ; have := hne φ hφ; positivity) ?_ c2 c3
    linear_combination Real.cos (2 * π * p.2) * c0 + Real.sin (2 * π * p.2) * c1 -
      (R p.1 θ - d * R p.1 φ) * Real.sin_sq_add_cos_sq (2 * π * p.2)
  · rw [hTin p θ (Ioo_subset_Icc_self hθ), turnedVec_apply_three]
    exact hpos p.1 θ hθ

end FloerLinks.SphereLoops

end
