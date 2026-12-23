/-
A sphere turned over, as an isotopy of link cobordisms over a disc.
-/
import Canon.Lemmas.Knot.Cobordism.SurfaceColour
import Canon.Lemmas.Knot.SeifertCap
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Over

/-!
# A sphere turned over

An oriented surface is, over a disc of the plane, a sphere whose levels are flat round circles.  A
second orientation of it is equal to the first one elsewhere.  If it is also equal on the sphere,
nothing needs to move; otherwise a half turn of the sphere about a line of the plane carries the one
orientation to the other.  So two link cobordisms with these points that rest outside the disc are
isotopic over it: they orient the part at rest in the same way, by its bottom.

## Main results

* `FurtherNotions.exists_isotopy_of_sphere_turned`: the isotopy of the surface.
* `FurtherNotions.isotopicOver_of_sphere_turned`: the two cobordisms are isotopic over the disc.
-/

open Filter Knot Set
open scoped Manifold ContDiff Topology

namespace FurtherNotions

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section HalfTurn

/-- The pull-back of a pair of forms along a diffeomorphism orients the surface that is carried to
one oriented by the pair. -/
theorem exists_chart_pullback {C C' : Set (E3 × ℝ)}
    {c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)}
    (Ψ : (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ)) (hΨ : Ψ '' C = C')
    (hc : ∀ p ∈ C', ∃ W ξ, IsPositiveChart C' c W ξ ∧ p ∈ ξ '' W) :
    ∀ p ∈ C, ∃ W ξ, IsPositiveChart C (fun p => ((c (Ψ p)).1.comp (fderiv ℝ Ψ p),
      (c (Ψ p)).2.comp (fderiv ℝ Ψ p))) W ξ ∧ p ∈ ξ '' W := by
  intro p hp
  obtain ⟨W, ξ, hξ, r, hr, hrp⟩ := hc (Ψ p) (hΨ ▸ mem_image_of_mem _ hp)
  have hs : ContDiff ℝ ∞ Ψ := Ψ.contMDiff.contDiff
  have hs' : ContDiff ℝ ∞ Ψ.symm := Ψ.symm.contMDiff.contDiff
  have hC : Ψ.symm.toHomeomorph '' C' = C := by
    rw [← hΨ]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (Ψ.symm_apply_apply z).symm ▸ hz
    · exact fun hy => ⟨Ψ y, ⟨y, hy, rfl⟩, Ψ.symm_apply_apply y⟩
  refine ⟨W, Ψ.symm ∘ ξ, ?_, r, hr, ?_⟩
  · have h := hξ.comp_homeomorph Ψ.symm.toHomeomorph hs'
      (c' := fun p => ((c (Ψ p)).1.comp (fderiv ℝ Ψ p), (c (Ψ p)).2.comp (fderiv ℝ Ψ p)))
      fun x hx => ?_
    · rw [hC] at h
      exact h
    · have hinv : ∀ v, fderiv ℝ Ψ (Ψ.symm (ξ x)) (fderiv ℝ Ψ.symm (ξ x) v) = v := fun v => by
        have h1 : HasFDerivAt (Ψ ∘ Ψ.symm) ((fderiv ℝ Ψ (Ψ.symm (ξ x))).comp
            (fderiv ℝ Ψ.symm (ξ x))) (ξ x) :=
          ((hs.differentiable (by simp)) _).hasFDerivAt.comp _
            ((hs'.differentiable (by simp)) _).hasFDerivAt
        have h2 : (Ψ ∘ Ψ.symm : E3 × ℝ → E3 × ℝ) = id := funext fun y => Ψ.apply_symm_apply y
        rw [h2] at h1
        exact congrArg (fun A : (E3 × ℝ) →L[ℝ] (E3 × ℝ) => A v) (h1.unique (hasFDerivAt_id _))
      change 0 < wedge (c (Ψ (Ψ.symm (ξ x))))
        (fderiv ℝ Ψ (Ψ.symm (ξ x)) (fderiv ℝ Ψ.symm (ξ x) (fderiv ℝ ξ x (1, 0))))
        (fderiv ℝ Ψ (Ψ.symm (ξ x)) (fderiv ℝ Ψ.symm (ξ x) (fderiv ℝ ξ x (0, 1))))
      rw [hinv, hinv, Ψ.apply_symm_apply]
      exact hξ.wedge_pos hx
  · rw [Function.comp_apply, hrp, Ψ.symm_apply_apply]

/-- The half turn of the slab about the second axis of its levels. -/
private noncomputable def halfTurn : (E3 × ℝ) →L[ℝ] (E3 × ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun p => (!₂[-p.1 0, p.1 1, -p.1 2], p.2)
    map_add' := fun p p' => by
      refine Prod.ext ?_ rfl
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := fun a p => by
      refine Prod.ext ?_ rfl
      ext i
      fin_cases i <;> simp }

/-- The half turn in coordinates. -/
private theorem halfTurn_apply (p : E3 × ℝ) : halfTurn p = (!₂[-p.1 0, p.1 1, -p.1 2], p.2) := rfl

/-- There is a smooth family of diffeomorphisms of the slab from the identity to a map that is the
half turn near the origin, for a while; they move nothing far from the origin, nor at the two
ends. -/
private theorem exists_turn {ρ r t₁ t₂ : ℝ} (hρ : ρ < r) (h₁ : 0 < t₁) (h₂ : t₂ < 1) :
    ∃ ψ : ℝ → (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (E3 × ℝ) => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧
      (∀ u p, r ≤ ‖p.1‖ ^ 2 ∨ p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) ∧
      ∀ p, ‖p.1‖ ^ 2 < ρ → t₁ / 2 < p.2 → p.2 < (t₂ + 1) / 2 → ψ 1 p = halfTurn p := by
  set θ : ℝ × ℝ → ℝ := fun y => Real.pi * ((1 - smoothStep ρ r y.1) *
    (smoothStep 0 (t₁ / 2) y.2 * (1 - smoothStep ((t₂ + 1) / 2) 1 y.2))) with hθdef
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul ((contDiff_const.sub
    ((contDiff_smoothStep _ _).comp contDiff_fst)).mul (((contDiff_smoothStep _ _).comp
      contDiff_snd).mul (contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_snd))))
  have hs : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {g : X → E3 × ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x => (Twist.rotY (f x * θ (‖(g x).1‖ ^ 2, (g x).2)) (g x).1, (g x).2) :=
    fun hf hg => (Twist.contDiff_rotY_comp (hf.mul (hθ.comp ((hg.fst.norm_sq ℝ).prodMk hg.snd)))
      hg.fst).prodMk hg.snd
  let ψ : ℝ → (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ) := fun u =>
    { toFun := fun p => (Twist.rotY (u * θ (‖p.1‖ ^ 2, p.2)) p.1, p.2)
      invFun := fun p => (Twist.rotY (-u * θ (‖p.1‖ ^ 2, p.2)) p.1, p.2)
      left_inv := fun p => by
        simp only [Twist.norm_sq_rotY, neg_mul, Twist.rotY_neg_rotY]
      right_inv := fun p => by
        simp only [Twist.norm_sq_rotY]
        refine Prod.ext ?_ rfl
        have := Twist.rotY_neg_rotY (-u * θ (‖p.1‖ ^ 2, p.2)) p.1
        rwa [← neg_mul, neg_neg] at this
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hs contDiff_const contDiff_id)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hs contDiff_const contDiff_id) }
  have hψ : ∀ u p, ψ u p = (Twist.rotY (u * θ (‖p.1‖ ^ 2, p.2)) p.1, p.2) := fun _ _ => rfl
  refine ⟨ψ, hs contDiff_fst contDiff_snd, fun p => ?_, fun u p hp => ?_, fun p h1 h2 h3 => ?_⟩
  · rw [hψ, zero_mul, Twist.rotY_zero]
  · have h0 : θ (‖p.1‖ ^ 2, p.2) = 0 := by
      rcases hp with hp | hp | hp
      · simp [θ, smoothStep_of_ge hρ hp]
      · simp [θ, smoothStep_of_le (half_pos h₁) hp]
      · simp [θ, smoothStep_of_ge (show (t₂ + 1) / 2 < 1 by linarith) hp]
    rw [hψ, h0, mul_zero, Twist.rotY_zero]
  · have h0 : θ (‖p.1‖ ^ 2, p.2) = Real.pi := by
      simp [θ, smoothStep_of_le hρ h1.le, smoothStep_of_ge (half_pos h₁) h2.le,
        smoothStep_of_le (show (t₂ + 1) / 2 < 1 by linarith) h3.le]
    rw [hψ, h0, one_mul]
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    · change Real.cos Real.pi * p.1 0 + Real.sin Real.pi * p.1 2 = -p.1 0
      simp
    · rfl
    · change -Real.sin Real.pi * p.1 0 + Real.cos Real.pi * p.1 2 = -p.1 2
      simp

/-- A half turn reverses the orientation of a plane on which it is a reflection. -/
private theorem wedge_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) {u w e : E} {k a b u₀ w₀ : ℝ} (hk : k ≠ 0)
    (he : a • u + b • w = k • e) (hk' : a * u₀ + b * w₀ = k) :
    wedge ab (u - (2 * u₀) • e) (w - (2 * w₀) • e) = -wedge ab u w := by
  have h1 := congrArg ab.1 he
  have h2 := congrArg ab.2 he
  simp only [map_add, map_smul, smul_eq_mul] at h1 h2
  simp only [wedge, map_sub, map_smul, smul_eq_mul]
  refine mul_left_cancel₀ hk ?_
  subst hk'
  linear_combination (2 * u₀ * ab.2 w - 2 * w₀ * ab.2 u) * h1 +
    (2 * w₀ * ab.1 u - 2 * u₀ * ab.1 w) * h2

/-- The half turn reverses a flat surface that contains a round circle of its level, at a point of
the axis on this circle. -/
private theorem wedge_halfTurn {C : Set (E3 × ℝ)}
    {c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ}
    (hφ : IsPositiveChart C c V φ) {x : ℝ × ℝ} (hx : x ∈ V) {k t : ℝ} (hk : k ≠ 0)
    (hp : φ x = (!₂[0, k, 0], t))
    (hC : ∀ a : ℝ, ((!₂[k * Real.sin a, k * Real.cos a, 0], t) : E3 × ℝ) ∈ C)
    (hflat : ∀ᶠ p in 𝓝 (φ x), p ∈ C → p.1 2 = 0)
    (ab : ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)) :
    wedge ab (halfTurn (fderiv ℝ φ x (1, 0))) (halfTurn (fderiv ℝ φ x (0, 1))) =
      -wedge ab (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) := by
  -- the tangent plane is horizontal in the third coordinate
  have h2 : ∀ v, (fderiv ℝ φ x v).1 2 = 0 := by
    intro v
    let l : (E3 × ℝ) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 2).comp (.fst ℝ E3 ℝ)
    have hz : l ∘ φ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(hφ.differentiableAt hx).continuousAt.eventually hflat,
        hφ.isOpen.mem_nhds hx] with y hy hyV using hy (hφ.mapsTo hyV)
    have hd := (l.hasFDerivAt.comp x (hφ.differentiableAt hx).hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hz)
    exact congrArg (fun B : ℝ × ℝ →L[ℝ] ℝ => B v) hd
  -- it contains the tangent of the circle
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ v, fderiv ℝ φ x v = k • (!₂[1, 0, 0], 0) := by
    let Φ : ℝ × ℝ → E3 × ℝ := fun y =>
      Real.sin y.1 • (k • (!₂[1, 0, 0], 0)) + Real.cos y.1 • (k • (!₂[0, 1, 0], 0)) + (0, t)
    have hΦ : ∀ y, Φ y = (!₂[k * Real.sin y.1, k * Real.cos y.1, 0], t) := fun y => by
      refine Prod.ext ?_ (by simp [Φ])
      ext i
      fin_cases i <;> simp [Φ, mul_comm]
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1) (.fst ℝ ℝ ℝ) ((0, 0) : ℝ × ℝ) := hasFDerivAt_fst
    have h := ((h1.sin.smul_const (k • ((!₂[1, 0, 0], 0) : E3 × ℝ))).add
      (h1.cos.smul_const (k • ((!₂[0, 1, 0], 0) : E3 × ℝ)))).add_const ((0, t) : E3 × ℝ)
    obtain ⟨v, hv⟩ := hφ.fderiv_mem_range_of_eventually_mem (Φ := Φ) h.differentiableAt
      (.of_forall fun y => (hΦ y).symm ▸ hC y.1) hx ((hΦ _).trans (by simp [hp])) (1, 0)
    refine ⟨v, hv.trans ?_⟩
    rw [show fderiv ℝ Φ (0, 0) = _ from h.fderiv]
    simp
  rw [continuousLinearMap_apply_prodMk] at hab
  have hA : ∀ v, halfTurn (fderiv ℝ φ x v) = fderiv ℝ φ x v -
      (2 * (fderiv ℝ φ x v).1 0) • ((!₂[1, 0, 0], 0) : E3 × ℝ) := by
    intro v
    rw [halfTurn_apply]
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i
    · simp only [Prod.fst_sub, Prod.smul_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change -(fderiv ℝ φ x v).1 0 = (fderiv ℝ φ x v).1 0 - 2 * (fderiv ℝ φ x v).1 0 * 1
      ring
    · simp
    · simp [h2 v]
  rw [hA, hA]
  refine wedge_reflect ab hk hab ?_
  have := congrArg (fun p : E3 × ℝ => p.1 0) hab
  simpa using this

end HalfTurn

/-- The disc of radius `r` in coordinates. -/
private theorem mem_vertCylinder_closedBall {r : ℝ} (hr : 0 ≤ r) (x : E3) :
    x ∈ vertCylinder (Metric.closedBall 0 r) ↔ x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 := by
  rw [vertCylinder, mem_preimage, mem_closedBall_zero_iff,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rfl

/-- The square of the norm of a point of space. -/
private theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The sphere with the flat round levels of squared radius `q t` is connected. -/
private theorem exists_isPreconnected_sphere {r : ℝ} {q : ℝ → ℝ} (hq : Continuous q) {t₁ t₂ : ℝ}
    (hq0 : ∀ t, t ∈ Icc t₁ t₂ ↔ 0 ≤ q t) (hr : 0 ≤ r) (hqr : ∀ t, q t < r ^ 2) {C : Set (E3 × ℝ)}
    (hin : ∀ x ∈ vertCylinder (Metric.closedBall 0 r), ∀ t,
      (x, t) ∈ C ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = q t) :
    ∃ I : Set (E3 × ℝ), IsPreconnected I ∧ I ⊆ C ∧
      (∀ t ∈ Icc t₁ t₂, ∀ a : ℝ, (!₂[√(q t) * Real.sin a, √(q t) * Real.cos a, 0], t) ∈ I) ∧
      ∀ p ∈ C, p.1 ∈ vertCylinder (Metric.closedBall 0 r) → p ∈ I := by
  set σ : ℝ × ℝ → E3 × ℝ := fun y =>
    (!₂[√(q y.1) * Real.sin y.2, √(q y.1) * Real.cos y.2, 0], y.1) with hσ
  have hσc : Continuous σ := by
    have hs : Continuous fun y : ℝ × ℝ => √(q y.1) := (hq.comp continuous_fst).sqrt
    refine Continuous.prodMk ?_ continuous_fst
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hs.mul (Real.continuous_sin.comp continuous_snd)
    · exact hs.mul (Real.continuous_cos.comp continuous_snd)
    · exact continuous_const
  refine ⟨σ '' (Icc t₁ t₂ ×ˢ univ),
    (isPreconnected_Icc.prod isPreconnected_univ).image σ hσc.continuousOn, ?_,
    fun t ht a => ⟨(t, a), ⟨ht, mem_univ _⟩, rfl⟩, ?_⟩
  · rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
    have h1 : (σ y).1 0 ^ 2 + (σ y).1 1 ^ 2 = q y.1 := by
      change (√(q y.1) * Real.sin y.2) ^ 2 + (√(q y.1) * Real.cos y.2) ^ 2 = q y.1
      rw [mul_pow, mul_pow, Real.sq_sqrt ((hq0 _).1 hy), ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    exact (hin _ ((mem_vertCylinder_closedBall hr _).2 (h1.trans_le (hqr _).le)) _).2 ⟨rfl, h1⟩
  · rintro ⟨x, t⟩ hp hx
    obtain ⟨h2, h3⟩ := (hin x hx t).1 hp
    have ht : t ∈ Icc t₁ t₂ := (hq0 t).2 (h3 ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine ⟨(t, Complex.arg ⟨x 1, x 0⟩), ⟨ht, mem_univ _⟩, Prod.ext ?_ rfl⟩
    have hz : √(q t) = ‖(⟨x 1, x 0⟩ : ℂ)‖ := by
      rw [← h3, Complex.norm_def, Complex.normSq_mk]
      ring_nf
    ext i
    fin_cases i
    · change √(q t) * Real.sin (Complex.arg ⟨x 1, x 0⟩) = x 0
      rw [hz, Complex.norm_mul_sin_arg]
    · change √(q t) * Real.cos (Complex.arg ⟨x 1, x 0⟩) = x 1
      rw [hz, Complex.norm_mul_cos_arg]
    · exact h2.symm

/-- **A sphere turned over.**  Over the disc of radius `r` an oriented surface is a sphere, whose
level at the time `t` is a flat round circle, and a second orientation of it is equal to the first
one elsewhere.  Then an isotopy that moves nothing elsewhere carries the surface to itself and the
first orientation to the second one. -/
theorem exists_isotopy_of_sphere_turned {C : Set (E3 × ℝ)}
    {c c' : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)} {r : ℝ} {q : ℝ → ℝ}
    (hq : Continuous q) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ < 1)
    (hneg : ∀ t ∉ Icc t₁ t₂, q t < 0)
    (hpos : ∀ t ∈ Ioo t₁ t₂, 0 < q t) (hr : 0 < r) (hqr : ∀ t, q t < r ^ 2)
    (hc : ∀ p ∈ C, ∃ W ξ, IsPositiveChart C c W ξ ∧ p ∈ ξ '' W)
    (hc' : ∀ p ∈ C, ∃ W ξ, IsPositiveChart C c' W ξ ∧ p ∈ ξ '' W)
    (hin : ∀ x ∈ vertCylinder (Metric.closedBall 0 r), ∀ t,
      (x, t) ∈ C ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = q t)
    (hout : ∀ p ∈ C, p.1 ∉ vertCylinder (Metric.closedBall 0 r) →
      orientationTurn C c c' p = false) :
    ∃ ψ : ℝ → (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (E3 × ℝ) => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧
      (∀ u, ∀ p ∉ vertCylinder (Metric.closedBall 0 r) ×ˢ Ioo 0 1, ψ u p = p) ∧ ψ 1 '' C = C ∧
      ∀ V φ, IsPositiveChart C c V φ → IsPositiveChart C c' V (ψ 1 ∘ φ) := by
  have hq0 : ∀ t, t ∈ Icc t₁ t₂ ↔ 0 ≤ q t := by
    refine fun t => ⟨fun ht => ?_, fun ht => by_contra fun h => (hneg t h).not_ge ht⟩
    rw [← closure_Ioo h₁₂.ne] at ht
    exact closure_minimal (fun t ht => (hpos t ht).le) (isClosed_le continuous_const hq) ht
  have hV := mem_vertCylinder_closedBall hr.le
  obtain ⟨I, hI, hIC, hcirc, hCI⟩ := exists_isPreconnected_sphere hq hq0 hr.le hqr hin
  obtain ⟨t₀, ht₀⟩ : (Ioo t₁ t₂).Nonempty := nonempty_Ioo.2 h₁₂
  have hk : 0 < √(q t₀) := Real.sqrt_pos.2 (hpos t₀ ht₀)
  have hp₀ : (!₂[0, √(q t₀), 0], t₀) ∈ I := by
    simpa using hcirc t₀ (Ioo_subset_Icc_self ht₀) 0
  -- an orientation that agrees elsewhere and at one point of the sphere agrees everywhere
  have key : ∀ {d : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)},
      (∀ p ∈ C, ∃ W ξ, IsPositiveChart C d W ξ ∧ p ∈ ξ '' W) →
      (∀ p ∈ C, p.1 ∉ vertCylinder (Metric.closedBall 0 r) → d p = c' p) →
      orientationTurn C c d (!₂[0, √(q t₀), 0], t₀) = false →
      ∀ p ∈ C, orientationTurn C c d p = false := by
    intro d hd hdc h₀ p hp
    by_cases hx : p.1 ∈ vertCylinder (Metric.closedBall 0 r)
    · rw [← h₀]
      exact hI.constant ((continuousOn_orientationTurn hc hd).mono hIC) (hCI p hp hx) hp₀
    · rw [← hout p hp hx, orientationTurn, hdc p hp hx, orientationTurn]
  cases hb : orientationTurn C c c' (!₂[0, √(q t₀), 0], t₀)
  · -- equal orientations: nothing moves
    exact ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, by simp,
      fun V φ hφ => hφ.of_orientationTurn_eq hc hc hc' fun p hp =>
        (orientationTurn_turnCoframe hc hp (b := false) rfl).trans
          (key hc' (fun _ _ _ => rfl) hb p hp).symm⟩
  -- opposite orientations: a half turn
  obtain ⟨tm, -, htm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h₁₂.le) hq.continuousOn
  obtain ⟨ρ, hρ, hρr⟩ := exists_between (hqr tm)
  obtain ⟨ψ, hψ, hψ0, hfix, hhalf⟩ := exists_turn hρr h₁ h₂
  have hfar : ∀ x : E3, x ∉ vertCylinder (Metric.closedBall 0 r) → r ^ 2 < ‖x‖ ^ 2 := fun x hx => by
    rw [hV, not_le] at hx
    rw [norm_sq_eq]
    nlinarith [sq_nonneg (x 2)]
  have hnear : ∀ p ∈ C, p.1 ∈ vertCylinder (Metric.closedBall 0 r) →
      ‖p.1‖ ^ 2 < ρ ∧ t₁ / 2 < p.2 ∧ p.2 < (t₂ + 1) / 2 := by
    rintro ⟨x, t⟩ hp hx
    obtain ⟨h2, h3⟩ := (hin x hx t).1 hp
    have ht : t ∈ Icc t₁ t₂ := (hq0 t).2 (h3 ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine ⟨?_, by linarith [ht.1], by linarith [ht.2]⟩
    rw [norm_sq_eq, h2, h3]
    simpa using (htm ht).trans_lt hρ
  have hself : ∀ p ∈ C, ψ 1 p ∈ C ∧ ψ 1 (ψ 1 p) = p := by
    rintro ⟨x, t⟩ hp
    by_cases hx : x ∈ vertCylinder (Metric.closedBall 0 r)
    · obtain ⟨h4, h5, h6⟩ := hnear _ hp hx
      obtain ⟨h2, h3⟩ := (hin x hx t).1 hp
      rw [hhalf _ h4 h5 h6]
      have hx' : (halfTurn (x, t)).1 ∈ vertCylinder (Metric.closedBall 0 r) := by
        rw [hV] at hx ⊢
        simpa [halfTurn_apply] using hx
      have hp' : halfTurn (x, t) ∈ C :=
        (hin _ hx' t).2 ⟨by simp [halfTurn_apply, h2], by simpa [halfTurn_apply] using h3⟩
      obtain ⟨h4', h5', h6'⟩ := hnear _ hp' hx'
      rw [hhalf _ h4' h5' h6']
      refine ⟨hp', Prod.ext ?_ rfl⟩
      ext i
      fin_cases i <;> simp [halfTurn_apply]
    · have e := hfix 1 (x, t) (Or.inl (hfar x hx).le)
      rw [e]
      exact ⟨hp, e⟩
  have himg : ψ 1 '' C = C :=
    subset_antisymm (image_subset_iff.2 fun p hp => (hself p hp).1)
      fun p hp => ⟨_, (hself p hp).1, (hself p hp).2⟩
  have hd := exists_chart_pullback (ψ 1) himg hc'
  -- elsewhere nothing moves
  have hfixd : ∀ p ∈ C, p.1 ∉ vertCylinder (Metric.closedBall 0 r) →
      ((c' (ψ 1 p)).1.comp (fderiv ℝ (ψ 1) p), (c' (ψ 1 p)).2.comp (fderiv ℝ (ψ 1) p)) = c' p := by
    intro p _ hx
    have hd : fderiv ℝ (ψ 1) p = .id ℝ _ := by
      refine ((hasFDerivAt_id _).congr_of_eventuallyEq ?_).fderiv
      filter_upwards [(continuous_fst.norm.pow 2).continuousAt.eventually_const_lt (hfar _ hx)]
        with p' hp'
      exact hfix 1 p' (Or.inl hp'.le)
    rw [hd, hfix 1 p (Or.inl (hfar _ hx).le)]
    rfl
  -- at a point of the axis the half turn reverses the sphere
  have h₀ : orientationTurn C c (fun p => ((c' (ψ 1 p)).1.comp (fderiv ℝ (ψ 1) p),
      (c' (ψ 1 p)).2.comp (fderiv ℝ (ψ 1) p))) (!₂[0, √(q t₀), 0], t₀) = false := by
    have hin₀ : (!₂[0, √(q t₀), 0] : E3) ∈ vertCylinder (Metric.closedBall 0 r) := by
      rw [hV]
      simpa [Real.sq_sqrt (hpos t₀ ht₀).le] using (hqr t₀).le
    obtain ⟨h4, h5, h6⟩ := hnear _ (hIC hp₀) hin₀
    have hball : ∀ᶠ p : E3 × ℝ in 𝓝 (!₂[0, √(q t₀), 0], t₀), ‖p.1‖ ^ 2 < ρ :=
      (continuous_fst.norm.pow 2).continuousAt.eventually_lt_const h4
    have hev : ψ 1 =ᶠ[𝓝 (!₂[0, √(q t₀), 0], t₀)] halfTurn := by
      filter_upwards [hball, continuousAt_snd.eventually_const_lt h5,
        continuousAt_snd.eventually_lt_const h6] with p using hhalf p
    have hflat : ∀ᶠ p : E3 × ℝ in 𝓝 (!₂[0, √(q t₀), 0], t₀), p ∈ C → p.1 2 = 0 := by
      filter_upwards [hball] with p hp hpC
      refine ((hin p.1 (by_contra fun h => ?_) p.2).1 hpC).1
      linarith [hfar _ h]
    obtain ⟨W, ξ, hξ, y, hy, hyp⟩ := hc _ (hIC hp₀)
    rw [← hyp] at hb hev hflat ⊢
    refine hξ.orientationTurn_eq hy (b := false) ?_
    have hd : fderiv ℝ (ψ 1) (ξ y) = halfTurn :=
      (halfTurn.hasFDerivAt.congr_of_eventuallyEq hev).fderiv
    have hself : ψ 1 (ξ y) = ξ y := by
      rw [hev.self_of_nhds, hyp, halfTurn_apply]
      simp
    change 0 < wedge (c' (ψ 1 (ξ y))) (fderiv ℝ (ψ 1) (ξ y) (fderiv ℝ ξ y (1, 0)))
      (fderiv ℝ (ψ 1) (ξ y) (fderiv ℝ ξ y (0, 1)))
    rw [hd, hself, wedge_halfTurn hξ hy hk.ne' hyp
      (fun a => hIC (hcirc t₀ (Ioo_subset_Icc_self ht₀) a)) hflat]
    exact neg_pos.2 ((hξ.orientationTurn_eq_true hy).1 hb)
  refine ⟨ψ, hψ, hψ0, fun u p hp => hfix u p ?_, himg, fun V φ hφ => ?_⟩
  · by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hp ⟨by_contra fun hx => hcon.1.not_ge (hfar _ hx).le, hcon.2⟩
  have h := hφ.comp_homeomorph (ψ 1).toHomeomorph (ψ 1).contMDiff.contDiff (c' := c') fun x hx => ?_
  · rwa [show (ψ 1).toHomeomorph '' C = C from himg] at h
  · have h := hφ.wedge_turn_pos hx hd
    rw [key hd hfixd h₀ _ (hφ.mapsTo hx)] at h
    exact h

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}
  {S S' : LinkCobordism L₀ L₁}

/-- Over a point of the first link at which the link cobordism rests, an orientation is that of the
cobordism if it is that of a cobordism between the same links below the bottom. -/
theorem orientationTurn_eq_false_of_rest {c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)}
    (hc : ∀ p ∈ S.carrier, ∃ W ξ, IsPositiveChart S.carrier c W ξ ∧ p ∈ ξ '' W) {x : E3}
    (hx : x ∈ L₀.carrier) (hline : ∀ u, (x, u) ∈ S.carrier) (hbot : c (x, -1) = S'.coframe (x, -1))
    (t : ℝ) : orientationTurn S.carrier S.coframe c (x, t) = false := by
  refine ((isPreconnected_range (f := fun u : ℝ => (x, u)) (by fun_prop)).constant
    ((continuousOn_orientationTurn S.exists_chart' hc).mono (range_subset_iff.2 hline)) ⟨t, rfl⟩
    ⟨-1, rfl⟩).trans ?_
  refine orientationTurn_turnCoframe S.exists_chart' (hline _) ?_
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', hb'⟩ := S'.bottom'
  rw [hbot, (hb' (-1) (by linarith)).2 i s]
  exact ((hb (-1) (by linarith)).2 i s).symm

/-- **A sphere turned over.**  Two link cobordisms have the same points: over the disc of radius
`r` a sphere, whose level at the time `t` is a flat round circle, and elsewhere the product of the
first link with the times.  Then they are isotopic over this disc, however the two spheres are
oriented. -/
theorem isotopicOver_of_sphere_turned {r : ℝ} {q : ℝ → ℝ} (hq : Continuous q) {t₁ t₂ : ℝ}
    (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ < 1) (hneg : ∀ t ∉ Icc t₁ t₂, q t < 0)
    (hpos : ∀ t ∈ Ioo t₁ t₂, 0 < q t) (hr : 0 < r) (hqr : ∀ t, q t < r ^ 2)
    (hcar : S.carrier = S'.carrier)
    (hout : ∀ x ∉ vertCylinder (Metric.closedBall 0 r), ∀ t, (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier)
    (hin : ∀ x ∈ vertCylinder (Metric.closedBall 0 r), ∀ t,
      (x, t) ∈ S.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = q t) :
    IsotopicOver (Metric.closedBall 0 r) S S' := by
  have hS' := S'.exists_chart_of_carrier hcar.symm
  obtain ⟨ψ, hψ, hψ0, hfix, himg, hch⟩ := exists_isotopy_of_sphere_turned hq h₁ h₁₂ h₂ hneg hpos hr
    hqr S.exists_chart' hS' hin fun p hp hx => orientationTurn_eq_false_of_rest hS'
      ((hout p.1 hx p.2).1 hp) (fun u => (hout p.1 hx u).2 ((hout p.1 hx p.2).1 hp)) rfl p.2
  exact ⟨hout, ψ, hψ, hψ0, hfix, himg.trans hcar, fun V φ hφ => hcar ▸ hch V φ hφ⟩

end FurtherNotions
