/-
Loops that turn an arc with a direction that varies along the axis.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleChange

/-!
# Turned arcs drawn as graphs over the axis

The arc of a turned arc is moved by multiplying its horizontal part with complex numbers of
modulus at least one that depend on the time and the height.  It then stays outside the ball.
When these numbers are never opposite to the direction of the full turn, the loop has the value
of the full turn.

## Main definitions and results

* `FloerLinks.SphereLoops.swungPoint`: a point with its horizontal part multiplied.
* `FloerLinks.SphereLoops.IsTurnedArc.exists_fullTurn`: the full turn of an arc with a radius.
* `FloerLinks.SphereLoops.IsTurnedArc.exists_swungLoop`: the loops of such arcs.
* `FloerLinks.SphereLoops.IsTurnedArc.map_eq_segTo_swung`: their values.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Knot Set CategoryTheory Filter

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}

/-- The point `(x, 0, z)` moved to `(x g.re, x g.im, z)`. -/
def swungPoint (g : ℂ) (p : E₃) : E₃ := !₂[p 0 * g.re, p 0 * g.im, p 2]

/-- The offset of a point `(1, 0, z)` moved by `g`. -/
def swingOffset (g : ℂ) : E₃ := !₂[g.re - 1, g.im, 0]

/-- The unit number in the direction of the full turn at a time. -/
def turnDirection (t : ℝ) : ℂ :=
  ⟨Real.cos (2 * Real.pi * Link.Isotopy.profile t), Real.sin (2 * Real.pi * Link.Isotopy.profile t)⟩

/-- The components of the link with the arc moved by `g`, along a radius `ρ` of the arc. -/
def swungCurve (L : Link (𝓡 3) E₃ n) (i : Fin n) (ρ : ℝ → ℝ) (g : ℝ → ℂ) (j : Fin n) (θ : ℝ) :
    E₃ :=
  L j θ + (if j = i then ρ θ else 0) • swingOffset (g (L j θ 2))

/-- The distance from the axis along the arc, continued by zero. -/
structure IsArcRadius (L : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ) (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  periodic : Function.Periodic ρ (2 * Real.pi)
  eq_arc : ∀ θ ∈ Icc a b, ρ θ = L i θ 0
  eq_off : ∀ θ ∈ Icc b (a + 2 * Real.pi), ρ θ = 0

theorem contDiff_turnDirection : ContDiff ℝ ∞ turnDirection := by
  have h : ContDiff ℝ ∞ fun t => 2 * Real.pi * Link.Isotopy.profile t :=
    contDiff_const.mul Link.Isotopy.contDiff_profile
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((Real.contDiff_cos.comp h).prodMk (Real.contDiff_sin.comp h))

theorem norm_turnDirection (t : ℝ) : ‖turnDirection t‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
  simp only [turnDirection]
  linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * Link.Isotopy.profile t)

theorem turnDirection_of_le {t : ℝ} (h : t ≤ 1 / 3) : turnDirection t = 1 := by
  simp [turnDirection, Link.Isotopy.profile_of_le h, Complex.ext_iff]

theorem turnDirection_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : turnDirection t = 1 := by
  simp [turnDirection, Link.Isotopy.profile_of_ge h, Complex.ext_iff]

theorem swungPoint_one {p : E₃} (h : p 1 = 0) : swungPoint 1 p = p := by
  ext k
  fin_cases k <;> simp [swungPoint, h]

theorem axisTurn_eq_swungPoint {p : E₃} (h : p 1 = 0) (t : ℝ) :
    Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) p = swungPoint (turnDirection t) p := by
  ext k
  fin_cases k <;> simp [swungPoint, turnDirection, Lasagna.axisTurn, Lasagna.blockMap_apply,
    Lasagna.turnColumn, Lasagna.turnColumn', Lasagna.axisVec, h]

theorem contDiff_swingOffset {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun p => swingOffset (g p) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp [swingOffset]
  · exact (Complex.reCLM.contDiff.comp hg).sub contDiff_const
  · exact Complex.imCLM.contDiff.comp hg
  · exact contDiff_const

/-- The derivative of a coordinate of a curve. -/
theorem hasDerivAt_coord {F : ℝ → E₃} {F' : E₃} {x : ℝ} (h : HasDerivAt F F' x) (c : Fin 3) :
    HasDerivAt (fun y => F y c) (F' c) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp_hasDerivAt x h

/-- Every parameter is, up to periods, on the open arc or off it. -/
theorem exists_reduced (i : Fin n) (a b : ℝ) (j : Fin n) (θ : ℝ) :
    ∃ k : ℤ, (j = i ∧ θ + k * (2 * Real.pi) ∈ Ioo a b) ∨
      OffArc i a b j (θ + k * (2 * Real.pi)) := by
  rcases eq_or_ne j i with rfl | hj
  · obtain ⟨k, hk⟩ := exists_param a b θ
    exact ⟨k, hk.imp (fun h => ⟨rfl, h⟩) Or.inr⟩
  · exact ⟨0, Or.inr (Or.inl hj)⟩

/-- Links that agree on the arc and off it are equal. -/
theorem ext_of_arc {M M' : Link (𝓡 3) E₃ n} (hon : ∀ θ ∈ Ioo a b, M i θ = M' i θ)
    (hoff : ∀ j θ, OffArc i a b j θ → M j θ = M' j θ) : M = M' := by
  refine Link.ext fun j θ => ?_
  obtain ⟨k, hk⟩ := exists_reduced i a b j θ
  rw [← (M.periodic j).int_mul k θ, ← (M'.periodic j).int_mul k θ]
  rcases hk with ⟨rfl, h⟩ | h
  exacts [hon _ h, hoff _ _ h]

namespace IsTurnedArc

variable (hL : IsTurnedArc L i a b)

include hL

/-- An isotopy that turns the arc fully gives a radius of the arc. -/
theorem exists_radius {f : Link.Isotopy L L} (hfix : FixesOffArc f i a b)
    (hturn : ∀ t, ∀ θ ∈ Icc a b,
      f.toFun t i θ = Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) (L i θ)) :
    ∃ ρ, IsArcRadius L i a b ρ := by
  obtain ⟨t, ht⟩ : ∃ t, Link.Isotopy.profile t = 1 / 2 :=
    intermediate_value_univ 0 1 Link.Isotopy.contDiff_profile.continuous
      (by rw [Link.Isotopy.profile_of_le (by norm_num), Link.Isotopy.profile_of_ge (by norm_num)]
          norm_num)
  have hc : ∀ M : Link (𝓡 3) E₃ n, ContDiff ℝ ∞ fun θ => M i θ 0 := fun M =>
    contDiff_euclidean.1 (M.contMDiff i).contDiff 0
  refine ⟨fun θ => (L i θ 0 - f.toFun t i θ 0) / 2, ⟨((hc _).sub (hc _)).div_const 2,
    fun θ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩⟩
  · simp only [L.periodic i θ, (f.toFun t).periodic i θ]
  · rw [hturn t θ hθ, axisTurn_eq_swungPoint (hL.plane θ hθ)]
    simp only [swungPoint, turnDirection, ht]
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp
  · simp [hfix t i θ (Or.inr hθ)]

variable {ρ : ℝ → ℝ} (hρ : IsArcRadius L i a b ρ)

include hρ

omit hL in
theorem swungCurve_off (g : ℝ → ℂ) {j : Fin n} {θ : ℝ} (h : OffArc i a b j θ) :
    swungCurve L i ρ g j θ = L j θ := by
  unfold swungCurve
  split_ifs with hj
  · simp [hρ.eq_off θ (h.resolve_left (not_not.2 hj))]
  · simp

theorem swungCurve_arc (g : ℝ → ℂ) {θ : ℝ} (h : θ ∈ Icc a b) :
    swungCurve L i ρ g i θ = swungPoint (g (L i θ 2)) (L i θ) := by
  rw [swungCurve, if_pos rfl, hρ.eq_arc θ h]
  ext k
  fin_cases k <;> simp [swungPoint, swingOffset, hL.plane θ h]
  ring

omit hL in
theorem periodic_swungCurve (g : ℝ → ℂ) (j : Fin n) :
    Function.Periodic (swungCurve L i ρ g j) (2 * Real.pi) := fun θ => by
  simp only [swungCurve, L.periodic j θ, hρ.periodic θ]

omit hL in
theorem contDiff_swungCurve {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℝ → ℂ}
    (hg : ContDiff ℝ ∞ fun q : P × ℝ => g q.1 q.2) (j : Fin n) :
    ContDiff ℝ ∞ fun q : P × ℝ => swungCurve L i ρ (g q.1) j q.2 := by
  have hl : ContDiff ℝ ∞ fun q : P × ℝ => L j q.2 := (L.contMDiff j).contDiff.comp contDiff_snd
  refine hl.add ?_
  have hs : ContDiff ℝ ∞ fun q : P × ℝ => if j = i then ρ q.2 else 0 := by
    split_ifs
    exacts [hρ.smooth.comp contDiff_snd, contDiff_const]
  exact hs.smul (contDiff_swingOffset (hg.comp (contDiff_fst.prodMk (contDiff_euclidean.1 hl 2))))

variable {g : ℝ → ℂ}

/-- The moved arc stays outside the ball. -/
theorem one_lt_norm_swungCurve (h1 : ∀ z, 1 ≤ ‖g z‖) {θ : ℝ} (h : θ ∈ Ioo a b) :
    1 < ‖swungCurve L i ρ g i θ‖ := by
  rw [hL.swungCurve_arc hρ g (Ioo_subset_Icc_self h)]
  refine (hL.outside θ h).trans_le ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_three, norm_sq_eq_sum_three]
  have hsq : 1 ≤ (g (L i θ 2)).re * (g (L i θ 2)).re + (g (L i θ 2)).im * (g (L i θ 2)).im := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact one_le_pow₀ (h1 _)
  simp [swungPoint, hL.plane θ (Ioo_subset_Icc_self h)]
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (L i θ 0))]

/-- The moved link has no double points. -/
theorem injective_swungCurve (h1 : ∀ z, 1 ≤ ‖g z‖) {j k : Fin n} {s t : ℝ}
    (e : swungCurve L i ρ g j s = swungCurve L i ρ g k t) :
    j = k ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  obtain ⟨p, hp⟩ := exists_reduced i a b j s
  obtain ⟨q, hq⟩ := exists_reduced i a b k t
  rw [← ((periodic_swungCurve hρ g) j).int_mul p s,
    ← ((periodic_swungCurve hρ g) k).int_mul q t] at e
  suffices h : L j (s + p * (2 * Real.pi)) = L k (t + q * (2 * Real.pi)) by
    obtain ⟨hjk, m, hm⟩ := L.injective h
    exact ⟨hjk, m - p + q, by push_cast; linarith⟩
  rcases hp with ⟨hj, hs⟩ | hs <;> rcases hq with ⟨hk, ht⟩ | ht
  · subst hj; subst hk
    rw [hL.swungCurve_arc hρ g (Ioo_subset_Icc_self hs),
      hL.swungCurve_arc hρ g (Ioo_subset_Icc_self ht)] at e
    have e2 := congrArg (fun v : E₃ => v 2) e
    have e0 := congrArg (fun v : E₃ => v 0) e
    have e1 := congrArg (fun v : E₃ => v 1) e
    simp [swungPoint] at e0 e1 e2
    rw [← e2] at e0 e1
    have hx : L k (s + p * (2 * Real.pi)) 0 = L k (t + q * (2 * Real.pi)) 0 := by
      by_contra hne
      have := h1 (L k (s + p * (2 * Real.pi)) 2)
      rw [show g (L k (s + p * (2 * Real.pi)) 2) = 0 from Complex.ext
        (mul_left_cancel₀ (sub_ne_zero.2 hne) (by rw [sub_mul]; simp; linarith))
        (mul_left_cancel₀ (sub_ne_zero.2 hne) (by rw [sub_mul]; simp; linarith)), norm_zero] at this
      linarith
    ext c
    fin_cases c
    exacts [hx, (hL.plane _ (Ioo_subset_Icc_self hs)).trans
      (hL.plane _ (Ioo_subset_Icc_self ht)).symm, e2]
  · subst hj
    have := hL.one_lt_norm_swungCurve hρ h1 hs
    rw [e, swungCurve_off hρ g ht] at this
    exact absurd (hL.inside _ _ ht) this.not_ge
  · subst hk
    have := hL.one_lt_norm_swungCurve hρ h1 ht
    rw [← e, swungCurve_off hρ g hs] at this
    exact absurd (hL.inside _ _ hs) this.not_ge
  · rwa [swungCurve_off hρ g hs, swungCurve_off hρ g ht] at e

/-- The moved link is immersed. -/
theorem deriv_swungCurve_ne_zero (hg : ContDiff ℝ ∞ g) (h1 : ∀ z, 1 ≤ ‖g z‖) (j : Fin n) (θ : ℝ) :
    deriv (swungCurve L i ρ g j) θ ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_reduced i a b j θ
  have hper : deriv (swungCurve L i ρ g j) θ =
      deriv (swungCurve L i ρ g j) (θ + k * (2 * Real.pi)) := by
    have e : (fun x => swungCurve L i ρ g j (x + k * (2 * Real.pi))) = swungCurve L i ρ g j :=
      funext fun x => (periodic_swungCurve hρ g j).int_mul k x
    conv_lhs => rw [← e, deriv_comp_add_const]
  rw [hper]
  set u := θ + k * (2 * Real.pi)
  have hv : deriv (L j) u ≠ 0 := fun h0 => L.mfderiv_ne_zero j u (by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0]
    simp
    rfl)
  rcases eq_or_ne j i with rfl | hj
  swap
  · rw [show swungCurve L i ρ g j = L j from funext fun x => by simp [swungCurve, hj]]
    exact hv
  set U : ℝ → E₃ := fun z => swingOffset (g z)
  have hU : HasDerivAt U (deriv U (L j u 2)) (L j u 2) :=
    ((contDiff_swingOffset hg).differentiable (by simp) _).hasDerivAt
  have hl : HasDerivAt (L j) (deriv (L j) u) u :=
    (((L.contMDiff j).contDiff).differentiable (by simp) _).hasDerivAt
  have hz : HasDerivAt (fun x => L j x 2) (deriv (L j) u 2) u :=
    hasDerivAt_coord hl 2
  have hr : HasDerivAt ρ (deriv ρ u) u := (hρ.smooth.differentiable (by simp) _).hasDerivAt
  have hd : HasDerivAt (swungCurve L j ρ g j) (deriv (L j) u +
      (ρ u • (deriv (L j) u 2 • deriv U (L j u 2)) + deriv ρ u • U (L j u 2))) u := by
    have hc : HasDerivAt (fun x => U (L j x 2)) (deriv (L j) u 2 • deriv U (L j u 2)) u :=
      HasDerivAt.scomp (h := fun x => L j x 2) u hU hz
    refine (hl.add (hr.smul hc)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [swungCurve, U]
  rw [hd.deriv]
  rcases hk with ⟨-, hu⟩ | hu
  · intro h0
    have hU2 : deriv U (L j u 2) 2 = 0 :=
      (hasDerivAt_coord hU 2).unique
        (by simpa [U, swingOffset] using (hasDerivAt_const (L j u 2) (0 : ℝ)))
    have h2 : deriv (L j) u 2 = 0 := by
      have e2 := congrArg (fun v : E₃ => v 2) h0
      simp [hU2] at e2
      simpa [U, swingOffset] using e2
    have hev : ∀ᶠ x in 𝓝 u, x ∈ Ioo a b := isOpen_Ioo.mem_nhds hu
    have hρ0 : deriv ρ u = deriv (L j) u 0 := hr.unique
      ((hasDerivAt_coord hl 0).congr_of_eventuallyEq
        (hev.mono fun x hx => hρ.eq_arc x (Ioo_subset_Icc_self hx)))
    have hy : deriv (L j) u 1 = 0 :=
      (hasDerivAt_coord hl 1).unique
        ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
          (hev.mono fun x hx => hL.plane x (Ioo_subset_Icc_self hx)))
    have e0 := congrArg (fun v : E₃ => v 0) h0
    have e1 := congrArg (fun v : E₃ => v 1) h0
    simp [h2, U, swingOffset, hρ0, hy] at e0 e1
    have hx : deriv (L j) u 0 = 0 := by
      by_contra hne
      have := h1 (L j u 2)
      rw [show g (L j u 2) = 0 from Complex.ext
          (mul_left_cancel₀ hne (by rw [Complex.zero_re, mul_zero]; linarith))
        (e1.resolve_left hne), norm_zero] at this
      linarith
    refine hv ?_
    ext c
    fin_cases c
    exacts [hx, hy, h2]
  · have hu' := hu.resolve_left (not_not.2 rfl)
    have h0 : ρ u = 0 := hρ.eq_off u hu'
    have h0' : deriv ρ u = 0 :=
      (uniqueDiffOn_Icc (by linarith [hL.lt_period]) u hu').eq_deriv _ hr.hasDerivWithinAt
        ((hasDerivWithinAt_const u _ (0 : ℝ)).congr hρ.eq_off h0)
    simpa [h0, h0'] using hv

/-- **Smooth families of moved links.** -/
theorem exists_swungFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℝ → ℂ}
    (hg : ContDiff ℝ ∞ fun q : P × ℝ => g q.1 q.2) (h1 : ∀ p z, 1 ≤ ‖g p z‖) :
    ∃ Q : P → Link (𝓡 3) E₃ n, Link.IsLinkFamily Q ∧
      (∀ p j θ, OffArc i a b j θ → Q p j θ = L j θ) ∧
      ∀ p, ∀ θ ∈ Icc a b, Q p i θ = swungPoint (g p (L i θ 2)) (L i θ) := by
  have hgp : ∀ p, ContDiff ℝ ∞ (g p) := fun p =>
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hc : ∀ p j, ContDiff ℝ ∞ (swungCurve L i ρ (g p) j) := fun p j =>
    (contDiff_swungCurve hρ hg j).comp ((contDiff_const (c := p)).prodMk contDiff_id)
  let Q : P → Link (𝓡 3) E₃ n := fun p =>
    { toFun := swungCurve L i ρ (g p)
      contMDiff' := fun j => (hc p j).contMDiff
      periodic' := periodic_swungCurve hρ (g p)
      mfderiv_ne_zero' := fun j θ h0 => hL.deriv_swungCurve_ne_zero hρ (hgp p) (h1 p) j θ (by
        rw [mfderiv_eq_fderiv] at h0
        rw [← fderiv_apply_one_eq_deriv, h0]
        rfl)
      injective' := fun j k s t e => hL.injective_swungCurve hρ (h1 p) e }
  refine ⟨Q, fun j => ?_, fun p j θ h => swungCurve_off hρ (g p) h,
    fun p θ h => hL.swungCurve_arc hρ (g p) h⟩
  exact (contDiff_swungCurve hρ hg j).contMDiff.comp
    (contMDiff_fst.prodMk_space contMDiff_snd)

/-- **An arc with a radius carries a full turn.** -/
theorem exists_fullTurn :
    ∃ f : Link.Isotopy L L, FixesOffArc f i a b ∧ ∀ t, ∀ θ ∈ Icc a b,
      f.toFun t i θ = Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) (L i θ) := by
  obtain ⟨P, hP, hoff, hon⟩ := hL.exists_swungFamily hρ (g := fun t _ => turnDirection t)
    (contDiff_turnDirection.comp contDiff_fst) fun t _ => (norm_turnDirection t).ge
  have rest : ∀ t, turnDirection t = 1 → P t = L := fun t ht => ext_of_arc (fun θ hθ => by
    rw [hon t θ (Ioo_subset_Icc_self hθ), ht]
    exact swungPoint_one (hL.plane θ (Ioo_subset_Icc_self hθ))) (hoff t)
  have h1 : P 1 = L := rest 1 (turnDirection_of_ge (by norm_num))
  refine ⟨{ toFun := P
            contMDiff' := hP
            start' := ⟨1 / 3, by norm_num, fun t ht => rest t (turnDirection_of_le ht.le)⟩
            finish' := ⟨1 / 3, by norm_num, fun t ht =>
              (rest t (turnDirection_of_ge (by linarith))).trans h1.symm⟩
            isReparametrization' := by
              rw [h1]
              exact (Link.Isotopy.refl L).isReparametrization' },
    fun t j θ h => hoff t j θ h, fun t θ hθ => ?_⟩
  rw [axisTurn_eq_swungPoint (hL.plane θ hθ)]
  exact hon t θ hθ

omit hρ

variable {f : Link.Isotopy L L} (hfix : FixesOffArc f i a b)
  (hturn : ∀ t, ∀ θ ∈ Icc a b,
    f.toFun t i θ = Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) (L i θ))

include hfix hturn

/-- **The loops of moved arcs.** -/
theorem exists_swungLoop {g : ℝ → ℝ → ℂ} (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2)
    (h1 : ∀ t z, 1 ≤ ‖g t z‖) (hstart : ∀ z, g 0 z = 1) (hend : ∀ z, g 1 z = 1) :
    ∃ P : ℝ → Link (𝓡 3) E₃ n, Link.IsLinkFamily P ∧ P 0 = L ∧ P 1 = L ∧
      (∀ t j θ, OffArc i a b j θ → P t j θ = L j θ) ∧
      ∀ t, ∀ θ ∈ Icc a b, P t i θ = swungPoint (g t (L i θ 2)) (L i θ) := by
  obtain ⟨ρ, hρ⟩ := hL.exists_radius hfix hturn
  obtain ⟨P, hP, hoff, hon⟩ := hL.exists_swungFamily hρ hg h1
  refine ⟨P, hP, ext_of_arc (fun θ hθ => ?_) (hoff 0), ext_of_arc (fun θ hθ => ?_) (hoff 1),
    hoff, hon⟩ <;>
  · rw [hon _ θ (Ioo_subset_Icc_self hθ)]
    simp only [hstart, hend]
    exact swungPoint_one (hL.plane θ (Ioo_subset_Icc_self hθ))

/-- **A loop of moved arcs has the value of the full turn** if it is never opposite to it. -/
theorem map_eq_segTo_swung {C : Type*} [Category C]
    (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C) {g : ℝ → ℝ → ℂ}
    (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2) (h1 : ∀ t z, 1 ≤ ‖g t z‖)
    (hstart : ∀ z, g 0 z = 1) (hend : ∀ z, g 1 z = 1)
    (hopp : ∀ t z, ∀ c : ℝ, 0 ≤ c → g t z ≠ -(c • turnDirection t))
    {P : ℝ → Link (𝓡 3) E₃ n} (hP : Link.IsLinkFamily P) (h0 : P 0 = L) (h1' : P 1 = L)
    (hoff : ∀ t j θ, OffArc i a b j θ → P t j θ = L j θ)
    (hon : ∀ t, ∀ θ ∈ Icc a b, P t i θ = swungPoint (g t (L i θ 2)) (L i θ)) :
    Ψ.map f = Ψ.segTo hP 0 1 h0 h1' := by
  obtain ⟨ρ, hρ⟩ := hL.exists_radius hfix hturn
  -- the numbers between the full turn and `g`
  let w : (ℝ × ℝ) → ℝ → ℂ := fun q z =>
    (1 - Real.smoothTransition q.1) • turnDirection q.2 + Real.smoothTransition q.1 • g q.2 z
  let k : (ℝ × ℝ) → ℝ → ℝ := fun q z =>
    (1 - Real.smoothTransition q.1) + Real.smoothTransition q.1 * ‖g q.2 z‖
  let W : (ℝ × ℝ) → ℝ → ℂ := fun q z => k q z • (‖w q z‖⁻¹ • w q z)
  have hg0 : ∀ t z, g t z ≠ 0 := fun t z h => by
    have := h1 t z
    rw [h, norm_zero] at this
    linarith
  have hw : ∀ q z, w q z ≠ 0 := by
    intro q z h
    rcases (Real.smoothTransition.nonneg q.1).eq_or_lt with hs | hs
    · have : turnDirection q.2 = 0 := by simpa [w, ← hs] using h
      simpa [this] using norm_turnDirection q.2
    · refine hopp q.2 z ((1 - Real.smoothTransition q.1) / Real.smoothTransition q.1)
        (div_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) hs.le) ?_
      rw [div_eq_inv_mul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hs.ne']
      exact eq_neg_of_add_eq_zero_right h
  have hW1 : ∀ q z, 1 ≤ ‖W q z‖ := fun q z => by
    have h0 := Real.smoothTransition.nonneg q.1
    have h2 := Real.smoothTransition.le_one q.1
    have hk : 1 ≤ k q z := by nlinarith [h1 q.2 z]
    simpa [W, norm_smul, hw q z, abs_of_nonneg (zero_le_one.trans hk)] using hk
  have hσ : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => Real.smoothTransition p.1.1 :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hgp : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => g p.1.2 p.2 :=
    hg.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hwp : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => w p.1 p.2 :=
    ((contDiff_const.sub hσ).smul
      (contDiff_turnDirection.comp (contDiff_snd.comp contDiff_fst))).add (hσ.smul hgp)
  have hWp : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => W p.1 p.2 :=
    ((contDiff_const.sub hσ).add (hσ.mul (hgp.norm ℝ fun p => hg0 _ _))).smul
      (((hwp.norm ℝ fun p => hw _ _).inv fun p => norm_ne_zero_iff.2 (hw _ _)).smul hwp)
  obtain ⟨Q, hQ, qoff, qon⟩ := hL.exists_swungFamily hρ hWp hW1
  have hW0 : ∀ t z, W (0, t) z = turnDirection t := fun t z => by
    simp [W, k, w, norm_turnDirection]
  have hWg : ∀ t z, W (1, t) z = g t z := fun t z => by
    have hn : ‖g t z‖ ≠ 0 := norm_ne_zero_iff.2 (hg0 t z)
    simp [W, k, w, hn]
  have hWrest : ∀ t, (t = 0 ∨ t = 1) → ∀ s z, W (s, t) z = 1 := fun t ht s z => by
    have e : turnDirection t = 1 ∧ g t z = 1 := by
      rcases ht with rfl | rfl
      exacts [⟨turnDirection_of_le (by norm_num), hstart z⟩,
        ⟨turnDirection_of_ge (by norm_num), hend z⟩]
    have hw1 : w (s, t) z = 1 := by simp [w, e]
    simp [W, hw1, k, e]
  have rest : ∀ t, (t = 0 ∨ t = 1) → ∀ s, Q (s, t) = L := fun t ht s =>
    ext_of_arc (fun θ hθ => by
      rw [qon _ θ (Ioo_subset_Icc_self hθ), hWrest t ht]
      exact swungPoint_one (hL.plane θ (Ioo_subset_Icc_self hθ))) (qoff _)
  have ef : ∀ t, Q (0, t) = f.toFun t := fun t => ext_of_arc (fun θ hθ => by
    rw [qon _ θ (Ioo_subset_Icc_self hθ), hW0, hturn t θ (Ioo_subset_Icc_self hθ),
      axisTurn_eq_swungPoint (hL.plane θ (Ioo_subset_Icc_self hθ))])
    fun j θ h => by rw [qoff _ j θ h, hfix t j θ h]
  have eP : ∀ t, Q (1, t) = P t := fun t => ext_of_arc (fun θ hθ => by
    rw [qon _ θ (Ioo_subset_Icc_self hθ), hWg, hon t θ (Ioo_subset_Icc_self hθ)])
    fun j θ h => by rw [qoff _ j θ h, hoff t j θ h]
  have f0 : f.toFun 0 = L := (ef 0).symm.trans (rest 0 (.inl rfl) 0)
  have f1 : f.toFun 1 = L := (ef 1).symm.trans (rest 1 (.inr rfl) 0)
  rw [Ball.map_eq_segTo f f0 f1]
  calc _ = Ψ.segTo hQ (0, 0) (0, 1) (rest 0 (.inl rfl) 0) (rest 1 (.inr rfl) 0) :=
        Ψ.segTo_congr _ _ (fun s => by simp [ef]) _ _ _ _
    _ = Ψ.segTo hQ (1, 0) (1, 1) (rest 0 (.inl rfl) 1) (rest 1 (.inr rfl) 1) :=
        Ψ.segTo_square hQ (rest 0 (.inl rfl)) (rest 1 (.inr rfl))
    _ = _ := Ψ.segTo_congr _ _ (fun s => by simp [eP]) _ _ _ _

end IsTurnedArc

end FloerLinks.SphereLoops

end
