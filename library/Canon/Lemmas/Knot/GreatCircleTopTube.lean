/-
The meridian of a positive topological tube of the great circle of the 3-sphere.
-/
import Canon.Knot.PositiveTube
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Canon.Lemmas.Topology.CircleWinding
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.SphereDegree

/-!
# Meridians of positive topological tubes of the great circle

For a tube of the great circle `x 2 = x 3 = 0` whose core runs in the direction of
`t ↦ (cos t, sin t, 0, 0)`, local degree one excludes that the angle of the last two coordinates
winds `-1` times along the boundary circle of a meridian disc.  Only continuity is used.

* `Sphere3.fundamentalGroupGreatCircleCompl_eq_degree`: the integer of a loop that factors
  through the circle is the degree of its angle.
* `Knot.degree_meridian_ne`, `Knot.degree_meridian_ne_neg_one`: the bounds on the meridian of a
  positive tube: it winds neither `-1` nor `0` times.
-/

open Metric Topology unitInterval

namespace Sphere3

/-- The integer of the loop `s ↦ G (exp (2π s))` of the complement of the great circle is the
degree of the angle of `G`. -/
theorem fundamentalGroupGreatCircleCompl_eq_degree (G : C(Circle, ↥(greatCircleᶜ)))
    {x : ↥(greatCircleᶜ)} (γ : Path x x) (hγ : ∀ s : I, γ s = G (Circle.exp (2 * Real.pi * s))) :
    fundamentalGroupGreatCircleCompl x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (Circle.degree (toCircle.comp G)) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (toCircle.comp G)
  refine (fundamentalGroupGreatCircleCompl_eq_iff γ
    ⟨fun s => F (2 * Real.pi * s), by fun_prop⟩ (fun s => ?_) _).2 ?_
  · show Circle.exp (F (2 * Real.pi * s)) = toCircle (γ s)
    rw [hF, hγ s]
    rfl
  · show F (2 * Real.pi * (1 : ℝ)) = F (2 * Real.pi * (0 : ℝ)) + _
    have h := Circle.lift_add_two_pi F.continuous hF 0
    rw [zero_add] at h
    rw [mul_one, mul_zero]
    exact h

end Sphere3

/-- Multiplying a bounded continuous function of modulus and direction by the modulus gives a
function that is continuous at the origin too. -/
theorem Complex.continuous_norm_mul_direction {X : Type*} [TopologicalSpace X]
    (K : X × ℝ × Circle → ℂ) (hK : Continuous K) (hb : ∀ p, ‖K p‖ ≤ 1) :
    Continuous fun p : X × ℂ =>
      if h : p.2 = 0 then 0 else (‖p.2‖ : ℂ) * K (p.1, ‖p.2‖, Circle.direction p.2 h) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  set f := fun p : X × ℂ =>
    if h : p.2 = 0 then 0 else (‖p.2‖ : ℂ) * K (p.1, ‖p.2‖, Circle.direction p.2 h) with hf
  by_cases h0 : p₀.2 = 0
  · have hle : ∀ p, ‖f p‖ ≤ ‖p.2‖ := fun p => by
      simp only [hf]
      split_ifs with h
      · simp
      · rw [norm_mul, Complex.norm_real, norm_norm]
        exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
    have hz : f p₀ = 0 := by simp [hf, h0]
    show Filter.Tendsto f (𝓝 p₀) (𝓝 (f p₀))
    rw [hz]
    refine squeeze_zero_norm hle ?_
    have := (continuous_snd.norm.tendsto p₀ : Filter.Tendsto (fun p : X × ℂ => ‖p.2‖) _ _)
    rwa [h0, norm_zero] at this
  · have hopen : IsOpen {p : X × ℂ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds h0)
    rw [continuousOn_iff_continuous_domRestrict]
    have e : {p : X × ℂ | p.2 ≠ 0}.domRestrict f = fun p : {p : X × ℂ | p.2 ≠ 0} =>
        (‖p.1.2‖ : ℂ) * K (p.1.1, ‖p.1.2‖, Circle.direction p.1.2 p.2) := by
      funext p
      exact dif_neg p.2
    change Continuous ({p : X × ℂ | p.2 ≠ 0}.domRestrict f)
    rw [e]
    have hd : Continuous fun p : {p : X × ℂ | p.2 ≠ 0} => Circle.direction p.1.2 p.2 :=
      Circle.continuous_direction (continuous_snd.comp continuous_subtype_val) _
    fun_prop

namespace Knot

namespace GreatCircleTopTube

/-- The point of `ℝ⁴` with the two complex coordinates `p` and `w`. -/
noncomputable def pack (p w : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[p.re, p.im, w.re, w.im]

/-- The point with two complex coordinates depends continuously on them. -/
theorem continuous_pack {X : Type*} [TopologicalSpace X] {p w : X → ℂ} (hp : Continuous p)
    (hw : Continuous w) : Continuous fun x => pack (p x) (w x) := by
  unfold pack
  have h0 : Continuous fun x => (p x).re := Complex.continuous_re.comp hp
  have h1 : Continuous fun x => (p x).im := Complex.continuous_im.comp hp
  have h2 : Continuous fun x => (w x).re := Complex.continuous_re.comp hw
  have h3 : Continuous fun x => (w x).im := Complex.continuous_im.comp hw
  fun_prop

/-- The point with two complex coordinates vanishes only if both do. -/
theorem pack_eq_zero {p w : ℂ} (h : pack p w = 0) : p = 0 ∧ w = 0 := by
  have h0 : p.re = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 : p.im = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 : w.re = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 : w.im = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  exact ⟨Complex.ext h0 h1, Complex.ext h2 h3⟩

/-- The stage of a family of maps without zeros at one time. -/
def stage {S : Type*} [TopologicalSpace S] (F : I × S → EuclideanSpace ℝ (Fin 4))
    (hF : Continuous F) (hn : ∀ p, F p ≠ 0) (t : I) :
    C(S, {z : EuclideanSpace ℝ (Fin 4) // z ≠ 0}) :=
  ⟨fun u => ⟨F (t, u), hn _⟩, by fun_prop⟩

/-- The two ends of a family of maps without zeros are homotopic among such maps. -/
theorem homotopic_stage {S : Type*} [TopologicalSpace S] (F : I × S → EuclideanSpace ℝ (Fin 4))
    (hF : Continuous F) (hn : ∀ p, F p ≠ 0) :
    (stage F hF hn 0).Homotopic (stage F hF hn 1) :=
  ⟨{ toFun := fun p => ⟨F p, hn p⟩
     continuous_toFun := hF.subtype_mk _
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

end GreatCircleTopTube

open GreatCircleTopTube

variable {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

set_option maxHeartbeats 1000000 in
/-- Along the boundary of a meridian disc of a positive tube of the great circle, whose core runs
in the direction `t ↦ (cos t, sin t, 0, 0)`, the angle of the last two coordinates does not wind
`-1` times and not `0` times: near the core the cone map would be homotopic to a reflection, or
to a map fixed by one, and its local degree would not be one. -/
theorem degree_meridian_ne {k : ℤ} (hk : k = -1 ∨ k = 0)
    (h : IsPositiveTube Sphere3.greatCircle ν) (φ : ℝ → ℝ)
    (hφc : Continuous φ) (hφ : StrictMono φ)
    (hcore : ∀ s, (ν (Circle.exp s, ⟨0, mem_closedBall_self zero_le_one⟩) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos (φ s), Real.sin (φ s), 0, 0])
    (G : C(Circle, ↥(Sphere3.greatCircleᶜ)))
    (hG : ∀ z : Circle, (G z).1 = ν (1, discPoint z)) :
    Circle.degree (Sphere3.toCircle.comp G) ≠ k := by
  intro hdeg
  -- coordinates of the tube
  have hdisc : Continuous discPoint := by
    refine Continuous.subtype_mk (Continuous.div continuous_id (by fun_prop) fun w => ?_) _
    exact_mod_cast (lt_max_of_lt_left one_pos).ne'
  have hdiscval : ∀ w : ℂ, ‖w‖ ≤ 1 → (discPoint w : ℂ) = w := fun w hw => by
    show w / ((max 1 ‖w‖ : ℝ) : ℂ) = w
    rw [max_eq_left hw, Complex.ofReal_one, div_one]
  have hν : Continuous ν := h.isTube.1.continuous
  let P : ℝ × ℂ → ℂ := fun q =>
    ⟨(ν (Circle.exp q.1, discPoint q.2)).1 0, (ν (Circle.exp q.1, discPoint q.2)).1 1⟩
  let W : ℝ × ℂ → ℂ := fun q =>
    ⟨(ν (Circle.exp q.1, discPoint q.2)).1 2, (ν (Circle.exp q.1, discPoint q.2)).1 3⟩
  have hX : Continuous fun q : ℝ × ℂ =>
      ((ν (Circle.exp q.1, discPoint q.2)).1 : EuclideanSpace ℝ (Fin 4)) := by fun_prop
  have hco : ∀ j : Fin 4, Continuous fun q : ℝ × ℂ =>
      (ν (Circle.exp q.1, discPoint q.2)).1 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hX
  have hP : Continuous P :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hco 0).prodMk (hco 1))
  have hW : Continuous W :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hco 2).prodMk (hco 3))
  have hW1 : ∀ q, ‖W q‖ ≤ 1 := fun q => by
    have h1 := Sphere3.norm_sq_eq (ν (Circle.exp q.1, discPoint q.2)).1
    rw [mem_sphere_zero_iff_norm.1 (ν _).2] at h1
    rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
    nlinarith [sq_nonneg ((ν (Circle.exp q.1, discPoint q.2)).1 0),
      sq_nonneg ((ν (Circle.exp q.1, discPoint q.2)).1 1)]
  have hWne : ∀ b z, z ≠ 0 → W (b, z) ≠ 0 := by
    intro b z hz h0
    have hmem : ν (Circle.exp b, discPoint z) ∈ Sphere3.greatCircle :=
      ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
    rw [← h.isTube.2.1] at hmem
    obtain ⟨q, hq, he⟩ := hmem
    rw [h.isTube.1.injective he] at hq
    have hq' : z / ((max 1 ‖z‖ : ℝ) : ℂ) = 0 := hq
    rcases div_eq_zero_iff.1 hq' with hz' | hm
    · exact hz hz'
    · exact (lt_max_of_lt_left one_pos : (0 : ℝ) < max 1 ‖z‖).ne' (by exact_mod_cast hm)
  have hd0 : discPoint 0 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
    rw [hdiscval 0 (by simp)])
  have hP0 : ∀ b, P (b, 0) = Complex.exp (φ b * Complex.I) := fun b => by
    apply Complex.ext
    · show (ν (Circle.exp b, discPoint 0)).1 0 = _
      rw [hd0, hcore, Complex.exp_ofReal_mul_I_re]
      rfl
    · show (ν (Circle.exp b, discPoint 0)).1 1 = _
      rw [hd0, hcore, Complex.exp_ofReal_mul_I_im]
      rfl
  have hW0 : ∀ b, W (b, 0) = 0 := fun b => by
    apply Complex.ext
    · show (ν (Circle.exp b, discPoint 0)).1 2 = _
      rw [hd0, hcore]
      rfl
    · show (ν (Circle.exp b, discPoint 0)).1 3 = _
      rw [hd0, hcore]
      rfl
  -- the meridian loop and the logarithm of its angle times the identity
  obtain ⟨f, hf⟩ : ∃ f : C(Circle, ℝ),
      ∀ z, Sphere3.toCircle (G z) * z ^ (-k) = Circle.exp (f z) := by
    obtain ⟨f, hf⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
      (f := ⟨fun z => (Sphere3.toCircle.comp G) z ^ (1 : ℤ) * (ContinuousMap.id Circle) z ^ (-k),
        by fun_prop⟩) (by
          rw [Circle.degree_zpow_mul_zpow, hdeg, Circle.degree_id]
          ring)
    exact ⟨f, fun z => by simpa using hf z⟩
  have hWG : ∀ z : Circle, W (0, (z : ℂ)) =
      ((Sphere3.radius (G z) : ℝ) : ℂ) * (Sphere3.toCircle (G z) : ℂ) := fun z => by
    rw [← Sphere3.coord_eq_radius_mul_toCircle]
    show (⟨(ν (Circle.exp 0, discPoint z)).1 2, (ν (Circle.exp 0, discPoint z)).1 3⟩ : ℂ) = _
    rw [Circle.exp_zero, hG]
  -- the small sphere
  set u₀ : EuclideanSpace ℝ (Fin 4) := !₂[1, 0, 0, 0] with hu₀
  obtain ⟨ε, hε, hsph⟩ :=
    (h.isOrientationPreservingAt u₀ (by simp [hu₀]) (by simp [hu₀])).exists_sphere_homotopy
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1 (hφc.continuousAt (x := 0)) Real.pi Real.pi_pos
  set r : ℝ := min (min (ε / 2) (δ / 2)) (1 / 2) with hrdef
  have hr : 0 < r := lt_min (lt_min (half_pos hε) (half_pos hδ)) (by norm_num)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hrε : r < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε)
  have hrδ : r < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ)
  obtain ⟨F, hFc, hFn, hF0, hF1⟩ := hsph r hr hrε
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let a : I × S → ℝ := fun p => r * p.2.1 0
  let b : I × S → ℝ := fun p => r * p.2.1 1
  let z : I × S → ℂ := fun p => (r : ℂ) * ⟨p.2.1 2, p.2.1 3⟩
  let l : I × S → ℝ := fun p => p.1
  have hs : ∀ j : Fin 4, Continuous fun p : I × S => p.2.1 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ha : Continuous a := continuous_const.mul (hs 0)
  have hb : Continuous b := continuous_const.mul (hs 1)
  have hz : Continuous z :=
    continuous_const.mul (Complex.equivRealProdCLM.symm.continuous.comp ((hs 2).prodMk (hs 3)))
  have hl : Continuous l := continuous_subtype_val.comp continuous_fst
  have hsum : ∀ p : I × S, p.2.1 0 ^ 2 + p.2.1 1 ^ 2 + p.2.1 2 ^ 2 + p.2.1 3 ^ 2 = 1 := fun p => by
    rw [← Sphere3.norm_sq_eq, mem_sphere_zero_iff_norm.1 p.2.2, one_pow]
  have ha1 : ∀ p, |a p| ≤ 1 / 2 := fun p => by
    have h1 : |p.2.1 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
      nlinarith [hsum p, sq_nonneg (p.2.1 1), sq_nonneg (p.2.1 2), sq_nonneg (p.2.1 3)])
    show |r * p.2.1 0| ≤ 1 / 2
    rw [abs_mul, abs_of_pos hr]
    nlinarith [abs_nonneg (p.2.1 0)]
  have hα : ∀ p, |φ (b p) - φ 0| < Real.pi := fun p => by
    have h1 : |p.2.1 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
      nlinarith [hsum p, sq_nonneg (p.2.1 0), sq_nonneg (p.2.1 2), sq_nonneg (p.2.1 3)])
    have h2 : dist (b p) 0 < δ := by
      show dist (r * p.2.1 1) 0 < δ
      rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hr]
      nlinarith [abs_nonneg (p.2.1 1)]
    simpa [Real.dist_eq] using hδφ h2
  have hlI : ∀ p, 0 ≤ l p ∧ l p ≤ 1 := fun p => ⟨p.1.2.1, p.1.2.2⟩
  -- the only zero is the centre
  have hne : ∀ p : I × S, z p = 0 → b p = 0 → a p = 0 → False := by
    intro p h1 h2 h3
    have h1' : (⟨p.2.1 2, p.2.1 3⟩ : ℂ) = 0 :=
      (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hr.ne')
    have h22 : p.2.1 2 = 0 := congrArg Complex.re h1'
    have h23 : p.2.1 3 = 0 := congrArg Complex.im h1'
    have h21 : p.2.1 1 = 0 := (mul_eq_zero.1 h2).resolve_left hr.ne'
    have h20 : p.2.1 0 = 0 := (mul_eq_zero.1 h3).resolve_left hr.ne'
    have := hsum p
    rw [h20, h21, h22, h23] at this
    norm_num at this
  have hmono : ∀ p, b p ≠ 0 → 0 < (φ (b p) - φ 0) * b p := by
    intro p hp
    rcases lt_or_gt_of_ne hp with h1 | h1
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hφ h1)) h1
    · exact mul_pos (sub_pos.2 (hφ h1)) h1
  -- stage A: the first two coordinates no longer depend on the disc
  let rot : I × S → ℂ := fun p => Complex.exp ((φ 0 * (1 - l p) : ℝ) * Complex.I)
  let FA : I × S → EuclideanSpace ℝ (Fin 4) := fun p =>
    pack ((1 - l p : ℝ) * ((1 + a p : ℝ) * P (b p, z p) - Complex.exp (φ 0 * Complex.I)) +
      (l p : ℂ) * ((1 + a p : ℝ) * Complex.exp (φ (b p) * Complex.I) -
        Complex.exp (φ 0 * Complex.I))) ((1 + a p : ℝ) * W (b p, z p))
  have hFAc : Continuous FA := continuous_pack (by fun_prop) (by fun_prop)
  have hpos : ∀ p, (0 : ℝ) < 1 + a p := fun p => by linarith [(abs_le.1 (ha1 p)).1]
  have hbzero : ∀ p, (1 + a p : ℝ) * Complex.exp (φ (b p) * Complex.I) =
      Complex.exp (φ 0 * Complex.I) → b p = 0 ∧ a p = 0 := by
    intro p hp
    have h1 := congrArg norm hp
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos (hpos p)] at h1
    have ha0 : a p = 0 := by linarith
    rw [ha0, add_zero, Complex.ofReal_one, one_mul] at hp
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hp
    have hk' : φ (b p) = φ 0 + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa using this
    have hk0 : k = 0 := by
      by_contra hk0
      have h2 := hα p
      rw [hk', add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
        at h2
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [Real.pi_pos]
    subst hk0
    exact ⟨hφ.injective (by simpa using hk'), ha0⟩
  have hFAn : ∀ p, FA p ≠ 0 := by
    intro p h0
    obtain ⟨h1, h2⟩ := pack_eq_zero h0
    have hz0 : z p = 0 := by
      by_contra hz0
      exact mul_ne_zero (by exact_mod_cast (hpos p).ne') (hWne _ _ hz0) h2
    rw [hz0, hP0, ← add_mul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_mul,
      sub_eq_zero] at h1
    exact hne p hz0 (hbzero p h1).1 (hbzero p h1).2
  -- stage B: straightening the first two coordinates
  let α : I × S → ℝ := fun p => φ (b p) - φ 0
  let FB : I × S → EuclideanSpace ℝ (Fin 4) := fun p =>
    pack (rot p * ((1 - l p : ℝ) * ((1 + a p : ℝ) * Complex.exp (α p * Complex.I) - 1) +
      (l p : ℂ) * ((a p : ℝ) + (α p : ℝ) * Complex.I))) ((1 + a p : ℝ) * W (b p, z p))
  have hFBc : Continuous FB := continuous_pack (by fun_prop) (by fun_prop)
  have hFBn : ∀ p, FB p ≠ 0 := by
    intro p h0
    obtain ⟨h1, h2⟩ := pack_eq_zero h0
    have hz0 : z p = 0 := by
      by_contra hz0
      exact mul_ne_zero (by exact_mod_cast (hpos p).ne') (hWne _ _ hz0) h2
    rw [mul_eq_zero] at h1
    have h1 := h1.resolve_left (Complex.exp_ne_zero _)
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    obtain ⟨hl0, hl1⟩ := hlI p
    have hc0 := hpos p
    have hα0 : α p = 0 := by
      have hlt := abs_lt.1 (hα p)
      rcases lt_trichotomy (α p) 0 with hn | hn | hn
      · have := Real.sin_neg_of_neg_of_neg_pi_lt hn hlt.1
        rcases eq_or_lt_of_le hl0 with hl | hl
        · rw [← hl] at him; nlinarith
        · nlinarith [mul_pos hl (neg_pos.2 hn), mul_nonneg (sub_nonneg.2 hl1)
            (mul_nonneg hc0.le (neg_nonneg.2 this.le))]
      · exact hn
      · have := Real.sin_pos_of_pos_of_lt_pi hn hlt.2
        rcases eq_or_lt_of_le hl0 with hl | hl
        · rw [← hl] at him; nlinarith
        · nlinarith [mul_pos hl hn, mul_nonneg (sub_nonneg.2 hl1) (mul_nonneg hc0.le this.le)]
    rw [hα0, Real.cos_zero] at hre
    exact hne p hz0 (hφ.injective (sub_eq_zero.1 hα0)) (by linarith)
  -- stage C: straightening the parameter of the core
  let FC : I × S → EuclideanSpace ℝ (Fin 4) := fun p =>
    pack ((a p : ℝ) + ((1 - l p) * α p + l p * b p : ℝ) * Complex.I)
      ((1 + (1 - l p) * a p : ℝ) * W ((1 - l p) * b p, z p))
  have hFCc : Continuous FC := continuous_pack (by fun_prop) (by fun_prop)
  have hFCn : ∀ p, FC p ≠ 0 := by
    intro p h0
    obtain ⟨h1, h2⟩ := pack_eq_zero h0
    obtain ⟨hl0, hl1⟩ := hlI p
    have hz0 : z p = 0 := by
      by_contra hz0
      refine mul_ne_zero ?_ (hWne _ _ hz0) h2
      have : (0 : ℝ) < 1 + (1 - l p) * a p := by
        nlinarith [(abs_le.1 (ha1 p)).1]
      exact_mod_cast this.ne'
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp at hre him
    refine hne p hz0 ?_ hre
    by_contra hb0
    have h3 := hmono p hb0
    have h4 : ((1 - l p) * α p + l p * b p) * b p = 0 := by rw [him, zero_mul]
    have h5 : 0 < b p * b p := mul_self_pos.2 hb0
    rcases eq_or_lt_of_le hl0 with hl | hl
    · rw [← hl] at h4; simp at h4; linarith [h3, show α p * b p = 0 by simpa using h4]
    · nlinarith [mul_pos hl h5, mul_nonneg (sub_nonneg.2 hl1) h3.le]
  -- stage D: the modulus as a factor
  let ab : I × S → ℂ := fun p => (a p : ℝ) + (b p : ℝ) * Complex.I
  have habz : ∀ p, z p = 0 → ab p ≠ 0 := by
    intro p hz0 h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [ab] at hre him
    exact hne p hz0 him hre
  let FD : I × S → EuclideanSpace ℝ (Fin 4) := fun p =>
    pack (ab p) (((1 - l p) + l p * ‖z p‖ : ℝ) * W (0, z p))
  have hFDc : Continuous FD := continuous_pack (by fun_prop) (by fun_prop)
  have hFDn : ∀ p, FD p ≠ 0 := by
    intro p h0
    obtain ⟨h1, h2⟩ := pack_eq_zero h0
    by_cases hz0 : z p = 0
    · exact habz p hz0 h1
    · refine mul_ne_zero ?_ (hWne _ _ hz0) h2
      have h3 : 0 < ‖z p‖ := norm_pos_iff.2 hz0
      have : (0 : ℝ) < (1 - l p) + l p * ‖z p‖ := by
        obtain ⟨hl0, hl1⟩ := hlI p
        rcases eq_or_lt_of_le hl0 with hl | hl
        · rw [← hl]; norm_num
        · nlinarith [mul_pos hl h3]
      exact_mod_cast this.ne'
  -- stages E, F, G: functions of modulus and direction
  have hmul : ∀ (K : I × ℝ × Circle → ℂ), Continuous K → (∀ q, ‖K q‖ ≤ 1) →
      (∀ q : I × ℝ × Circle, 0 < q.2.1 → K q ≠ 0) →
      ∃ (F : I × S → EuclideanSpace ℝ (Fin 4)) (hc : Continuous F) (hn : ∀ p, F p ≠ 0),
        ∀ p, F p = pack (ab p)
          (if h : z p = 0 then 0 else (‖z p‖ : ℂ) * K (p.1, ‖z p‖, Circle.direction (z p) h)) := by
    intro K hK hb1 hK0
    refine ⟨_, continuous_pack (by fun_prop)
      ((Complex.continuous_norm_mul_direction K hK hb1).comp (continuous_fst.prodMk hz)),
      fun p h0 => ?_, fun p => rfl⟩
    obtain ⟨h1, h2⟩ := pack_eq_zero h0
    by_cases hz0 : z p = 0
    · exact habz p hz0 h1
    · simp only [Function.comp_apply, dif_neg hz0] at h2
      exact mul_ne_zero (by exact_mod_cast norm_ne_zero_iff.2 hz0) (hK0 _ (norm_pos_iff.2 hz0)) h2
  obtain ⟨FE, hFEc, hFEn, hFE⟩ := hmul
    (fun q => W (0, (((1 - q.1) * q.2.1 + q.1 : ℝ) : ℂ) * (q.2.2 : ℂ))) (by fun_prop)
    (fun q => hW1 _) (fun q hq => hWne _ _ (mul_ne_zero (by
      have h1 : (0 : ℝ) < (1 - (q.1 : ℝ)) * q.2.1 + q.1 := by
        rcases eq_or_lt_of_le q.1.2.1 with hl | hl
        · rw [← hl]; linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 q.1.2.2) hq.le]
      exact_mod_cast h1.ne') (Circle.coe_ne_zero _)))
  have hrad : ∀ ζ : Circle, 0 < Sphere3.radius (G ζ) ∧ Sphere3.radius (G ζ) ≤ 1 := fun ζ => by
    refine ⟨Sphere3.radius_pos _, ?_⟩
    have h1 := hW1 (0, (ζ : ℂ))
    rwa [hWG, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (Sphere3.radius_pos _)] at h1
  obtain ⟨FF, hFFc, hFFn, hFF⟩ := hmul
    (fun q => (1 - (q.1 : ℝ) : ℝ) * W (0, (q.2.2 : ℂ)) +
      ((q.1 : ℝ) : ℂ) * (Sphere3.toCircle (G q.2.2) : ℂ))
    (Continuous.add (by fun_prop) (Continuous.mul (by fun_prop) (continuous_subtype_val.comp
      ((Sphere3.toCircle.comp G).continuous.comp (continuous_snd.comp continuous_snd)))))
    (fun q => by
      obtain ⟨h1, h2⟩ := hrad q.2.2
      rw [hWG, ← mul_assoc, ← add_mul, norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [q.1.2.1, q.1.2.2])
    (fun q hq => by
      obtain ⟨h1, h2⟩ := hrad q.2.2
      rw [hWG, ← mul_assoc, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      refine mul_ne_zero ?_ (Circle.coe_ne_zero _)
      have : (0 : ℝ) < (1 - (q.1 : ℝ)) * Sphere3.radius (G q.2.2) + q.1 := by
        rcases eq_or_lt_of_le q.1.2.1 with hl | hl
        · rw [← hl]; linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 q.1.2.2) h1.le]
      exact_mod_cast this.ne')
  obtain ⟨FG, hFGc, hFGn, hFG⟩ := hmul
    (fun q => ((Circle.exp ((1 - (q.1 : ℝ)) * f q.2.2) * q.2.2 ^ k : Circle) : ℂ))
    (continuous_subtype_val.comp ((Circle.exp.continuous.comp (by fun_prop)).mul
      ((continuous_snd.comp continuous_snd).zpow k)))
    (fun q => (Circle.norm_coe _).le) (fun q _ => Circle.coe_ne_zero _)
  -- the chain of homotopies
  let R := SphereDegree.coordReflection (3 : Fin 4)
  have h01 : stage F hFc hFn 0 = stage FA hFAc hFAn 0 := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show F (0, u) = FA (0, u)
    rw [hF0]
    have hv : ‖z (0, u)‖ ≤ 1 := by
      show ‖(r : ℂ) * ⟨u.1 2, u.1 3⟩‖ ≤ 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      have : ‖(⟨u.1 2, u.1 3⟩ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
        nlinarith [hsum (0, u), sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
      nlinarith [norm_nonneg (⟨u.1 2, u.1 3⟩ : ℂ)]
    have hcone : ∀ v : EuclideanSpace ℝ (Fin 4), v 2 ^ 2 + v 3 ^ 2 ≤ 1 →
        solidTorusCone ν v = pack ((v 0 : ℂ) * P (v 1, ⟨v 2, v 3⟩))
          ((v 0 : ℂ) * W (v 1, ⟨v 2, v 3⟩)) := by
      intro v hv'
      rw [solidTorusCone, if_pos hv']
      ext j
      fin_cases j <;> simp [pack, P, W]
    have hv2 : (u₀ + r • u.1) 2 ^ 2 + (u₀ + r • u.1) 3 ^ 2 ≤ 1 := by
      simp [hu₀]
      nlinarith [hsum (0, u), sq_nonneg (u.1 0), sq_nonneg (u.1 1), mul_pos hr hr]
    rw [hcone _ hv2, hcone u₀ (by simp [hu₀])]
    have e1 : (⟨(u₀ + r • u.1) 2, (u₀ + r • u.1) 3⟩ : ℂ) = z (0, u) := by
      apply Complex.ext <;> simp [hu₀, z]
    have e2 : (⟨u₀ 2, u₀ 3⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [hu₀]
    have e3 : (u₀ + r • u.1) 1 = b (0, u) := by simp [hu₀, b]
    have e4 : (u₀ + r • u.1) 0 = 1 + a (0, u) := by simp [hu₀, a]
    have e5 : u₀ 0 = 1 := by simp [hu₀]
    have e6 : u₀ 1 = 0 := by simp [hu₀]
    rw [e1, e2, e3, e4, e5, e6, hP0, hW0]
    ext j
    fin_cases j <;> simp [pack, FA, l]
  have hAB : stage FA hFAc hFAn 1 = stage FB hFBc hFBn 0 := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show FA (1, u) = FB (0, u)
    have e : Complex.exp (φ 0 * Complex.I) * Complex.exp (α (0, u) * Complex.I) =
        Complex.exp (φ (b (0, u)) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      simp [α]
      ring
    show pack _ _ = pack _ _
    congr 1
    simp only [rot, l, Set.Icc.coe_zero, Set.Icc.coe_one]
    rw [show a (1, u) = a (0, u) from rfl, show b (1, u) = b (0, u) from rfl, ← e]
    push_cast
    ring_nf
  have hBC : stage FB hFBc hFBn 1 = stage FC hFCc hFCn 0 := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show pack _ _ = pack _ _
    simp [rot, l, a, b, z, α]
  have hCD : stage FC hFCc hFCn 1 = stage FD hFDc hFDn 0 := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show pack _ _ = pack _ _
    simp [l, a, b, z, ab]
  have hDE : stage FD hFDc hFDn 1 = stage FE hFEc hFEn 0 := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show FD (1, u) = FE (0, u)
    rw [hFE]
    show pack _ _ = pack _ _
    congr 1
    by_cases hz0 : z (0, u) = 0
    · rw [dif_pos hz0]
      simp [show z (1, u) = z (0, u) from rfl, hz0, hW0]
    · rw [dif_neg hz0]
      simp only [l, Set.Icc.coe_zero, Set.Icc.coe_one, Circle.coe_direction,
        show z (1, u) = z (0, u) from rfl]
      have hn : ((‖z (0, u)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz0
      push_cast
      simp only [sub_self, zero_add, one_mul, sub_zero, add_zero]
      rw [mul_div_cancel₀ _ hn]
  have hEF : stage FE hFEc hFEn 1 = stage FF hFFc hFFn 0 := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show FE (1, u) = FF (0, u)
    rw [hFE, hFF]
    simp [show z (1, u) = z (0, u) from rfl, show ab (1, u) = ab (0, u) from rfl]
  have hFG' : stage FF hFFc hFFn 1 = stage FG hFGc hFGn 0 := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show FF (1, u) = FG (0, u)
    rw [hFF, hFG]
    have e : ∀ ζ : Circle, Circle.exp (f ζ) * ζ ^ k = Sphere3.toCircle (G ζ) := fun ζ => by
      rw [← hf, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    simp [show z (1, u) = z (0, u) from rfl, show ab (1, u) = ab (0, u) from rfl, ← e]
  have hend : ∀ u : S, FG (1, u) = r • if k = -1 then R u.1 else
      !₂[u.1 0, u.1 1, ‖(⟨u.1 2, u.1 3⟩ : ℂ)‖, 0] := by
    intro u
    rw [hFG]
    have hw : (if h : z (1, u) = 0 then 0 else (‖z (1, u)‖ : ℂ) *
        ((Circle.exp ((1 - ((1 : I) : ℝ)) * f (Circle.direction (z (1, u)) h)) *
          (Circle.direction (z (1, u)) h) ^ k : Circle) : ℂ)) =
        if k = -1 then (starRingEnd ℂ) (z (1, u)) else (‖z (1, u)‖ : ℂ) := by
      split_ifs with h0 hk1 hk1
      · simp [h0]
      · simp [h0]
      · have hn : ((‖z (1, u)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
        rw [hk1, zpow_neg_one, Set.Icc.coe_one, sub_self, zero_mul, Circle.exp_zero, one_mul,
          Circle.coe_inv_eq_conj, Circle.coe_direction, map_div₀, Complex.conj_ofReal,
          mul_div_cancel₀ _ hn]
      · rw [hk.resolve_left hk1]
        simp
    rw [hw]
    rcases hk with rfl | rfl <;> ext j <;> fin_cases j <;>
      simp [pack, R, ab, a, b, z, SphereDegree.coordReflection_apply, abs_of_pos hr]
  have htot : (stage F hFc hFn 1).Homotopic (stage FG hFGc hFGn 1) := by
    refine (homotopic_stage F hFc hFn).symm.trans ?_
    rw [h01]
    refine (homotopic_stage FA hFAc hFAn).trans ?_
    rw [hAB]
    refine (homotopic_stage FB hFBc hFBn).trans ?_
    rw [hBC]
    refine (homotopic_stage FC hFCc hFCn).trans ?_
    rw [hCD]
    refine (homotopic_stage FD hFDc hFDn).trans ?_
    rw [hDE]
    refine (homotopic_stage FE hFEc hFEn).trans ?_
    rw [hEF]
    refine (homotopic_stage FF hFFc hFFn).trans ?_
    rw [hFG']
    exact homotopic_stage FG hFGc hFGn
  obtain ⟨H⟩ := htot
  let J : I × S → EuclideanSpace ℝ (Fin 4) := fun p => r⁻¹ • (H p).1
  have hJ : Continuous J := by fun_prop
  have hJn : ∀ p, J p ≠ 0 := fun p => smul_ne_zero (inv_ne_zero hr.ne') (H p).2
  have hJ0 : ∀ u, J (0, u) = u.1 := fun u => by
    show r⁻¹ • (H (0, u)).1 = _
    rw [H.apply_zero]
    show r⁻¹ • F (1, u) = _
    rw [hF1, inv_smul_smul₀ hr.ne']
  have hJ1 : ∀ u, J (1, u) = if k = -1 then R u.1 else
      !₂[u.1 0, u.1 1, ‖(⟨u.1 2, u.1 3⟩ : ℂ)‖, 0] := fun u => by
    show r⁻¹ • (H (1, u)).1 = _
    rw [H.apply_one]
    show r⁻¹ • FG (1, u) = _
    rw [hend, inv_smul_smul₀ hr.ne']
  have hdet : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
    rcases hk with rfl | rfl
    · exact SphereDegree.det_eq_one_of_homotopy R J hJ hJn hJ0 fun u => by simp [hJ1]
    · -- the final map is fixed by the reflection, so go on to it by the reflected homotopy
      have hfix : ∀ u, R (J (1, u)) = J (1, u) := fun u => by
        rw [hJ1, if_neg (by norm_num)]
        ext j
        fin_cases j <;> simp [R, SphereDegree.coordReflection_apply]
      let RJ : I × S → EuclideanSpace ℝ (Fin 4) := fun p => R (J p)
      have hRJ : Continuous RJ := R.continuous.comp hJ
      have hRJn : ∀ p, RJ p ≠ 0 := fun p hp => hJn p ((map_eq_zero_iff R R.injective).1 hp)
      obtain ⟨K⟩ : (stage J hJ hJn 0).Homotopic (stage RJ hRJ hRJn 0) := by
        refine (homotopic_stage J hJ hJn).trans ?_
        rw [show stage J hJ hJn 1 = stage RJ hRJ hRJn 1 from
          ContinuousMap.ext fun u => Subtype.ext (hfix u).symm]
        exact (homotopic_stage RJ hRJ hRJn).symm
      refine SphereDegree.det_eq_one_of_homotopy R (fun p => (K p).1) (by fun_prop)
        (fun p => (K p).2) (fun u => ?_) fun u => ?_
      · rw [K.apply_zero]
        exact hJ0 u
      · rw [K.apply_one]
        exact congrArg R (hJ0 u)
  rw [SphereDegree.det_coordReflection] at hdet
  norm_num at hdet

/-- Along the boundary of a meridian disc of a positive tube of the great circle, whose core runs
in the direction `t ↦ (cos t, sin t, 0, 0)`, the angle of the last two coordinates does not wind
`-1` times. -/
theorem degree_meridian_ne_neg_one (h : IsPositiveTube Sphere3.greatCircle ν) (φ : ℝ → ℝ)
    (hφc : Continuous φ) (hφ : StrictMono φ)
    (hcore : ∀ s, (ν (Circle.exp s, ⟨0, mem_closedBall_self zero_le_one⟩) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos (φ s), Real.sin (φ s), 0, 0])
    (G : C(Circle, ↥(Sphere3.greatCircleᶜ)))
    (hG : ∀ z : Circle, (G z).1 = ν (1, discPoint z)) :
    Circle.degree (Sphere3.toCircle.comp G) ≠ -1 :=
  degree_meridian_ne (Or.inl rfl) h φ hφc hφ hcore G hG

end Knot
