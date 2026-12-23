/-
The fixed set of an orientation-preserving periodic diffeomorphism of the 3-sphere.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Manifold.PeriodicMap.RotationChart
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CircleHasTurns

/-!
# The fixed set of a periodic map of the 3-sphere is empty or one circle

Let `h` be a smooth orientation-preserving map of the 3-sphere with `h^[n] = id`, `h ≠ id`, with
a fixed point.  The fixed points form a link, and near a point of a component `K` the map rotates
the planes across `K` by `2π k / n` with `0 < k < n`.  There is no further fixed point `y`.
Indeed a circle-valued map `u` on the complement of `K` that generates its first cohomology
winds as often as `u ∘ h`, so `u ∘ h = u · exp (i F)` for a real function `F`; the sum of `F`
over the iterates of `h` is a constant multiple of `2π`, which at `y` is divisible by `n` and on a
small meridian, `h` turning it by `k / n`, is `± k` modulo `n`.  This is the connectedness in
Smith's theorem, for all periods at once and without coefficients modulo a prime.

## Main results

* `Knot.Link.exists_circle_map_complement_ker`: a circle-valued map on a knot complement that is
  the abelianisation of the group.
* `Knot.Link.exists_hasTurns_axisCircle`: it turns once around a small circle about the knot in
  any flattening chart.
* `Knot.Link.mem_carrier_of_fixed`: no fixed point off a pointwise fixed knot.
* `Knot.exists_knot_carrier_eq_fixedPoints`: the fixed set is the image of a knot.
-/

open Set Metric Filter Function Topology unitInterval FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- The complement of a knot has a map to the circle that is `1` on meridians and whose induced
homomorphism to the integers kills nothing but commutators. -/
theorem exists_circle_map_complement_ker :
    ∃ u : C(↥K.complement, Circle),
      (∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
        Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) =
          Multiplicative.ofAdd 1) ∧
      ∀ (x : K.complement) (g : FundamentalGroup K.complement x),
        Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) = 1 →
          g ∈ commutator (FundamentalGroup K.complement x) := by
  obtain ⟨u, -, hm⟩ := K.exists_circle_map_complement
  refine ⟨u, hm, fun x g hg => ?_⟩
  obtain ⟨ψ, -, hker, hψ⟩ := K.exists_monoidHom_meridian x
  obtain ⟨g₁, hg₁⟩ := K.exists_isMeridian_at 0 x
  let w : FundamentalGroup K.complement x →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (u x)).toMonoidHom.comp (FundamentalGroup.map u x)
  set j : ℤ := Multiplicative.toAdd (ψ g) 0 with hj
  have hψg : ψ g = ψ (g₁ ^ j) := by
    rw [map_zpow, hψ 0 g₁ hg₁]
    apply Multiplicative.toAdd.injective
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [toAdd_zpow]
    simp [hj]
  have hmem : g * (g₁ ^ j)⁻¹ ∈ commutator (FundamentalGroup K.complement x) := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hψg, mul_inv_cancel]
  have hw : w (g * (g₁ ^ j)⁻¹) = 1 :=
    MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker w hmem)
  have hj0 : j = 0 := by
    rw [map_mul, map_inv, map_zpow, show w g = 1 from hg, one_mul, inv_eq_one,
      show w g₁ = _ from hm x g₁ hg₁] at hw
    simpa using congrArg Multiplicative.toAdd hw
  rwa [hj0, zpow_zero, inv_one, mul_one] at hmem

/-- A function on the complement of a knot as a function on the sphere, `1` on the knot. -/
def extendOne (u : C(↥K.complement, Circle)) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Circle := by
  classical exact if hp : p ∈ K.complement then u ⟨p, hp⟩ else 1

/-- The extension restricts to the function. -/
theorem extendOne_coe (u : C(↥K.complement, Circle)) (x : K.complement) :
    K.extendOne u x = u x := by
  simp [extendOne]

/-- The extension is continuous along curves and families that avoid the knot. -/
theorem continuous_extendOne_comp (u : C(↥K.complement, Circle)) {X : Type*} [TopologicalSpace X]
    {f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : Continuous f)
    (hfK : ∀ a, f a ∈ K.complement) : Continuous fun a => K.extendOne u (f a) := by
  refine (u.continuous.comp (hf.subtype_mk hfK)).congr fun a => ?_
  exact (K.extendOne_coe u ⟨f a, hfK a⟩).symm

/-- Let a chart `Φ` to `ℝ × ℂ` carry a point of the knot to the origin and the knot, inside the
box of radius `r`, to the real axis.  A map to the circle that winds once along the meridians
turns once, in one direction or the other, around the circle of radius `r / 2` about the axis. -/
theorem exists_hasTurns_axisCircle {u : C(↥K.complement, Circle)}
    (hm : ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
      Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) = Multiplicative.ofAdd 1)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx₀ : x₀ ∈ K.carrier)
    {Φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℝ × ℂ)}
    (hx₀Φ : x₀ ∈ Φ.source) (hΦ₀ : Φ x₀ = 0) {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : ℝ × ℂ) r ⊆ Φ.target)
    (haxis : ∀ p ∈ Φ.source, Φ p ∈ ball (0 : ℝ × ℂ) r → (p ∈ K.carrier ↔ (Φ p).2 = 0)) :
    ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ Circle.HasTurns (fun τ => K.extendOne u
      (Φ.symm (0, (r / 2 : ℝ) * Complex.exp (2 * Real.pi * τ * Complex.I)))) w := by
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  -- points of the tube off the core avoid the knot
  have hTK : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → T 0 (t, w) ∈ K.complement :=
    fun t w hw => T.mem_complement 0 t hw
  have hTc : Continuous (T 0) := (T.contMDiff 0).continuous
  -- the meridian turns once
  set m₀ : ℝ → Circle :=
    fun τ => K.extendOne u (T 0 (0, Complex.exp (2 * Real.pi * τ * Complex.I))) with hm₀
  have hper : ∀ τ : ℝ, Complex.exp (2 * Real.pi * (τ + 1 : ℝ) * Complex.I) =
      Complex.exp (2 * Real.pi * τ * Complex.I) := by
    intro τ
    rw [show (2 * Real.pi * (τ + 1 : ℝ) * Complex.I : ℂ) =
      2 * Real.pi * τ * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hm₀1 : Circle.HasTurns m₀ 1 := by
    obtain ⟨q, hq⟩ := Circle.exists_hasTurns (f := m₀)
      (K.continuous_extendOne_comp u (hTc.comp (by fun_prop))
        fun τ => hTK 0 _ (Complex.exp_ne_zero _))
      fun τ => by simp only [hm₀, hper]
    have hmer : K.IsMeridian 0 (T.meridianClass 0) :=
      ⟨T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
    have h1 : Circle.fundamentalGroupEquiv (u (T.basePoint 0))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((T.torusLoop 0 1 0).map u.continuous))) = Multiplicative.ofAdd q := by
      refine hq.fundamentalGroupEquiv_eq _ fun t => ?_
      show u (T.torusLoop 0 1 0 t) = m₀ t
      rw [← K.extendOne_coe u, hm₀]
      refine congrArg (K.extendOne u) ?_
      show T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * t),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * t) * Complex.I)) = _
      simp
    have h2 := (hm _ _ hmer).symm.trans h1
    rwa [← Multiplicative.ofAdd.injective h2] at hq
  -- a meridian of small radius at `x₀` lies in the box
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, K 0 t₀ = x₀ := by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx₀
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨t, ht⟩
  set O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Φ.source ∩ Φ ⁻¹' ball 0 r with hO
  have hOo : IsOpen O := Φ.isOpen_inter_preimage isOpen_ball
  have hT0 : T 0 (t₀, 0) = x₀ := (T.core 0 t₀).trans ht₀
  have hOmem : ((fun w : ℂ => T 0 (t₀, w)) ⁻¹' O) ∈ 𝓝 (0 : ℂ) :=
    (hOo.preimage (hTc.comp (by fun_prop))).mem_nhds
      (by show T 0 (t₀, 0) ∈ O; rw [hT0]; exact ⟨hx₀Φ, by simp [hΦ₀, hr]⟩)
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 hOmem
  set δ' : ℝ := δ / 2 with hδ'
  have hδ'0 : 0 < δ' := half_pos hδ
  set m₁ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun τ => T 0 (t₀, δ' * Complex.exp (2 * Real.pi * τ * Complex.I)) with hm₁
  have hm₁c : Continuous m₁ := hTc.comp (by fun_prop)
  have hnorm : ∀ τ : ℝ, ‖Complex.exp (2 * Real.pi * τ * Complex.I)‖ = 1 := fun τ => by
    rw [show (2 * Real.pi * τ * Complex.I : ℂ) = ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hm₁O : ∀ τ, m₁ τ ∈ O := fun τ => hδO (by
    rw [mem_ball_zero_iff, norm_mul, hnorm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hδ'0.le]
    exact half_lt_self hδ)
  have hm₁K : ∀ τ, m₁ τ ∈ K.complement := fun τ =>
    hTK _ _ (mul_ne_zero (by exact_mod_cast hδ'0.ne') (Complex.exp_ne_zero _))
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclc : Continuous cl := by fun_prop
  have hcl : ∀ s, 0 ≤ cl s ∧ cl s ≤ 1 :=
    fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl0 : cl 0 = 0 := by simp [cl]
  have hcl1 : cl 1 = 1 := by simp [cl]
  have hm₁1 : Circle.HasTurns (fun τ => K.extendOne u (m₁ τ)) 1 := by
    let ρ : ℝ → ℝ := fun s => (1 - cl s) + cl s * δ'
    have hρ : ∀ s, 0 < ρ s := by
      intro s
      rcases (hcl s).2.lt_or_eq with h | h
      · have := mul_nonneg (hcl s).1 hδ'0.le
        simp only [ρ]; linarith
      · simp only [ρ]; rw [h]; linarith
    have h := Circle.hasTurns_congr_family
      (H := fun s τ => K.extendOne u
        (T 0 (cl s * t₀, ρ s * Complex.exp (2 * Real.pi * τ * Complex.I))))
      (r := 0) (q := 1)
      (K.continuous_extendOne_comp u (hTc.comp (by fun_prop))
        fun p => hTK _ _ (mul_ne_zero (by exact_mod_cast (hρ p.1).ne') (Complex.exp_ne_zero _)))
      (fun s τ => by simp only [hper]) (by simpa [ρ, hcl0] using hm₀1) 1
    simpa [ρ, hcl1, hm₁] using h
  -- in the chart the small meridian runs some number of times around the axis
  set z : ℝ → ℂ := fun τ => (Φ (m₁ τ)).2 with hz
  have hΦc : Continuous fun τ => Φ (m₁ τ) :=
    Φ.continuousOn.comp_continuous hm₁c fun τ => (hm₁O τ).1
  have hz0 : ∀ τ, z τ ≠ 0 := fun τ h0 => by
    have h1 : m₁ τ ∈ K.carrier := (haxis _ (hm₁O τ).1 (hm₁O τ).2).2 h0
    exact (hm₁K τ) h1
  have hzc : Continuous z := continuous_snd.comp hΦc
  obtain ⟨q, θ, hθ, hθq⟩ := Circle.exists_hasTurns
    (f := fun τ => Circle.unitVector (z τ) (hz0 τ))
    (Circle.unitVectorMap z hzc hz0).continuous fun τ => by
      refine Circle.unitVector_congr ?_ _ _
      simp only [hz, hm₁, hper]
  set L : ℝ → ℂ := fun τ => (Real.log ‖z τ‖ : ℝ) + (θ τ : ℝ) * Complex.I with hL
  have hLc : Continuous L := (Complex.continuous_ofReal.comp
    (hzc.norm.log fun τ => norm_ne_zero_iff.2 (hz0 τ))).add
      ((Complex.continuous_ofReal.comp θ.continuous).mul continuous_const)
  have hexpL : ∀ τ, Complex.exp (L τ) = z τ := by
    intro τ
    rw [hL, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hz0 τ)),
      ← Circle.coe_exp, hθ, Circle.coe_unitVector, mul_div_cancel₀ _
        (by exact_mod_cast norm_ne_zero_iff.2 (hz0 τ))]
  have hLq : ∀ τ, L (τ + 1) = L τ + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    intro τ
    have hz1 : z (τ + 1) = z τ := by simp only [hz, hm₁, hper]
    simp only [hL, hz1, hθq]
    push_cast
    ring
  -- the homotopy inside the box
  set E : ℝ → ℝ → ℂ := fun s τ => (1 - cl s : ℝ) * L τ +
    (cl s : ℝ) * ((Real.log (r / 2) : ℝ) + (q : ℂ) * (2 * Real.pi * τ * Complex.I)) with hE
  have hbox : ∀ s τ, (((1 - cl s) * (Φ (m₁ τ)).1, Complex.exp (E s τ)) : ℝ × ℂ) ∈ ball 0 r := by
    intro s τ
    have hm : Φ (m₁ τ) ∈ ball (0 : ℝ × ℂ) r := (hm₁O τ).2
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hm ⊢
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (hcl s).2)]
      calc (1 - cl s) * ‖(Φ (m₁ τ)).1‖ ≤ 1 * ‖(Φ (m₁ τ)).1‖ :=
            mul_le_mul_of_nonneg_right (by linarith [(hcl s).1]) (norm_nonneg _)
        _ < r := by rw [one_mul]; exact hm.1
    · have hre : (E s τ).re = (1 - cl s) * Real.log ‖z τ‖ + cl s * Real.log (r / 2) := by
        simp [hE, hL]
      rw [Complex.norm_exp, hre, ← Real.lt_log_iff_exp_lt hr]
      have h1 : Real.log ‖z τ‖ < Real.log r := Real.log_lt_log (norm_pos_iff.2 (hz0 τ)) hm.2
      have h2 : Real.log (r / 2) < Real.log r := Real.log_lt_log (by linarith) (by linarith)
      exact Convex.combo_self (R := ℝ) (sub_add_cancel 1 (cl s)) (Real.log r) ▸ by
        simp only [smul_eq_mul]
        rcases (hcl s).2.lt_or_eq with h | h
        · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 h),
            mul_le_mul_of_nonneg_left h2.le (hcl s).1]
        · rw [h]; linarith
  set G : ℝ → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun s τ => Φ.symm ((1 - cl s) * (Φ (m₁ τ)).1, Complex.exp (E s τ)) with hG
  have hGc : Continuous fun p : ℝ × ℝ => G p.1 p.2 :=
    Φ.continuousOn_symm.comp_continuous (by
        have h1 : Continuous fun p : ℝ × ℝ => (Φ (m₁ p.2)).1 :=
          continuous_fst.comp (hΦc.comp continuous_snd)
        have h2 : Continuous fun p : ℝ × ℝ => L p.2 := hLc.comp continuous_snd
        have h3 : Continuous fun p : ℝ × ℝ => cl p.1 := hclc.comp continuous_fst
        simp only [hE]
        fun_prop)
      fun p => hball (hbox p.1 p.2)
  have hGK : ∀ s τ, G s τ ∈ K.complement := by
    intro s τ hmem
    have hsrc := Φ.map_target (hball (hbox s τ))
    have h1 := (haxis _ hsrc (by rw [Φ.right_inv (hball (hbox s τ))]; exact hbox s τ)).1 hmem
    rw [Φ.right_inv (hball (hbox s τ))] at h1
    exact Complex.exp_ne_zero _ h1
  have hGper : ∀ s τ, G s (τ + 1) = G s τ := by
    intro s τ
    have hmper : m₁ (τ + 1) = m₁ τ := by simp only [hm₁, hper]
    have hEper : E s (τ + 1) = E s τ + (q : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [hE, hLq]
      push_cast
      ring
    simp only [hG, hmper, hEper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hG0 : ∀ τ, G 0 τ = m₁ τ := by
    intro τ
    simp only [hG, hE, hcl0]
    rw [sub_zero, one_mul, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
      hexpL, hz]
    exact Φ.left_inv (hm₁O τ).1
  have hG1 : ∀ τ, G 1 τ = Φ.symm (0, (r / 2 : ℝ) *
      Complex.exp (2 * Real.pi * ((q : ℤ) * τ : ℝ) * Complex.I)) := by
    intro τ
    simp only [hG, hE, hcl1]
    rw [sub_self, zero_mul, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (half_pos hr)]
    congr 4
    push_cast
    ring
  have hG1turns : Circle.HasTurns (fun τ => K.extendOne u (G 1 τ)) 1 :=
    Circle.hasTurns_congr_family (H := fun s τ => K.extendOne u (G s τ))
      (K.continuous_extendOne_comp u hGc fun p => hGK p.1 p.2)
      (fun s τ => by simp only [hGper]) (r := 0) (by simpa only [hG0] using hm₁1) 1
  -- compare with the circle about the axis
  have hcK : ∀ τ : ℝ, Φ.symm (0, (r / 2 : ℝ) * Complex.exp (2 * Real.pi * τ * Complex.I)) ∈
      K.complement := by
    intro τ hmem
    have hb : ((0 : ℝ), ((r / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * τ * Complex.I)) ∈
        ball (0 : ℝ × ℂ) r := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_zero, norm_mul, hnorm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact ⟨hr, half_lt_self hr⟩
    have h1 := (haxis _ (Φ.map_target (hball hb)) (by rw [Φ.right_inv (hball hb)]; exact hb)).1 hmem
    rw [Φ.right_inv (hball hb)] at h1
    exact mul_ne_zero (by exact_mod_cast (half_pos hr).ne') (Complex.exp_ne_zero _) h1
  obtain ⟨w, hw⟩ := Circle.exists_hasTurns
    (f := fun τ => K.extendOne u
      (Φ.symm (0, (r / 2 : ℝ) * Complex.exp (2 * Real.pi * τ * Complex.I))))
    (K.continuous_extendOne_comp u (Φ.continuousOn_symm.comp_continuous (by fun_prop) fun τ =>
      hball (by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_zero, norm_mul, hnorm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
        exact ⟨hr, half_lt_self hr⟩)) hcK)
    fun τ => by simp only [hper]
  refine ⟨w, Int.eq_one_or_neg_one_of_mul_eq_one (v := q) ?_, hw⟩
  rw [mul_comm]
  exact (hw.comp_int_mul q).unique (by simpa only [hG1] using hG1turns)

/-- **No fixed point off a pointwise fixed knot.**  Let a continuous map `h` of the 3-sphere with
`h^[n] = id` fix a knot `K` pointwise and be, in a chart at a point of `K` that flattens `K`, the
rotation by `2π k / n` about it, `0 < k < n`.  Then every fixed point of `h` lies on `K`. -/
theorem mem_carrier_of_fixed
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : Continuous h) {n k : ℕ} (hk : k ≠ 0) (hkn : k < n) (hper : h^[n] = id)
    (hK : ∀ p ∈ K.carrier, h p = p) {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx₀ : x₀ ∈ K.carrier)
    {Φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℝ × ℂ)}
    (hx₀Φ : x₀ ∈ Φ.source) (hΦ₀ : Φ x₀ = 0) (hmaps : MapsTo h Φ.source Φ.source)
    (hrot : ∀ p ∈ Φ.source,
      Φ (h p) = ((Φ p).1, Complex.exp (2 * Real.pi * Complex.I * (k / n)) * (Φ p).2))
    {r : ℝ} (hr : 0 < r) (hball : ball (0 : ℝ × ℂ) r ⊆ Φ.target)
    (haxis : ∀ p ∈ Φ.source, Φ p ∈ ball (0 : ℝ × ℂ) r → (p ∈ K.carrier ↔ (Φ p).2 = 0))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : h y = y) : y ∈ K.carrier := by
  by_contra hyK
  have hn : n ≠ 0 := Nat.ne_zero_of_lt hkn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hiter : ∀ p, h^[n] p = p := fun p => congrFun hper p
  have hinj : Injective h := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    intro a b hab
    rw [← hiter a, ← hiter b, iterate_succ_apply, iterate_succ_apply, hab]
  have hcompl : ∀ p ∈ K.complement, h p ∈ K.complement := fun p hp hmem => by
    have := hinj (hK _ hmem)
    exact hp (this ▸ hmem)
  let hX : C(↥K.complement, ↥K.complement) :=
    ⟨fun p => ⟨h p.1, hcompl p.1 p.2⟩, (hh.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨u, hm, hker⟩ := K.exists_circle_map_complement_ker
  obtain ⟨w, hw1, C, hC, hCw⟩ := K.exists_hasTurns_axisCircle hm hx₀ hx₀Φ hΦ₀ hr hball haxis
  -- the circle about the axis, in the complement
  have hcb : ∀ τ : ℝ, ((0 : ℝ), ((r / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * τ * Complex.I)) ∈
      ball (0 : ℝ × ℂ) r := by
    intro τ
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_zero, norm_mul,
      show (2 * Real.pi * τ * Complex.I : ℂ) = ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
    exact ⟨hr, half_lt_self hr⟩
  let c : ℝ → K.complement := fun τ =>
    ⟨Φ.symm (0, (r / 2 : ℝ) * Complex.exp (2 * Real.pi * τ * Complex.I)), fun hmem => by
      have h1 := (haxis _ (Φ.map_target (hball (hcb τ)))
        (by rw [Φ.right_inv (hball (hcb τ))]; exact hcb τ)).1 hmem
      rw [Φ.right_inv (hball (hcb τ))] at h1
      exact mul_ne_zero (by exact_mod_cast (half_pos hr).ne') (Complex.exp_ne_zero _) h1⟩
  have hcc : Continuous c :=
    (Φ.continuousOn_symm.comp_continuous (by fun_prop) fun τ => hball (hcb τ)).subtype_mk _
  have hCc : ∀ τ, Circle.exp (C τ) = u (c τ) := fun τ =>
    (hC τ).trans (K.extendOne_coe u (c τ))
  have hc1 : ∀ τ, c (τ + 1) = c τ := by
    intro τ
    apply Subtype.ext
    show Φ.symm _ = Φ.symm _
    congr 3
    rw [show (2 * Real.pi * ((τ + 1 : ℝ) : ℂ) * Complex.I : ℂ) =
      2 * Real.pi * τ * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  -- the rotation turns it by `k / n`
  have hhc : ∀ τ, hX (c τ) = c (τ + k / n) := by
    intro τ
    apply Subtype.ext
    have hsrc := Φ.map_target (hball (hcb τ))
    show h (Φ.symm _) = Φ.symm _
    rw [← Φ.left_inv (hmaps hsrc), hrot _ hsrc, Φ.right_inv (hball (hcb τ))]
    refine congrArg Φ.symm (Prod.ext rfl ?_)
    show Complex.exp _ * (((r / 2 : ℝ) : ℂ) * _) = _
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hiterc : ∀ (i : ℕ) τ, (⇑hX)^[i] (c τ) = c (τ + i * (k / n)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro τ
      rw [iterate_succ_apply', ih, hhc]
      congr 1
      push_cast
      ring
  -- `u ∘ h / u` has a logarithm
  let v : C(↥K.complement, Circle) := u.comp hX * u⁻¹
  have hv : ∀ p, v p = u (hX p) * (u p)⁻¹ := fun p => rfl
  have hv0 : Circle.HasTurns (fun τ => v (c τ)) 0 := by
    refine ⟨⟨fun τ => C (τ + k / n) - C τ, by fun_prop⟩, fun τ => ?_, fun τ => ?_⟩
    · show Circle.exp (C (τ + k / n) - C τ) = v (c τ)
      rw [Circle.exp_sub, hCc, hCc, ← hhc, hv, div_eq_mul_inv]
    · show C (τ + 1 + k / n) - C (τ + 1) = C (τ + k / n) - C τ + ((0 : ℤ) : ℝ) * _
      rw [show τ + 1 + (k : ℝ) / n = τ + k / n + 1 by ring, hCw, hCw]
      push_cast
      ring
  let g₁ : Path (c 0) (c 0) :=
    { toFun := fun t => c (t : ℝ)
      continuous_toFun := hcc.comp continuous_subtype_val
      source' := by simp
      target' := by simpa using hc1 0 }
  let γ : FundamentalGroup K.complement (c 0) := fromPath (Path.Homotopic.Quotient.mk g₁)
  have hvγ : Circle.fundamentalGroupEquiv (v (c 0)) (FundamentalGroup.map v (c 0) γ) = 1 :=
    (hv0.fundamentalGroupEquiv_eq (g₁.map v.continuous) fun t => rfl).trans ofAdd_zero
  have huγ : Circle.fundamentalGroupEquiv (u (c 0)) (FundamentalGroup.map u (c 0) γ) =
      Multiplicative.ofAdd w :=
    Circle.HasTurns.fundamentalGroupEquiv_eq (f := fun τ => u (c τ)) ⟨C, hCc, hCw⟩
      (g₁.map u.continuous) fun t => rfl
  have hvall : ∀ α : FundamentalGroup K.complement (c 0), FundamentalGroup.map v (c 0) α = 1 := by
    intro α
    let W : FundamentalGroup K.complement (c 0) →* Multiplicative ℤ :=
      (Circle.fundamentalGroupEquiv (v (c 0))).toMonoidHom.comp (FundamentalGroup.map v (c 0))
    let Wu : FundamentalGroup K.complement (c 0) →* Multiplicative ℤ :=
      (Circle.fundamentalGroupEquiv (u (c 0))).toMonoidHom.comp (FundamentalGroup.map u (c 0))
    set j : ℤ := Multiplicative.toAdd (Wu α) * w with hj
    have h1 : Wu (α * (γ ^ j)⁻¹) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [map_mul, map_inv, map_zpow, show Wu γ = _ from huγ, toAdd_mul, toAdd_inv, toAdd_zpow,
        toAdd_ofAdd, toAdd_one, smul_eq_mul, hj]
      rcases hw1 with rfl | rfl <;> ring
    have h2 : W (α * (γ ^ j)⁻¹) = 1 :=
      MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker W (hker _ _ h1))
    rw [map_mul, map_inv, map_zpow, show W γ = 1 from hvγ, one_zpow, inv_one, mul_one] at h2
    exact (Circle.fundamentalGroupEquiv (v (c 0))).map_eq_one_iff.1 h2
  have hpc := K.pathConnectedSpace_complement_sphere
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace K.complement := K.complement.isOpen.locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one v (c 0) hvall
  -- the sum over the iterates is constant
  let S : K.complement → ℝ := fun p => ∑ i ∈ Finset.range n, F ((⇑hX)^[i] p)
  have hSexp : ∀ (i : ℕ) p, Circle.exp (∑ l ∈ Finset.range i, F ((⇑hX)^[l] p)) =
      u ((⇑hX)^[i] p) * (u p)⁻¹ := by
    intro i p
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, Circle.exp_add, ih, hF, hv, iterate_succ_apply']
      rw [mul_comm (u _ * (u p)⁻¹), mul_assoc, inv_mul_cancel_left]
  have hXn : ∀ p, (⇑hX)^[n] p = p := by
    intro p
    have : ∀ i, ((⇑hX)^[i] p).1 = h^[i] p.1 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ← ih]
        rfl
    exact Subtype.ext ((this n).trans (hiter p.1))
  obtain ⟨m, hm'⟩ := Circle.exists_const_of_exp_eq_one (g := S)
    (continuous_finsetSum _ fun i _ => F.continuous.comp (hX.continuous.iterate i))
    fun p => by rw [hSexp, hXn, mul_inv_cancel]
  -- at the fixed point it is a multiple of `n`
  let y' : K.complement := ⟨y, hyK⟩
  have hy' : hX y' = y' := Subtype.ext hy
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 (show Circle.exp (F y') = 1 by
    rw [hF, hv, hy', mul_inv_cancel])
  have hSy : S y' = n * (j * (2 * Real.pi)) := by
    simp only [S, iterate_fixed hy', Finset.sum_const, Finset.card_range, hj]
    simp
  -- on the small circle it is `± k` modulo `n`
  obtain ⟨d, hd⟩ := Circle.exists_lift_sub_const
    (D := fun τ => F (c τ)) (D' := fun τ => C (τ + k / n) - C τ) (F.continuous.comp hcc)
    (by fun_prop) fun τ => by
      rw [hF, hv, hhc, Circle.exp_sub, hCc, hCc]
      exact (div_eq_mul_inv _ _).symm
  have hCk : ∀ i : ℕ, C (i : ℝ) = C 0 + i * (w * (2 * Real.pi)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, hCw, ih]; ring
  have hsum : ∀ i : ℕ, ∑ l ∈ Finset.range i, F ((⇑hX)^[l] (c 0)) =
      C (i * (k / n)) - C 0 + i * (d * (2 * Real.pi)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, ih, hiterc, zero_add, hd,
        show ((i + 1 : ℕ) : ℝ) * (k / n) = i * (k / n) + k / n by push_cast; ring]
      push_cast
      ring
  have hSc : S (c 0) = (k * w + n * d : ℤ) * (2 * Real.pi) := by
    show ∑ l ∈ Finset.range n, F ((⇑hX)^[l] (c 0)) = _
    rw [hsum, mul_div_cancel₀ _ hn', hCk]
    push_cast
    ring
  have hkey : ((k * w + n * d : ℤ) : ℝ) * (2 * Real.pi) = ((n * j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← hSc, hm' (c 0), ← hm' y', hSy]
    push_cast
    ring
  have hkey' : (k : ℤ) * w + n * d = n * j :=
    by exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hkey
  have hdvd : (n : ℤ) ∣ k := by
    rcases hw1 with rfl | rfl
    · exact ⟨j - d, by linear_combination hkey'⟩
    · exact ⟨d - j, by linear_combination -hkey'⟩
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Int.natCast_dvd_natCast.1 hdvd))
    (not_le.2 hkn)

end Link

/-- **The fixed set of an orientation-preserving periodic diffeomorphism of the 3-sphere.**  If a
smooth map `h` of the 3-sphere satisfies `h^[n] = id`, is not the identity, has positive Jacobian
at its fixed points and has a fixed point, its fixed set is the image of a knot. -/
theorem exists_knot_carrier_eq_fixedPoints
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h) {n : ℕ} (hn : n ≠ 0) (hper : h^[n] = id) (hne : h ≠ id)
    (hdet : ∀ y, h y = y → ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) h y v) → 0 < LinearMap.det A.toLinearMap)
    (hfix : ∃ y, h y = y) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.carrier = {y | h y = y} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := Manifold.connectedSpace_sphere 3
  obtain ⟨m, L, hL⟩ :=
    (Manifold.PeriodicMap.isSmoothCurves_fixedPoints hh hn hper hne hdet).exists_link
  obtain ⟨y₀, hy₀⟩ := hfix
  obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.1 (hL.symm.subset hy₀)
  refine ⟨L.component i, Subset.antisymm ?_ fun y hy => ?_⟩
  · rw [← hL]
    exact iUnion_subset fun j => subset_iUnion (fun a => range (L a)) i
  have hcar : (L.component i).carrier = range (L i) := by
    show (⋃ _ : Fin 1, range (L i)) = _
    exact iUnion_const _
  have hKfix : ∀ p ∈ (L.component i).carrier, h p = p := fun p hp =>
    hL.subset (mem_iUnion.2 ⟨i, hcar ▸ hp⟩)
  have hx₀ : y₀ ∈ (L.component i).carrier := hcar.symm ▸ ⟨t₀, ht₀⟩
  obtain ⟨Φ, k, hk, hkn, hx₀Φ, hΦ₀, -, -, hmaps, hrot, hfixiff⟩ :=
    Manifold.PeriodicMap.exists_rotation_chart hh hn hper hne hdet hy₀
  -- the other components stay away from the base point
  set C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⋃ j ∈ {j | j ≠ i}, range (L j) with hC
  have hCcl : IsClosed C := (toFinite _).isClosed_biUnion fun j _ => by
    rw [L.range_eq_image_Icc j]
    exact (isCompact_Icc.image (L.contMDiff j).continuous).isClosed
  have hx₀C : y₀ ∉ C := by
    intro hmem
    obtain ⟨j, hj, t, ht⟩ := mem_iUnion₂.1 hmem
    exact hj (L.injective (ht.trans ht₀.symm)).1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((Φ.isOpen_image_of_subset_source (s := Φ.source ∩ Cᶜ)
      (Φ.open_source.inter hCcl.isOpen_compl) inter_subset_left).mem_nhds
        (hΦ₀ ▸ mem_image_of_mem Φ (show y₀ ∈ Φ.source ∩ Cᶜ from ⟨hx₀Φ, hx₀C⟩)))
  refine (L.component i).mem_carrier_of_fixed hh.continuous hk hkn hper hKfix hx₀ hx₀Φ hΦ₀ hmaps
    hrot hr (hball.trans (image_subset_iff.2 fun p hp => Φ.map_source hp.1)) (fun p hp hpb => ?_)
    hy
  constructor
  · exact fun hpK => (hfixiff p hp).1 (hKfix p hpK)
  · intro hz
    obtain ⟨p', ⟨hp's, hp'C⟩, hp'e⟩ := hball hpb
    obtain rfl := Φ.injOn hp's hp hp'e
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 (hL.symm.subset ((hfixiff p' hp).2 hz))
    rcases eq_or_ne j i with rfl | hji
    · exact hcar.symm ▸ ⟨t, hjt⟩
    · exact absurd (show p' ∈ C from mem_iUnion₂.2 ⟨j, hji, t, hjt⟩) hp'C

end Knot
