/-
The normalisation of the cup product near the cone over a knot.
-/
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationChart
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision

/-!
# The cup product near the cone over a knot

Let `e` be a linking cochain of a knot `z` in `ℝ⁴`, `T` an open set containing the cone over `z`
in the closed unit ball and `u` a `1`-cochain which is a cocycle on the points of `T` of norm
greater than `r`.  The value of `δe ∪ δu` on a chain of `T` which represents the orientation
along the cone up to radius `r`, and whose boundary avoids this part of the cone, is the value
of `u` on the knot at radius `1`.

The set `T` is first shrunk to a set `T₁` in which every loop of radius greater than `r` is
homotopic, off radius `r`, to a loop on the knot at radius `1`, so that `u` differs there by a
coboundary from a multiple of one test cochain, whose value is computed in a chart.

## Main results

* `Knot.GordonLitherland.exists_collarDomain`: the directions near the knot.
* `Knot.GordonLitherland.linearCombination_cup_eq_loopChain`: the normalisation.
-/

open CategoryTheory Simplicial Opposite SingularSimplex AlgebraicTopology Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Knot.GordonLitherland

variable {K : Link (𝓡 3) E3 1}

/-- The knot in the 3-sphere as a map of the circle. -/
def coreMap (T : Tube K) : C(Circle, EuclideanSpace ℝ (Fin 4)) where
  toFun v := stereoInv (T.solidTorusMap 0 (⟨0, Metric.mem_closedBall_self zero_le_one⟩, v))
  continuous_toFun := (continuous_subtype_val.comp continuous_stereoInv).comp
    ((T.continuous_solidTorusMap 0).comp (by fun_prop))

/-- The map of the circle at `e^{it}` is the knot at `t`. -/
theorem coreMap_exp (T : Tube K) (t : ℝ) :
    coreMap T (Circle.exp t) = (stereoInv (K 0 t) : EuclideanSpace ℝ (Fin 4)) := by
  change (stereoInv (T.solidTorusMap 0 (_, Circle.exp t)) : EuclideanSpace ℝ (Fin 4)) = _
  rw [T.solidTorusMap_exp, T.core]

/-- The points of the circle map have norm `1`. -/
theorem norm_coreMap (T : Tube K) (v : Circle) : ‖coreMap T v‖ = 1 :=
  norm_eq_of_mem_sphere (stereoInv _)

/-- The unit complex number of the argument depends continuously on a nonzero number. -/
theorem continuousAt_circleExp_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun z : ℂ => Circle.exp (Complex.arg z)) z := by
  refine (Topology.IsInducing.continuousAt_iff (g := ((↑) : Circle → ℂ)) ⟨rfl⟩).2 ?_
  have h : ∀ᶠ y in 𝓝 z, y / (‖y‖ : ℂ) = (Circle.exp (Complex.arg y) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    rw [Circle.coe_exp, div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)), mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  exact (continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp
    continuousAt_id.norm) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))).congr h

/-- The point of the knot with the angle of `F w`. -/
def coreProjection (T : Tube K) (F : C(EuclideanSpace ℝ (Fin 4), ℂ))
    (w : EuclideanSpace ℝ (Fin 4)) : (EuclideanSpace ℝ (Fin 4)) :=
  coreMap T (Circle.exp (Complex.arg (F w)))

/-- The point of the knot with the angle of `F w` depends continuously on `w` where `F w` is not
zero. -/
theorem continuousAt_coreProjection (T : Tube K) (F : C(EuclideanSpace ℝ (Fin 4), ℂ))
    {w : (EuclideanSpace ℝ (Fin 4))} (hw : F w ≠ 0) : ContinuousAt (coreProjection T F) w := by
  exact (coreMap T).continuous.continuousAt.comp
    ((continuousAt_circleExp_arg hw).comp F.continuous.continuousAt)

/-- The straight path from `w` to the knot, projected to the sphere. -/
def collarMove (T : Tube K) (F : C(EuclideanSpace ℝ (Fin 4), ℂ)) (w : EuclideanSpace ℝ (Fin 4))
    (p : ℝ × ℝ) : (EuclideanSpace ℝ (Fin 4)) :=
  p.1 • (‖(1 - p.2) • w + p.2 • coreProjection T F w‖⁻¹ •
    ((1 - p.2) • w + p.2 • coreProjection T F w))

/-- **The directions near the knot.**  For an open set `O` containing the knot at all radii in
`[r, 1]` there is an open set `V` of vectors containing the knot such that, for `w` in `V`, the
projected straight path from `w` to the knot runs in `O` at all these radii. -/
theorem exists_collarDomain (T : Tube K) {F : C(EuclideanSpace ℝ (Fin 4), ℂ)}
    (hF : ∀ ρ t : ℝ, ∀ w : ℂ, 0 ≤ ρ → ‖w‖ ≤ 1 →
      F (ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))) =
        ρ * Complex.exp (t * Complex.I))
    {O : Set (EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O) {r : ℝ}
    (hKO : ∀ ρ ∈ Icc r 1, ∀ t, ρ • (stereoInv (K 0 t) : EuclideanSpace ℝ (Fin 4)) ∈ O) :
    ∃ V : Set (EuclideanSpace ℝ (Fin 4)), IsOpen V ∧
      (∀ t, (stereoInv (K 0 t) : EuclideanSpace ℝ (Fin 4)) ∈ V) ∧
      ∀ w ∈ V, ∀ p ∈ Icc r 1 ×ˢ Icc (0 : ℝ) 1, F w ≠ 0 ∧
        (1 - p.2) • w + p.2 • coreProjection T F w ≠ 0 ∧ collarMove T F w p ∈ O := by
  set P : (EuclideanSpace ℝ (Fin 4)) → ℝ × ℝ → Prop := fun w p => F w ≠ 0 ∧
    (1 - p.2) • w + p.2 • coreProjection T F w ≠ 0 ∧ collarMove T F w p ∈ O
  refine ⟨interior ((fun w => ∀ p ∈ Icc r 1 ×ˢ Icc (0 : ℝ) 1, P w p)), isOpen_interior,
    fun t => ?_, fun w hw => interior_subset hw⟩
  refine mem_interior_iff_mem_nhds.2
    ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_)
  rintro ⟨ρ, s⟩ ⟨hρ, -⟩
  set w₀ : (EuclideanSpace ℝ (Fin 4)) := (stereoInv (K 0 t) : EuclideanSpace ℝ (Fin 4))
  have hFw : F w₀ = Complex.exp (t * Complex.I) := by
    have h := hF 1 t 0 zero_le_one (by simp)
    simpa [T.core] using h
  have hne : F w₀ ≠ 0 := by
    rw [hFw]
    exact Complex.exp_ne_zero _
  have hπ : coreProjection T F w₀ = w₀ := by
    rw [coreProjection, hFw, ← Circle.coe_exp, Circle.exp_arg, coreMap_exp]
  have hM : (1 - s) • w₀ + s • coreProjection T F w₀ = w₀ := by
    rw [hπ, ← add_smul, sub_add_cancel, one_smul]
  have hw₀ : ‖w₀‖ = 1 := norm_eq_of_mem_sphere _
  have hMc : ContinuousAt (fun x : (EuclideanSpace ℝ (Fin 4)) × (ℝ × ℝ) =>
      (1 - x.2.2) • x.1 + x.2.2 • coreProjection T F x.1) (w₀, (ρ, s)) :=
    ((continuousAt_const.sub continuousAt_snd.snd).smul continuousAt_fst).add
      (continuousAt_snd.snd.smul (ContinuousAt.comp (g := coreProjection T F)
        (f := fun x : (EuclideanSpace ℝ (Fin 4)) × (ℝ × ℝ) => x.1) (x := (w₀, (ρ, s)))
        (continuousAt_coreProjection T F hne) continuousAt_fst))
  have hM0 : (fun x : (EuclideanSpace ℝ (Fin 4)) × (ℝ × ℝ) =>
      (1 - x.2.2) • x.1 + x.2.2 • coreProjection T F x.1) (w₀, (ρ, s)) ≠ 0 := by
    simp only [hM]
    intro h
    rw [h, norm_zero] at hw₀
    exact zero_ne_one hw₀
  have hmove : ContinuousAt (fun x : (EuclideanSpace ℝ (Fin 4)) × (ℝ × ℝ) =>
      collarMove T F x.1 x.2) (w₀, (ρ, s)) :=
    continuousAt_snd.fst.smul ((hMc.norm.inv₀ (norm_ne_zero_iff.2 hM0)).smul hMc)
  have hval : collarMove T F w₀ (ρ, s) ∈ O := by
    rw [collarMove, hM, hw₀, inv_one, one_smul]
    exact hKO ρ hρ t
  filter_upwards [((F.continuous.comp continuous_fst).continuousAt.eventually_ne hne),
    hMc.eventually_ne hM0, hmove.preimage_mem_nhds (hO.mem_nhds hval)] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A loop whose directions lie near the knot is freely homotopic, at radii above `r`, to a loop
on the knot at radius `1`; so a cocycle there without period on the knot vanishes on it. -/
theorem apply_ofPath_eq_zero_of_collar (T : Tube K) {F : C(EuclideanSpace ℝ (Fin 4), ℂ)}
    {O V : Set (EuclideanSpace ℝ (Fin 4))} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hV : ∀ w ∈ V, ∀ p ∈ Icc r 1 ×ˢ Icc (0 : ℝ) 1, F w ≠ 0 ∧
      (1 - p.2) • w + p.2 • coreProjection T F w ≠ 0 ∧ collarMove T F w p ∈ O)
    (hKO : ∀ t, (stereoInv (K 0 t) : EuclideanSpace ℝ (Fin 4)) ∈ O)
    {φ : singularCochain (EuclideanSpace ℝ (Fin 4)) ℤ 1}
    (hφ : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 φ)
      (O ∩ (Metric.closedBall 0 r)ᶜ))
    (hgen : φ (ofPath (loopPath 1 (x := ⟨K 0, (K.contDiff 0).continuous⟩) (K.periodic 0))) = 0)
    {x : (EuclideanSpace ℝ (Fin 4))} (γ : Path x x)
    (hγ : ∀ s, r < ‖γ s‖ ∧ ‖γ s‖ ≤ 1 ∧ ‖γ s‖⁻¹ • γ s ∈ V) : φ (ofPath γ) = 0 := by
  have hn : ∀ s, ‖γ s‖ ≠ 0 := fun s => (hr.trans (hγ s).1).ne'
  let w : C(unitInterval, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun s => ‖γ s‖⁻¹ • γ s, ((γ.continuous.norm).inv₀ hn).smul γ.continuous⟩
  have h1 : ∀ (a : ℝ) (b : unitInterval), a ∈ Icc r 1 → ∀ s, F (w s) ≠ 0 ∧
      (1 - (b : ℝ)) • w s + (b : ℝ) • coreProjection T F (w s) ≠ 0 ∧
        collarMove T F (w s) (a, b) ∈ O := fun a b ha s => hV _ (hγ s).2.2 (a, b) ⟨ha, b.2⟩
  have hF0 : ∀ s, F (w s) ≠ 0 := fun s => (h1 1 0 ⟨hr1.le, le_rfl⟩ s).1
  have hπc : Continuous fun s => coreProjection T F (w s) := continuous_iff_continuousAt.2
    fun s => (continuousAt_coreProjection T F (hF0 s)).comp w.continuous.continuousAt
  let η : C(unitInterval, Circle) :=
    ⟨fun s => Circle.exp (Complex.arg (F (w s))), continuous_iff_continuousAt.2 fun s =>
      (continuousAt_circleExp_arg (hF0 s)).comp (f := fun s => F (w s))
        (F.continuous.comp w.continuous).continuousAt⟩
  have hηloop : η 0 = η 1 := by simp [η, w, γ.source, γ.target]
  let ηp : Path (η 0) (η 0) := ⟨η, rfl, hηloop.symm⟩
  let rad : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun q => (1 - (q.1 : ℝ)) * ‖γ q.2‖ + q.1, by fun_prop⟩
  have hrad : ∀ q, rad q ∈ Ioc r 1 := fun q => by
    obtain ⟨h, h', -⟩ := hγ q.2
    have := q.1.2.1
    have := q.1.2.2
    change r < (1 - (q.1 : ℝ)) * ‖γ q.2‖ + q.1 ∧ (1 - (q.1 : ℝ)) * ‖γ q.2‖ + q.1 ≤ 1
    constructor <;> nlinarith
  have hM : Continuous fun q : unitInterval × unitInterval =>
      (1 - (q.1 : ℝ)) • w q.2 + (q.1 : ℝ) • coreProjection T F (w q.2) := by
    have h : Continuous fun q : unitInterval × unitInterval => w q.2 :=
      w.continuous.comp continuous_snd
    have h' : Continuous fun q : unitInterval × unitInterval => coreProjection T F (w q.2) :=
      hπc.comp continuous_snd
    fun_prop
  let H : C(unitInterval × unitInterval, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun q => collarMove T F (w q.2) (rad q, q.1),
      rad.continuous.smul ((hM.norm.inv₀ fun q => norm_ne_zero_iff.2
        (h1 1 q.1 ⟨hr1.le, le_rfl⟩ q.2).2.1).smul hM)⟩
  have hHn : ∀ q, ‖H q‖ = rad q := fun q => by
    change ‖collarMove T F (w q.2) (rad q, q.1)‖ = rad q
    rw [collarMove, norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h1 1 q.1 ⟨hr1.le, le_rfl⟩ q.2).2.1), mul_one,
      Real.norm_of_nonneg (hr.trans (hrad q).1).le]
  have hball : ∀ y : (EuclideanSpace ℝ (Fin 4)), r < ‖y‖ →
      y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r)ᶜ := fun y hy h => by
    rw [mem_closedBall_zero_iff] at h
    linarith
  rw [apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn hφ H
    (fun q => ⟨(h1 _ q.1 ⟨(hrad q).1.le, (hrad q).2⟩ q.2).2.2,
      hball _ (by rw [hHn]; exact (hrad q).1)⟩)
    (fun s => by simp [H, rad, w, γ.source, γ.target]) γ (ηp.map (coreMap T).continuous)
    (fun s => ?_) fun s => ?_]
  · refine apply_ofPath_map_circle_eq_zero hφ (coreMap T) (fun v => ?_) ?_ ηp
    · rw [← Circle.exp_arg v, coreMap_exp]
      exact ⟨hKO _, hball _ (by rw [norm_eq_of_mem_sphere]; exact hr1)⟩
    · refine Eq.trans (congrArg φ (ofPath_eq_ofPath_of_forall _ _ fun s => ?_)) hgen
      change coreMap T (Circle.exp (0 + (1 : ℤ) * s * (2 * Real.pi))) = _
      rw [coreMap_exp, loopPath_apply, one_smul, zero_add, Int.cast_one, one_mul,
        mul_comm (s : ℝ)]
      rfl
  · change γ s = collarMove T F (w s) (rad (0, s), ((0 : unitInterval) : ℝ))
    have hw : ‖w s‖ = 1 := by
      change ‖‖γ s‖⁻¹ • γ s‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn s)]
    simp only [collarMove, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hw, inv_one]
    simp [rad, w, smul_smul, mul_inv_cancel₀ (hn s)]
  · change coreMap T (η s) = collarMove T F (w s) (rad (1, s), ((1 : unitInterval) : ℝ))
    simp [collarMove, rad, η, coreProjection, norm_coreMap]

/-- The test cochain takes the value `1` on the knot at radius `1`. -/
theorem apply_coneAngleMap_loopPath (T : Tube K) {F : C(EuclideanSpace ℝ (Fin 4), ℂ)}
    (hF : ∀ ρ t : ℝ, ∀ w : ℂ, 0 ≤ ρ → ‖w‖ ≤ 1 →
      F (ρ • (stereoInv (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4))) =
        ρ * Complex.exp (t * Complex.I)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    singularCochainMap ℤ ℤ 1 F (argCochain r)
      (ofPath (loopPath 1 (x := ⟨K 0, (K.contDiff 0).continuous⟩) (K.periodic 0))) = 1 := by
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  let γ₁ : Path ((r : ℂ) + (1 : ℝ)) ((r : ℂ) + (1 : ℝ)) :=
    { toFun := fun t => (r : ℂ) + (1 : ℝ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [Complex.exp_two_pi_mul_I] }
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun q => ((q.1 : ℝ) * r : ℝ) + Complex.exp ((2 * Real.pi * q.2 : ℝ) * Complex.I),
      by fun_prop⟩
  rw [apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn
    (isVanishingOn_coboundary_argCochain (r : ℂ)) H (fun q h => ?_)
    (fun s => by simp [H, Complex.exp_two_pi_mul_I]) _ γ₁ (fun s => ?_) (fun s => ?_)]
  · exact argCochain_ofPath_circle (r : ℂ) one_pos γ₁ fun _ => rfl
  · change (((q.1 : ℝ) * r : ℝ) : ℂ) + Complex.exp ((2 * Real.pi * q.2 : ℝ) * Complex.I) = r at h
    have h' : Complex.exp ((2 * Real.pi * q.2 : ℝ) * Complex.I) =
        ((r - (q.1 : ℝ) * r : ℝ) : ℂ) := by
      push_cast at h ⊢
      linear_combination h
    have hn := congrArg norm h'
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [q.1.2.2])] at hn
    nlinarith [q.1.2.1]
  · rw [Path.map_coe, Function.comp_apply, loopPath_apply]
    change F ((1 : ℝ) • (stereoInv (K 0 (2 * Real.pi * s)) : EuclideanSpace ℝ (Fin 4))) = _
    rw [← T.core 0, hF 1 _ 0 zero_le_one (by simp)]
    simp [H]
  · simp [H, γ₁]

/-- **The normalisation of the cup product.**  Let `z` be a knot of `ℝ³` and `e` a cochain of
`ℝ⁴` which is a cocycle off the cone over `z` and takes on the loops over closed curves their
linking numbers with `z`.  Let `T` be open and contain the cone in the closed unit ball,
`0 < r < 1`, let `u` be a cocycle on the points of `T` of norm greater than `r`, and `c` a chain
of `T` with boundary in `C(T ∖ cone) + C(T ∩ (r < ‖y‖))` which represents the orientation at
the points of the cone of norm at most `r`.  Then `⟨δe ∪ δu, c⟩` is the value of `u` on `z` at
radius `1`. -/
theorem linearCombination_cup_eq_loopChain {e : singularCochain (EuclideanSpace ℝ (Fin 4)) ℤ 1}
    (he : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e)
      (loopCone (K 0))ᶜ)
    (he1 : ∀ x : C(ℝ, E3), ContDiff ℝ 1 x → Function.Periodic x (2 * Real.pi) →
      (∀ u t, K 0 u ≠ x t) → ∀ ρ : ℝ, 0 < ρ →
        Finsupp.linearCombination ℤ e (loopChain ρ x) = curveLinkingNumber (K 0) x)
    {T : Set (EuclideanSpace ℝ (Fin 4))} (hT : IsOpen T)
    (hKT : loopCone (K 0) ∩ Metric.closedBall 0 1 ⊆ T) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {u : singularCochain (EuclideanSpace ℝ (Fin 4)) ℤ 1}
    (hu : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u)
      (T ∩ (Metric.closedBall 0 r)ᶜ))
    {c : singularChain (EuclideanSpace ℝ (Fin 4)) 4}
    (hc : c ∈ singularChainsIn (EuclideanSpace ℝ (Fin 4)) T 4)
    (hdc : singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 4 c ∈
      singularChainsIn (EuclideanSpace ℝ (Fin 4)) (T \ loopCone (K 0)) 3 ⊔
        singularChainsIn (EuclideanSpace ℝ (Fin 4)) (T ∩ (Metric.closedBall 0 r)ᶜ) 3)
    (hloc : ∀ p ∈ loopCone (K 0), ‖p‖ ≤ r →
      Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 4) c p) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2
      (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e)
      (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u)) c =
      Finsupp.linearCombination ℤ u (loopChain 1 ⟨K 0, (K.contDiff 0).continuous⟩) := by
  obtain ⟨τ, -, hτ⟩ := Tube.exists_positive_closedTube_subset K isOpen_univ (subset_univ _)
  obtain ⟨F, hF⟩ := exists_coneAngleMap τ
  set r₀ := r / 4 with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hcone : IsClosed (loopCone (K 0)) :=
    isClosed_loopCone (K.contDiff 0).continuous (K.periodic 0)
  have hnorm : ∀ (ρ t : ℝ), 0 ≤ ρ → ‖ρ • (stereoInv (K 0 t) : EuclideanSpace ℝ (Fin 4))‖ = ρ :=
      fun ρ t hρ => by
    rw [norm_smul, Real.norm_of_nonneg hρ, norm_eq_of_mem_sphere, mul_one]
  -- the shrunk set
  set O := T ∩ (F ⁻¹' {(r₀ : ℂ)})ᶜ with hOdef
  have hO : IsOpen O := hT.inter (isClosed_singleton.preimage F.continuous).isOpen_compl
  have hKO : ∀ ρ ∈ Icc r 1, ∀ t, ρ • (stereoInv (K 0 t) : EuclideanSpace ℝ (Fin 4)) ∈ O :=
      fun ρ hρ t => by
    have hρ0 : 0 ≤ ρ := hr.le.trans hρ.1
    refine ⟨hKT ⟨⟨ρ, t, hρ0, rfl⟩, mem_closedBall_zero_iff.2 (by rw [hnorm ρ t hρ0]; exact hρ.2)⟩,
      fun h => ?_⟩
    rw [mem_preimage, mem_singleton_iff, ← τ.core 0 t, hF ρ t 0 hρ0 (by simp)] at h
    have hn := congrArg norm h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ0, Real.norm_of_nonneg hr₀0.le] at hn
    linarith [hρ.1]
  obtain ⟨V, hV, hKV, hVP⟩ := exists_collarDomain τ hF hO hKO
  set T₁ := T ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r ∪
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩
    ({0}ᶜ ∩ (fun y : (EuclideanSpace ℝ (Fin 4)) => ‖y‖⁻¹ • y) ⁻¹' V))) with hT₁def
  have hT₁ : IsOpen T₁ := hT.inter (Metric.isOpen_ball.union (Metric.isOpen_ball.inter
    (ContinuousOn.isOpen_inter_preimage
      (fun y hy => ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hy)).smul
        continuousAt_id).continuousWithinAt) isClosed_singleton.isOpen_compl hV)))
  set Kr := loopCone (K 0) ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r with hKr
  have hKrT₁ : Kr ⊆ T₁ := by
    rintro y ⟨⟨ρ, t, hρ, rfl⟩, hy⟩
    rw [mem_closedBall_zero_iff, hnorm ρ t hρ] at hy
    refine ⟨hKT ⟨⟨ρ, t, hρ, rfl⟩, mem_closedBall_zero_iff.2 (by rw [hnorm ρ t hρ]; linarith)⟩, ?_⟩
    rcases hy.eq_or_lt with rfl | h
    · right
      refine ⟨mem_ball_zero_iff.2 (by rwa [hnorm ρ t hρ]), fun h0 => ?_, ?_⟩
      · have := hnorm ρ t hρ
        rw [mem_singleton_iff.1 h0, norm_zero] at this
        linarith
      · rw [mem_preimage, hnorm ρ t hρ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        exact hKV t
    · exact Or.inl (mem_ball_zero_iff.2 (by rwa [hnorm ρ t hρ]))
  set B := T ∩ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r)ᶜ with hBdef
  set B₁ := T₁ ∩ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r)ᶜ with hB₁def
  have hB₁ : ∀ y ∈ B₁, r < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ ‖y‖⁻¹ • y ∈ V := by
    rintro y ⟨⟨-, hy⟩, hyr⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hyr
    rcases hy with h | ⟨h, -, h'⟩
    · exact absurd (mem_ball_zero_iff.1 h) (not_lt.2 hyr.le)
    · exact ⟨hyr, (mem_ball_zero_iff.1 h).le, h'⟩
  have hB₁O : B₁ ⊆ O := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hB₁ y hy
    have h := (hVP _ h3 (‖y‖, 0) ⟨⟨h1.le, h2⟩, le_rfl, zero_le_one⟩).2.2
    have hn : ‖y‖ ≠ 0 := (hr.trans h1).ne'
    have hy1 : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    simp only [collarMove, sub_zero, one_smul, zero_smul, add_zero] at h
    rw [hy1, inv_one, one_smul, smul_smul, mul_inv_cancel₀ hn, one_smul] at h
    exact h
  -- excision in `T`
  let ι : C(T, EuclideanSpace ℝ (Fin 4)) := (ContinuousMap.id (EuclideanSpace ℝ (Fin 4))).restrict T
  obtain ⟨c', rfl⟩ : ∃ c', singularChainPush 4 ι c' = c := hc
  have hT₁T : T₁ ⊆ T := inter_subset_left
  let f : C(T₁, T) := ⟨Set.inclusion hT₁T, continuous_inclusion hT₁T⟩
  have hf : Topology.IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_comp f hT.isOpenEmbedding_subtypeVal
      hT₁.isOpenEmbedding_subtypeVal
  set K' : Set T := Subtype.val ⁻¹' Kr
  have hK'c : IsClosed K' :=
    (hcone.inter Metric.isClosed_closedBall).preimage continuous_subtype_val
  have himg : f '' (f ⁻¹' K') = K' := image_preimage_eq_of_subset fun y hy =>
    ⟨⟨y, hKrT₁ hy⟩, Subtype.ext rfl⟩
  have hdc' : singularChainBoundary T 4 c' ∈ singularChainsIn T (f '' (f ⁻¹' K'))ᶜ (4 - 1) := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := ι) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, himg]
    refine (sup_le (singularChainsIn_mono ?_ _) (singularChainsIn_mono ?_ _)) hdc
    · exact fun y hy => ⟨⟨y, hy.1⟩, fun h => hy.2 h.1, rfl⟩
    · exact fun y hy => ⟨⟨y, hy.1⟩, fun h => hy.2 h.2, rfl⟩
  obtain ⟨c₁, hc₁, hrel₁⟩ := exists_homologousRel_singularChainPush hf (by rwa [himg]) c' hdc'
  set cE := singularChainPush 4 ι (singularChainPush 4 f c₁) with hcE
  have hrel : HomologousRel (T \ Kr) (singularChainPush 4 ι c') cE := by
    obtain ⟨w, v, hv, hw⟩ := hrel₁
    refine ⟨singularChainPush 5 ι w, singularChainPush 4 ι v,
      singularChainPush_mem_singularChainsIn 4 ι (S := (f '' (f ⁻¹' K'))ᶜ) (T := T \ Kr)
        (fun y hy => ⟨y.2, fun h => hy ?_⟩) hv, ?_⟩
    · rw [himg]
      exact h
    · rw [singularChainBoundary_singularChainPush]
      change singularChainPush 4 ι (singularChainBoundary T 5 w) = _
      rw [hw, map_sub, map_sub]
  have hdcE : singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 4 cE ∈
      singularChainsIn (EuclideanSpace ℝ (Fin 4)) ((T₁ \ loopCone (K 0)) ∪ B₁) 3 := by
    rw [hcE, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn 3 ι (fun y hy => ?_)
      (singularChainPush_mem_singularChainsIn 3 f (T := f '' (f ⁻¹' K')ᶜ)
        (fun y hy => mem_image_of_mem _ hy) hc₁)
    obtain ⟨y', hy', rfl⟩ := hy
    by_cases h : (y' : EuclideanSpace ℝ (Fin 4)) ∈ loopCone (K 0)
    · exact Or.inr ⟨y'.2, fun h' => hy' ⟨h, h'⟩⟩
    · exact Or.inl ⟨y'.2, h⟩
  -- split the boundary
  obtain ⟨d, hd, cU, hcU, cV, hcV, hde⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union (hT₁.sdiff hcone)
      (hT₁.inter Metric.isClosed_closedBall.isOpen_compl) hdcE (by
        rw [singularChainBoundary_singularChainBoundary_succ]
        exact Submodule.zero_mem _)
  set c₂ := cE - d with hc₂
  have hdc₂ : singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 4 c₂ = cU + cV := by
    rw [hc₂, map_sub]
    erw [hde]
    abel
  have hrel₂ : HomologousRel (T \ Kr) (singularChainPush 4 ι c') c₂ := by
    refine hrel.trans ⟨0, -d, Submodule.neg_mem _ (singularChainsIn_mono ?_ _ hd), ?_⟩
    · rintro y (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨hT₁T h, fun hk => h' hk.1⟩
      · exact ⟨hT₁T h, fun hk => h' hk.2⟩
    · rw [hc₂, map_zero]
      abel
  -- the two cochains
  set a := singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 e
  set u₀ := singularCochainMap ℤ ℤ 1 F (argCochain r₀) with hu₀
  have hb₀ : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u₀)
      (F ⁻¹' {(r₀ : ℂ)})ᶜ := by
    rw [hu₀, ← singularCochainMap_singularCoboundary]
    exact (isVanishingOn_coboundary_argCochain (r₀ : ℂ)).singularCochainMap ℤ F
  set γ₀ := loopPath 1 (x := ⟨K 0, (K.contDiff 0).continuous⟩) (K.periodic 0)
  set m := u (ofPath γ₀) with hm
  have hR : Finsupp.linearCombination ℤ u (loopChain 1 ⟨K 0, (K.contDiff 0).continuous⟩) = m := by
    rw [loopChain_eq_single_ofPath 1 (x := ⟨K 0, (K.contDiff 0).continuous⟩) (K.periodic 0),
      Finsupp.linearCombination_single, one_smul]
  rw [hR]
  set u' := u - m • u₀ with hu'
  have hu'D : IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u')
      (O ∩ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r)ᶜ) := by
    rw [hu', map_sub, map_zsmul]
    exact (hu.mono fun y hy => ⟨hy.1.1, hy.2⟩).sub ((hb₀.mono fun y hy => hy.1.2).smul m)
  obtain ⟨χ, hχ⟩ := exists_isVanishingOn_sub_coboundary_of_loops
    (hu'D.mono fun y hy => ⟨hB₁O hy, hy.2⟩) fun x γ hγ => by
      refine apply_ofPath_eq_zero_of_collar τ hr hr1 hVP (fun t => ?_) hu'D ?_ γ
        fun s => hB₁ _ (hγ s)
      · simpa using hKO 1 ⟨hr1.le, le_rfl⟩ t
      · rw [hu', Pi.sub_apply, Pi.smul_apply, hu₀,
          apply_coneAngleMap_loopPath τ hF hr₀0 (by linarith), smul_eq_mul, mul_one, ← hm, sub_self]
  -- the chain may be replaced
  have hA : IsOpen (loopCone (K 0))ᶜ := hcone.isOpen_compl
  have hBo : IsOpen B := hT.inter Metric.isClosed_closedBall.isOpen_compl
  have hcoc : singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 4
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 a
      (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u)) = 0 :=
    LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
      (LinearMap.mem_ker.2 (singularCoboundary_singularCoboundary 1 e))
      (LinearMap.mem_ker.2 (singularCoboundary_singularCoboundary 1 u)))
  have hsub : T \ Kr ⊆ (loopCone (K 0))ᶜ ∪ B := fun y hy => by
    by_cases h : y ∈ loopCone (K 0)
    · exact Or.inr ⟨hy.1, fun h' => hy.2 ⟨h, h'⟩⟩
    · exact Or.inl h
  rw [linearCombination_eq_of_homologousRel_union ℤ hA hBo hcoc
    (by rw [cochainCup_eq_cochainCupAux]; exact he.cochainCupAux_left _ _ _ _)
    (by rw [cochainCup_eq_cochainCupAux]; exact hu.cochainCupAux_right _ _ _ _)
    (sup_le_sup (singularChainsIn_mono (fun y hy => hy.2) _) le_rfl hdc)
    (hdc₂ ▸ Submodule.add_mem_sup (singularChainsIn_mono (fun y hy => hy.2) _ hcU)
      (singularChainsIn_mono (T := B) (fun y hy => ⟨hT₁T hy.1, hy.2⟩) _ hcV))
    (hrel₂.mono hsub)]
  have hsplit : singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u =
      singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u' +
          m • singularCoboundary ℤ (EuclideanSpace ℝ (Fin 4)) ℤ 1 u₀ := by
    rw [hu', map_sub, map_zsmul, sub_add_cancel]
  rw [hsplit, map_add, map_zsmul, linearCombination_add_cochain, linearCombination_smul_cochain,
    linearCombination_cup_coboundaries_eq_zero_right he hχ
      (hdc₂ ▸ Submodule.add_mem_sup (singularChainsIn_mono (fun y hy => hy.2) _ hcU) hcV),
    linearCombination_cup_coneAngleMap_eq_one τ hτ hF he he1 hr₀0 (by linarith)
      (hdc₂ ▸ Submodule.add_mem_sup (singularChainsIn_mono (fun y hy => hy.2) _ hcU)
        (singularChainsIn_mono (fun y hy => (hB₁O hy).2) _ hcV))]
  · rw [zero_add, smul_eq_mul, mul_one]
  · have hp0 : r₀ • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4)) ∈ loopCone (K 0) :=
      ⟨r₀, 0, hr₀0.le, rfl⟩
    have hpn : ‖r₀ • (stereoInv (K 0 0) : EuclideanSpace ℝ (Fin 4))‖ ≤ r := by
      rw [hnorm r₀ 0 hr₀0.le]
      linarith
    exact (hloc _ hp0 hpn).of_homologousRel (hrel₂.mono fun y hy h => hy.2 (by
      rw [mem_singleton_iff] at h
      rw [h]
      exact ⟨hp0, mem_closedBall_zero_iff.2 hpn⟩))

end Knot.GordonLitherland
