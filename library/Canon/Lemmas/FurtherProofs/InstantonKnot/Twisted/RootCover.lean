/-
The covering by square roots of two functions and the flat bundle of their phases.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.Cover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.RootMap

/-!
# The flat bundle of two phases as a quotient of a trivial one

On the covering by the square roots of two functions the flat bundle of their phases is trivial: in
a chart half the phases are the phases of two roots, and the signs by which other roots differ from
these turn the frame of the chart into one that does not depend on the chart.

## Main definitions

* `FurtherProofs.InstantonKnot.TorusMap.rootSign`: the signs.
* `FurtherProofs.InstantonKnot.TorusMap.IsPhase.twistedCover`: the covering.
-/

open scoped Manifold ContDiff Topology Real Quaternion
open Set Filter Function Manifold InstantonWeb GaugeAnalysis.Marking GaugeAnalysis.TwistedTorus
open GaugeAnalysis.ConvexCharts InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame (lifts_mul unit_mul_star)

noncomputable section

namespace FurtherProofs.InstantonKnot.TorusMap

/-- The quaternions of two signs lie over the half turns. -/
theorem liftsRotation_pairTwist {v : Coord 3} {g : Fin 2 → ℤˣ}
    (h : ∀ k : Fin 2, ((g k : ℤ) : ℝ) = parity (v k.castSucc)) :
    LiftsRotation (PropertyP.pairTwist g) (twist v) := by
  have h0 : parity (v 0) = (g 0 : ℤ) := (h 0).symm
  have h1 : parity (v 1) = (g 1 : ℤ) := (h 1).symm
  obtain ⟨hi, hj⟩ : LiftsRotation PropertyP.unitI _ ∧ LiftsRotation PropertyP.unitJ _ :=
    GaugeAnalysis.Excision.TwistedTorus.liftsRotation_units
  have ht (b c : ℤ) (hb : ((g 0 : ℤ) : ℝ) = (-1) ^ b) (hc : ((g 1 : ℤ) : ℝ) = (-1) ^ c) :
      twist v = GaugeAnalysis.Excision.TwistedTorus.turn b c := by
    rw [twist, GaugeAnalysis.Excision.TwistedTorus.turn, diag, signs, h0, h1, hb, hc,
      zpow_add₀ (by norm_num)]
  rcases Int.units_eq_one_or (g 0) with h2 | h2 <;> rcases Int.units_eq_one_or (g 1) with h3 | h3
  · rw [ht 0 0 (by simp [h2]) (by simp [h3]), GaugeAnalysis.Excision.TwistedTorus.turn_zero]
    simpa [PropertyP.pairTwist, h2, h3] using liftsRotation_one
  · rw [ht 0 1 (by simp [h2]) (by simp [h3])]
    simpa [PropertyP.pairTwist, h2, h3] using hj
  · rw [ht 1 0 (by simp [h2]) (by simp [h3])]
    simpa [PropertyP.pairTwist, h2, h3] using hi
  · rw [ht 1 1 (by simp [h2]) (by simp [h3]), show GaugeAnalysis.Excision.TwistedTorus.turn 1 1 =
      GaugeAnalysis.Excision.TwistedTorus.turn 1 0 * GaugeAnalysis.Excision.TwistedTorus.turn 0 1 by
        simp [GaugeAnalysis.Excision.TwistedTorus.turn_mul]]
    simpa [PropertyP.pairTwist, h2, h3] using lifts_mul hi hj

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {Θ : TorusMap A}
  {a : PropertyP.RootData (Fin 2) M} {i j : A.Index} {p : a.Cover}

/-- The exponential of half the phase in a chart. -/
def halfPhase (Θ : TorusMap A) (i : A.Index) (m : M) (k : Fin 2) : ℂ :=
  Circle.exp (π * Θ.toFun i (inv A i m) k.castSucc)

theorem halfPhase_ne_zero (m : M) (k : Fin 2) : Θ.halfPhase i m k ≠ 0 := Circle.coe_ne_zero _

open scoped Classical in
/-- The sign by which a root differs from that of half the phase in a chart. -/
def rootSign (Θ : TorusMap A) (i : A.Index) (p : a.Cover) (k : Fin 2) : ℤˣ :=
  if a.root k p = ‖a.root k p‖ * Θ.halfPhase i (a.proj p) k then 1 else -1

theorem rootSign_eq {k : Fin 2} {ε : ℤˣ}
    (h : a.root k p = (ε : ℤ) * (‖a.root k p‖ * Θ.halfPhase i (a.proj p) k)) :
    Θ.rootSign i p k = ε := by
  have h0 : a.root k p ≠ 0 := PropertyP.RootData.root_ne_zero k p
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact if_pos (by simpa using h)
  · refine if_neg fun h1 => h0 ?_
    rw [← h1] at h
    simp at h
    have h2 : (2 : ℂ) * a.root k p = 0 := by linear_combination h
    simpa using h2

namespace IsPhase

variable (h : Θ.IsPhase a)
include h

theorem root_eq (hp : a.proj p ∈ A.chart i '' A.domain i) (k : Fin 2) : a.root k p =
    (Θ.rootSign i p k : ℤ) * (‖a.root k p‖ * Θ.halfPhase i (a.proj p) k) := by
  have hx := inv_spec hp
  have h1 := h i _ hx.1 k
  rw [hx.2] at h1
  have h2 : a.root k p ^ 2 = (‖a.root k p‖ * Θ.halfPhase i (a.proj p) k) ^ 2 := by
    rw [mul_pow, halfPhase, ← Complex.ofReal_pow, ← norm_pow, PropertyP.RootData.root_sq,
      ← Circle.coe_pow, ← Circle.exp_natCast_mul]
    refine h1.trans (congrArg _ (congrArg _ (congrArg _ ?_)))
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · rw [rootSign_eq (ε := 1) (by simpa using h3)]
    simpa using h3
  · rw [rootSign_eq (ε := -1) (by simpa using h3)]
    simpa using h3

/-- The signs change with the roots. -/
theorem rootSign_smul (hp : a.proj p ∈ A.chart i '' A.domain i) (g : Fin 2 → ℤˣ) :
    Θ.rootSign i (g • p) = g * Θ.rootSign i p := by
  funext k
  refine rootSign_eq ?_
  have h1 : ‖((g k : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (g k) with h1 | h1 <;> simp [h1]
  rw [PropertyP.RootData.root_smul, PropertyP.RootData.proj_smul, norm_mul, h1, one_mul]
  conv_lhs => rw [h.root_eq hp k]
  push_cast [Pi.mul_apply]
  ring

/-- The signs in two charts differ by the parities of the changes of the phases. -/
theorem liftsRotation_rootSign (hi : a.proj p ∈ A.chart i '' A.domain i)
    (hj : a.proj p ∈ A.chart j '' A.domain j) :
    LiftsRotation (PropertyP.pairTwist (Θ.rootSign i p * Θ.rootSign j p))
      (twist (Θ.toFun i (inv A i (a.proj p)) - Θ.toFun j (inv A j (a.proj p)))) := by
  refine liftsRotation_pairTwist fun k => ?_
  have hx := inv_spec hi
  have hy := inv_spec hj
  obtain ⟨m, hm⟩ := Θ.exists_int hy.1 hx.1 (hy.2.trans hx.2.symm) k.castSucc
  rw [hm, parity_intCast]
  have h1 : Θ.halfPhase i (a.proj p) k = (-1) ^ m * Θ.halfPhase j (a.proj p) k := by
    have h2 : Θ.toFun i (inv A i (a.proj p)) k.castSucc =
        m + Θ.toFun j (inv A j (a.proj p)) k.castSucc := by
      rw [← hm]
      simp
    rw [halfPhase, halfPhase, h2, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_pi_mul_I,
      ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 := (h.root_eq hi k).symm.trans (h.root_eq hj k)
  have h3 : Θ.halfPhase j (a.proj p) k ≠ 0 := halfPhase_ne_zero _ _
  have h4 : (‖a.root k p‖ : ℂ) ≠ 0 := by
    simpa using PropertyP.RootData.root_ne_zero k p
  rw [h1] at h2
  have h5 : ((Θ.rootSign i p k : ℤ) : ℂ) * (-1) ^ m = (Θ.rootSign j p k : ℤ) :=
    mul_right_cancel₀ (mul_ne_zero h4 h3) (by linear_combination h2)
  have h6 : ((Θ.rootSign i p k : ℤ) : ℝ) * (-1) ^ m = (Θ.rootSign j p k : ℤ) :=
    Complex.ofReal_injective (by push_cast; exact h5)
  rw [Pi.mul_apply, Units.val_mul, Int.cast_mul, ← h6]
  rcases Int.units_eq_one_or (Θ.rootSign i p k) with h7 | h7 <;> simp [h7]

/-- The signs are locally constant. -/
theorem eventually_rootSign (hA : Convex ℝ (A.domain i))
    (hp : a.proj p ∈ A.chart i '' A.domain i) :
    ∀ᶠ q in 𝓝 p, a.proj q ∈ A.chart i '' A.domain i ∧ Θ.rootSign i q = Θ.rootSign i p := by
  have ho : ∀ᶠ q in 𝓝 p, a.proj q ∈ A.chart i '' A.domain i :=
    PropertyP.RootData.continuous_proj.continuousAt.eventually
      ((A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hp)
  have hc (k : Fin 2) : ContinuousAt (fun q : a.Cover =>
      a.root k q / (‖a.root k q‖ * Θ.halfPhase i (a.proj q) k)) p := by
    have h1 : ContinuousAt (fun q : a.Cover => inv A i (a.proj q)) p :=
      (continuousAt_inv (injOn_chart hA fun x hx => isFree_of_mem_domain hx) hp).comp
        PropertyP.RootData.continuous_proj.continuousAt
    have h2 : ContinuousAt (fun q : a.Cover => Θ.toFun i (inv A i (a.proj q)) k.castSucc) p :=
      (PiLp.continuous_apply 2 _ _).continuousAt.comp
        ((Θ.continuousAt (inv_spec hp).1).comp (f := fun q : a.Cover => inv A i (a.proj q)) h1)
    have h3 := PropertyP.RootData.continuous_root (a := a) k
    refine h3.continuousAt.div ((Complex.continuous_ofReal.comp h3.norm).continuousAt.mul
      (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul h2)).mul continuousAt_const))) ?_
    exact mul_ne_zero (by simpa using PropertyP.RootData.root_ne_zero k p) (Complex.exp_ne_zero _)
  have he {q : a.Cover} (hq : a.proj q ∈ A.chart i '' A.domain i) (k : Fin 2) :
      a.root k q / (‖a.root k q‖ * Θ.halfPhase i (a.proj q) k) = (Θ.rootSign i q k : ℤ) := by
    refine (div_eq_iff (mul_ne_zero ?_ (Complex.exp_ne_zero _))).2 (h.root_eq hq k)
    simpa using PropertyP.RootData.root_ne_zero k q
  filter_upwards [ho, eventually_all.2 fun k =>
    (hc k).eventually_mem (Metric.ball_mem_nhds _ one_pos)] with q hq hb
  refine ⟨hq, funext fun k => ?_⟩
  have h1 := hb k
  rw [he hq, he hp, Metric.mem_ball, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast,
    ← Int.cast_abs] at h1
  exact Units.ext (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h1)))

end IsPhase

/-! ### The covering -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- The identification of a fibre on the covering. -/
def rootFibre (Θ : TorusMap A) (p : a.Cover) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  Official.conjugation
    (PropertyP.pairTwist (Θ.rootSign (Official.baseChart (I := I) g ho hA (a.proj p)) p))
    (PropertyP.norm_pairTwist _)

/-- Conjugations with quaternions which agree up to sign. -/
theorem conj_eq_of_or {q q' v : ℍ[ℝ]} (h : q = q' ∨ q = -q') :
    q * v * star q = q' * v * star q' := by
  rcases h with rfl | rfl <;> simp

/-- The quaternions of signs are real or imaginary. -/
theorem star_pairTwist (s : Fin 2 → ℤˣ) : star (PropertyP.pairTwist s) = PropertyP.pairTwist s ∨
    star (PropertyP.pairTwist s) = -PropertyP.pairTwist s := by
  set q := PropertyP.pairTwist s with hq
  have h1 : star q * q = 1 := (unit_mul_star (PropertyP.norm_pairTwist s)).2
  have h2 := PropertyP.pairTwist_mul s s
  rw [show s * s = 1 from funext fun k => Int.units_mul_self _,
    show PropertyP.pairTwist 1 = 1 by simp [PropertyP.pairTwist], ← hq] at h2
  rcases h2 with h2 | h2
  · exact .inl (by rw [← mul_one (star q), h2, ← mul_assoc, h1, one_mul])
  · exact .inr (by rw [← mul_one (star q), h2, mul_neg, ← mul_assoc, h1, one_mul])

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- The local inverses of the covering are smooth. -/
theorem contMDiffOn_localInverse_symm (p : a.Cover) :
    ContMDiffOn I I ∞ (PropertyP.RootData.localInverse p).symm
      (PropertyP.RootData.localInverse p).target := fun m hm => by
  set j := PropertyP.RootData.localInverse p
  have hl := PropertyP.RootData.isLocalDiffeomorph_proj I ∞ (j.symm m)
  have hs : a.proj (j.symm m) = m := j.right_inv hm
  have h1 := hl.localInverse_contMDiffAt
  rw [hs] at h1
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(j.continuousAt_symm hm).eventually hl.localInverse_eventuallyEq_left,
    j.open_target.mem_nhds hm] with y hy hyt
  have h2 : a.proj (j.symm y) = y := j.right_inv hyt
  exact hy.symm.trans (congrArg hl.localInverse h2)

namespace IsPhase

variable (h : Θ.IsPhase a)
include h

/-- **The fibres in charts.** -/
theorem chartTurn_rootFibre (hp : a.proj p ∈ A.chart i '' A.domain i) (v : ℍ[ℝ]) :
    Official.chartTurn (I := I) g ho hA Θ.bundle i (a.proj p) (Θ.rootFibre g ho hA p v) =
      PropertyP.pairTwist (Θ.rootSign i p) * v * star (PropertyP.pairTwist (Θ.rootSign i p)) := by
  set j := Official.baseChart (I := I) g ho hA (a.proj p) with hj
  have hb := Official.mem_baseChart (I := I) g ho hA (a.proj p)
  have h1 : Official.change (I := I) Θ.bundle hA i j (a.proj p) =
      twist (Θ.toFun i (inv A i (a.proj p)) - Θ.toFun j (inv A j (a.proj p))) := rfl
  have h2 := h.liftsRotation_rootSign hp hb
  have h3 := PropertyP.pairTwist_mul (Θ.rootSign i p * Θ.rootSign j p) (Θ.rootSign j p)
  have h4 : Θ.rootSign i p * Θ.rootSign j p * Θ.rootSign j p = Θ.rootSign i p := by
    rw [mul_assoc, show Θ.rootSign j p * Θ.rootSign j p = 1 from funext fun k =>
      Int.units_mul_self _, mul_one]
  rw [h4] at h3
  rw [conj_eq_of_or h3, Official.chartTurn, ← hj, h1,
    Official.quaternionTurn_of_lifts (isRotation_twist _) h2]
  show _ * (_ * v * star _) * star _ = _
  rw [star_mul]
  simp only [mul_assoc]
  rfl

variable {e : Fin n → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  (hR : ∀ x, ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i, e i x =
    ∑ l, R i l • (Official.frameCover (I := I) g ho hA).toMetricFrame.frame l x)

/-- Near a point the fibres are those of a gauge up to a fixed conjugation. -/
theorem eventually_turn_rootFibre {k : (Official.frameCover (I := I) g ho hA).Index}
    (hp : a.proj p ∈ A.chart k.1 '' A.domain k.1) : ∀ᶠ q in 𝓝 p, ∀ v,
      (Official.quaternionBundle g ho hA Θ.isConnection_zero).turn k (a.proj q)
        (Θ.rootFibre g ho hA q v) = Official.conjugation (PropertyP.pairTwist (Θ.rootSign k.1 p))
          (PropertyP.norm_pairTwist _) v := by
  filter_upwards [h.eventually_rootSign (hA k.1) hp] with q hq v
  refine (Official.turn_eq_chartTurn g ho hA Θ.isConnection_zero hq.1 _).trans ?_
  rw [h.chartTurn_rootFibre g ho hA hq.1, hq.2]
  rfl

theorem isBundleMap (p : a.Cover) :
    (QuaternionBundle.trivial (MetricFrame.ofFrame (a.isLocalFrameOn_liftFrame he))).IsBundleMap
      (Official.quaternionBundle g ho hA Θ.isConnection_zero) (PropertyP.RootData.localInverse p)
        (Θ.rootFibre g ho hA) (fun q => (hR (a.proj q)).choose) 0 where
  contMDiffOn := (PropertyP.RootData.contMDiff_proj (n := ∞)).contMDiffOn
  contMDiffOn_symm := contMDiffOn_localInverse_symm p
  mfderiv_frame i _ := (PropertyP.RootData.mfderiv_proj_liftFrame i _).trans
    ((hR _).choose_spec.2 i)
  map_mul q u v := by
    set s := PropertyP.pairTwist (Θ.rootSign (Official.baseChart (I := I) g ho hA (a.proj q)) q)
    show s * (u * v) * star s = s * u * star s * (s * v * star s)
    simp only [mul_assoc]
    rw [← mul_assoc (star s) s, (unit_mul_star (PropertyP.norm_pairTwist _)).2, one_mul]
  isCovered k _ q _ hk _ := by
    refine (contMDiffAt_const (c := ((Official.conjugation (PropertyP.pairTwist
      (Θ.rootSign k.1 q)) (PropertyP.norm_pairTwist _)).toContinuousLinearEquiv :
        ℍ[ℝ] →L[ℝ] ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_turn_rootFibre g ho hA hk] with y hy
    exact ContinuousLinearMap.ext fun v => hy v
  re_eq_zero _ _ := rfl
  deriv_comp {q φ} i hq hφ := by
    let F := Official.quaternionBundle (I := I) g ho hA Θ.isConnection_zero
    let T := (Official.frameCover (I := I) g ho hA).toMetricFrame
    let k : T.Index := T.index (a.proj q)
    have hk : a.proj q ∈ T.source k := T.mem_source_index _
    let s := Official.conjugation (PropertyP.pairTwist (Θ.rootSign k.1 q))
      (PropertyP.norm_pairTwist _)
    have h1 : ∀ᶠ y in 𝓝 q, ∀ v, F.turn k (a.proj y) (Θ.rootFibre g ho hA y v) = s v :=
      h.eventually_turn_rootFibre g ho hA hk
    have h2 {y : a.Cover} (hy : ∀ v, F.turn k (a.proj y) (Θ.rootFibre g ho hA y v) = s v)
        (w : ℍ[ℝ]) : (Θ.rootFibre g ho hA y).symm w = s.symm (F.turn k (a.proj y) w) :=
      s.injective (by rw [← hy, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply])
    have h3 (l : Fin n) : F.turn k (a.proj q) (F.deriv l φ (a.proj q)) =
        frameDeriv T.frame l (F.read k φ) (a.proj q) := by
      have h3 : F.form k l (a.proj q) = 0 := by
        show Official.imAction (Official.formValue (0 : FrameOneForm A) k.1 (a.proj q) _) = 0
        rw [Official.formValue_apply]
        simp
      exact (MetricBundle.turn_deriv hk hφ l).trans (by rw [h3, LinearMap.zero_apply, add_zero])
    have h4 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k φ) (a.proj q) :=
      (MetricBundle.isDiffAt_iff hk).1 hφ
    have h5 : MDifferentiableAt I I a.proj q :=
      (PropertyP.RootData.contMDiff_proj (n := ∞) q).mdifferentiableAt (by simp)
    have h6 : frameDeriv (a.liftFrame e) i (fun y => F.read k φ (a.proj y)) q =
        ∑ l, (hR (a.proj q)).choose i l • frameDeriv T.frame l (F.read k φ) (a.proj q) := by
      refine (mfderiv_comp_apply q h4 h5 _).trans ?_
      rw [PropertyP.RootData.mfderiv_proj_liftFrame, (hR (a.proj q)).choose_spec.2 i, map_sum]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    refine (MetricBundle.deriv_trivial i _ q).trans ?_
    have h7 : (fun y => (Θ.rootFibre g ho hA y).symm (φ (a.proj y))) =ᶠ[𝓝 q]
        fun y => (s.symm.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.read k φ (a.proj y)) :=
      h1.mono fun y hy => h2 hy _
    have h8 := frameDeriv_clm_apply (a.liftFrame e) i
      (s.symm.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (h4.comp q h5)
    refine (congrArg (fun L : TangentSpace I q →L[ℝ] ℍ[ℝ] => L (a.liftFrame e i q))
      h7.mfderiv_eq).trans (h8.trans ?_)
    refine (congrArg s.symm h6).trans ?_
    have h9 : (Θ.rootFibre g ho hA q).symm
        (∑ l, (hR (a.proj q)).choose i l • F.deriv l φ (a.proj q)) = s.symm
          (∑ l, (hR (a.proj q)).choose i l • frameDeriv T.frame l (F.read k φ) (a.proj q)) := by
      rw [h2 h1.self_of_nhds, map_sum]
      simp only [map_smul, h3]
    have h10 (w : ℍ[ℝ]) : ⁅(0 : ℍ[ℝ]), w⁆ = 0 := by rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]
    exact h9.symm.trans ((sub_zero _).symm.trans (congrArg _ (h10 _).symm))

/-- **The flat bundle as a quotient** of the trivial bundle over the covering. -/
def twistedCover : TwistedCover (Official.quaternionBundle g ho hA Θ.isConnection_zero)
    (a.isLocalFrameOn_liftFrame he) PropertyP.pairTwist where
  toFun := a.proj
  fibre := Θ.rootFibre g ho hA
  turn p := (hR (a.proj p)).choose
  isTwist := a.isTwist e
  surjective m := ⟨⟨(m, fun k => a.toFun k m ^ (2⁻¹ : ℂ)), fun k => Complex.cpow_ofNat_inv_pow _ _⟩,
    rfl⟩
  eq_iff _ _ := PropertyP.RootData.proj_eq_iff
  turn_mem p := (hR (a.proj p)).choose_spec.1
  exists_isBundleMap p := ⟨PropertyP.RootData.localInverse p, fun k => by
    show 0 < (a.root k p / a.root k p).re
    rw [div_self (PropertyP.RootData.root_ne_zero k p)]
    exact one_pos, rfl, h.isBundleMap g ho hA he hR p⟩
  symm_smul s p v := by
    set i := Official.baseChart (I := I) g ho hA (a.proj p)
    have h1 := PropertyP.pairTwist_mul (Θ.rootSign i p) s
    rw [mul_comm, ← h.rootSign_smul (Official.mem_baseChart g ho hA (a.proj p))] at h1
    have h2 : (PropertyP.pairTwist s)⁻¹ = star (PropertyP.pairTwist s) :=
      inv_eq_of_mul_eq_one_right (unit_mul_star (PropertyP.norm_pairTwist s)).1
    rw [h2, ← conj_eq_of_or (star_pairTwist s), star_star]
    set q := PropertyP.pairTwist (Θ.rootSign i (s • p))
    set q' := PropertyP.pairTwist (Θ.rootSign i p)
    show star q * v * q = star _ * (star q' * v * q') * _
    have h3 : star q = star (q' * PropertyP.pairTwist s) ∨
        star q = -star (q' * PropertyP.pairTwist s) :=
      h1.imp (congrArg star) fun h => (congrArg star h).trans (star_neg _)
    have h4 := conj_eq_of_or (v := v) h3
    rw [star_star, star_star, star_mul] at h4
    rw [h4]
    simp only [mul_assoc]

end IsPhase

end FurtherProofs.InstantonKnot.TorusMap
