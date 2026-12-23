/-
Cylinder functions detect obstructions in a collar of an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.DenseTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Independent
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Meetings
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Obstructions
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndLines
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Instantons
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.SimpleTimes

/-!
# Detection in a collar

A path of connections runs against the gradient of the Chern-Simons function with two perturbations,
whose weights depend on the time.  The secondary one acts in a collar, the other one only later.  A
solution of the adjoint of the linearised equation which no cylinder function sees in the collar is
zero, if the gradients of the two perturbations and of the Chern-Simons function are related on no
interval at the beginning of the collar, and if the derivative of the curvature in the direction of
the secondary gradient does not vanish where the path leaves a flat connection.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsHiddenInCollar`: solutions which no cylinder function
  sees.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHiddenInCollar.eq_zero`: they are zero.
* `FurtherProofs.Orbifold.SliceTerm.AreDense.detectsInCollar`: dense sequences of slice terms
  detect the obstructions.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {P Q : SliceTerm F} {φ b : ℝ → ℝ} {ε α β γ δ t : ℝ}
  {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (e A₀ P Q φ b ε α β δ a w) in
/-- **Obstructions which no cylinder function sees** in a collar. -/
structure QuaternionBundle.IsHiddenInCollar : Prop
    extends F.IsCollarObstruction P Q φ b ε α β δ a w where
  integral_eq_zero (D : CylinderData U) : ∫ t, deriv (fun s : ℝ =>
    D.eval e (A₀ + onPart U (a t) + s • onPart U (b (ε * t) • w t))) 0 = 0

/-- The gradient with two perturbations. -/
private theorem gradient_eq (x y : ℝ) (A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (x • P + y • Q).gradient A = F.starCurvature A + (x • P.toFun A + y • Q.toFun A) := rfl

namespace QuaternionBundle.IsHiddenInCollar

variable (h : F.IsHiddenInCollar e A₀ P Q φ b ε α β δ a w) (hb : IsCollarWeight φ b α β γ δ)
  (hε : ε * ε = 1)
include h

/-- The form with its weight. -/
private theorem isConnectionPath_smul (hb : IsCollarWeight φ b α β γ δ) :
    F.IsConnectionPath fun t => b (ε * t) • w t :=
  ⟨h.isConnectionPath_form.isSmooth.smul ((hb.contDiff.comp
    (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst), fun t x i => by
      simp [h.isConnectionPath_form.re_eq_zero t x i]⟩

include hb

/-- The velocity at the beginning of the collar. -/
private theorem velocity_eq_neg (ht : ε * t ∈ Ico α β) :
    pathVelocity a t = -(F.starCurvature (a t) + b (ε * t) • Q.toFun (a t)) := funext fun x => by
  rw [h.velocity_eq t x ⟨ht.1, ht.2.le.trans hb.le⟩, hb.early_eq_zero _ ht.2, gradient_eq,
    zero_smul, zero_add]
  rfl

/-- The path moves at many times. -/
private theorem frequently_velocity_ne_zero (ht : ε * t ∈ Ioo α β)
    (h2 : ∃ᶠ s in 𝓝 t, Q.toFun (a s) ∉ Submodule.span ℝ {P.toFun (a s), F.starCurvature (a s)}) :
    ∃ᶠ s in 𝓝 t, pathVelocity a s ≠ 0 := by
  have hA : ∀ᶠ s in 𝓝 t, ε * s ∈ Ioo α β :=
    (continuous_const.mul continuous_id).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
  refine (h2.and_eventually hA).mono fun s ⟨h3, hs⟩ h4 => h3 ?_
  rw [h.velocity_eq_neg hb (Ioo_subset_Ico_self hs), neg_eq_zero] at h4
  refine Submodule.mem_span_pair.2 ⟨0, -(b (ε * s))⁻¹, ?_⟩
  rw [zero_smul, zero_add, eq_neg_of_add_eq_zero_left h4, neg_smul_neg, smul_smul,
    inv_mul_cancel₀ (hb.pos hs).ne', one_smul]

include hε

/-- The forms with their weight are hidden. -/
private theorem isHidden : F.IsHidden e A₀ (fun _ : Unit => a) (fun _ t => b (ε * t) • w t)
    (fun _ => {t | ε * t ∈ Icc α δ}) (fun _ => a (ε * α)) {a (ε * α)} where
  isConnectionPath _ := h.isConnectionPath
  isConnectionPath_form _ := h.isConnectionPath_smul hb
  isClosed _ := isClosed_Icc.preimage (continuous_const.mul continuous_id)
  eq_zero _ t ht := by rw [hb.eq_zero _ fun h => ht (Ioo_subset_Icc_self h), zero_smul]
  mem _ := rfl
  exists_norm_sub_le _ η _ := by
    refine ⟨|α| + |δ| + 1, fun t ht h1 => absurd h1 (not_le.2 ?_)⟩
    have h2 : |ε| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, hε, one_pow]
    rw [← one_mul |t|, ← h2, ← abs_mul]
    have h3 := abs_le_max_abs_abs ht.1 ht.2
    have h4 := max_le_add_of_nonneg (abs_nonneg α) (abs_nonneg δ)
    linarith
  finite := finite_singleton _
  isConnection := by
    rintro _ rfl
    exact h.isConnectionPath.isConnection _
  sum_integral_eq_zero D _ := by simpa using h.integral_eq_zero D

/-- **The factor is zero** if it is constant at the beginning of the collar. -/
private theorem eq_zero_of_smul_eq {c : ℝ}
    (hc : ∀ t, ε * t ∈ Ico α β → b (ε * t) • w t = c • pathVelocity a t)
    (h3 : F.starCurvature (a (ε * α)) = 0 → ∃ x i,
      F.covExtDeriv (a (ε * α)) (Q.toFun (a (ε * α))) (i + 1) (i + 2) x ≠ 0) : c = 0 := by
  by_contra hc0
  have ha := h.isConnectionPath
  have hw := h.isConnectionPath_form
  have hεt (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  have hα : ε * (ε * α) ∈ Ico α β := by rw [hεt]; exact ⟨le_rfl, hb.lt⟩
  have hb0 : b α = 0 := hb.eq_zero α fun h => h.1.false
  -- the derivatives of paths of sections
  have hd {u : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : F.IsConnectionPath u) {t : ℝ}
      {v : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t) :
      (hu.isSmooth.cylinder_deriv_zero.path t : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) = v :=
    funext fun x => (MetricBundle.hasDerivAt_cylinder (hu.isSmooth.isDiffAt (t, x))).unique (hv x)
  have hd' {u : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : F.IsConnectionPath u) (t : ℝ) :
      HasDerivAt (fun s => hu.isSmooth.path (ε * s))
        (ε • hu.isSmooth.cylinder_deriv_zero.path (ε * t)) t := by
    simpa [Function.comp_def] using
      (hu.isSmooth.hasDerivAt_path (ε * t)).scomp t ((hasDerivAt_id t).const_mul ε)
  have hG := (0 : SliceTerm F).isConnectionPath_gradient ha
  have hQ := Q.isConnectionPath ha
  have hD := Q.isConnectionPath_deriv ha hw
  -- the derivative of the curvature in the direction of the form
  let K : ℝ → SmoothSection F.forms := fun u =>
    hw.isSmooth.cylinder_deriv_zero.path (ε * u) - b u • hD.isSmooth.path (ε * u)
  have hK {u : ℝ} (hu : u ∈ Ico α β) : (K u : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) = fun x =>
      WithLp.toLp 2 fun i => F.covExtDeriv (a (ε * u)) (w (ε * u)) (i + 1) (i + 2) x := by
    rw [← hεt u] at hu
    have h4 := hd hw fun x => h.hasDerivAt (ε * u) x hu
    rw [hεt] at h4
    simp only [K, SmoothSection.coe_sub, h4]
    funext x
    refine PiLp.ext fun i => ?_
    exact add_sub_cancel_right _ _
  have hv {u : ℝ} (hu : u ∈ Ico α β) :
      b u • w (ε * u) = c • pathVelocity a (ε * u) := by
    simpa only [hεt] using hc (ε * u) (by rwa [hεt])
  have hv0 : pathVelocity a (ε * α) = 0 := by
    have h4 := hv ⟨le_rfl, hb.lt⟩
    rw [hb0, zero_smul] at h4
    exact (smul_eq_zero.1 h4.symm).resolve_left hc0
  have hQ0 : hQ.isSmooth.cylinder_deriv_zero.path (ε * α) = 0 := by
    refine DFunLike.coe_injective ((hd hQ fun x => Q.hasDerivAt (ε * α) x ha).trans ?_)
    have h4 := Q.deriv_smul 0 (ha.isConnection (ε * α)) (ha.isConnection (ε * α))
    rw [zero_smul, zero_smul] at h4
    exact (congrArg (Q.deriv (a (ε * α))) hv0).trans h4
  have hbw (u : ℝ) (hu : u ∈ Ico α β) (x : X) (i : Fin 3) :
      c • F.covExtDeriv (a (ε * u)) (pathVelocity a (ε * u)) (i + 1) (i + 2) x =
        b u • F.covExtDeriv (a (ε * u)) (w (ε * u)) (i + 1) (i + 2) x := by
    rw [← QuaternionBundle.covExtDeriv_smul ((ha.velocity.isConnection _).1.isDiffAt x),
      ← QuaternionBundle.covExtDeriv_smul ((hw.isConnection _).1.isDiffAt x), hv hu]
  have hKc : ContinuousAt (fun u => ε • K u) α :=
    (((hw.isSmooth.cylinder_deriv_zero.contDiff_path.continuous.comp
      (continuous_const.mul continuous_id)).sub (hb.contDiff.continuous.smul
        (hD.isSmooth.contDiff_path.continuous.comp
          (continuous_const.mul continuous_id)))).const_smul ε).continuousAt
  have hG' (u : ℝ) : (hG.isSmooth.path (ε * u) : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) =
      F.starCurvature (a (ε * u)) := funext fun x => add_zero (F.starCurvature (a (ε * u)) x)
  have hg (u : ℝ) (hu : u ∈ Ico α β) : -(c • hG.isSmooth.path (ε * u)) =
      b u • (hw.isSmooth.path (ε * u) + c • hQ.isSmooth.path (ε * u)) := by
    refine DFunLike.coe_injective ?_
    have h4 := hv hu
    rw [h.velocity_eq_neg hb (by rwa [hεt]), hεt] at h4
    calc _ = -(c • F.starCurvature (a (ε * u))) := congrArg (-(c • ·)) (hG' u)
      _ = b u • (w (ε * u) + c • Q.toFun (a (ε * u))) := by
        rw [smul_add, h4]
        module
      _ = _ := rfl
  have hg' (u : ℝ) (hu : u ∈ Ico α β) :
      HasDerivAt (fun u => -(c • hG.isSmooth.path (ε * u))) (-(b u • ε • K u)) u := by
    refine ((hd' hG u).const_smul c).neg.congr_deriv (congrArg (-·) ?_)
    rw [smul_comm c, smul_comm (b u)]
    refine congrArg (ε • ·) (DFunLike.coe_injective ?_)
    rw [SmoothSection.coe_smul, SmoothSection.coe_smul, hK hu,
      hd hG fun x => (0 : SliceTerm F).hasDerivAt_gradient ha (ε * u) x]
    funext x
    refine PiLp.ext fun i => ?_
    exact (congrArg (c • ·) (add_zero _)).trans (hbw u hu x i)
  obtain ⟨h4, h5⟩ := eq_zero_of_hasDerivAt_smul hb.lt hb0 (fun t ht => hb.pos ht)
    (((hd' hw α).add ((hd' hQ α).const_smul c)).congr_deriv (by simp [K, hQ0, hb0])) hKc hg hg'
  -- so the path leaves a flat connection in a direction which is excluded
  have hI : α ∈ Ico α β := ⟨le_rfl, hb.lt⟩
  have h6 : F.starCurvature (a (ε * α)) = 0 := by
    have h6 := hg α hI
    rw [hb0, zero_smul, neg_eq_zero] at h6
    rw [← hG', (smul_eq_zero.1 h6).resolve_left hc0]
    rfl
  obtain ⟨x, i, h7⟩ := h3 h6
  have h8 : w (ε * α) = -c • Q.toFun (a (ε * α)) := by
    rw [neg_smul]
    exact congrArg DFunLike.coe (eq_neg_of_add_eq_zero_left h4)
  have h9 : F.covExtDeriv (a (ε * α)) (w (ε * α)) (i + 1) (i + 2) x = 0 := by
    have h9 : K α = 0 := by rw [← one_smul ℝ (K α), ← hε, mul_smul, h5, smul_zero]
    have h10 := congrFun (hK hI) x
    rw [h9] at h10
    exact (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h10).symm
  rw [h8, QuaternionBundle.covExtDeriv_smul ((hQ.isConnection _).1.isDiffAt x)] at h9
  exact h7 ((smul_eq_zero.1 h9).resolve_left (neg_ne_zero.2 hc0))

variable [T2Space X] [ConnectedSpace X] (hU : F.IsPart e A₀)
  (hg : F.IsGeneralInCollar P Q ε α β a)
include hU hg

/-- **Simple times are dense** at the beginning of the collar. -/
private theorem frequently_simple (ht : ε * t ∈ Ioo α β) : ∃ᶠ s in 𝓝 t,
    ∀ r, ε * r ∈ Icc α δ → r ≠ s → ¬F.IsGaugeEquivalent (a s) (a r) := by
  have ha := h.isConnectionPath
  by_contra h3
  rw [not_frequently] at h3
  push Not at h3
  have hA : ∀ᶠ s in 𝓝 t, ε * s ∈ Ioo α β :=
    (continuous_const.mul continuous_id).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
  obtain ⟨W, hW, hWo, htW⟩ := eventually_nhds_iff.1 (h3.and hA)
  -- an open set of times at which the gradients have no relation
  have hP := (P.isConnectionPath ha).isSmooth
  have hQ := (Q.isConnectionPath ha).isSmooth
  have hG := ((0 : SliceTerm F).isConnectionPath_gradient ha).isSmooth
  have hG' (t : ℝ) : (hG.path t : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) = F.starCurvature (a t) :=
    funext fun x => add_zero (F.starCurvature (a t) x)
  have h4 (t : ℝ) (ht : t ∈ W) : ∃ᶠ s in 𝓝 t, hG.path s ∉ Submodule.span ℝ {hP.path s} :=
    (hg.frequently_starCurvature t (hW t ht).2).mono fun s hs h4 => hs (by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h4
      exact Submodule.mem_span_singleton.2 ⟨c, by rw [← hG' s, ← hc]; rfl⟩)
  have h5 (t : ℝ) (ht : t ∈ W) :
      ∃ᶠ s in 𝓝 t, hQ.path s ∉ Submodule.span ℝ {hP.path s, hG.path s} :=
    (hg.frequently_toFun t (hW t ht).2).mono fun s hs h4 => hs (by
      obtain ⟨c, d, hc⟩ := Submodule.mem_span_pair.1 h4
      exact Submodule.mem_span_pair.2 ⟨c, d, by
        rw [← hG' s]
        exact congrArg DFunLike.coe hc⟩)
  obtain ⟨V, hVW, hV, hne, hV'⟩ := exists_isOpen_forall_eq_zero hP.contDiff_path.continuous
    hG.contDiff_path.continuous hQ.contDiff_path.continuous hWo ⟨t, htW⟩ h4 h5
  replace hV' (s : ℝ) (hs : s ∈ V) (p q r : ℝ)
      (h4 : p • P.toFun (a s) + q • F.starCurvature (a s) + r • Q.toFun (a s) = 0) :
      p • P.toFun (a s) = 0 ∧ q = 0 ∧ r = 0 := by
    obtain ⟨h5, h6⟩ := hV' s hs p q r (DFunLike.coe_injective ((congrArg
      (fun g => p • P.toFun (a s) + q • g + r • Q.toFun (a s)) (hG' s)).trans h4))
    exact ⟨congrArg DFunLike.coe h5, h6⟩
  -- the times which come again with another direction or in the opposite order
  have hZ := hU.countable_reversed (s := {t | ε * t ∈ Icc α δ})
    (R := fun t => φ (ε * t) • P + b (ε * t) • Q)
    (Z := {p | ε * p.1 ∈ Ioo α β ∧ ε * p.2 ∈ Icc γ δ ∧ b (ε * p.1) = b (ε * p.2)}) ha
    (fun t ht x => h.velocity_eq t x ht) h.eq_zero_of_covForm
    fun p hp q hq => hb.mul_nonpos hε hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2
  have hC := hU.countable_independent (s := {t | ε * t ∈ Icc α δ})
    (R := fun t => φ (ε * t) • P + b (ε * t) • Q) ha (fun t ht x => h.velocity_eq t x ht)
    h.eq_zero_of_covForm
  obtain ⟨s, hs, hs'⟩ := (((hC.union hZ).image Prod.fst).dense_compl ℝ).inter_open_nonempty V hV hne
  obtain ⟨⟨r, hr, hrs, heq⟩, hsA⟩ := hW s (hVW hs)
  have hsI : ε * s ∈ Icc α δ := ⟨hsA.1.le, hsA.2.le.trans hb.le⟩
  have hφs := hb.early_eq_zero _ hsA.2
  by_cases h4 : LinearIndependent ℝ ![(φ (ε * s) • P + b (ε * s) • Q).gradient (a s),
      (φ (ε * r) • P + b (ε * r) • Q).gradient (a s)]
  · exact hs' ⟨(s, r), .inl ⟨hsI, hr, h4, heq⟩, rfl⟩
  rw [LinearIndependent.pair_iff] at h4
  push Not at h4
  obtain ⟨c, d, h4, h5⟩ := h4
  rw [gradient_eq, gradient_eq, hφs, zero_smul, zero_add] at h4
  obtain ⟨h6, h7, h8⟩ := hV' s hs (d * φ (ε * r)) (c + d) (c * b (ε * s) + d * b (ε * r)) (by
    rw [← h4]
    module)
  have hd : d ≠ 0 := fun hd => h5 (by linarith) hd
  have h9 : b (ε * r) = b (ε * s) := mul_left_cancel₀ hd (by
    linear_combination h8 - b (ε * s) * h7)
  rw [mul_smul] at h6
  replace h6 := (smul_eq_zero.1 h6).resolve_left hd
  rcases hb.eq_or_mem hsA h9 with h10 | h10
  · exact hrs (by linear_combination ε * h10 - (r - s) * hε)
  · refine hs' ⟨(s, r), .inr ⟨⟨hsA, h10, h9.symm⟩, hsI, hr, fun h11 => ?_, ?_, heq⟩, rfl⟩
    · rw [gradient_eq, hφs, zero_smul, zero_add] at h11
      exact one_ne_zero (hV' s hs 0 1 (b (ε * s)) (by rw [← h11]; module)).2.1
    · rw [gradient_eq, gradient_eq, hφs, zero_smul, h6, h9]

/-- **Hidden forms are a constant multiple of the velocity** while the path moves. -/
private theorem exists_smul_eq {J : Set ℝ} (hJ : IsOpen J) (hJ' : IsPreconnected J)
    (hJA : ∀ t ∈ J, ε * t ∈ Ioo α β) (hv : ∀ t ∈ J, pathVelocity a t ≠ 0) :
    ∃ c : ℝ, ∀ t ∈ J, b (ε * t) • w t = c • pathVelocity a t := by
  have ha := h.isConnectionPath
  have hbw := h.isConnectionPath_smul hb
  have hJI : J ⊆ {t | ε * t ∈ Icc α δ} := fun t ht =>
    ⟨(hJA t ht).1.le, (hJA t ht).2.le.trans hb.le⟩
  have hA {t : ℝ} (ht : t ∈ J) : {t | ε * t ∈ Icc α δ} ∈ 𝓝 t :=
    mem_of_superset (hJ.mem_nhds ht) hJI
  have hp {t : ℝ} (ht : ε * t ∈ Ioo α β)
      (h3 : ∀ r, ε * r ∈ Icc α δ → r ≠ t → ¬F.IsGaugeEquivalent (a t) (a r)) :
      ¬F.IsGaugeEquivalent (a t) (a (ε * α)) := by
    have h4 : ε * (ε * α) = α := by rw [← mul_assoc, hε, one_mul]
    refine h3 _ (by rw [h4]; exact ⟨le_rfl, hb.lt.le.trans hb.le⟩) ?_
    rintro rfl
    exact (h4 ▸ ht.1).false
  refine (exists_forall_eq_smul ha.velocity.isSmooth.contDiff_path hbw.isSmooth.contDiff_path hJ hJ'
    (fun t ht h3 => hv t ht (funext (DFunLike.congr_fun h3)))
    (fun t ht => h.frequently_simple hb hε hU hg (hJA t ht)) (fun t ht h3 => ?_)
    fun t ht h3 q hq h4 => ?_).imp fun c hc t ht => funext (DFunLike.congr_fun (hc t ht))
  · have h4 : pathVelocity a t = (-1 : ℝ) • (φ (ε * t) • P + b (ε * t) • Q).gradient (a t) :=
      funext fun x => by
        rw [h.velocity_eq t x (hJI ht), Pi.smul_apply, neg_one_smul]
    obtain ⟨c, hc⟩ := hU.exists_eq_smul_velocity (k₀ := ()) (h.isHidden hb hε)
      (by rintro _ rfl; exact hp (hJA t ht) h3) (fun _ => hp (hJA t ht) h3)
      (h.eq_zero_of_covForm t (hJI ht))
      (fun _ r hr hne => h3 r hr (hne rfl)) (hA ht) (hv t ht) (funext fun x => by
        rw [h4]
        refine (QuaternionBundle.covDivergence_smul (A := a t) (((φ (ε * t) • P +
          b (ε * t) • Q).isConnection_gradient (ha.isConnection t)).1.isDiffAt x) (-1)).trans ?_
        exact (congrArg (-1 • ·) ((φ (ε * t) • P + b (ε * t) • Q).divergence_gradient
          (ha.isConnection t) x)).trans (smul_zero _)) (funext fun x => by
        refine (QuaternionBundle.covDivergence_smul (A := a t)
          ((h.isConnectionPath_form.isConnection t).1.isDiffAt x) (b (ε * t))).trans ?_
        rw [h.covDivergence_eq_zero t (hJA t ht), Pi.zero_apply, smul_zero])
    exact ⟨c, DFunLike.ext _ _ fun x => congrFun hc x⟩
  · exact hU.deriv_eq_zero_of_eq_smul_velocity (k₀ := ()) (h.isHidden hb hε)
      (by rintro _ rfl; exact hp (hJA t ht) h3) (fun _ => hp (hJA t ht) h3)
      (h.eq_zero_of_covForm t (hJI ht))
      (fun _ r hr hne => h3 r hr (hne rfl)) (hA ht) hq (h4.mono fun s hs =>
        funext (DFunLike.congr_fun hs))

/-- **Cylinder functions detect obstructions in a collar.** -/
theorem eq_zero (ht : ε * t ∈ Ico α β) : w t = 0 := by
  have ha := h.isConnectionPath
  have hbw := h.isConnectionPath_smul hb
  have hv := ha.velocity.isSmooth.contDiff_path.continuous
  set A := LinearMap.mulLeft ℝ ε ⁻¹' Ioo α β
  have hA : IsOpen A := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  have hA' : IsPreconnected A := ((convex_Ioo α β).linear_preimage _).isPreconnected
  have hεt (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  -- hidden forms which vanish at one time vanish
  have h0 {s : ℝ} (hs : ε * s ∈ Ico α β) (h4 : w s = 0) : w t = 0 := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
      hb.contDiff.continuous.continuousOn
    exact SliceTerm.eqOn_zero_of_adjoint (s := LinearMap.mulLeft ℝ ε ⁻¹' Ico α β)
      ((convex_Ico α β).linear_preimage _).ordConnected ha h.isConnectionPath_form
        (fun t ht => hK (ε * t) (Ico_subset_Icc_self ht)) (fun t ht x => h.hasDerivAt t x ht) hs h4
          t ht
  -- a maximal interval on which the path moves
  set V := A ∩ {t | ha.velocity.isSmooth.path t ≠ 0}
  have hV : IsOpen V := hA.inter (isOpen_ne_fun hv continuous_const)
  have hV0 {t : ℝ} : ha.velocity.isSmooth.path t = 0 ↔ pathVelocity a t = 0 :=
    ⟨fun h => funext (DFunLike.congr_fun h), fun h => DFunLike.ext _ _ (congrFun h)⟩
  obtain ⟨m, hm⟩ := exists_between hb.lt
  replace hm : ε * (ε * m) ∈ Ioo α β := by rwa [hεt]
  obtain ⟨t₁, h4, ht₁⟩ := ((h.frequently_velocity_ne_zero hb hm
    (hg.frequently_toFun _ hm)).and_eventually (hA.mem_nhds hm)).exists
  replace h4 : t₁ ∈ V := ⟨ht₁, hV0.not.2 h4⟩
  set J := connectedComponentIn V t₁
  have hJV : J ⊆ V := connectedComponentIn_subset V t₁
  obtain ⟨c, hc⟩ := h.exists_smul_eq hb hε hU hg hV.connectedComponentIn
    isPreconnected_connectedComponentIn (fun t ht => (hJV ht).1) fun t ht => hV0.not.1 (hJV ht).2
  replace hc (t : ℝ) (ht : t ∈ closure J) : b (ε * t) • w t = c • pathVelocity a t :=
    funext (DFunLike.congr_fun (closure_minimal
      (t := {t | hbw.isSmooth.path t = c • ha.velocity.isSmooth.path t})
        (fun t ht => DFunLike.ext _ _ (congrFun (hc t ht)))
          (isClosed_eq hbw.isSmooth.contDiff_path.continuous (hv.const_smul c)) ht))
  by_cases h5 : ∃ s ∈ closure J ∩ A, pathVelocity a s = 0
  · obtain ⟨s, ⟨hs, hsA⟩, h5⟩ := h5
    have h6 := hc s hs
    rw [h5, smul_zero] at h6
    exact h0 (Ioo_subset_Ico_self hsA) ((smul_eq_zero.1 h6).resolve_left (hb.pos hsA).ne')
  push Not at h5
  have hAJ : A ⊆ J := hA'.subset_of_closure_inter_subset hV.connectedComponentIn
    ⟨t₁, ht₁, mem_connectedComponentIn h4⟩ fun s hs => by
      have h6 : IsPreconnected (insert s J) := isPreconnected_connectedComponentIn.subset_closure
        (subset_insert s J) (insert_subset hs.1 subset_closure)
      have h7 : insert s J ⊆ V := insert_subset ⟨hs.2, hV0.not.2 (h5 s hs)⟩ hJV
      exact h6.subset_connectedComponentIn (mem_insert_of_mem s (mem_connectedComponentIn h4)) h7
        (mem_insert s J)
  have h6 (t : ℝ) (ht : ε * t ∈ Ico α β) : b (ε * t) • w t = c • pathVelocity a t := by
    have h6 := map_mem_closure (continuous_const_mul ε) (s := Ioo α β) (t := A) (x := ε * t) (by
      rw [closure_Ioo hb.lt.ne]
      exact Ico_subset_Icc_self ht) fun v hv => by
        rwa [mem_preimage, LinearMap.mulLeft_apply, hεt]
    exact hc t (closure_mono hAJ (by rwa [hεt] at h6))
  have h7 := h6 t₁ (Ioo_subset_Ico_self ht₁)
  rw [h.eq_zero_of_smul_eq hb hε h6 hg.exists_covExtDeriv_ne_zero, zero_smul] at h7
  exact h0 (Ioo_subset_Ico_self ht₁) ((smul_eq_zero.1 h7).resolve_left (hb.pos ht₁).ne')

end QuaternionBundle.IsHiddenInCollar

/-- **Dense sequences of slice terms detect** the obstructions in a collar. -/
theorem SliceTerm.AreDense.detectsInCollar [T2Space X] [ConnectedSpace X] {R : ℕ → SliceTerm F}
    (h : AreDense e A₀ R) (hU : F.IsPart e A₀) : DetectsInCollar (range R) := by
  intro P Q φ b ε α β γ δ a w hb hε ho hg h0 t ht
  refine QuaternionBundle.IsHiddenInCollar.eq_zero ⟨ho, fun D => ?_⟩ hb hε hU hg ht
  obtain ⟨S, -, hS⟩ := hU.exists_sliceTerm D
  obtain ⟨u, m, hu⟩ := h D S hS
  have ha := ho.isConnectionPath
  have hw := ho.isConnectionPath_form
  have hbc : Continuous fun t => b (ε * t) := hb.contDiff.continuous.comp (continuous_const_mul ε)
  have hc {f : ℝ → X → ℝ} (hf : Continuous f.uncurry) :
      Continuous fun t => ∫ y, f t y ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume) hf isCompact_univ
  have hi (S : SliceTerm F) : Continuous (fun t y => ⟪S.toFun (a t) y, w t y⟫).uncurry :=
    ((S.isConnectionPath ha).isSmooth.contMDiff_inner hw.isSmooth).continuous
  have hn : Continuous (fun t y => m * ‖w t y‖).uncurry :=
    continuous_const.mul hw.isSmooth.continuous_norm
  have hle (n : ℕ) (t : ℝ) (y : X) : ‖⟪(R (u n)).toFun (a t) y, w t y⟫‖ ≤ m * ‖w t y‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hu _ y (ha.isConnection t)).1 n) (norm_nonneg _))
  have hn' (t : ℝ) : Integrable (fun y => m * ‖w t y‖) T.volume :=
    (hn.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 (t : ℝ) : deriv (fun s : ℝ => D.eval e (A₀ + onPart U (a t) +
      s • onPart U (b (ε * t) • w t))) 0 = b (ε * t) * ∫ y, ⟪S.toFun (a t) y, w t y⟫ ∂T.volume := by
    rw [SliceTerm.deriv_eval_eq hS (ha.isConnection t) ((hw.isConnection t).const_smul _),
      ← integral_const_mul]
    simp only [Pi.smul_apply, inner_smul_right]
  simp only [h1]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun t => ‖b (ε * t)‖ * ∫ y, m * ‖w t y‖ ∂T.volume) (fun n => ?_) ?_
      (fun n => .of_forall fun t => ?_) (.of_forall fun t => tendsto_const_nhds.mul
        (tendsto_integral_of_dominated_convergence _ (fun n => ?_) (hn' t)
          (fun n => .of_forall (hle n t)) (.of_forall fun y =>
            (hu _ y (ha.isConnection t)).2.inner tendsto_const_nhds))))
        ((tendsto_congr fun n => h0 _ (mem_range_self (u n))).2 tendsto_const_nhds)
  · exact (hbc.mul (hc (hi _))).aestronglyMeasurable
  · refine (hbc.norm.mul (hc hn)).integrable_of_hasCompactSupport
      (.intro ((isCompact_Icc (a := α) (b := δ)).image (continuous_const_mul ε)) fun t ht => ?_)
    have h2 := hb.eq_zero (ε * t) fun h2 => ht ⟨ε * t, Ioo_subset_Icc_self h2, by
      dsimp only
      rw [← mul_assoc, hε, one_mul]⟩
    rw [Pi.mul_apply, h2, norm_zero, zero_mul]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hn' t) (.of_forall (hle n t)))
      (norm_nonneg _)
  · exact ((hi _).comp (Continuous.prodMk_right t)).aestronglyMeasurable

end FurtherProofs.Orbifold
