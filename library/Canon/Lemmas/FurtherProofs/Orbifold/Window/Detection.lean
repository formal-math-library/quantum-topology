/-
Cylinder functions detect obstructions in a window of an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndLines
import Canon.Lemmas.FurtherProofs.Orbifold.Window.EarlyRegion
import Canon.Lemmas.FurtherProofs.Orbifold.Window.FlatStart
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Meetings
import Canon.Lemmas.FurtherProofs.Orbifold.Window.SimpleTimes

/-!
# Detection in a window

A path of connections runs against the gradient of the Chern-Simons function with a perturbation,
which acts in a window of the time.  A solution of the adjoint of the linearised equation which no
cylinder function of twin traces sees in this window is zero, if the gradient of the perturbation
vanishes over an open set but not at a flat connection, and the path has no short periods.

## Main definition

* `FurtherProofs.Orbifold.TwinBundle.IsHidden`: solutions which no cylinder function sees.

## Main result

* `FurtherProofs.Orbifold.TwinBundle.IsHidden.eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold.TwinBundle

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {R : Set X} {Y : TwinBundle T e R} {S : SliceTerm Y.bundle} {b : ℝ → ℝ} {r L t : ℝ}
  {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (S b r L a w) in
/-- **Obstructions which no cylinder function sees in a window.**  Between the times `-r` and
`L + r` the path `a` runs against the gradient of the Chern-Simons function with `b` times the
perturbation, and the one-forms `w` solve the adjoint of the linearised equation. -/
structure IsHidden : Prop where
  isConnectionPath : Y.bundle.IsConnectionPath a
  isConnectionPath_form : Y.bundle.IsConnectionPath w
  velocity_eq (t : ℝ) (x : X) : t ∈ Ioo (-r) (L + r) →
    pathVelocity a t x = -(b t • S).gradient (a t) x
  hasDerivAt (t : ℝ) (x : X) : t ∈ Ioo (-r) (L + r) → HasDerivAt (fun s => w s x)
    (WithLp.toLp 2 fun i => Y.bundle.covExtDeriv (a t) (w t) (i + 1) (i + 2) x +
      b t • S.deriv (a t) (w t) x i) t
  covDivergence_eq_zero (t : ℝ) : t ∈ Ioo (-r) (L + r) → Y.bundle.covDivergence (a t) (w t) = 0
  isUnseen : Y.trivialization.IsUnseen R Y.sign 0 L a fun t => b t • w t

/-- The connection at the time `t` is irreducible, and its twin traces come at no other time. -/
private def IsSimple (Y : TwinBundle T e R) (L : ℝ) (a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (x : U) (t : ℝ) : Prop :=
  Y.bundle.IsIrreducibleOver R (a t) ∧ ∀ s ∈ Icc 0 L, s ≠ t → ¬IsTwin e {y : U | y.1.1 ∈ R} x 1
    (Y.trivialization.connection (a t)) (Y.trivialization.connection (a s))

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The values of a path of one-forms at a point depend continuously on the time. -/
private theorem continuous_apply {f : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hf : Y.bundle.IsConnectionPath f) (x : X) : Continuous fun t => f t x :=
  continuous_iff_continuousAt.2 fun t =>
    (MetricBundle.hasDerivAt_cylinder (hf.isSmooth.isDiffAt (t, x))).continuousAt

namespace IsHidden

variable (h : IsHidden S b r L a w) (hr : 0 < r)
include h hr

omit [CompactSpace X] [T2Space X] in
/-- The velocity in terms of the two gradients. -/
private theorem velocity_eq_add (ht : t ∈ Icc 0 L) (x : X) :
    pathVelocity a t x = -(S.gradient (a t) x + (b t - 1) • S.toFun (a t) x) := by
  refine (h.velocity_eq t x ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans
    (congrArg (-·) (PiLp.ext fun i => ?_))
  show _ + b t • S.toFun (a t) x i = _ + S.toFun (a t) x i + (b t - 1) • S.toFun (a t) x i
  module

omit [CompactSpace X] [T2Space X] in
/-- The path moves where the two gradients are independent. -/
private theorem velocity_ne_zero (ht : t ∈ Icc 0 L)
    (hi : LinearIndependent ℝ ![S.gradient (a t), S.toFun (a t)]) : pathVelocity a t ≠ 0 := by
  intro h1
  have h2 : (1 : ℝ) • S.gradient (a t) + (b t - 1) • S.toFun (a t) = 0 := funext fun x => by
    have h3 := h.velocity_eq_add hr ht x
    rw [h1] at h3
    rw [one_smul]
    exact neg_eq_zero.1 h3.symm
  exact one_ne_zero (LinearIndependent.pair_iff.1 hi _ _ h2).1

/-- The velocity is coclosed. -/
private theorem covDivergence_velocity (ht : t ∈ Icc 0 L) :
    Y.bundle.covDivergence (a t) (pathVelocity a t) = 0 := funext fun x => by
  have h1 : pathVelocity a t = (-1 : ℝ) • (b t • S).gradient (a t) := funext fun x => by
    rw [h.velocity_eq t x ⟨by linarith [ht.1], by linarith [ht.2]⟩, Pi.smul_apply, neg_one_smul]
  have h2 := h.isConnectionPath.isConnection t
  rw [h1]
  refine (QuaternionBundle.covDivergence_smul (A := a t)
    (((b t • S).isConnection_gradient h2).1.isDiffAt x) (-1)).trans ?_
  exact (congrArg (-1 • ·) ((b t • S).divergence_gradient h2 x)).trans (smul_zero _)

variable [ConnectedSpace X] (hb : IsWindow L b) (hU : IsFull U) (hR : IsOpen R)
  (hR' : IsPreconnected R) {x : U} (hx : x.1.1 ∈ R)
include hb hU hR hR' hx

/-- **Hidden forms are a constant multiple of the velocity** while simple times are dense. -/
private theorem exists_smul_eq {J : Set ℝ} (hJ : IsOpen J) (hJ' : IsPreconnected J)
    (hJL : J ⊆ Ioo 0 L) (hv : ∀ t ∈ J, pathVelocity a t ≠ 0)
    (hs : ∀ t ∈ J, ∃ᶠ s in 𝓝 t, IsSimple Y L a x s) :
    ∃ c : ℝ, ∀ t ∈ J, b t • w t = c • pathVelocity a t := by
  have ha := h.isConnectionPath
  have hw := h.isConnectionPath_form
  have hbw : Y.bundle.IsConnectionPath fun t => b t • w t :=
    ⟨hw.isSmooth.smul (hb.contDiff.contMDiff.comp contMDiff_fst), fun t x i => by
      simp [hw.re_eq_zero t x i]⟩
  let P : ℝ → SmoothSection Y.bundle.forms := ha.velocity.isSmooth.path
  let Q : ℝ → SmoothSection Y.bundle.forms := hbw.isSmooth.path
  have hP : ContDiff ℝ 1 P := ha.velocity.isSmooth.contDiff_path
  have hQ : ContDiff ℝ 1 Q := hbw.isSmooth.contDiff_path
  have hP0 {t : ℝ} (ht : t ∈ J) : P t ≠ 0 := fun h1 => hv t ht (funext (DFunLike.congr_fun h1))
  have hJs {t : ℝ} (ht : t ∈ J) := (hs t ht).and_eventually (hJ.mem_nhds ht)
  -- the factor
  let q : ℝ → ℝ := fun t => ⟪P t, Q t⟫ / ⟪P t, P t⟫
  have hq {t : ℝ} (ht : t ∈ J) : ContDiffAt ℝ 1 q t :=
    (hP.inner ℝ hQ).contDiffAt.div (hP.inner ℝ hP).contDiffAt (inner_self_ne_zero.2 (hP0 ht))
  have hQq {t : ℝ} (ht : t ∈ J) : Q t = q t • P t := by
    refine tendsto_nhds_unique_of_frequently_eq hQ.continuous.continuousAt
      ((hq ht).continuousAt.smul hP.continuous.continuousAt) ((hJs ht).mono ?_)
    rintro s ⟨⟨h1, h2⟩, hs⟩
    obtain ⟨c, hc⟩ := h.isUnseen.exists_eq_smul_velocity hU hR hR' hx Y.isSign ha hbw (hJL hs) h1 h2
      (hv s hs) (h.covDivergence_velocity hr (Ioo_subset_Icc_self (hJL hs))) (funext fun x => by
        refine (QuaternionBundle.covDivergence_smul (A := a s)
          ((hw.isConnection s).1.isDiffAt x) (b s)).trans ?_
        rw [h.covDivergence_eq_zero s ⟨by linarith [(hJL hs).1], by linarith [(hJL hs).2]⟩,
          Pi.zero_apply, smul_zero])
    have h3 : Q s = c • P s := DFunLike.ext _ _ fun x => congrFun hc x
    have h4 : q s = c := by
      simp only [q, h3, inner_smul_right]
      exact mul_div_cancel_right₀ _ (inner_self_ne_zero.2 (hP0 hs))
    exact h3.trans (congrArg (· • P s) h4.symm)
  have hq' {t : ℝ} (ht : t ∈ J) : deriv q t = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq ((ContDiffOn.continuousOn_deriv_of_isOpen
      (fun t ht => (hq ht).contDiffWithinAt) hJ le_rfl).continuousAt (hJ.mem_nhds ht))
      tendsto_const_nhds ((hJs ht).mono ?_)
    rintro s ⟨⟨-, h1⟩, hs⟩
    exact h.isUnseen.deriv_eq_zero hR Y.isSign ha hbw (hJL hs) h1 (hq hs)
      (mem_of_superset (hJ.mem_nhds hs) fun t ht => funext fun x => DFunLike.congr_fun (hQq ht) x)
  obtain ⟨c, hc⟩ := hJ.exists_is_const_of_deriv_eq_zero hJ'
    (fun t ht => ((hq ht).differentiableAt one_ne_zero).differentiableWithinAt) fun t ht => hq' ht
  exact ⟨c, fun t ht => hc t ht ▸ funext fun x => DFunLike.congr_fun (hQq ht) x⟩

variable (hS : Y.DependsOnTwins S)
include hS

/-- **Simple times are dense** where the two gradients are independent. -/
private theorem frequently_isSimple (ht : t ∈ Ioo 0 L)
    (hI : ∃ᶠ s in 𝓝 t, Y.bundle.IsIrreducibleOver R (a s))
    (hi : LinearIndependent ℝ ![S.gradient (a t), S.toFun (a t)]) :
    ∃ᶠ s in 𝓝 t, IsSimple Y L a x s := by
  have ha := h.isConnectionPath
  have hL : Ioo 0 L ⊆ Ioo (-r) (L + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  set K := {t | t ∈ Ioo 0 L ∧ Y.bundle.IsIrreducibleOver R (a t)}
  have hv (t : ℝ) (ht : t ∈ Ioo (-r) (L + r)) (x : X) := h.velocity_eq t x ht
  have h1 := countable_isTwin hU hR hR' hx hS ha hv (fun t (ht : t ∈ K) => hL ht.1) fun t ht => ht.2
  have h2 := countable_isTwin_symm hU hR hR' hx hS ha hv (fun t (ht : t ∈ K) => hL ht.1)
    (fun t ht => ht.2) L
  have h3 := (S.isConnectionPath_gradient ha).isOpen_linearIndependent (S.isConnectionPath ha)
  have h4 : IsOpen (K ∩ {t | LinearIndependent ℝ ![S.gradient (a t), S.toFun (a t)]}) :=
    (isOpen_Ioo.inter (Y.trivialization.isOpen_isIrreducibleOver hU hR hR' ha)).inter h3
  have h5 : ∃ᶠ s in 𝓝 t, s ∈ K ∩ {t | LinearIndependent ℝ ![S.gradient (a t), S.toFun (a t)]} :=
    (hI.and_eventually ((isOpen_Ioo.eventually_mem ht).and (h3.eventually_mem hi))).mono
      fun s hs => ⟨⟨hs.2.1, hs.1⟩, hs.2.2⟩
  refine (mem_closure_iff_frequently.1 (closure_minimal
    ((((h1.image Prod.fst).union h2).dense_compl ℝ).open_subset_closure_inter h4) isClosed_closure
      (mem_closure_iff_frequently.2 h5))).mono ?_
  rintro s ⟨⟨hs, hi⟩, hs'⟩
  refine ⟨hs.2, fun u hu hne htw => hs' ?_⟩
  by_cases h6 : b s = b u
  · have h7 : u ∈ Ioo 0 L := by_contra fun h7 =>
      (hb.pos s hs.1).ne' (h6.trans (hb.eq_zero u h7))
    obtain h8 | h8 := (hb.eq_iff s u hs.1 h7).1 h6
    · exact absurd h8.symm hne
    · obtain rfl : u = L - s := by linarith
      exact .inr ⟨hs, hL h7, h6, h.velocity_ne_zero hr (Ioo_subset_Icc_self hs.1) hi, htw⟩
  · exact .inl ⟨(s, u), ⟨hs, ⟨by linarith [hu.1], by linarith [hu.2]⟩, h6, hi, htw⟩, rfl⟩

omit hr hU hR hR' hx hS [ConnectedSpace X] in
/-- Hidden forms which vanish at one time vanish at all times. -/
private theorem eq_zero_of_apply_eq_zero {s : ℝ} (hs : s ∈ Ioo (-r) (L + r)) (h1 : w s = 0)
    (ht : t ∈ Ioo (-r) (L + r)) : w t = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -r) (b := L + r)).exists_bound_of_continuousOn
    hb.contDiff.continuous.continuousOn
  exact SliceTerm.eqOn_zero_of_adjoint ordConnected_Ioo h.isConnectionPath h.isConnectionPath_form
    (fun t ht => hK t (Ioo_subset_Icc_self ht)) (fun t ht x => h.hasDerivAt t x ht) hs h1 t ht

variable {O : Set X} (hO : IsOpen O) (hO' : O.Nonempty)
  (hSO : ∀ A, Y.bundle.IsConnection A → ∀ x ∈ O, S.toFun A x = 0)
include hO hO' hSO

/-- **Hidden forms are zero** if the two gradients are independent at a time near which many
connections are irreducible. -/
private theorem eq_zero_of_linearIndependent [SecondCountableTopology X] {s : ℝ} (hs : s ∈ Ioo 0 L)
    (hI : ∀ᶠ t in 𝓝 s, ∃ᶠ u in 𝓝 t, Y.bundle.IsIrreducibleOver R (a u))
    (hi : LinearIndependent ℝ ![S.gradient (a s), S.toFun (a s)]) (ht : t ∈ Ioo (-r) (L + r)) :
    w t = 0 := by
  have ha := h.isConnectionPath
  have hw := h.isConnectionPath_form
  have hL : Ioo 0 L ⊆ Ioo (-r) (L + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hL' : Ioo (-r) L ⊆ Ioo (-r) (L + r) := Ioo_subset_Ioo le_rfl (by linarith)
  obtain ⟨α, β, hs', hαβ⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((isOpen_Ioo.eventually_mem hs).and
    ((((S.isConnectionPath_gradient ha).isOpen_linearIndependent
      (S.isConnectionPath ha)).eventually_mem hi).and hI))
  obtain ⟨c, hc⟩ := h.exists_smul_eq hr hb hU hR hR' hx isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (hαβ ht).1)
      (fun t ht => h.velocity_ne_zero hr (Ioo_subset_Icc_self (hαβ ht).1) (hαβ ht).2.1)
        fun t ht => h.frequently_isSimple hr hb hU hR hR' hx hS (hαβ ht).1 (hαβ ht).2.2 (hαβ ht).2.1
  have h1 := hb.eq_zero_of_smul_eq ha isOpen_Ioo (fun t ht => (hαβ ht).1) hO
    (fun t ht x hx i => ?_) (fun t ht x hx => ?_) fun t ht x hx => congrFun (hc t ht) x
  · refine h.eq_zero_of_apply_eq_zero hb (s := -r / 2) ⟨by linarith, by linarith [hs.1, hs.2]⟩
      (SliceTerm.eq_zero_of_neg (fun t ht => hb.eq_zero t fun h1 => ht.not_gt h1.1) hSO hO hO' hr
        (hs.1.trans hs.2) ha isOpen_Ioo ⟨s, hs, hs'⟩ hw (fun t ht x => h.hasDerivAt t x (hL' ht))
          (fun t ht => h.covDivergence_eq_zero t (hL' ht)) h1 ⟨by linarith, by linarith⟩) ht
  · have h1 : b t • S.toFun (a t) x = 0 := by rw [hSO _ (ha.isConnection t) x hx, smul_zero]
    refine (congrArg (fun v => v.ofLp i) (h.velocity_eq t x (hL (hαβ ht).1))).trans
      (congrArg (-·) ?_)
    exact (congrArg (Y.bundle.curvature (a t) (i + 1) (i + 2) x + ·)
      (congrArg (fun v => v.ofLp i) h1)).trans (add_zero _)
  · have h1 : b t • S.deriv (a t) (w t) x = 0 := by
      rw [SliceTerm.deriv_eq_zero hSO (ha.isConnection t) (hw.isConnection t) hx, smul_zero]
    refine (h.hasDerivAt t x (hL (hαβ ht).1)).congr_deriv (PiLp.ext fun i => ?_)
    exact (congrArg (Y.bundle.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + ·)
      (congrArg (fun v => v.ofLp i) h1)).trans (add_zero _)

omit hU hR hR' hx hS in
/-- If the two gradients are dependent for a while, then the path rests over the open set, so it
starts at a flat connection. -/
private theorem isCritical_zero {s : ℝ} (hs : s ∈ Ioo 0 L) (h1 : S.toFun (a s) ≠ 0)
    (hd : ∀ᶠ t in 𝓝 s, ¬LinearIndependent ℝ ![S.gradient (a t), S.toFun (a t)]) :
    (0 : SliceTerm Y.bundle).IsCritical (a 0) := by
  have ha := h.isConnectionPath
  obtain ⟨x₀, hx₀⟩ : ∃ x, S.toFun (a s) x ≠ 0 := Function.ne_iff.1 h1
  obtain ⟨α, β, hs', hαβ⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (((continuous_apply (S.isConnectionPath ha) x₀).continuousAt.eventually_ne hx₀).and
      ((isOpen_Ioo.eventually_mem hs).and hd))
  refine SliceTerm.isCritical_start (fun t ht => hb.eq_zero t fun h1 => ht.not_gt h1.1) hSO hO hO'
    hr (hs.1.trans hs.2) ha isOpen_Ioo ⟨s, hs, hs'⟩
      (fun t ht x => h.velocity_eq t x (Ioo_subset_Ioo le_rfl (by linarith) ht)) fun t ht x hx => ?_
  obtain ⟨h4, h5, h6⟩ := hαβ ht
  rw [LinearIndependent.pair_iff] at h6
  push Not at h6
  obtain ⟨c, d, h6, h7⟩ := h6
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at h6
    exact h4 (congrFun ((smul_eq_zero.1 h6).resolve_left (h7 rfl)) x₀)
  have h8 : c • S.gradient (a t) x + d • S.toFun (a t) x = 0 := congrFun h6 x
  rw [hSO _ (ha.isConnection t) x hx, smul_zero, add_zero] at h8
  rw [h.velocity_eq_add hr (Ioo_subset_Icc_self h5), (smul_eq_zero.1 h8).resolve_left hc,
    hSO _ (ha.isConnection t) x hx, smul_zero, add_zero, neg_zero]

end IsHidden

/-- **Cylinder functions detect obstructions in a window.** -/
theorem IsHidden.eq_zero [SecondCountableTopology X] [ConnectedSpace X] (h : IsHidden S b r L a w)
    (hL : 0 < L) (hr : 0 < r) (hb : IsWindow L b) (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) {x : U} (hx : x.1.1 ∈ R) (hS : Y.DependsOnTwins S)
    (hI : ∀ t ∈ Ioo 0 L, ∃ᶠ s in 𝓝 t, Y.bundle.IsIrreducibleOver R (a s))
    (hS0 : ∀ A, (0 : SliceTerm Y.bundle).IsCritical A → S.toFun A ≠ 0) {O : Set X} (hO : IsOpen O)
    (hO' : O.Nonempty) (hSO : ∀ A, Y.bundle.IsConnection A → ∀ x ∈ O, S.toFun A x = 0)
    (hp : (∀ t ∈ Icc 0 L, S.toFun (a t) = 0) → ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, t ≠ t' →
      Y.bundle.IsIrreducibleOver R (a t) → ¬IsTwin e {y : U | y.1.1 ∈ R} x 1
        (Y.trivialization.connection (a t)) (Y.trivialization.connection (a t')))
    (ht : t ∈ Ioo (-r) (L + r)) : w t = 0 := by
  have ha := h.isConnectionPath
  have hL' : Ioo 0 L ⊆ Ioo (-r) (L + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  by_cases hJ : ∃ s ∈ Ioo 0 L, LinearIndependent ℝ ![S.gradient (a s), S.toFun (a s)]
  · obtain ⟨s, hs, hi⟩ := hJ
    exact h.eq_zero_of_linearIndependent hr hb hU hR hR' hx hS hO hO' hSO hs
      ((isOpen_Ioo.eventually_mem hs).mono hI) hi ht
  push Not at hJ
  by_cases h2 : ∃ s ∈ Ioo 0 L, S.toFun (a s) ≠ 0
  · exfalso
    obtain ⟨s, hs, h2⟩ := h2
    have h0 := h.isCritical_zero hr hb hO hO' hSO hs h2
      ((isOpen_Ioo.eventually_mem hs).mono hJ)
    obtain ⟨s, h3, h4⟩ := ((hb.frequently_linearIndependent hL ha (fun t ht x =>
      h.velocity_eq t x (hL' ht)) h0 (hS0 _ h0) hO hO' (hSO _ h0.1)).and_eventually
        (Ioo_mem_nhdsGT hL)).exists
    exact hJ s h4 h3
  -- the perturbation does not act on the path
  push Not at h2
  have h3 (t : ℝ) (ht : t ∈ Icc 0 L) : S.toFun (a t) = 0 := funext fun x =>
    closure_minimal (t := {t | S.toFun (a t) x = 0}) (fun t ht => congrFun (h2 t ht) x)
      (isClosed_eq (continuous_apply (S.isConnectionPath ha) x) continuous_const)
        (closure_Ioo hL.ne ▸ ht)
  have h4 (t : ℝ) (ht : t ∈ Icc 0 L) : pathVelocity a t ≠ 0 := fun h4 => by
    refine hS0 (a t) ⟨ha.isConnection t, fun i x => ?_⟩ (h3 t ht)
    have h5 := h.velocity_eq_add hr ht x
    rw [h4, h3 t ht] at h5
    have h6 : S.gradient (a t) x = 0 := neg_eq_zero.1 (Eq.trans (by simp) h5.symm)
    refine Eq.trans (congrArg (Y.bundle.curvature (a t) (i + 1) (i + 2) x + ·) ?_)
      (congrArg (fun v => v.ofLp i) h6)
    rw [h3 t ht]
    rfl
  obtain ⟨c, hc⟩ := h.exists_smul_eq hr hb hU hR hR' hx isOpen_Ioo isPreconnected_Ioo
    subset_rfl (fun t ht => h4 t (Ioo_subset_Icc_self ht)) fun t ht =>
      ((hI t ht).and_eventually (isOpen_Ioo.eventually_mem ht)).mono
        fun s hs => ⟨hs.1, fun u hu hne => hp h3 s (Ioo_subset_Icc_self hs.2) u hu hne.symm hs.1⟩
  -- the factor is zero, as the path moves at the beginning of the window
  obtain ⟨x₀, hx₀⟩ : ∃ x, pathVelocity a 0 x ≠ 0 := Function.ne_iff.1 (h4 0 ⟨le_rfl, hL.le⟩)
  have h5 : b 0 • w 0 x₀ = c • pathVelocity a 0 x₀ := closure_minimal
    (t := {t | b t • w t x₀ = c • pathVelocity a t x₀}) (fun t ht => congrFun (hc t ht) x₀)
      (isClosed_eq (hb.contDiff.continuous.smul (continuous_apply h.isConnectionPath_form x₀))
        ((continuous_apply ha.velocity x₀).const_smul c)) (closure_Ioo hL.ne ▸ ⟨le_rfl, hL.le⟩)
  rw [hb.eq_zero 0 fun h => h.1.false, zero_smul] at h5
  have h6 : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have h7 := hc _ h6
  rw [(smul_eq_zero.1 h5.symm).resolve_right hx₀, zero_smul] at h7
  exact h.eq_zero_of_apply_eq_zero hb (hL' h6) ((smul_eq_zero.1 h7).resolve_left
    (hb.pos _ h6).ne') ht

end FurtherProofs.Orbifold.TwinBundle
