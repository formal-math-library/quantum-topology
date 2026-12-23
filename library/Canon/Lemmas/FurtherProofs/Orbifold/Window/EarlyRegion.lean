/-
Unique continuation over an open set to the times before a window.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Continuation

/-!
# The times before a window

A perturbation acts after the time zero only, and its gradient vanishes over an open set.  So before
the time zero, and over the open set at all times, a path of connections moves by its curvature, and
the linearised equation and its adjoint have the unique continuation property.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.eq_zero_of_neg`: a solution of the adjoint equation which
  vanishes over the open set for a while vanishes before the time zero.
* `FurtherProofs.Orbifold.SliceTerm.isCritical_start`: a path which rests over the open set for a
  while starts at a flat connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

section Region

variable {N : Type*} [TopologicalSpace N] {r L : ℝ} {O : Set N}

variable (r L O) in
/-- The times before zero, and the later times over an open set. -/
private def region : Set (ℝ × N) := {p | p.1 ∈ Ioo (-r) L ∧ (p.1 < 0 ∨ p.2 ∈ O)}

private theorem isOpen_region (hO : IsOpen O) : IsOpen (region r L O) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Iio.preimage continuous_fst).union (hO.preimage continuous_snd))

private theorem isPreconnected_region [PreconnectedSpace N] (hr : 0 < r) (hL : 0 < L) :
    IsPreconnected (region r L O) := by
  have h1 : IsPreconnected (Ioo (-r) 0 ×ˢ (univ : Set N)) :=
    isPreconnected_Ioo.prod isPreconnected_univ
  have h2 : Ioo (-r) 0 ×ˢ (univ : Set N) ⊆ region r L O := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans hL⟩, .inl hp.1.2⟩
  have h3 : -r / 2 ∈ Ioo (-r) 0 := ⟨by linarith, by linarith⟩
  obtain h4 | ⟨⟨t₀, x₀⟩, h4⟩ := (region r L O).eq_empty_or_nonempty
  · rw [h4]
    exact isPreconnected_empty
  refine isPreconnected_of_forall (-r / 2, x₀) fun p hp => ?_
  obtain ⟨h5, h6 | h6⟩ := hp
  · exact ⟨_, h2, ⟨h3, mem_univ _⟩, ⟨⟨h5.1, h6⟩, mem_univ _⟩, h1⟩
  · refine ⟨_, union_subset h2 (t := Ioo (-r) L ×ˢ {p.2}) ?_, .inl ⟨h3, mem_univ _⟩, .inr ⟨h5, rfl⟩,
      h1.union (-r / 2, p.2) ⟨h3, mem_univ _⟩ ⟨⟨h3.1, h3.2.trans hL⟩, rfl⟩
        (isPreconnected_Ioo.prod isPreconnected_singleton)⟩
    rintro ⟨t, x⟩ ⟨ht, rfl⟩
    exact ⟨ht, .inr h6⟩

end Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {a w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {r L : ℝ} {O : Set N}

/-- The derivative of the gradient vanishes where the gradient does. -/
theorem deriv_eq_zero (hS : ∀ A, F.IsConnection A → ∀ x ∈ O, S.toFun A x = 0)
    {A b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (hb : F.IsConnection b) {x : N}
    (hx : x ∈ O) : S.deriv A b x = 0 := by
  have h1 := S.hasDerivAt 0 x (hA.line hb)
  have h2 : (fun y => deriv (fun s : ℝ => (A + s • b) y) 0) = b := funext fun y => by
    have h2 : HasDerivAt (fun s : ℝ => (A + s • b) y) (b y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b y)).const_add (A y)
    exact h2.deriv
  rw [h2, zero_smul, add_zero] at h1
  exact h1.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
    (.of_forall fun s => hS _ ((hA.line hb).isConnection s) x hx))

variable [I.Boundaryless] [T2Space N] [PreconnectedSpace N]

/-- Unique continuation to the times before zero. -/
private theorem eq_zero_of_hasDerivAt (ha : F.IsConnectionPath a) (hw : F.IsConnectionPath w)
    {c : ℝ} (hc : c * c = 1) (hr : 0 < r) (hL : 0 < L) (hO : IsOpen O) (hO' : O.Nonempty)
    (hd : ∀ p ∈ region r L O, HasDerivAt (fun t => w t p.2)
      (c • WithLp.toLp 2 fun i => F.covExtDeriv (a p.1) (w p.1) (i + 1) (i + 2) p.2) p.1)
    (h0 : ∀ t ∈ Ioo (-r) L, F.covDivergence (a t) (w t) = 0) {J : Set ℝ} (hJ : IsOpen J)
    (hJ' : (Ioo 0 L ∩ J).Nonempty) (h : ∀ t ∈ J, ∀ x ∈ O, w t x = 0) {t : ℝ}
    (ht : t ∈ Ioo (-r) 0) : w t = 0 := by
  obtain ⟨s, hs, hsJ⟩ := hJ'
  obtain ⟨y, hy⟩ := hO'
  exact funext fun x => ha.eq_zero_of_isPreconnected hw hc (isOpen_region hO)
    (isPreconnected_region hr hL) hd (fun p hp => congrFun (h0 _ hp.1) _) (hJ.prod hO)
      ⟨(s, y), ⟨⟨(neg_neg_of_pos hr).trans hs.1, hs.2⟩, .inr hy⟩, hsJ, hy⟩
        (fun p hp => h _ hp.1 _ hp.2) (t, x) ⟨⟨ht.1, ht.2.trans hL⟩, .inl ht.2⟩

variable {b : ℝ → ℝ} (hb : ∀ t < 0, b t = 0)
  (hS : ∀ A, F.IsConnection A → ∀ x ∈ O, S.toFun A x = 0) (hO : IsOpen O) (hO' : O.Nonempty)
  (hr : 0 < r) (hL : 0 < L) (ha : F.IsConnectionPath a) {J : Set ℝ} (hJ : IsOpen J)
  (hJ' : (Ioo 0 L ∩ J).Nonempty)
include hb hS hO hO' hr hL ha hJ hJ'

/-- **Solutions of the adjoint equation which vanish over an open set** for a while vanish before
the time zero. -/
theorem eq_zero_of_neg (hw : F.IsConnectionPath w)
    (hd : ∀ t ∈ Ioo (-r) L, ∀ x, HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + b t • S.deriv (a t) (w t) x i) t)
    (h0 : ∀ t ∈ Ioo (-r) L, F.covDivergence (a t) (w t) = 0) (h : ∀ t ∈ J, ∀ x ∈ O, w t x = 0)
    {t : ℝ} (ht : t ∈ Ioo (-r) 0) : w t = 0 := by
  refine eq_zero_of_hasDerivAt ha hw (one_mul 1) hr hL hO hO' (fun p hp => ?_) h0 hJ hJ' h ht
  refine (hd _ hp.1 _).congr_deriv (PiLp.ext fun i => ?_)
  have h1 : b p.1 • S.deriv (a p.1) (w p.1) p.2 = 0 := by
    obtain h1 | h1 := hp.2
    · rw [hb _ h1, zero_smul]
    · rw [deriv_eq_zero hS (ha.isConnection _) (hw.isConnection _) h1, smul_zero]
  rw [one_smul]
  exact (congrArg (F.covExtDeriv (a p.1) (w p.1) (i + 1) (i + 2) p.2 + ·)
    (congrArg (fun v => v.ofLp i) h1)).trans (add_zero _)

/-- **A path which rests over an open set** for a while starts at a flat connection. -/
theorem isCritical_start [CompactSpace N]
    (hv : ∀ t ∈ Ioo (-r) L, ∀ x, pathVelocity a t x = -(b t • S).gradient (a t) x)
    (h : ∀ t ∈ J, ∀ x ∈ O, pathVelocity a t x = 0) : (0 : SliceTerm F).IsCritical (a 0) := by
  have h0 (p : ℝ × N) (hp : p ∈ region r L O) :
      pathVelocity a p.1 p.2 = -(0 : SliceTerm F).gradient (a p.1) p.2 := by
    refine (hv _ hp.1 _).trans (congrArg (-·) (PiLp.ext fun i => ?_))
    have h1 : b p.1 • S.toFun (a p.1) p.2 = 0 := by
      obtain h1 | h1 := hp.2
      · rw [hb _ h1, zero_smul]
      · rw [hS _ (ha.isConnection _) _ h1, smul_zero]
    exact congrArg (F.curvature (a p.1) (i + 1) (i + 2) p.2 + ·) (congrArg (fun v => v.ofLp i) h1)
  have h1 {t : ℝ} (ht : t ∈ Ioo (-r) 0) : pathVelocity a t = 0 := by
    refine eq_zero_of_hasDerivAt ha ha.velocity (c := -1) (by norm_num) hr hL hO hO'
      (fun p hp => ?_) (fun t ht => funext fun x => ?_) hJ hJ' h ht
    · refine (((0 : SliceTerm F).hasDerivAt_gradient ha p.1 p.2).neg.congr_of_eventuallyEq
        ?_).congr_deriv ?_
      · have h1 : ∀ᶠ t in 𝓝 p.1, (t, p.2) ∈ region r L O :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually_mem
            ((isOpen_region hO).mem_nhds hp)
        filter_upwards [h1] with t ht using h0 _ ht
      · rw [neg_one_smul]
        exact congrArg (-·) (PiLp.ext fun i => add_zero _)
    · have h1 : pathVelocity a t = (-1 : ℝ) • (b t • S).gradient (a t) := funext fun x => by
        rw [hv t ht, Pi.smul_apply, neg_one_smul]
      have h2 := ha.isConnection t
      rw [h1]
      refine (QuaternionBundle.covDivergence_smul (A := a t)
        (((b t • S).isConnection_gradient h2).1.isDiffAt x) (-1)).trans ?_
      exact (congrArg (-1 • ·) ((b t • S).divergence_gradient h2 x)).trans (smul_zero _)
  refine (0 : SliceTerm F).isCritical_iff.2 ⟨ha.isConnection 0, fun x => ?_⟩
  have h2 := (MetricBundle.hasDerivAt_cylinder
    (((0 : SliceTerm F).isConnectionPath_gradient ha).isSmooth.isDiffAt (0, x))).continuousAt
  refine tendsto_nhds_unique (h2.continuousWithinAt (s := Iio 0)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hr)] with t ht
  have h3 := h0 (t, x) ⟨⟨ht.1, ht.2.trans hL⟩, .inl ht.2⟩
  exact (neg_eq_zero.1 (h3.symm.trans (congrFun (h1 ht) x))).symm

end FurtherProofs.Orbifold.SliceTerm
