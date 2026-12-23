/-
Finitely many cylinder functions that see the kernels at all critical connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.NoParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Charts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.KernelLimits
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Finitely many functions that see the kernels

The critical connections with a marking form a compact space up to automorphisms.  So, if a family
of cylinder functions sees the kernels of the extended Hessians at all of them, then finitely many
of these functions do, also for nearby perturbations.

## Main results

* `FurtherProofs.InstantonKnot.exists_finite_detects`: finitely many functions.
* `FurtherProofs.InstantonKnot.eventually_forall_detects`: nearby perturbations.
* `FurtherProofs.InstantonKnot.exists_detecting_combination`: small perturbations.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Module InstantonWeb GaugeAnalysis SmoothConvergence
open InstantonFloer.Admissible (IsTransverseCurve)
open FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

/-- If linear functions on a space of finite dimension vanish together only at zero, then so do
finitely many of them. -/
theorem Module.Dual.exists_finite_forall_eq_zero {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : ι → Dual ℝ V) {T : Set ι}
    (h : ∀ v, (∀ i ∈ T, f i v = 0) → v = 0) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ v, (∀ i ∈ T', f i v = 0) → v = 0 := by
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent ℝ (f '' T)
  have h1 (v : V) (hv : ∀ φ ∈ b, φ v = 0) : v = 0 := h v fun i hi =>
    (Submodule.span_le (p := LinearMap.ker (Dual.eval ℝ V v))).2 hv
      (hspan ▸ Submodule.subset_span (mem_image_of_mem f hi))
  obtain ⟨T', hT', hfin, h'⟩ := (exists_subset_image_finite_and
    (p := fun b => ∀ v, (∀ φ ∈ b, φ v = 0) → v = 0)).1 ⟨b, hb, hlin.setFinite, h1⟩
  exact ⟨T', hT', hfin, fun v hv => h' v (forall_mem_image.2 hv)⟩

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A} {P : BifoldBundle A} {U w : Set M}
  {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (∅ ∪ w))}
  {T T' : Set (CylinderDatum A U w)} {B B' : FrameOneForm A}

theorem Detects.mono (h : Detects g π L B T) (hT : T ⊆ T') : Detects g π L B T' :=
  fun u hu hu0 hT' => h u hu hu0 fun D hD => hT' D (hT hD)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- Functions see the kernels at all connections in a class. -/
theorem Detects.of_carries {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ)
    (hL : L.IsCompatible L (U \ (∅ ∪ w)) τ) (hc : Carries τ B B') (hB : P.IsConnection B)
    (hB' : P.IsConnection B') (h : Detects g π L B' T) : Detects g π L B T := by
  intro u hu hu0 hT
  have key : ∀ {i x a}, (x ∉ A.domain i → a = 0) → τ i x * a * star (τ i x) = 0 → a = 0 :=
    fun {i x a} ha h => by
      by_cases hx : x ∈ A.domain i
      · have hs := (hτ.2.1 i x hx).1
        calc a = star (τ i x) * (τ i x * a * star (τ i x)) * τ i x := by
              rw [← mul_assoc (star (τ i x)), ← mul_assoc (star (τ i x)), hs, one_mul, mul_assoc,
                hs, mul_one]
          _ = 0 := by rw [h, mul_zero, zero_mul]
      · exact ha hx
  have h0 := h (conjSection τ u.1, conjForm τ u.2)
    ⟨isZeroForm_conjSection hτ hu.1, isOneForm_conjForm hτ hu.2⟩ (fun i x hx => ?_) fun D hD => ?_
  · exact Prod.ext (funext fun i => funext fun x => key (hu.1.2.1 i x)
      (congrFun (congrFun (congrArg Prod.fst h0) i) x)) (funext fun i => funext fun x =>
        funext fun μ => key (fun hx => congrFun (hu.2.2.1 i x hx) μ)
          (congrFun (congrFun (congrFun (congrArg Prod.snd h0) i) x) μ))
  · obtain ⟨e₁, e₂⟩ := extendedHessian_conj g π hτ hc hB hB' hL hu.1 hu.2 hx
    refine ⟨by rw [e₁, (hu0 i x hx).1, mul_zero, zero_mul], funext fun μ => ?_⟩
    rw [e₂ μ, (hu0 i x hx).2]
    simp
  · refine (congrArg (deriv · 0) (funext fun t => ?_)).trans (hT D hD)
    have h1 := perturbationEval_eq [(1, D)] hτ (carries_add_smul hτ.2.1 hc u.2 t)
      (isConnection_add hB (isOneForm_smul t hu.2))
      (isConnection_add hB' (isOneForm_smul t (isOneForm_conjForm hτ hu.2))) hL
    simpa [InstantonWeb.Perturbation.eval] using h1.symm

variable [CompactSpace M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
include ho hA

/-- Finitely many functions see the kernel at one connection. -/
theorem Detects.exists_finite (hB : P.IsConnection B) (h : Detects g π L B T) :
    ∃ T' ⊆ T, T'.Finite ∧ Detects g π L B T' := by
  borelize M
  choose Q hQ using fun D => exists_isTermOf (I := 𝓡 3) g ho hA [(1, D)] L hB
  obtain ⟨S, hS⟩ := exists_isTermOf (I := 𝓡 3) g ho hA π L hB
  have ha := isConnection_toForm (I := 𝓡 3) g ho hA hB (isOneForm_sub hB hB)
  have h1 {T : Set (CylinderDatum A U w)} := detects_iff (T := T) ho hA hB hB hQ hS ha
  have hreg := (SliceTerm.solvableOperator_hessian (S := S) ha).toRegularOperator
  have := hreg.finiteDimensional_ker_sub 0
  rw [zero_smul, sub_zero] at this
  obtain ⟨T', hT', hfin, h'⟩ := Dual.exists_finite_forall_eq_zero (T := T) (fun D =>
    innerₛₗ ℝ ((Q D).gradientPair ha) ∘ₗ (S.hessian ha).ker.subtype) fun v hv =>
      Subtype.ext (h1.1 h v v.2 (forall_mem_image.2 hv))
  exact ⟨T', hT', hfin, h1.2 fun v hv hT => congrArg Subtype.val (h' ⟨v, hv⟩
    (forall_mem_image.1 hT))⟩

section Limits

variable {w : Set M} {θ : M → ℂ} {L : SpinLift P (univ \ (∅ ∪ w))} {N : ℕ}
  (D : Fin N → CylinderDatum A univ w) (c₀ : Fin N → ℝ)

/-- **Finitely many functions suffice at all critical connections.** -/
theorem exists_finite_detects (hwθ : IsTransverseCurve (𝓡 3) θ w) (hL : L.IsMarking univ w)
    {F : Set (CylinderDatum A univ w)}
    (h : ∀ B ∈ criticalForms g (combination D c₀) L, Detects g (combination D c₀) L B F) :
    ∃ T ⊆ F, T.Finite ∧
      ∀ B ∈ criticalForms g (combination D c₀) L, Detects g (combination D c₀) L B T := by
  classical
  obtain ⟨t, ht⟩ := exists_finite_patches A
  have : CompactSpace (closure (cube 3 (1 / 2))) :=
    isCompact_iff_compactSpace.1 (Patch.isCompact_closure_cube _)
  -- the topology of uniform convergence on the patches
  let S := {B : FrameOneForm A // P.IsConnection B}
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → C(closure (cube 3 (1 / 2)), t × Fin 3 → End3), ∀ B B' ε, 0 < ε →
      (dist (Φ B') (Φ B) ≤ ε ↔ IsFrameBound t (B'.1 - B.1) ε) := by
    refine ⟨fun B => ⟨fun x a => B.1 a.1.1.index (a.1.1.toFun x) a.2, continuous_pi fun a =>
      continuousOn_iff_continuous_domRestrict.1 ((B.2.1 a.1.1.index a.2).continuousOn.comp
        (a.1.1.contDiffOn_toFun.continuousOn.mono (closure_halfCube_subset a.1.1)) fun x hx =>
          (a.1.1.mapsTo (closure_halfCube_subset a.1.1 hx)).1)⟩, fun B B' ε hε => ?_⟩
    rw [ContinuousMap.dist_le hε.le]
    simp only [dist_pi_le_iff hε.le]
    exact ⟨fun h a ha x hx μ => (dist_eq_norm _ _).symm.trans_le (h ⟨x, hx⟩ ⟨⟨a, ha⟩, μ⟩),
      fun h x a => (dist_eq_norm _ _).trans_le (h _ a.1.2 _ x.2 _)⟩
  let _ : TopologicalSpace S := .induced Φ inferInstance
  have : SecondCountableTopology S := TopologicalSpace.secondCountableTopology_induced _ _ Φ
  have h1 (B : S) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ B' in 𝓝 B, IsFrameBound t (B'.1 - B.1) ε := by
    filter_upwards [(continuous_induced_dom (f := Φ)).continuousAt.eventually
      (Metric.ball_mem_nhds (Φ B) hε)] with B' hB'
    exact (hΦ _ _ _ hε).1 (Metric.mem_ball.1 hB').le
  let R (s : Finset F) : Set S :=
    {B | Detects g (combination D c₀) L B.1 (Subtype.val '' (s : Set F))}
  let K : Set S := {B | B.1 ∈ criticalForms g (combination D c₀) L}
  suffices h' : ∃ s, K ⊆ R s by
    obtain ⟨s, hs⟩ := h'
    exact ⟨_, by simp, s.finite_toSet.image _, fun B hB => @hs ⟨B, hB.1⟩ hB⟩
  refine exists_finset_subset (R := R) (K := K)
    (fun s s' hs B hB => Detects.mono hB (image_mono hs))
    (fun s => isOpen_iff_mem_nhds.2 fun B hB => eventually_iff_seq_eventually.2 fun u hu =>
      eventually_detects ho hA ht tendsto_const_nhds (fun n => (u n).2) B.2
        (fun ε hε => hu.eventually (h1 B ε hε)) hB)
    (r := fun B B' => ∃ τ, P.IsBundleIso P τ ∧ L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧
      Carries τ B.1 B'.1)
    (fun s B B' ⟨τ, hτ, hτL, hc⟩ hB' => Detects.of_carries hτ hτL hc B.2 B'.2 hB')
    (fun B hB => ?_) fun B hB => ?_
  · obtain ⟨T, hT, hfin, h2⟩ := (h B hB).exists_finite ho hA B.2
    lift T to Set F using hT
    exact mem_iUnion.2 ⟨(hfin.of_finite_image Subtype.val_injective.injOn).toFinset, by
      simpa [R] using h2⟩
  · obtain ⟨φ, τ, B₀, hφ, hτ, hB₀, hlim⟩ :=
      exists_criticalLimit_combination g D hwθ hL (tendsto_const_nhds (x := c₀)) hB
    let B' (n : ℕ) : S := ⟨_, Marking.isConnection_carriedForm (hτ n).1 (B (φ n)).2⟩
    have h2 : Tendsto B' atTop (𝓝 ⟨B₀, hB₀.1⟩) := by
      refine (Topology.IsInducing.mk rfl : Topology.IsInducing Φ).tendsto_nhds_iff.2
        (Metric.tendsto_nhds (α := C(closure (cube 3 (1 / 2)), t × Fin 3 → End3)).2 fun ε hε => ?_)
      filter_upwards [eventually_isFrameBound_of_tendstoNear (s := t) hlim (half_pos hε)] with n hn
      exact ((hΦ ⟨B₀, hB₀.1⟩ (B' n) _ (half_pos hε)).2 hn).trans_lt (half_lt_self hε)
    refine ⟨⟨B₀, hB₀.1⟩, hB₀, fun N hN => ?_⟩
    have h3 : ∃ᶠ n in atTop, ∃ B' ∈ N, ∃ τ, P.IsBundleIso P τ ∧
        L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧ Carries τ (B (φ n)).1 B'.1 :=
      (h2.eventually hN).frequently.mono fun n hn =>
        ⟨_, hn, τ n, (hτ n).1, (hτ n).2, Marking.carries_carriedForm (hτ n).1⟩
    exact hφ.tendsto_atTop.frequently h3

/-- **The kernels are seen for nearby coefficients**, too. -/
theorem eventually_forall_detects (hwθ : IsTransverseCurve (𝓡 3) θ w) (hL : L.IsMarking univ w)
    {T : Set (CylinderDatum A univ w)}
    (h : ∀ B ∈ criticalForms g (combination D c₀) L, Detects g (combination D c₀) L B T) :
    ∀ᶠ c in 𝓝 c₀, ∀ B ∈ criticalForms g (combination D c) L, Detects g (combination D c) L B T := by
  by_contra h'
  obtain ⟨c, hc, hB⟩ := exists_seq_forall_of_frequently (not_eventually.1 h')
  push Not at hB
  choose B hB hB' using hB
  obtain ⟨t, ht⟩ := exists_finite_patches A
  obtain ⟨φ, τ, B₀, hφ, hτ, hB₀, hlim⟩ := exists_criticalLimit_combination g D hwθ hL hc hB
  have hC n := Marking.isConnection_carriedForm (hτ n).1 (hB (φ n)).1
  obtain ⟨n, hn⟩ := (eventually_detects ho hA ht (hc.comp hφ.tendsto_atTop) hC hB₀.1
    (fun ε hε => eventually_isFrameBound_of_tendstoNear hlim hε) (h B₀ hB₀)).exists
  exact hB' _ (hn.of_carries (hτ n).1 (hτ n).2 (Marking.carries_carriedForm (hτ n).1) (hB _).1
    (hC n))

/-- **Finitely many functions see the kernels for all small coefficients.** -/
theorem exists_detecting_combination (hwθ : IsTransverseCurve (𝓡 3) θ w)
    (hL : L.IsMarking univ w) (h0 : ∀ B ∈ criticalForms g [] L, HasNoParallel P B)
    {F : Set (CylinderDatum A univ w)}
    (hF : ∀ B ∈ criticalForms g [] L, ∀ b, P.IsOneForm b →
      (∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0) →
      (∀ D ∈ F, deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) → b = 0) :
    ∃ (N : ℕ) (D : Fin N → CylinderDatum A univ w), (∀ j, D j ∈ F) ∧ ∃ r > 0, ∀ c, ‖c‖ ≤ r →
      ∀ B ∈ criticalForms g (combination D c) L, Detects g (combination D c) L B (range D) := by
  -- the family sees the kernels at the flat connections
  have h1 (B : FrameOneForm A) (hB : B ∈ criticalForms g [] L) : Detects g [] L B F := by
    rintro ⟨γ, b⟩ hu hu0 hT
    obtain rfl : b = 0 := hF B hB b hu.2 (fun i x hx => neg_eq_zero.1 (hu0 i x hx).1) hT
    refine Prod.ext (h0 B hB γ hu.1 fun i x hx μ => ?_) rfl
    have h2 : starTwo g (covCurl B 0) i x μ + InstantonWeb.Perturbation.gradientDeriv [] g L B 0
      i x μ - covDeriv B γ i x μ = 0 := congrFun (hu0 i x hx).2 μ
    simpa [starTwo, covCurl, pderiv, InstantonWeb.Perturbation.gradientDeriv] using h2
  obtain ⟨T, hTF, hfin, hT⟩ := exists_finite_detects ho hA (g := g) (L := L)
    (Fin.elim0 : Fin 0 → CylinderDatum A univ w) 0 hwθ hL h1
  obtain ⟨N, D, -, rfl⟩ := hfin.fin_param
  have h2 (B : FrameOneForm A) (hB : B ∈ criticalForms g (combination D 0) L) :
      Detects g (combination D 0) L B (range D) := by
    have h3 {B : FrameOneForm A} (hB : P.IsConnection B) : (combination D 0).gradient g L B =
        InstantonWeb.Perturbation.gradient [] g L B :=
      (gradient_combination g L D 0 hB).trans (Eq.trans (by simp)
        (gradient_combination g L (Fin.elim0 : Fin 0 → CylinderDatum A univ w) 0 hB).symm)
    refine fun u hu hu0 => hT B ⟨hB.1, fun i x hx => Eq.trans (congrArg (fun v : FrameOneForm A =>
      (starTwo g (curvature B) + v) i x) (h3 hB.1).symm) (hB.2 i x hx)⟩ u hu fun i x hx =>
        ⟨(hu0 i x hx).1, Eq.trans (congrArg (fun v : FrameOneForm A =>
          (starTwo g (covCurl B u.2) + v - covDeriv B u.1) i x) ?_) (hu0 i x hx).2⟩
    refine funext fun i => funext fun x => funext fun μ => congrArg (deriv · 0) (funext fun s => ?_)
    rw [h3 (isConnection_add hB.1 (isOneForm_smul s hu.2))]
    rfl
  obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (eventually_forall_detects ho hA D 0 hwθ hL h2)
  exact ⟨N, D, fun j => hTF (mem_range_self j), r, hr, fun c hc => h3 (by simpa using hc)⟩

end Limits

end FurtherProofs.InstantonKnot
