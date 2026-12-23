/-
Perturbations by twin traces with non-degenerate critical connections on several bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CriticalKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Nondegenerate
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Poincare
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.SystemTerm

/-!
# Non-degenerate critical connections on several bundles

Let the flat connections on finitely many bundles over a closed three-orbifold be irreducible over
the region where the second loops of twin traces lie.  Then some small perturbation by twin traces
makes the critical connections on all these bundles non-degenerate, and they are irreducible over
the region.

## Main results

* `FurtherProofs.Orbifold.TwinBundle.eq_zero_of_hessian`: twin traces detect the kernels of the
  extended Hessians.
* `FurtherProofs.Orbifold.TwinBundle.exists_isRegular`: the perturbation.
-/

open scoped Manifold Quaternion RealInnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart QuaternionBundle

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [ConnectedSpace X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {R : Set X}

/-- Connections which are irreducible over a region have no parallel sections with imaginary
values. -/
theorem QuaternionBundle.IsIrreducibleOver.eq_zero {F : QuaternionBundle T}
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsIrreducibleOver R a) (hR : R.Nonempty)
    (ha : F.IsConnection a) {f : X → ℍ[ℝ]} (hf : F.IsSmooth f) (h0 : ∀ x, (f x).re = 0)
    (hf0 : F.covForm a f = 0) : f = 0 := by
  obtain ⟨x, hx⟩ := hR
  have h1 : f x = 0 := h f (fun x _ => ⟨hf.isSmoothAt x, h0 x, congrFun hf0 x⟩) x hx
  have h2 : (F.recentre ha.1).IsSmooth f := hf
  have h3 := h2.isClopen_norm_sq_eq ((gradient_recentre ha.1 f).trans hf0) 0
  have h4 := h3.eq_univ ⟨x, by simp [h1]⟩
  exact funext fun y => by simpa using h4.superset (Set.mem_univ y)

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **The kernel of the extended Hessian** at a critical connection which is irreducible over a
region is zero if it contains no one-forms which are orthogonal to the gauge orbit. -/
theorem QuaternionBundle.IsIrreducibleOver.eq_zero_of_hessian {F : QuaternionBundle T}
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hi : F.IsIrreducibleOver R a) (hR : R.Nonempty)
    {S : SliceTerm F} (ha : S.IsCritical a) {u : SmoothSection F.imaginaryPairs}
    (hu : S.hessian ha.1 u = 0) (h : F.covDivergence a (fun x => (u x).1.snd) = 0 →
      (fun x => (u x).1.snd) = 0) : u = 0 := by
  obtain ⟨h1, h2⟩ := ha.covForm_eq_zero hu
  have h3 := hi.eq_zero hR ha.1 (isSmooth_imaginaryPairs.1 u.isSmooth).1 (fun x => (u x).2.1) h1
  have h4 := h (funext fun x => (S.hessian_formPair_fst ha.1 (isConnection_snd u) x).symm.trans
    (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.fst) h2))
  exact DFunLike.ext _ _ fun x =>
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrFun h3 x) (congrFun h4 x)))

namespace TwinBundle

/-- **Twin traces detect** the kernel of the extended Hessian at a critical connection which is
irreducible over the region. -/
theorem eq_zero_of_hessian (Y : TwinBundle T e R) (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    {Q : TwinData {y : U | y.1.1 ∈ R} → SliceTerm Y.bundle}
    (hQ : ∀ D, Y.IsTerm [(1, D)] (Q D)) {S : SliceTerm Y.bundle}
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : S.IsCritical a)
    (hi : Y.bundle.IsIrreducibleOver R a)
    {u : SmoothSection Y.bundle.imaginaryPairs} (hu : S.hessian ha.1 u = 0)
    (h1 : ∀ D, ∫ x, ⟪(Q D).toFun a x, (u x).1.snd⟫ ∂T.volume = 0) : u = 0 := by
  refine hi.eq_zero_of_hessian hR0 ha hu fun h2 => by_contra fun h3 => ?_
  obtain ⟨D, hD⟩ := Y.trivialization.exists_deriv_eval_ne_zero hU hR hR' hR0 Y.isSign ha.1 hi
    (isConnection_snd u) h2 h3
  have h4 := (Q D).hasDerivAt_function_pair ha.1 u
  rw [SliceTerm.inner_gradientPair, h1 D] at h4
  refine hD (Eq.trans (congrArg (deriv · 0) (funext fun s => ?_)) h4.deriv)
  rw [(hQ D).function_eq ((ha.1.line (isConnection_snd u)).isConnection s)]
  simp [eval]

/-- **Small perturbations by twin traces** make the critical connections on several bundles
non-degenerate.  The weights are small, by any measure `N` of the data. -/
theorem exists_isRegular (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R)
    (hR0 : R.Nonempty) {ι : Type*} [Finite ι] {Y : ι → TwinBundle T e R}
    (hirr : ∀ i a, (0 : SliceTerm (Y i).bundle).IsCritical a → (Y i).bundle.IsIrreducibleOver R a)
    {ε : ℝ} (hε : 0 < ε) (N : TwinData {y : U | y.1.1 ∈ R} → ℝ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      ∀ i (S : SliceTerm (Y i).bundle), (Y i).IsTerm π S → S.IsRegular ∧
        ∀ a, S.IsCritical a → (Y i).bundle.IsIrreducibleOver R a := by
  choose Q hQ using fun (Z : TwinBundle T e R) (D : TwinData {y : U | y.1.1 ∈ R}) =>
    Z.exists_isTerm [(1, D)]
  choose C hC using exists_norm_toFun_le (T := T) (e := e) (R := R)
  -- finitely many cylinder functions detect the kernels
  obtain ⟨k, D, r, hr, hD⟩ := SliceTerm.exists_finite_detecting_of_family
    (S := fun i => (0 : SliceTerm (Y i).bundle)) (R := fun D i => Q (Y i) D) fun i a ha u hu h1 =>
      (Y i).eq_zero_of_hessian hU hR hR' hR0 (hQ (Y i)) ha (hirr i a ha) hu h1
  -- irreducible connections
  choose ρ hρ hρi using fun i =>
    (Y i).trivialization.exists_forall_isIrreducibleOver hU hR hR' hR0 (hirr i)
  have hle {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r :=
    mem_of_superset (Ioc_mem_nhdsGT hr) fun _ h => h.2
  obtain ⟨δ, ⟨hδε, hδρ⟩, hδ⟩ : ∃ δ : ℝ, (δ ≤ ε ∧ ∀ i, δ ≤ ρ i) ∧ 0 < δ :=
    (((hle hε).and (eventually_all.2 fun i => hle (hρ i))).and self_mem_nhdsWithin).exists
  -- combinations of these functions
  have hfun (Z : TwinBundle T e R) (c : Fin k → ℝ) {S : SliceTerm Z.bundle}
      (hS : Z.IsTerm (List.ofFn fun j => (c j, D j)) S) (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (ha : Z.bundle.IsConnection a) :
      S.function a = (0 : SliceTerm Z.bundle).function a + ∑ j, c j * (Q Z (D j)).function a := by
    simp [hS.function_eq ha, (hQ Z _).function_eq ha, eval, SliceTerm.zero_function, List.map_ofFn,
      List.sum_ofFn]
  let P (i : ι) (c : Fin k → ℝ) : SliceTerm (Y i).bundle :=
    0 + SliceTerm.combination (fun j => Q (Y i) (D j)) c
  have hP (i : ι) (c : Fin k → ℝ) (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (_ : (Y i).bundle.IsConnection a) : (P i c).function a =
        (0 : SliceTerm (Y i).bundle).function a + ∑ j, c j * (Q (Y i) (D j)).function a :=
    congrArg (_ + ·) (SliceTerm.combination_function _ c a)
  have hK : 0 < 1 + ∑ j, (|C (D j)| + |N (D j)|) := by positivity
  obtain ⟨c, hc, hcr⟩ := (Measure.dense_of_ae (ae_all_iff.2 fun i =>
    SliceTerm.ae_hessian_eq_zero (hP i))).exists_mem_open Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self (lt_min hr (div_pos hδ hK))⟩
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ hK] at hcr
  have hsum {f : Fin k → ℝ} (hf : ∀ j, f j ≤ |C (D j)| + |N (D j)|) : ∑ j, |c j| * f j ≤ δ := by
    refine le_trans ?_ hcr.2.le
    rw [mul_add, Finset.mul_sum]
    exact le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm c j) (by positivity)))
  refine ⟨List.ofFn fun j => (c j, D j), ?_, fun i S hS => ⟨fun a ha u hu => ?_, hρi i S
    fun a ha x => ?_⟩⟩
  · rw [List.map_ofFn, List.sum_ofFn]
    exact (hsum fun j => le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _)).trans hδε
  swap
  · rw [SliceTerm.toFun_eq_add_sum (hfun _ c hS) ha, Pi.add_apply, Finset.sum_apply]
    refine (congrArg norm (zero_add _)).trans_le ((norm_sum_le _ _).trans (le_trans ?_ (hδρ i)))
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact hsum fun j => ((hC (D j) _ _ (hQ _ _) a ha x).trans (le_abs_self _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have h1 : S.toFun a = (P i c).toFun a := (SliceTerm.toFun_eq_add_sum (hfun _ c hS) ha.1).trans
    (SliceTerm.toFun_eq_add_sum (hP i c) ha.1).symm
  have h2 : S.hessian ha.1 = (P i c).hessian ha.1 :=
    (SliceTerm.hessian_eq_add_sum (hfun _ c hS) ha.1).trans
      (SliceTerm.hessian_eq_add_sum (hP i c) ha.1).symm
  have h3 : (P i c).IsCritical a := ⟨ha.1, fun j x => h1 ▸ ha.2 j x⟩
  exact hc i a h3 (hD c hcr.1.le i (P i c) (hP i c) a h3) u (h2 ▸ hu)

end TwinBundle

end FurtherProofs.Orbifold
