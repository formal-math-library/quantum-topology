/-
Cylinder functions of twin traces detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GapTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.FlatPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Full
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.ThinTori

/-!
# Detection of one-forms by twin traces

Let a connection be irreducible over the region where the second loops lie.  Then cylinder functions
of twin traces see each one-form which is orthogonal to its gauge orbit.  Connections near the flat
ones are irreducible over the region if the flat ones are.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_deriv_eval_ne_zero`: detection.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_finite_span_eq_top`: near a
  connection finitely many loops are enough.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.isIrreducibleOver_of_span`: a connection
  whose transports span all quaternions is irreducible.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_forall_isIrreducibleOver`:
  critical connections of small perturbations are irreducible.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form alongCurve)
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

/-- **Irreducibility over a region** is a property of classes of connections. -/
theorem QuaternionBundle.IsIrreducibleOver.of_gaugeTransform {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {R : Set X}
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    (h : F.IsIrreducibleOver R (F.gaugeTransform u a)) : F.IsIrreducibleOver R a := by
  intro f hf x hx
  have h0 (x : X) : u x ≠ 0 := ne_zero_of_mem_gaugeGroup hu x
  have h1 := h (fun y => (u y)⁻¹ * f y * u y) (fun y hy => ?_) x hx
  · simpa [h0 x] using h1
  obtain ⟨h1, h2, h3⟩ := hf y hy
  refine ⟨isSmoothAt_mul (isSmoothAt_mul (isSmoothAt_inv (hu.1.isSmoothAt y) (h0 y)) h1)
    (hu.1.isSmoothAt y), ?_, PiLp.ext fun i => ?_⟩
  · have h4 (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
      simp only [Quaternion.re_mul]
      ring
    rw [h4, mul_inv_cancel_left₀ (h0 y), h2]
  · rw [covForm_gaugeTransform (hu.1.isSmoothAt y) (h0 y) h1.isDiffAt, h3]
    simp

/-- An imaginary quaternion which commutes with a spanning set is zero. -/
private theorem eq_zero_of_mul_eq {s : Set ℍ[ℝ]} (hs : Submodule.span ℝ s = ⊤) {p : ℍ[ℝ]}
    (hp : p.re = 0) (h : ∀ q ∈ s, p * q = q * p) : p = 0 := by
  have h1 (q : ℍ[ℝ]) : p * q = q * p := LinearMap.congr_fun
    (LinearMap.ext_on hs (f := LinearMap.mulLeft ℝ p) (g := LinearMap.mulRight ℝ p) h) q
  have h2 (q : ℍ[ℝ]) := congrArg (fun q : ℍ[ℝ] => q.imJ) (h1 q)
  have h3 (q : ℍ[ℝ]) := congrArg (fun q : ℍ[ℝ] => q.imK) (h1 q)
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at h2 h3
  have h4 := h2 ⟨0, 1, 0, 0⟩
  have h5 := h3 ⟨0, 1, 0, 0⟩
  have h6 := h3 ⟨0, 0, 1, 0⟩
  refine QuaternionAlgebra.ext hp ?_ ?_ ?_ <;> simp <;> linarith

/-- The transports along a curve carry a field along which is parallel there. -/
private theorem mul_curveTransport_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A : Form M}
    (hA : InstantonFloer.Closed.IsConnection A) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    {n : M → ℍ[ℝ]} (hn : ∀ t, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n (c t))
    (h : ∀ t i, InstantonFloer.Closed.covDeriv e A n i (c t) = 0) (t : ℝ) :
    n (c t) * curveTransport e A c t = curveTransport e A c t * n (c 0) := by
  have h1 (r : ℝ) : HasDerivAt (fun r => n (c r)) (∑ i, frameSpeed e c r 1 i • e.deriv i n (c r))
      r := by
    refine (((hn r).comp r (hc r)).contDiffAt.differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
    rw [← fderiv_apply_one_eq_deriv]
    exact Manifold.fderiv_comp_eq_sum_coeff e.isFrame ((hc r).mdifferentiableAt (by simp))
      ((hn r).mdifferentiableAt (by simp)) 1
  have h2 (r : ℝ) (i : Fin 3) : e.deriv i n (c r) = n (c r) * A i (c r) - A i (c r) * n (c r) := by
    have h2 := h r i
    rw [InstantonFloer.Closed.covDeriv, Ring.lie_def] at h2
    rw [← sub_eq_zero, ← h2]
    abel
  have h3 := eq_curveTransport_mul e hc hA convex_univ (mem_univ 0)
    (u := fun r => n (c r) * curveTransport e A c r) (fun r _ => by
      refine (((h1 r).mul (hasDerivAt_curveTransport e hc hA r)).congr_deriv ?_).hasDerivWithinAt
      have h3 : ∑ i, frameSpeed e c r 1 i • e.deriv i n (c r) =
          n (c r) * alongCurve e A c r - alongCurve e A c r * n (c r) := by
        simp only [alongCurve_eq_frameSpeed, h2, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [h3]
      noncomm_ring) (mem_univ t)
  simpa [curveTransport_zero e hc hA] using h3

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)}

/-- The part of a region is open. -/
private theorem isOpen_part {R : Set X} (hR : IsOpen R) : IsOpen {y : U | y.1.1 ∈ R} :=
  hR.preimage (isOpenEmbedding_val.continuous.comp continuous_subtype_val)

/-- The transports along a curve depend on the connection with a Lipschitz constant. -/
private theorem exists_norm_curveTransport_sub_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) : ∃ K, 0 ≤ K ∧ ∀ A B : Form M,
      InstantonFloer.Closed.IsConnection A → InstantonFloer.Closed.IsConnection B → ∀ r : ℝ,
        (∀ i x, ‖(A - B) i x‖ ≤ r) → ‖curveTransport e B c 1 - curveTransport e A c 1‖ ≤ K * r := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_alongCurve_le e hc
  refine ⟨K, hK0, fun A B hA hB r hr => ?_⟩
  refine (norm_curveTransport_sub_form_le e hc hA hB zero_le_one).trans ((Real.le_norm_self _).trans
    ((intervalIntegral.norm_integral_le_of_norm_le_const (C := K * r) fun s hs => ?_).trans_eq
      (by simp)))
  rw [uIoc_of_le zero_le_one] at hs
  rw [norm_norm, show alongCurve e A c s - alongCurve e B c s = alongCurve e (A - B) c s by
    simp [alongCurve, smul_sub, Finset.sum_sub_distrib]]
  exact hK _ _ hr s ⟨hs.1.le, hs.2⟩

namespace QuaternionBundle.Trivialization

variable {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
  (V : F.Trivialization e)

/-- **Finitely many loops are enough**: if the transports of a connection round the loops in a set
span all quaternions, then so do those of the connections near it round finitely many loops. -/
theorem exists_finite_span_eq_top {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b)
    {S : Set U} {x : U} (h : Submodule.span ℝ (loopTransports e (V.connection b) S x) = ⊤) :
    ∃ Λ : Set (ℝ → U), Λ.Finite ∧ (∀ c ∈ Λ, IsFlatPath x x c ∧ range c ⊆ S) ∧ ∃ r > 0,
      ∀ a, F.IsConnection a → (∀ y, ‖a y - b y‖ ≤ r) →
        Submodule.span ℝ ((fun c => curveTransport e (V.connection a) c 1) '' Λ) = ⊤ := by
  obtain ⟨s, hs, hs', hli⟩ := exists_linearIndependent ℝ (loopTransports e (V.connection b) S x)
  have := hli.setFinite.fintype
  choose c hc hcR hcs using fun q : s => hs q.2
  choose K hK hKc using fun q : s => exists_norm_curveTransport_sub_le e (hc q).1
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 hli.eventually
  have hK' := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hK q
  refine ⟨range c, finite_range c, forall_mem_range.2 fun q => ⟨hc q, hcR q⟩,
    r / (1 + ∑ q, K q), by positivity, fun a ha hab => ?_⟩
  have h2 := h1 (y := fun q => curveTransport e (V.connection a) (c q) 1) <|
    (dist_pi_lt_iff hr).2 fun q => by
      have h2 := hKc q _ _ (V.isConnection_connection hb) (V.isConnection_connection ha) _
        fun i y => by
          rw [V.connection_sub]
          exact (V.norm_form_le i y).trans ((norm_sub_rev _ _).trans_le (hab y.1.1))
      rw [dist_eq_norm, ← hcs q]
      refine h2.trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm]
      refine mul_lt_mul_of_pos_left ?_ hr
      linarith [Finset.single_le_sum (fun q _ => hK q) (Finset.mem_univ q)]
  rw [← range_comp]
  refine h2.span_eq_top_of_card_eq_finrank' ?_
  rw [← finrank_span_eq_card hli, Subtype.range_coe, hs', h, finrank_top]

variable (hU : IsFull U) {R : Set X} (hR : IsOpen R) (hR' : IsPreconnected R)

include hU hR hR' in
/-- **Connections whose transports round the loops in a region span all quaternions** are
irreducible over it. -/
theorem isIrreducibleOver_of_span {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a)
    {x : U} (hx : x.1.1 ∈ R)
    (h : Submodule.span ℝ (loopTransports e (V.connection a) {y : U | y.1.1 ∈ R} x) = ⊤) :
    F.IsIrreducibleOver R a := by
  intro f hf
  have hA := V.isConnection_connection ha
  set n : U → ℍ[ℝ] := fun y => (V.toFibre y).symm (f y.1.1)
  have hn (y : U) (hy : y.1.1 ∈ R) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n y :=
    V.isSmoothAt_iff.1 (hf _ hy).1
  have hd (y : U) (hy : y.1.1 ∈ R) (i : Fin 3) :
      InstantonFloer.Closed.covDeriv e (V.connection a) n i y = 0 := by
    rw [V.covDeriv_eq (hf _ hy).1, ← norm_le_zero_iff]
    exact (V.norm_form_le i y).trans (by rw [(hf _ hy).2.2, norm_zero])
  have hc {z : U} {c : ℝ → U} (hc : IsFlatPath x z c) (hcR : range c ⊆ {y : U | y.1.1 ∈ R}) :
      n z * curveTransport e (V.connection a) c 1 =
        curveTransport e (V.connection a) c 1 * n x := by
    have h1 := mul_curveTransport_eq e hA hc.1 (fun t => hn _ (hcR ⟨t, rfl⟩))
      (fun t => hd _ (hcR ⟨t, rfl⟩)) 1
    rwa [hc.2.2 1 (by norm_num), hc.2.1 0 (by norm_num)] at h1
  have hre : (n x).re = 0 := by
    have h1 := InstantonKnot.re_apply_of_map_mul (V.isBundleMap.map_mul x) (n x)
    rwa [(V.toFibre x).apply_symm_apply, (hf _ hx).2.1, eq_comm] at h1
  have hx0 : n x = 0 := eq_zero_of_mul_eq h hre <| by
    rintro _ ⟨c, hc', hcR, rfl⟩
    exact hc hc' hcR
  have hy0 (y : U) (hy : y.1.1 ∈ R) : f y.1.1 = 0 := by
    obtain ⟨c, hc', hcR⟩ := exists_isFlatPath_subset e (isOpen_part hR) (hU.isPreconnected hR hR')
      (x := x) (y := y) hx hy
    have h1 := hc hc' hcR
    rw [hx0, mul_zero, mul_eq_zero, or_iff_left (norm_ne_zero_iff.1
      ((norm_curveTransport e hc'.1 hA 1).trans_ne one_ne_zero))] at h1
    exact (V.toFibre y).symm.map_eq_zero_iff.1 h1
  intro z hz
  rw [← norm_eq_zero]
  refine tendsto_nhds_unique_of_frequently_eq (hf z hz).1.continuousAt_norm tendsto_const_nhds ?_
  refine ((mem_closure_iff_frequently.1 (hU.dense z)).and_eventually (hR.mem_nhds hz)).mono ?_
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  rw [hy0 y hy, norm_zero]

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] (hR0 : R.Nonempty)
include V hU hR hR' hR0

/-- **Detection of one-forms** which are orthogonal to the gauge orbit. -/
theorem exists_deriv_eval_ne_zero {χ : (ℝ → U) → ℝ} (hχ : IsSign {y : U | y.1.1 ∈ R} χ)
    {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (hi : F.IsIrreducibleOver R a)
    (hb : F.IsConnection b) (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0) :
    ∃ D : TwinData {y : U | y.1.1 ∈ R},
      deriv (fun s : ℝ => D.eval e χ (V.connection (a + s • b))) 0 ≠ 0 := by
  by_contra! h
  obtain ⟨_, hx, x, rfl⟩ := hU.dense.inter_open_nonempty R hR hR0
  have : PreconnectedSpace U := ⟨by simpa using hU.isPreconnected isOpen_univ isPreconnected_univ⟩
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  have hA := V.isConnection_connection ha
  have hb' := V.isConnection_form hb
  let f : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  obtain ⟨ξ, hξ, -, h1⟩ := exists_covDeriv_eq_of_twin e hA
    (V.span_loopTransports_eq_top hU hR hR' ha hi hx) hb' fun c hc hcR => by
      obtain ⟨D, hD⟩ := exists_seq_twinData e (isOpen_part hR) (c := fun _ : Fin 1 => c)
        (fun _ => hc) (fun _ => hcR) f.contDiff
      have h1 := (hD χ hχ).1 _ _ hA hb'
      simp only [← V.connection_add_smul, h, f.fderiv] at h1
      have h2 : χ (c 1) * loopVariation e twin c (V.connection a) (V.form b) = 0 :=
        tendsto_nhds_unique h1 tendsto_const_nhds
      refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
      rcases hχ.eq_one_or (c 1) with h4 | h4 <;> simp [h4] at h3
  exact hb0 (V.eq_zero_of_covDeriv hU ha hb hd hξ h1)

variable [MeasurableSpace X] [BorelSpace X]

/-- **Critical connections of small perturbations** are irreducible over a region if the flat
connections are. -/
theorem exists_forall_isIrreducibleOver
    (h : ∀ a, (0 : SliceTerm F).IsCritical a → F.IsIrreducibleOver R a) :
    ∃ r > 0, ∀ S : SliceTerm F, (∀ a, F.IsConnection a → ∀ x, ‖S.toFun a x‖ ≤ r) →
      ∀ a, S.IsCritical a → F.IsIrreducibleOver R a := by
  by_contra! hcon
  choose S hS a ha hia using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb, hlim⟩ := (0 : SliceTerm F).exists_isCritical (l := hyperfilter ℕ)
    (fun n => (ha n).1) fun ε hε => by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε
      refine (h0.filter_mono Nat.hyperfilter_le_atTop).mono fun n hn x => ?_
      have h1 : (0 : SliceTerm F).gradient (a n) x = -(S n).toFun (a n) x := PiLp.ext fun i =>
        (add_zero _).trans (eq_neg_of_add_eq_zero_left
          (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
            (((S n).isCritical_iff.1 (ha n)).2 x)))
      rw [h1, norm_neg]
      exact (hS n _ (ha n).1 x).trans hn
  obtain ⟨_, hx, x, rfl⟩ := hU.dense.inter_open_nonempty R hR hR0
  obtain ⟨Λ, -, hΛ, r, hr, h1⟩ := V.exists_finite_span_eq_top hb.1
    (V.span_loopTransports_eq_top hU hR hR' hb.1 (h b hb) hx)
  obtain ⟨n, u, hu, hub⟩ := (hlim r hr).exists
  have hB := (ha n).1.gaugeTransform hu
  refine hia n (.of_gaugeTransform hu (V.isIrreducibleOver_of_span hU hR hR' hB hx
    (top_le_iff.1 ((h1 _ hB hub).ge.trans (Submodule.span_mono ?_)))))
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, (hΛ c hc).1, (hΛ c hc).2, rfl⟩

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
