/-
Twin traces with several signs detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinValues
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Symmetry

/-!
# Twin traces with several signs

The cylinder functions of twin traces depend on signs of the loops in a region.  Take the sum of
such a function over finitely many signs.  These sums detect each one-form which is orthogonal to
the gauge orbit, up to the forms which the differences of the functions for two signs detect.  The
squares of these differences are at most such functions again.

## Main results

* `FurtherProofs.Orbifold.mul_twin_eq_of_eval_eq`: cylinder functions see the twin traces.
* `FurtherProofs.Orbifold.TwinData.exists_eval_eq_sum`: sums over signs.
* `FurtherProofs.Orbifold.TwinData.exists_sq_sub_le`: squares of differences.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_sum_deriv_eval_ne_zero`: sums
  over signs detect one-forms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory TopologicalSpace FarTopology.InstantonClosed
open InstantonFloer.Closed (CylinderData OrientedFrame Form IsConnection)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A smooth function which is one near a point and zero near finitely many others. -/
private theorem exists_contDiff_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : s.Finite) {v : E} (hv : v ∉ s) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ w in 𝓝 v, f w = 1) ∧ ∀ u ∈ s, ∀ᶠ w in 𝓝 u, f w = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hs.isClosed.isOpen_compl.mem_nhds hv)
  let f : ContDiffBump v := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨f, f.contDiff, f.eventuallyEq_one, fun u hu =>
    notMem_tsupport_iff_eventuallyEq.1 fun hu' => h (f.tsupport_eq ▸ hu') hu⟩

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {R : Set M}
  {χ χ' : (ℝ → M) → ℝ} {A B : Form M} {x : M}

/-- **Cylinder functions see the twin traces**, with their signs. -/
theorem mul_twin_eq_of_eval_eq [T2Space M] [SigmaCompactSpace M] (hR : IsOpen R)
    (hχ : IsSign R χ) (hχ' : IsSign R χ') (hA : IsConnection A) (hB : IsConnection B)
    (h : ∀ D : TwinData R, D.eval e χ A = D.eval e χ' B) {c : Fin 2 → ℝ → M}
    (hc : ∀ j, IsFlatPath x x (c j)) (hcR : range (c 1) ⊆ R) :
    χ (c 1) * (twin fun j => curveTransport e A (c j) 1) =
      χ' (c 1) * twin fun j => curveTransport e B (c j) 1 := by
  by_contra hne
  obtain ⟨f, hf, h1, h2⟩ := exists_contDiff_eventually (finite_singleton (fun _ : Fin 1 =>
    χ' (c 1) * twin fun j => curveTransport e B (c j) 1)) (v := fun _ =>
      χ (c 1) * twin fun j => curveTransport e A (c j) 1) fun h3 => hne (congrFun h3 0)
  obtain ⟨D, hD⟩ := exists_seq_twinData e hR (c := fun _ : Fin 1 => c) (fun _ => hc)
    (fun _ => hcR) hf
  obtain ⟨ε, hε, h3⟩ := (hD χ hχ).2.2 A hA h1
  obtain ⟨δ, hδ, h4⟩ := (hD χ' hχ').2.2 B hB (h2 _ rfl)
  obtain ⟨n, h5, h6⟩ := (h3.and h4).exists
  exact one_ne_zero ((h5 A hA (by simp [hε.le])).symm.trans
    ((h (D n)).trans (h6 B hB (by simp [hδ.le]))))

namespace TwinData

variable (D : TwinData R)

/-- The twin traces round the pairs of solid tori. -/
def twins (A : Form M) (y : EuclideanSpace ℝ (Fin 2)) (k : Fin D.l) : ℝ :=
  twin fun j => curveTransport e A (fun τ => D.tori.q (D.pair (k, j)) τ y) (2 * Real.pi)

/-- The loops round a pair of solid tori, carried along a path, as flat loops. -/
theorem exists_isFlatPath (k : Fin D.l) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) {p : ℝ → M}
    (hp : IsFlatPath x (D.tori.q (D.pair (k, 1)) 0 y) p) (hpR : range p ⊆ R) :
    ∃ c : Fin 2 → ℝ → M, (∀ j, IsFlatPath x x (c j)) ∧ range (c 1) ⊆ R ∧
      (∀ χ, IsSign R χ → χ (c 1) = χ fun τ => D.tori.q (D.pair (k, 1)) τ y) ∧
        ∀ A, IsConnection A → (twin fun j => curveTransport e A (c j) 1) = D.twins e A y k := by
  obtain ⟨η, hη, hbase⟩ := D.tori.base_q
  let γ (j : Fin 2) (τ : ℝ) : M := D.tori.q (D.pair (k, j)) τ y
  let φ (t : ℝ) : ℝ := 2 * Real.pi * flatTime t
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul contDiff_flatTime
  have hφ0 {t : ℝ} (ht : t ≤ 1 / 3) : φ t = 0 := by simp [φ, flatTime_early ht]
  have hφ1 {t : ℝ} (ht : 2 / 3 ≤ t) : φ t = 2 * Real.pi := by simp [φ, flatTime_late ht]
  have hγ (j : Fin 2) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (γ j) :=
    (D.tori.contMDiff_q _).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have h0 (j : Fin 2) : γ j 0 = γ 1 0 := hbase _ _ 0 y (by simp [hη.le]) hy
  have h1 (j : Fin 2) : γ j (2 * Real.pi) = γ 1 0 := (D.tori.periodic_q _ y).eq.trans (h0 j)
  have hR : range (γ 1) ⊆ R := range_subset_iff.2 fun τ => D.mem_q k τ y hy
  have h2 (j : Fin 2) : IsFlatPath (γ 1 0) (γ 1 0) (γ j ∘ φ) :=
    ⟨(hγ j).comp hφ.contMDiff, fun t ht => by rw [Function.comp_apply, hφ0 ht, h0],
      fun t ht => by rw [Function.comp_apply, hφ1 ht, h1]⟩
  have h3 (j : Fin 2) := isFlatPath_composite hp (h2 j)
  refine ⟨fun j => composite (composite p (γ j ∘ φ)) fun t => p (1 - t),
    fun j => isFlatPath_composite (h3 j) hp.symm, ?_, fun χ hχ =>
      hχ.eq_of_isFlatPath hp hpR (hγ 1) rfl (h1 1) hR hφ (fun _ => hφ0) fun _ => hφ1,
        fun A hA => ?_⟩
  · rw [range_composite (h3 1) hp.symm, range_composite hp (h2 1)]
    exact union_subset (union_subset hpR ((range_comp_subset_range φ _).trans hR))
      ((range_comp_subset_range (fun t => 1 - t) p).trans hpR)
  · have h4 (j : Fin 2) : curveTransport e A (γ j ∘ φ) 1 =
        curveTransport e A (γ j) (2 * Real.pi) := by
      rw [curveTransport_comp e (hγ j) hA hφ, hφ0 (t := 0) (by norm_num),
        hφ1 (t := 1) (by norm_num), curveTransport_zero e (hγ j) hA, star_one, mul_one]
    refine Eq.trans (congrArg twin (funext fun j => ?_))
      (twin_conj (g := star (curveTransport e A p 1))
        ((norm_star _).trans (norm_curveTransport e hp.1 hA 1))
          fun j => curveTransport e A (γ j) (2 * Real.pi))
    rw [curveTransport_composite e (h3 j) hp.symm hA, curveTransport_composite e hp (h2 j) hA,
      (hp.symm_transport e hA hA).1, h4, star_star, mul_assoc]

/-- The twin traces depend continuously on the point of the disc. -/
private theorem continuous_twins (hA : IsConnection A) : Continuous (D.twins e A) := by
  have h := (continuous_discData e D.tori hA hA).fst
  exact continuous_pi fun k => contDiff_twin.continuous.comp (continuous_pi fun j =>
    (continuous_apply (D.pair (k, j))).comp h)

/-- Cylinder functions of twin traces are integrals over the disc. -/
private theorem eval_eq_integral (hA : IsConnection A) {f : (Fin D.l → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (χ : (ℝ → M) → ℝ) :
    TwinData.eval e { D with f, contDiff_f := hf } χ A = ∫ y, f (fun k =>
      χ (fun τ => D.tori.q (D.pair (k, 1)) τ 0) * D.twins e A y k) * D.tori.μ y := by
  rw [TwinData.eval, CylinderData.eval_eq_loopHolonomy e _ 0 hA]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [(loopHolonomy_eq e _ hA hA y).1]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- Products of continuous functions and the density are integrable. -/
private theorem integrable_mul_μ {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    Integrable fun y => f y * D.tori.μ y := by
  obtain ⟨r, hr, h⟩ := D.tori.support_μ
  exact (hf.mul D.tori.contDiff_μ.continuous).integrable_of_hasCompactSupport
    (.intro (isCompact_closedBall 0 r) fun y hy => mul_eq_zero_of_right _
      (h y (not_le.1 (mt mem_closedBall_zero_iff.2 hy)).le))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The square of a mean is at most the mean of the squares. -/
private theorem sq_integral_mul_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    (∫ y, f y * D.tori.μ y) ^ 2 ≤ ∫ y, f y ^ 2 * D.tori.μ y := by
  set m := ∫ y, f y * D.tori.μ y
  have h1 : 0 ≤ ∫ y, (f y - m) ^ 2 * D.tori.μ y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (D.tori.nonneg_μ y)
  have h2 (y) : (f y - m) ^ 2 * D.tori.μ y =
      f y ^ 2 * D.tori.μ y - 2 * m * (f y * D.tori.μ y) + m ^ 2 * D.tori.μ y := by ring
  have h3 := D.integrable_mul_μ (hf.fun_pow 2)
  have h4 := (D.integrable_mul_μ hf).const_mul (2 * m)
  have h5 : Integrable fun y => f y ^ 2 * D.tori.μ y - 2 * m * (f y * D.tori.μ y) := h3.sub h4
  simp only [h2] at h1
  rw [integral_add h5 (D.integrable_mul_μ continuous_const), integral_sub h3 h4,
    integral_const_mul, integral_const_mul, D.tori.integral_μ, mul_one] at h1
  nlinarith

/-- **Sums over signs** of cylinder functions of twin traces are such functions. -/
theorem exists_eval_eq_sum {ι : Type*} [Fintype ι] (χ : ι → (ℝ → M) → ℝ) :
    ∃ D' : TwinData R, ∀ ψ A, IsConnection A →
      D'.eval e ψ A = ∑ i, D.eval e (ψ * χ i) A := by
  refine ⟨{ D with
    f v := ∑ i, D.f fun k => χ i (fun τ => D.tori.q (D.pair (k, 1)) τ 0) * v k
    contDiff_f := ContDiff.sum fun i _ => D.contDiff_f.comp
      (contDiff_pi.2 fun k => contDiff_const.mul (contDiff_apply ℝ ℝ k)) }, fun ψ A hA => ?_⟩
  rw [eval_eq_integral, Finset.sum_congr rfl fun i _ =>
    D.eval_eq_integral e hA D.contDiff_f (ψ * χ i), ← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun y => (Finset.sum_mul ..).trans
      (Finset.sum_congr rfl fun i _ => congrArg (fun v => D.f v * D.tori.μ y) (funext fun k => ?_)))
    rw [Pi.mul_apply, mul_left_comm, mul_assoc]
  · exact fun i _ => D.integrable_mul_μ (D.contDiff_f.continuous.comp (continuous_pi fun k =>
      continuous_const.mul ((continuous_apply k).comp (D.continuous_twins e hA))))
  · exact hA

/-- **Squares of differences** of cylinder functions of twin traces for two signs are at most such
functions, which vanish at the connections which do not tell the signs apart. -/
theorem exists_sq_sub_le [T2Space M] [SigmaCompactSpace M] (hR : IsOpen R) (hχ : IsSign R χ)
    (hχ' : IsSign R χ') : ∃ D' : TwinData R, ∀ A, IsConnection A → (∀ ψ, 0 ≤ D'.eval e ψ A) ∧
      (D.eval e χ A - D.eval e χ' A) ^ 2 ≤ D'.eval e χ A ∧
        ((∀ D : TwinData R, D.eval e χ A = D.eval e χ' A) → ∀ ψ, D'.eval e ψ A = 0) := by
  let ε (k : Fin D.l) : ℝ := χ (fun τ => D.tori.q (D.pair (k, 1)) τ 0) *
    χ' fun τ => D.tori.q (D.pair (k, 1)) τ 0
  refine ⟨{ D with
    f v := (D.f v - D.f fun k => ε k * v k) ^ 2
    contDiff_f := (D.contDiff_f.sub (D.contDiff_f.comp
      (contDiff_pi.2 fun k => contDiff_const.mul (contDiff_apply ℝ ℝ k)))).pow 2 }, fun A hA => ?_⟩
  have hc (χ : (ℝ → M) → ℝ) : Continuous fun y => D.f fun k =>
      χ (fun τ => D.tori.q (D.pair (k, 1)) τ 0) * D.twins e A y k :=
    D.contDiff_f.continuous.comp (continuous_pi fun k =>
      continuous_const.mul ((continuous_apply k).comp (D.continuous_twins e hA)))
  simp only [D.eval_eq_integral e hA]
  refine ⟨fun ψ => integral_nonneg fun y => mul_nonneg (sq_nonneg _) (D.tori.nonneg_μ y), ?_,
    fun h ψ => integral_eq_zero_of_ae (.of_forall fun y => ?_)⟩
  · rw [← integral_sub (D.integrable_mul_μ (hc χ)) (D.integrable_mul_μ (hc χ'))]
    simp only [← sub_mul]
    refine (D.sq_integral_mul_le ((hc χ).sub (hc χ'))).trans_eq
      (integral_congr_ae (.of_forall fun y => ?_))
    refine congrArg (fun v => (D.f _ - D.f v) ^ 2 * D.tori.μ y) (funext fun k => ?_)
    rcases hχ.eq_one_or fun τ => D.tori.q (D.pair (k, 1)) τ 0 with h | h <;> simp [ε, h]
  · obtain ⟨r, hr, hμ⟩ := D.tori.support_μ
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · refine mul_eq_zero_of_left (sq_eq_zero_iff.2 (sub_eq_zero.2 (congrArg D.f
        (funext fun k => ?_)))) _
      obtain ⟨c, hc, hcR, h1, h2⟩ := D.exists_isFlatPath e k hy (p := fun _ => _)
        ⟨contMDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
        (range_subset_iff.2 fun _ => D.mem_q k 0 y hy)
      have h3 := mul_twin_eq_of_eval_eq e hR hχ hχ' hA hA h hc hcR
      have h4 {χ : (ℝ → M) → ℝ} (hχ : IsSign R χ) := (h1 χ hχ).trans (hχ.apply_eq_core
        (D.tori.contMDiff_q _) (fun y => (D.tori.periodic_q _ y).eq) (D.mem_q k) hy)
      rw [h4 hχ, h4 hχ', h2 A hA] at h3
      have h5 := mul_self_eq_one_iff.2 (hχ'.eq_one_or fun τ => D.tori.q (D.pair (k, 1)) τ 0)
      dsimp only [ε]
      linear_combination -ψ (fun τ => D.tori.q (D.pair (k, 1)) τ 0) *
        χ' (fun τ => D.tori.q (D.pair (k, 1)) τ 0) * h3 -
          ψ (fun τ => D.tori.q (D.pair (k, 1)) τ 0) * D.twins e A y k * h5
    · exact mul_eq_zero_of_right _ (hμ y (hr.le.trans hy.le))

end TwinData

end Manifold

open RegularPart

namespace QuaternionBundle.Trivialization

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [T2Space X] [CompactSpace X]
  [ConnectedSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}

/-- **Sums over signs detect one-forms** which are orthogonal to the gauge orbit, up to those which
the differences for two signs detect. -/
theorem exists_sum_deriv_eval_ne_zero (V : F.Trivialization e) (hU : IsFull U) {R : Set X}
    (hR : IsOpen R) (hR' : IsPreconnected R) (hR0 : R.Nonempty) {ι : Type*} [Fintype ι]
    {χ : ι → (ℝ → U) → ℝ} (hχ : ∀ i, IsSign {y : U | y.1.1 ∈ R} (χ i)) (i₀ : ι)
    {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (hi : F.IsIrreducibleOver R a)
    (hb : F.IsConnection b) (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0)
    (h : ∀ i, (∀ D : TwinData {y : U | y.1.1 ∈ R},
      D.eval e (χ i) (V.connection a) = D.eval e (χ i₀) (V.connection a)) →
        ∀ D : TwinData {y : U | y.1.1 ∈ R},
          deriv (fun s : ℝ => D.eval e (χ i) (V.connection (a + s • b))) 0 =
            deriv (fun s : ℝ => D.eval e (χ i₀) (V.connection (a + s • b))) 0) :
    ∃ D : TwinData {y : U | y.1.1 ∈ R},
      ∑ i, deriv (fun s : ℝ => D.eval e (χ i) (V.connection (a + s • b))) 0 ≠ 0 := by
  classical
  by_contra! h0
  obtain ⟨_, hx, x, rfl⟩ := hU.dense.inter_open_nonempty R hR hR0
  have : PreconnectedSpace U := ⟨by simpa using hU.isPreconnected isOpen_univ isPreconnected_univ⟩
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  have hRU : IsOpen {y : U | y.1.1 ∈ R} := hR.preimage (by fun_prop)
  have hA := V.isConnection_connection ha
  have hb' := V.isConnection_form hb
  obtain ⟨ξ, hξ, -, h1⟩ := exists_covDeriv_eq_of_twin e hA
    (V.span_loopTransports_eq_top hU hR hR' ha hi hx) hb' fun c hc hcR => by
      by_contra hne
      let S : Set ι := {i | ∀ D : TwinData {y : U | y.1.1 ∈ R},
        D.eval e (χ i) (V.connection a) = D.eval e (χ i₀) (V.connection a)}
      -- loops which tell the signs apart
      have h1 (i : ι) : ∃ d : Fin 2 → ℝ → U, ((∀ j, IsFlatPath x x (d j)) ∧
          range (d 1) ⊆ {y : U | y.1.1 ∈ R}) ∧ (i ∈ S → d = c) ∧
            (i ∉ S → χ i (d 1) * (twin fun j => curveTransport e (V.connection a) (d j) 1) ≠
              χ i₀ (d 1) * twin fun j => curveTransport e (V.connection a) (d j) 1) := by
        by_cases h2 : i ∈ S
        · exact ⟨c, ⟨hc, hcR⟩, fun _ => rfl, fun h3 => absurd h2 h3⟩
        · by_contra! h3
          refine h2 fun D => D.eval_eq e hA hA (hχ i) (hχ i₀) fun k y hy => ?_
          obtain ⟨p, hp, hpR⟩ := exists_isFlatPath_subset e hRU (hU.isPreconnected hR hR') hx
            (D.mem_q k 0 y hy)
          obtain ⟨d, hd, hdR, h4, h5⟩ := D.exists_isFlatPath e k hy hp hpR
          have h6 := (h3 d ⟨hd, hdR⟩ fun h => absurd h h2).2
          rwa [h4 _ (hχ i), h4 _ (hχ i₀), h5 _ hA] at h6
      choose d hd hdc hdi using h1
      let σ := Fintype.equivFin ι
      let w (i : ι) (k : Fin (Fintype.card ι)) : ℝ := χ i (d (σ.symm k) 1) *
        twin fun j => curveTransport e (V.connection a) (d (σ.symm k) j) 1
      obtain ⟨f, hf, hf1, hf0⟩ := exists_contDiff_eventually (toFinite (w '' Sᶜ)) (v := w i₀) <| by
        rintro ⟨i, hi, h2⟩
        exact hdi i hi (by simpa [w] using congrFun h2 (σ i))
      obtain ⟨D, hD⟩ := exists_seq_twinData e hRU (c := fun k => d (σ.symm k)) (fun k => (hd _).1)
        (fun k => (hd _).2) (hf.mul (contDiff_apply ℝ ℝ (σ i₀)))
      have h2 := tendsto_finsetSum Finset.univ fun i _ => (hD (χ i) (hχ i)).1 _ _ hA hb'
      simp only [← V.connection_add_smul, h0] at h2
      have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
      -- the signs of the pair `c`
      let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      obtain ⟨Q, hQ⟩ := exists_seq_twinData e hRU (c := fun _ : Fin 1 => c) (fun _ => hc)
        (fun _ => hcR) L.contDiff
      have h4 (i : ι) := (hQ (χ i) (hχ i)).1 _ _ hA hb'
      simp only [← V.connection_add_smul, L.fderiv] at h4
      have h5 (i : ι) : fderiv ℝ (fun v => f v * v (σ i₀)) (w i) (fun k => χ i (d (σ.symm k) 1) *
          loopVariation e twin (d (σ.symm k)) (V.connection a) (V.form b)) = if i ∈ S then
            χ i₀ (c 1) * loopVariation e twin c (V.connection a) (V.form b) else 0 := by
        split_ifs with hi
        · have h6 : w i = w i₀ := funext fun k =>
            mul_twin_eq_of_eval_eq e hRU (hχ i) (hχ i₀) hA hA hi (hd _).1 (hd _).2
          have h7 : (fun v => f v * v (σ i₀)) =ᶠ[𝓝 (w i)]
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (σ i₀) := by
            filter_upwards [h6 ▸ hf1] with v hv
            simp [hv]
          rw [h7.fderiv_eq, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply,
            σ.symm_apply_apply, hdc i₀ fun _ => rfl]
          exact tendsto_nhds_unique (h4 i) ((h4 i₀).congr fun n => (h i hi (Q n)).symm)
        · have h7 : (fun v => f v * v (σ i₀)) =ᶠ[𝓝 (w i)] fun _ => 0 :=
            (hf0 _ (mem_image_of_mem w hi)).mono fun v hv => by simp [hv]
          rw [h7.fderiv_eq, fderiv_const_apply, zero_apply]
      rw [← Finset.sum_congr rfl fun i _ => (h5 i).symm, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, nsmul_eq_mul] at h3
      have h6 : i₀ ∈ Finset.univ.filter (· ∈ S) := by simp [S]
      rcases (hχ i₀).eq_one_or (c 1) with h7 | h7 <;>
        simp [h7, hne, Finset.card_ne_zero_of_mem h6] at h3
  exact hb0 (V.eq_zero_of_covDeriv hU ha hb hd hξ h1)

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
