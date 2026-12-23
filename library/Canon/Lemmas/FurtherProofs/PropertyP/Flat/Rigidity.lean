/-
Connections with a parallel frame which does not leave its class along a one-form.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelLine

/-!
# Rigidity

Let the connection `A` on a closed framed manifold have a parallel frame, and let `n` be a parallel
function with square `-1`.  If the real one-form `β` has no divergence and all connections
`A + s β n` are equivalent to `A`, then `β = 0`: the gauge transformations turn at the rate `s β`,
so the integral of the square of `β` against them vanishes, and they are nearly parallel for
small `s`.

## Main results

* `FurtherProofs.PropertyP.eq_zero_of_forall_add_smul`: rigidity along one parallel function.
* `FurtherProofs.PropertyP.exists_isUnitPair`: the parallel frame of a twisted connection which is
  equivalent to its pull-backs by the group of the twist.
* `FurtherProofs.PropertyP.IsParallelFunction.eq_zero`: such connections are irreducible.
* `FurtherProofs.PropertyP.eq_zero_of_isGaugeEquivalent`: their rigidity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {v : M → ℍ[ℝ]}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]

/-- A one-form without divergence is orthogonal to the differentials. -/
theorem integral_sum_mul_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {β : ι → M → ℝ}
    (hβ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (β i))
    (hdiv : ∀ x, ∑ i, (frameDeriv e i (β i) x + frameDivergence he i x * β i x) = 0) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) : ∫ x, ∑ i, β i x * frameDeriv e i f x ∂frameVolume e = 0 := by
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => β i x * f x := fun i =>
    contDiff_mul.comp_contMDiff ((hβ i).prodMk_space hf)
  have h2 : ∀ x, ∑ i, β i x * frameDeriv e i f x = ∑ i, (frameDeriv e i (fun x => β i x * f x) x +
      frameDivergence he i x • (β i x * f x)) := fun x => by
    have h3 : ∀ i, frameDeriv e i (fun x => β i x * f x) x +
        frameDivergence he i x • (β i x * f x) = β i x * frameDeriv e i f x +
          (frameDeriv e i (β i) x + frameDivergence he i x * β i x) * f x := fun i => by
      rw [frameDeriv_fun_mul e i ((hβ i).mdifferentiable (by simp) x)
        (hf.mdifferentiable (by simp) x), smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib, ← Finset.sum_mul, hdiv,
      zero_mul, add_zero]
  simp_rw [h2]
  rw [integral_finsetSum _ fun i _ => integrable_frameDeriv_add_frameDivergence_smul he i
    ((h1 i).of_le (by simp)) (HasCompactSupport.of_compactSpace _)]
  exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul he i
    ((h1 i).of_le (by simp)) (HasCompactSupport.of_compactSpace _)

/-- **Rigidity.** -/
theorem eq_zero_of_forall_add_smul [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i x, (A i x).re = 0) {n : M → ℍ[ℝ]} (hn : IsParallelFunction e A n)
    (hn1 : ∀ x, n x * n x = -1) {x₀ : M}
    (hpar : ∀ c : ℍ[ℝ], ∃ v, IsParallelFunction e A v ∧ v x₀ = c) {β : ι → M → ℝ}
    (hβ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (β i))
    (hdiv : ∀ x, ∑ i, (frameDeriv e i (β i) x + frameDivergence he i x * β i x) = 0)
    (h : ∀ s : ℝ, ∃ u : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
      ∀ i x, frameDeriv e i u x = u x * A i x - A i x * u x + (s * β i x) • (u x * n x))
    (i : ι) (x : M) : β i x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  choose u hu hu1 hud using fun m : ℕ => h (1 / (m + 1))
  choose v hv hv0 using fun m : ℕ => hpar (star (u m x₀))
  have hs : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  let S : M → ℝ := fun x => ∑ i, β i x ^ 2
  have hS : Continuous S := continuous_finsetSum _ fun i _ => (hβ i).continuous.pow 2
  let F : ℕ → M → ℝ := fun m x => (u m x * v m x).re
  have hF : ∀ m, ContMDiff I 𝓘(ℝ) ∞ (F m) := fun m =>
    realPart.contMDiff.comp (contDiff_mul.comp_contMDiff ((hu m).prodMk_space (hv m).contMDiff))
  -- the integrals
  have hint : ∀ m, ∫ x, S x * F m x ∂frameVolume e = 0 := fun m => by
    have hnv := hn.mul (hv m)
    have h1 := integral_sum_mul_frameDeriv he hβ hdiv (f := fun x => (u m x * (n x * v m x)).re)
      (realPart.contMDiff.comp (contDiff_mul.comp_contMDiff ((hu m).prodMk_space hnv.contMDiff)))
    have h2 : ∀ x, ∑ i, β i x * frameDeriv e i (fun x => (u m x * (n x * v m x)).re) x =
        -(1 / (m + 1)) * (S x * F m x) := fun x => by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hnv.frameDeriv_re_mul ((hu m).mdifferentiable (by simp) x) (hud m i x), smul_mul_assoc,
        Quaternion.re_smul, show u m x * n x * (n x * v m x) = u m x * (n x * n x) * v m x by
          noncomm_ring, hn1, mul_neg_one, neg_mul, Quaternion.re_neg, smul_eq_mul]
      ring
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (hs m).ne')
  -- the norms
  have hn2 : ∀ x, ‖n x‖ = 1 := fun x => by
    have h1 := congrArg norm (hn1 x)
    rw [norm_mul, norm_neg, norm_one] at h1
    exact (mul_self_eq_one_iff.1 h1).resolve_right fun h2 => by linarith [norm_nonneg (n x)]
  have hv1 : ∀ m x, ‖v m x‖ = 1 := fun m x => by
    rw [(hv m).norm_eq he hA x x₀, hv0, norm_star, hu1]
  have hF1 : ∀ m x, ‖F m x‖ ≤ 1 := fun m x => (abs_re_le_norm _).trans_eq (by
    rw [norm_mul, hu1, hv1, one_mul])
  -- the limit
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hβS : ∀ i x, β i x ^ 2 ≤ S x := fun i x =>
    Finset.single_le_sum (f := fun i => β i x ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  have hlim : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 1) := fun x => by
    obtain ⟨C, hC⟩ := exists_norm_sub_le he x x₀
    have h1 : ∀ m, ‖F m x - 1‖ ≤ C * (1 + B) * (1 / (m + 1)) := fun m => by
      have h2 : F m x₀ = 1 := by
        show (u m x₀ * v m x₀).re = 1
        rw [hv0, Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self,
          hu1, one_mul]
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x (mem_univ x))
      have h3 := hC (F m) (1 / (m + 1) * (1 + B)) (mul_nonneg (hs m).le (by linarith))
        ((hF m).mdifferentiable (by simp)) fun i y => ?_
      · rw [h2] at h3
        exact h3.trans_eq (by ring)
      · rw [(hv m).frameDeriv_re_mul ((hu m).mdifferentiable (by simp) y) (hud m i y)]
        refine (abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_smul, norm_mul (u m y), hu1, hn2, hv1, mul_one, mul_one, mul_one,
          norm_mul, Real.norm_of_nonneg (hs m).le]
        refine mul_le_mul_of_nonneg_left ?_ (hs m).le
        have h4 := (le_abs_self _).trans (hB y (mem_univ y))
        rw [Real.norm_eq_abs]
        nlinarith [hβS i y, sq_abs (β i y), sq_nonneg (|β i y| - 1), abs_nonneg (β i y)]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) h1 ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C * (1 + B))
  have h1 : Tendsto (fun m => ∫ x, S x * F m x ∂frameVolume e) atTop
      (𝓝 (∫ x, S x * 1 ∂frameVolume e)) :=
    tendsto_integral_of_dominated_convergence S
      (fun m => (hS.mul (hF m).continuous).aestronglyMeasurable)
      (hS.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun m => Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (hS0 x)]
        exact mul_le_of_le_one_right (hS0 x) (hF1 m x))
      (Eventually.of_forall fun x => (hlim x).const_mul _)
  simp only [hint, mul_one] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg hS0 (hS.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).1 (tendsto_nhds_unique h1 tendsto_const_nhds)
  have h3 := congrFun ((hS.ae_eq_iff_eq (frameVolume e) continuous_zero).1 h2) x
  have h4 := hβS i x
  rw [h3] at h4
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {a : ι → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The quaternions of a commutative group commute up to signs. -/
theorem IsTwist.exists_mul_eq_smul (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k) (k l : G) :
    ∃ ε : ℝ, q l * q k = ε • (q k * q l) := by
  rcases ht.mul l k with h3 | h3 <;> rcases ht.mul k l with h4 | h4 <;> rw [hG, h4] at h3
  · exact ⟨1, by rw [one_smul, h3]⟩
  · exact ⟨-1, by rw [neg_one_smul, h3]⟩
  · exact ⟨-1, by rw [neg_one_smul, h3, neg_neg]⟩
  · exact ⟨1, by rw [one_smul, neg_injective h3]⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The conjugations by the quaternions of a commutative group commute. -/
theorem IsTwist.conj_comm (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k) (k l : G)
    (w : ℍ[ℝ]) : (q k)⁻¹ * (q l * w * (q l)⁻¹) * q k = q l * ((q k)⁻¹ * w * q k) * (q l)⁻¹ := by
  obtain ⟨ε, hε⟩ := ht.exists_mul_eq_smul hG k l
  have hk := ht.ne_zero k
  have hl := ht.ne_zero l
  have h1 : (q k)⁻¹ * q l = ε • (q l * (q k)⁻¹) := by
    have h := congrArg (fun w => (q k)⁻¹ * w * (q k)⁻¹) hε
    simpa only [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_inv_cancel₀ hk, mul_one,
      inv_mul_cancel_left₀ hk] using h
  have h2 : q k * (q l)⁻¹ = ε • ((q l)⁻¹ * q k) := by
    have h := congrArg (fun w => (q l)⁻¹ * w * (q l)⁻¹) hε
    simpa only [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_inv_cancel₀ hl, mul_one,
      inv_mul_cancel_left₀ hl] using h
  calc (q k)⁻¹ * (q l * w * (q l)⁻¹) * q k = (q k)⁻¹ * q l * w * ((q l)⁻¹ * q k) := by
        simp only [mul_assoc]
    _ = q l * (q k)⁻¹ * w * (q k * (q l)⁻¹) := by
        rw [h1, h2]
        simp only [mul_smul_comm, smul_mul_assoc]
    _ = _ := by simp only [mul_assoc]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The pull-backs of twisted functions under a commutative group are twisted. -/
theorem IsTwisted.conj (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k) (hv : IsTwisted q v)
    (k : G) : IsTwisted q fun x => (q k)⁻¹ * v x * q k := fun l x => by
  beta_reduce
  rw [hv, ht.conj_comm hG]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] in
/-- **The parallel frame.**  A connection which is equivalent to its pull-backs under a commutative
group in which two quaternions anticommute has two anticommuting parallel functions. -/
theorem exists_isUnitPair [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hG : ∀ k l : G, k * l = l * k) {g h : G} (hq : q g * q h = -(q h * q g))
    (h₁ : ∀ k, IsGaugeEquivalent e q A fun i x => (q k)⁻¹ * A i x * q k) :
    ∃ (ε δ : G → ℝ) (n m : M → ℍ[ℝ]), IsParallelLine e A q ε n ∧ IsParallelLine e A q δ m ∧
      (∀ x, IsUnitPair ![n x, m x]) ∧ ε g = 1 ∧ ε h = -1 ∧ δ g = -1 := by
  choose ε hε using ht.exists_mul_eq_smul hG
  have hval : ∀ {k l : G} {c : ℝ}, q l * q k = c • (q k * q l) → ε k l = c := fun {k l c} h3 =>
    smul_left_injective ℝ (mul_ne_zero (ht.ne_zero k) (ht.ne_zero l)) ((hε k l).symm.trans h3)
  have egh : ε g h = -1 := hval (by rw [hq, neg_one_smul, neg_neg])
  have ehg : ε h g = -1 := hval (by rw [hq, neg_one_smul])
  have egg : ε g g = 1 := hval (one_smul ℝ _).symm
  obtain ⟨n, hn⟩ := exists_isParallelLine he ht (h₁ g) (hε g) egh
  obtain ⟨m, hm⟩ := exists_isParallelLine he ht (h₁ h) (hε h) ehg
  refine ⟨ε g, ε h, n, m, hn, hm, fun x => ⟨fun k => ?_, hn.anticommute he ht hm (g := g)
    (by rw [egg, ehg, one_mul]) x⟩, egg, egh, ehg⟩
  fin_cases k
  exacts [hn.mul_self x, hm.mul_self x]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] in
/-- Such a connection is irreducible: it has no parallel sections. -/
theorem IsParallelFunction.eq_zero [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k) {g h : G} (hq : q g * q h = -(q h * q g))
    (h₁ : ∀ k, IsGaugeEquivalent e q A fun i x => (q k)⁻¹ * A i x * q k)
    (hv : IsParallelFunction e A v) (hre : ∀ x, (v x).re = 0) (hvt : IsTwisted q v) : v = 0 := by
  obtain ⟨ε, δ, n, m, hn, hm, hnm, εg, εh, δg⟩ := exists_isUnitPair he ht hG hq h₁
  have key : ∀ {ε : G → ℝ} {w : M → ℍ[ℝ]} {k : G}, IsParallelLine e A q ε w → ε k = -1 →
      ∀ x, (v x * w x).re = 0 := fun {ε w k} hw hk x => by
    have h1 := (hv.mul hw.isParallelFunction).re_eq he (k • x) x
    have h2 : q k * v x * (q k)⁻¹ * (q k * w x * (q k)⁻¹) = q k * (v x * w x) * (q k)⁻¹ := by
      calc _ = q k * v x * ((q k)⁻¹ * q k) * w x * (q k)⁻¹ := by noncomm_ring
        _ = _ := by
          rw [inv_mul_cancel₀ (ht.ne_zero k)]
          noncomm_ring
    simp only [hvt k x, hw.smul_eq, hk, mul_smul_comm, h2] at h1
    rw [Quaternion.re_smul, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero k), one_mul,
      smul_eq_mul] at h1
    linarith
  funext x
  have h3 := key hn εh x
  have h4 := key hm δg x
  have h5 := key (hn.mul ht hm fun x => (hnm x).2) (k := g) (by rw [εg, δg, one_mul]) x
  rw [(hnm x).eq_sum (v x)]
  show (v x).re • 1 - (v x * n x).re • n x - (v x * m x).re • m x -
    (v x * (n x * m x)).re • (n x * m x) = 0
  rw [hre, h3, h4, h5]
  simp

/-- **Rigid connections have no harmonic forms.**  Let the connection `A` be equivalent to its
pull-backs under a commutative group in which two quaternions anticommute.  A twisted one-form `a`
without covariant divergence vanishes, if adding the part of `s a` along a parallel function to `A`
does not change the class of `A`. -/
theorem eq_zero_of_isGaugeEquivalent [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hA : IsConnection I q A) (hG : ∀ k l : G, k * l = l * k) {g h : G}
    (hq : q g * q h = -(q h * q g))
    (h₁ : ∀ k, IsGaugeEquivalent e q A fun i x => (q k)⁻¹ * A i x * q k)
    (ha : IsConnection I q a) (hdiv : ∀ x, covDivergence he A a x = 0)
    (h₂ : ∀ (ε : G → ℝ) (n : M → ℍ[ℝ]), IsParallelLine e A q ε n → ε g = -1 ∨ ε h = -1 →
      ∀ s : ℝ, IsGaugeEquivalent e q A (A + s • partAlong n a)) : a = 0 := by
  obtain ⟨ε, δ, n, m, hn, hm, hnm, εg, εh, δg⟩ := exists_isUnitPair he ht hG hq h₁
  have hA0 : ∀ i x, (A i x).re = 0 := fun i => (hA i).2.1
  have hl := hn.mul ht hm fun x => (hnm x).2
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hpar : ∀ c : ℍ[ℝ], ∃ v, IsParallelFunction e A v ∧ v x₀ = c := fun c => by
    refine ⟨_, (((IsParallelFunction.one.smul c.re).add (hn.isParallelFunction.smul
      (-(c * n x₀).re))).add (hm.isParallelFunction.smul (-(c * m x₀).re))).add
        (hl.isParallelFunction.smul (-(c * (n x₀ * m x₀)).re)), ?_⟩
    conv_rhs => rw [(hnm x₀).eq_sum c]
    simp only [neg_smul, ← sub_eq_add_neg]
    rfl
  have key : ∀ {ε' : G → ℝ} {v : M → ℍ[ℝ]}, IsParallelLine e A q ε' v → ε' g = -1 ∨ ε' h = -1 →
      ∀ i x, (a i x * v x).re = 0 := fun {ε' v} hv hε' => by
    refine eq_zero_of_forall_add_smul he hA0 hv.isParallelFunction hv.mul_self hpar (fun i =>
      realPart.contMDiff.comp (contDiff_mul.comp_contMDiff
        ((ha i).1.prodMk_space hv.isParallelFunction.contMDiff))) (fun x => ?_) fun s => ?_
    · rw [hv.isParallelFunction.sum_frameDeriv_re_form he fun i => (ha i).1, hdiv, zero_mul,
        Quaternion.re_zero]
    · obtain ⟨u, hu, huA⟩ := h₂ ε' v hv hε' s
      refine ⟨u, hu.1, hu.2.1, fun i x => ?_⟩
      have h3 : (u x)⁻¹ * A i x * u x + (u x)⁻¹ * frameDeriv e i u x =
          A i x + (s * (a i x * v x).re) • v x := by
        rw [← smul_smul]
        exact congrFun (congrFun huA i) x
      have h4 := congrArg (u x * ·) h3
      simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul,
        mul_smul_comm] at h4
      rw [← eq_sub_iff_add_eq'] at h4
      rw [h4]
      abel
  funext i x
  have h3 := key hn (Or.inr εh) i x
  have h4 := key hm (Or.inl δg) i x
  have h5 := key hl (Or.inl (by rw [εg, δg, one_mul])) i x
  rw [(hnm x).eq_sum (a i x)]
  show (a i x).re • 1 - (a i x * n x).re • n x - (a i x * m x).re • m x -
    (a i x * (n x * m x)).re • (n x * m x) = 0
  rw [(ha i).2.1, h3, h4, h5]
  simp

end FurtherProofs.PropertyP
