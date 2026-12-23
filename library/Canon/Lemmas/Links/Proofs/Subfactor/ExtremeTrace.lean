import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness
import Canon.Other.Proofs.Subfactor.TraceSequence

/-!
# Extreme tracial states of increasing sequences of algebras

A tracial functional below an extreme tracial state is a multiple of it. Let an increasing sequence
of algebras be mapped into a II₁ factor, so that its union is dense in the norm of the trace. Then
the trace is an extreme tracial state of the sequence: a tracial functional below a multiple of it
extends to the factor, whose trace is unique.

## Main results

* `Published.Links.SubfactorIsStronglyAmenable.exists_eq_mul_of_le`
* `Published.Links.SubfactorIsStronglyAmenable.isExtremeTracialState_of_dense`
-/

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped ComplexOrder ComplexConjugate

universe u v

namespace Published.Links.SubfactorIsStronglyAmenable

open Canon Canon.FiniteVonNeumannAlgebra Canon.Subfactor

section

variable {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]

/-- A compatible tracial family below an extreme tracial state is a multiple of it. -/
theorem exists_eq_mul_of_le {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ ψ : ∀ k, A k →ₗ[ℂ] ℂ}
    (h : IsExtremeTracialState ι φ) (hι : ∀ k x, ψ (k + 1) (ι k x) = ψ k x)
    (hcomm : ∀ k x y, ψ k (x * y) = ψ k (y * x))
    (hle : ∀ k x, 0 ≤ ψ k (star x * x) ∧ ψ k (star x * x) ≤ φ k (star x * x)) :
    ∃ c : ℂ, ∀ k x, ψ k x = c * φ k x := by
  obtain ⟨hφ, hext⟩ := isExtremeTracialState_iff.1 h
  have hone : ∀ k, ψ k 1 = ψ 0 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [← map_one (ι k), hι, ih]
  have h0 := hle 0 1
  rw [star_one, one_mul, hφ.2.1] at h0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ψ 0 1 = r := ⟨_, Complex.ext rfl (Complex.nonneg_iff.1 h0.1).2.symm⟩
  rw [hr, Complex.zero_le_real, ← Complex.ofReal_one, Complex.real_le_real] at h0
  -- the combinations that are tracial states
  have hstate : ∀ a b : ℝ, 0 ≤ b → 0 ≤ a + b → a * r + b = 1 →
      IsTracialStateOnTower ι fun k => (a : ℂ) • ψ k + (b : ℂ) • φ k := fun a b hb hab h1 => by
    refine ⟨fun k x => ?_, fun k => ?_, fun k x y => ?_, fun k x => ?_⟩
    · simp [hι, hφ.1]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, hone, hr, hφ.2.1, smul_eq_mul, mul_one]
      exact_mod_cast h1
    · simp [hcomm k x y, hφ.2.2.1 k x y]
    · obtain ⟨h2, h3⟩ := hle k x
      have h4 := add_nonneg (mul_nonneg (Complex.zero_le_real.2 hab) h2)
        (mul_nonneg (Complex.zero_le_real.2 hb) (sub_nonneg.2 h3))
      refine h4.trans_eq ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      ring
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 2 - r := by linarith
  have h1' : (1 + r : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : (2 - r : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have key := hext _ _ (hstate (1 + r)⁻¹ (1 + r)⁻¹ (by positivity) (by positivity)
      (by field_simp; ring))
    (hstate (-(2 - r)⁻¹) (2 * (2 - r)⁻¹) (by positivity)
      (by rw [two_mul, neg_add_cancel_left]; positivity) (by field_simp; ring))
    ((1 + r) / 3) (by positivity) (by linarith) fun k x => ?_
  · refine ⟨r, fun k x => ?_⟩
    have h3 := LinearMap.congr_fun (congrFun key k) x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    push_cast at h3
    field_simp at h3
    linear_combination h3
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

end

/-- The inequality of Cauchy and Schwarz for a positive functional and the unit. -/
theorem norm_sq_le_of_nonneg {A : Type v} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {φ : A →ₗ[ℂ] ℂ} (hpos : ∀ a, 0 ≤ φ (star a * a)) (hone : φ 1 = 1) (d : A) :
    ‖φ d‖ ^ 2 ≤ (φ (star d * d)).re := by
  have key : ∀ c : ℂ, 0 ≤ φ (star d * d) + c * φ (star d) + conj c * φ d + conj c * c := fun c => by
    have := hpos (d + c • 1)
    simp only [star_add, star_smul, star_one, add_mul, mul_add, map_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, map_smul, hone, smul_eq_mul, RCLike.star_def] at this
    refine this.trans_eq ?_
    ring
  have h1 := (Complex.le_def.1 (key 1)).2
  have h2 := (Complex.le_def.1 (key Complex.I)).2
  have h0 := (Complex.le_def.1 (hpos d)).2
  have hstar : φ (star d) = conj (φ d) := by
    simp at h1 h2 h0
    apply Complex.ext <;> simp <;> linarith
  have h3 := (Complex.le_def.1 (key (-φ d))).1
  rw [hstar] at h3
  simp [Complex.mul_re] at h3
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]

/-- A tracial functional that is continuous in the norm of the trace is a multiple of the trace. -/
theorem eq_mul_tr_of_tracial {g : L2 M →L[ℂ] ℂ}
    (hg : ∀ x y : M, g (toL2 (x * y)) = g (toL2 (y * x))) (x : M) :
    g (toL2 x) = g (toL2 1) * tr x := by
  obtain ⟨y, hy, hlim⟩ := exists_seq_conj_average x
  have hconst : ∀ n, g (toL2 (y n)) = g (toL2 x) := fun n => by
    have hconv : Convex ℝ {z : M | g (toL2 z) = g (toL2 x)} := fun a ha b hb s t _ _ hst => by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [map_add, map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, map_smul,
        map_smul, ha, hb, ← add_smul, ← Complex.ofReal_add, hst, Complex.ofReal_one, one_smul]
    refine convexHull_min ?_ hconv (hy n)
    rintro _ ⟨u, hu, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [hg, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
  have h := (g.continuous.tendsto _).comp hlim
  rw [map_smul, map_smul, smul_eq_mul, mul_comm] at h
  exact tendsto_nhds_unique (by simp [Function.comp_def, hconst]) h

variable {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  [∀ k, StarModule ℂ (A k)]

/-- **Dense increasing sequences of algebras have extreme traces.** The maps `π k` may reverse
products. -/
theorem isExtremeTracialState_of_dense (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)) (π : ∀ k, A k →ₗ[ℂ] M)
    (hone : ∀ k, π k 1 = 1) (hmul : ∀ k x y, π k (x * y) = π k y * π k x)
    (hstar : ∀ k x, π k (star x) = star (π k x)) (hι : ∀ k x, π (k + 1) (ι k x) = π k x)
    (hdense : ∀ x : M, ∀ ε > (0 : ℝ), ∃ k, ∃ a : A k, ‖toL2 (x - π k a)‖ < ε) :
    IsExtremeTracialState ι fun k => (tr (M := M)).comp (π k) := by
  refine isExtremeTracialState_iff.2 ⟨⟨fun k x => congrArg tr (hι k x), fun k => ?_,
    fun k x y => ?_, fun k x => ?_⟩, fun ψ χ hψ hχ t h0 h1 heq => ?_⟩
  · exact (congrArg tr (hone k)).trans tr_one
  · change tr (π k (x * y)) = tr (π k (y * x))
    rw [hmul, hmul, tr_mul_comm]
  · change 0 ≤ tr (π k (star x * x))
    rw [hmul, hstar, tr_mul_comm]
    exact tr_star_mul_self_nonneg _
  -- the functional `ψ` is continuous in the norm of the trace
  have hbound : ∀ k a, ‖ψ k a‖ ≤ Real.sqrt t⁻¹ * ‖toL2 (π k a)‖ := fun k a => by
    have h2 := congrArg Complex.re (heq k (star a * a))
    have h3 := mul_nonneg (sub_nonneg.2 h1.le) (Complex.nonneg_iff.1 (hχ.2.2.2 k a)).1
    rw [LinearMap.comp_apply, hmul, hstar, tr_mul_comm, ← norm_toL2_sq] at h2
    have h4 : t * (ψ k (star a * a)).re ≤ ‖toL2 (π k a)‖ ^ 2 := by
      simp at h2
      linarith
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (norm_sq_le_of_nonneg (hψ.2.2.2 k) (hψ.2.1 k) a).trans
      ((le_inv_mul_iff₀ h0).2 h4)
  let G : ℕ → Submodule ℂ (L2 M × ℂ) := fun k =>
    LinearMap.range (((toL2 : M →ₗ[ℂ] L2 M).comp (π k)).prod (ψ k))
  have hG : Monotone G := monotone_nat_of_le_succ fun k => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι k a, Prod.ext (congrArg toL2 (hι k a)) (hψ.1 k a)⟩
  have hGbound : ∀ z ∈ ⨆ k, G k, ‖z.2‖ ≤ Real.sqrt t⁻¹ * ‖z.1‖ := fun z hz => by
    obtain ⟨k, a, rfl⟩ := (Submodule.mem_iSup_of_directed _ hG.directed_le).1 hz
    exact hbound k a
  have hG0 : ∀ z ∈ ⨆ k, G k, z.1 = 0 → z.2 = 0 := fun z hz h => by
    have := hGbound z hz
    rwa [h, norm_zero, mul_zero, norm_le_zero_iff] at this
  let f := (⨆ k, G k).toLinearPMap
  have hf := fun x : f.domain => Submodule.mem_graph_toLinearPMap hG0 x
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq f.domain
    (f.toFun.mkContinuous (Real.sqrt t⁻¹) fun x => hGbound _ (hf x))
  have hgψ : ∀ k a, g (toL2 (π k a)) = ψ k a := fun k a => by
    have hmem : (toL2 (π k a), ψ k a) ∈ ⨆ k, G k := le_iSup G k ⟨a, rfl⟩
    have hdom : toL2 (π k a) ∈ f.domain := ⟨_, hmem, rfl⟩
    have := hG0 _ (sub_mem (hf ⟨_, hdom⟩) hmem) (sub_self _)
    rw [hg ⟨_, hdom⟩]
    exact sub_eq_zero.1 this
  -- it is tracial on the images of the algebras, hence on `M`
  have hlift : ∀ {k l}, k ≤ l → ∀ a : A k, ∃ b : A l, π l b = π k a := fun {k l} hkl => by
    induction l, hkl using Nat.le_induction with
    | base => exact fun a => ⟨a, rfl⟩
    | succ l _ ih => exact fun a => (ih a).elim fun b hb => ⟨ι l b, (hι l b).trans hb⟩
  have hd : DenseRange fun p : Σ k, A k => toL2 (π p.1 p.2) := fun ξ =>
    Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨x, hx⟩ := (denseRange_toL2 (M := M)).exists_dist_lt ξ (half_pos hε)
      obtain ⟨k, a, ha⟩ := hdense x (ε / 2) (half_pos hε)
      refine ⟨_, ⟨⟨k, a⟩, rfl⟩, (dist_triangle _ (toL2 x) _).trans_lt ?_⟩
      rw [dist_eq_norm (toL2 x), ← map_sub]
      linarith
  have htr : ∀ (p q : Σ k, A k), g (toL2 (π p.1 p.2 * π q.1 q.2)) =
      g (toL2 (π q.1 q.2 * π p.1 p.2)) := fun ⟨k, a⟩ ⟨l, b⟩ => by
    obtain ⟨a', ha⟩ := hlift (le_max_left k l) a
    obtain ⟨b', hb⟩ := hlift (le_max_right k l) b
    rw [← ha, ← hb, ← hmul, ← hmul, hgψ, hgψ, hψ.2.2.1]
  have htr' : ∀ (x : M) (q : Σ k, A k), g (toL2 (x * π q.1 q.2)) = g (toL2 (π q.1 q.2 * x)) :=
    fun x q => by
      have := congrFun (hd.equalizer (g.comp (rightMul (π q.1 q.2))).continuous
        (g.comp (leftMul (π q.1 q.2))).continuous (funext fun p => by
          simpa using htr p q)) (toL2 x)
      simpa using this
  have htr'' : ∀ x y : M, g (toL2 (x * y)) = g (toL2 (y * x)) := fun x y => by
    have := congrFun (hd.equalizer (g.comp (leftMul x)).continuous
      (g.comp (rightMul x)).continuous (funext fun q => by simpa using htr' x q)) (toL2 y)
    simpa using this
  funext k
  ext a
  have h2 := eq_mul_tr_of_tracial htr'' (π k a)
  rw [← hone 0, hgψ, hgψ, hψ.2.1, one_mul] at h2
  exact h2

end Published.Links.SubfactorIsStronglyAmenable
