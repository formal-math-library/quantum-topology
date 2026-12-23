/-
Self-adjoint operators with compact resolvent.
-/
import Canon.Published3.Analysis.CompactResolvent
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Self-adjoint operators with compact resolvent

## Main results

* `Published3.IsResolvent.isCompactOperator`: the resolvents of an operator are compact when one of
  them is.
* `Published3.HasCompactResolvent.exists_isResolvent_or`: the spectrum consists of eigenvalues.
* `Published3.HasCompactResolvent.finite_eigenvalues`: a bounded interval holds finitely many
  eigenvalues of a symmetric operator.
* `Published3.isSelfAdjoint_and_hasCompactResolvent_iff`: the operators whose domain is given as a
  space of its own with a compact inclusion.
-/

open Filter Topology

namespace Published3

section Normed

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {T : H →ₗ.[𝕜] H} {c d : 𝕜} {R S : H →L[𝕜] H}

/-- The values of an operator on the range of its resolvent. -/
theorem IsResolvent.exists_apply_eq (h : IsResolvent T c R) (y : H) :
    ∃ hy : R y ∈ T.domain, T ⟨R y, hy⟩ = y + c • R y :=
  (h.1 y).imp fun _ e => eq_add_of_sub_eq e

/-- The resolvent at a scalar is unique. -/
theorem IsResolvent.unique (h : IsResolvent T c R) (h' : IsResolvent T c S) : R = S := by
  ext y
  obtain ⟨hy, e⟩ := h.1 y
  simpa [e] using (h'.2 ⟨R y, hy⟩).symm

/-- The resolvent identity. -/
theorem IsResolvent.sub_eq (h : IsResolvent T c R) (h' : IsResolvent T d S) :
    R - S = (c - d) • R ∘L S := by
  ext y
  obtain ⟨hy, e⟩ := h'.exists_apply_eq y
  have h1 := h.2 ⟨S y, hy⟩
  simp only [e, map_sub, map_add, map_smul] at h1
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  linear_combination (norm := module) h1

/-- All resolvents of an operator are compact when one of them is. -/
theorem IsResolvent.isCompactOperator (h : IsResolvent T c R) (hR : IsCompactOperator R)
    (h' : IsResolvent T d S) : IsCompactOperator S := by
  have h1 : S = R - (c - d) • R ∘L S := by rw [← h.sub_eq h', sub_sub_cancel]
  rw [h1]
  exact hR.sub ((hR.comp_clm S).smul (c - d))

/-- A scalar is an eigenvalue of an operator with compact resolvent, or it lies outside the
spectrum. -/
theorem HasCompactResolvent.exists_isResolvent_or [CompleteSpace H] (h : HasCompactResolvent T)
    (d : 𝕜) : (∃ S, IsResolvent T d S) ∨ ∃ x : T.domain, x ≠ 0 ∧ T x = d • (x : H) := by
  obtain ⟨c, R, hR, hc⟩ := h
  obtain rfl | hd := eq_or_ne d c
  · exact Or.inl ⟨R, hR⟩
  have hd' : d - c ≠ 0 := sub_ne_zero.2 hd
  obtain h1 | h1 := hc.hasEigenvalue_or_mem_resolventSet (inv_ne_zero hd')
  · obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
    have h2 : R x = (d - c)⁻¹ • x := hx.apply_eq_smul
    obtain ⟨hy, e⟩ := hR.exists_apply_eq ((d - c) • x)
    have h3 : R ((d - c) • x) = x := by rw [map_smul, h2, smul_inv_smul₀ hd']
    refine Or.inr ⟨⟨R ((d - c) • x), hy⟩,
      fun h => hx.2 (h3.symm.trans (congrArg Subtype.val h)), e.trans ?_⟩
    change _ = d • R ((d - c) • x)
    linear_combination (norm := module) (c - d) • h3
  · obtain ⟨u, hu⟩ := h1
    have h2 : ∀ x, (u : H →L[𝕜] H) x = (d - c)⁻¹ • x - R x := fun x => by
      rw [hu]
      rfl
    have h3 : ∀ x, u.1 (u.2 x) = x := fun x => DFunLike.congr_fun u.3 x
    have h4 : ∀ x, u.2 (u.1 x) = x := fun x => DFunLike.congr_fun u.4 x
    refine Or.inl ⟨(d - c)⁻¹ • R ∘L u.2, fun y => ?_, fun x => ?_⟩
    · obtain ⟨hy, e⟩ := hR.exists_apply_eq ((d - c)⁻¹ • u.2 y)
      have h5 := (h2 (u.2 y)).symm.trans (h3 y)
      have h6 : ((d - c)⁻¹ • R ∘L u.2) y = R ((d - c)⁻¹ • u.2 y) := (map_smul R _ _).symm
      have h7 : d • R ((d - c)⁻¹ • u.2 y) = c • R ((d - c)⁻¹ • u.2 y) + R (u.2 y) := by
        rw [map_smul]
        have := smul_inv_smul₀ hd' (R (u.2 y))
        linear_combination (norm := module) this
      refine ⟨h6 ▸ hy, ?_⟩
      rw [show T ⟨_, h6 ▸ hy⟩ = T ⟨_, hy⟩ from congrArg T (Subtype.ext h6), e, h6, h7]
      linear_combination (norm := module) h5
    · have h5 := hR.2 x
      have h6 : T x - d • (x : H) = u.1 ((d - c) • (T x - c • (x : H))) := by
        rw [h2, map_smul, h5, inv_smul_smul₀ hd']
        module
      rw [h6]
      change (d - c)⁻¹ • R (u.2 _) = _
      rw [h4, map_smul, inv_smul_smul₀ hd', h5]

/-- The eigenvectors of an operator with compact resolvent for one eigenvalue form a
finite-dimensional space. -/
theorem HasCompactResolvent.finiteDimensional [CompleteSpace 𝕜] (h : HasCompactResolvent T)
    {d : 𝕜} {V : Submodule 𝕜 H} (hV : ∀ x ∈ V, ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = d • x) :
    FiniteDimensional 𝕜 V := by
  obtain ⟨c, R, hR, hc⟩ := h
  have h1 : ∀ x ∈ V, (d - c) • R x = x := fun x hx => by
    obtain ⟨hx', e⟩ := hV x hx
    have h2 := hR.2 ⟨x, hx'⟩
    rw [e] at h2
    rw [← map_smul, sub_smul]
    exact h2
  let E : Submodule 𝕜 H := LinearMap.ker ((d - c) • R - 1 : H →L[𝕜] H).toLinearMap
  have hE : ∀ x, x ∈ E ↔ (d - c) • R x = x := fun x => sub_eq_zero
  have h3 : IsClosed (E : Set H) := ContinuousLinearMap.isClosed_ker ((d - c) • R - 1)
  have h4 : ∀ x ∈ E, ((d - c) • R : H →L[𝕜] H).toLinearMap x ∈ E := fun x hx => by
    rwa [show ((d - c) • R : H →L[𝕜] H).toLinearMap x = x from (hE x).1 hx]
  have h5 : IsCompactOperator (id : E → E) := by
    convert! IsCompactOperator.restrict (f := ((d - c) • R : H →L[𝕜] H).toLinearMap)
      (hc.smul (d - c)) h4 h3 using 1
    ext x
    exact ((hE x).1 x.2).symm
  have := FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) h5
  exact Submodule.finiteDimensional_of_le (S₂ := E) fun x hx => (hE x).2 (h1 x hx)

end Normed

section Hilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {T : H →ₗ.[𝕜] H}

/-- A bounded interval holds finitely many eigenvalues of a symmetric operator with compact
resolvent. -/
theorem HasCompactResolvent.finite_eigenvalues (h : HasCompactResolvent T)
    (hT : T.IsFormalAdjoint T) (a b : ℝ) :
    {μ ∈ Set.Icc a b | ∃ x : T.domain, x ≠ 0 ∧ T x = (μ : 𝕜) • (x : H)}.Finite := by
  obtain ⟨c, R, hR, hc⟩ := h
  by_contra hinf
  let μ := Set.Infinite.natEmbedding _ hinf
  choose x hx0 hx using fun n => (μ n).2.2
  let y : ℕ → H := fun n => ((‖(x n : H)‖⁻¹ : ℝ) : 𝕜) • (x n : H)
  have hx0' : ∀ n, ‖(x n : H)‖ ≠ 0 := fun n => norm_ne_zero_iff.2 fun h => hx0 n (Subtype.ext h)
  have hy : ∀ n, ‖y n‖ = 1 := fun n => by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), inv_mul_cancel₀ (hx0' n)]
  have horth : ∀ m n, m ≠ n → inner 𝕜 (y m) (y n) = 0 := fun m n hmn => by
    have h1 := hT (x m) (x n)
    rw [hx, hx, inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h1
    have h2 : ((μ m : ℝ) : 𝕜) - ((μ n : ℝ) : 𝕜) ≠ 0 := sub_ne_zero.2 fun h3 =>
      hmn (μ.injective (Subtype.ext (RCLike.ofReal_injective h3)))
    have h4 : inner 𝕜 (x m : H) (x n : H) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left h2
      rw [sub_mul, h1, sub_self]
    rw [inner_smul_left, inner_smul_right, h4, mul_zero, mul_zero]
  have hRy : ∀ n, (((μ n : ℝ) : 𝕜) - c) • R (y n) = y n := fun n => by
    have h1 := hR.2 (x n)
    rw [hx, ← sub_smul, map_smul] at h1
    rw [map_smul, smul_comm, h1]
  obtain ⟨K, hK, hK'⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨z, -, φ, hφ, hz⟩ := ((isCompact_Icc (a := a) (b := b)).prod hK).tendsto_subseq
    (x := fun n => ((μ n : ℝ), R (y n)))
    fun n => ⟨(μ n).2.1, hK' ⟨y n, by simp [hy], rfl⟩⟩
  have h1 : Tendsto (fun n => y (φ n)) atTop (𝓝 (((z.1 : 𝕜) - c) • z.2)) := by
    have h2 : Continuous fun w : ℝ × H => ((w.1 : 𝕜) - c) • w.2 := by fun_prop
    refine ((h2.tendsto z).comp hz).congr fun n => hRy (φ n)
  have h2 : Tendsto (fun n => ‖y (φ (n + 1)) - y (φ n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((h1.comp (tendsto_add_atTop_nat 1)).sub h1).norm.pow 2)
  have h3 : ∀ n, ‖y (φ (n + 1)) - y (φ n)‖ ^ 2 = 2 := fun n => by
    rw [@norm_sub_sq 𝕜, horth _ _ (hφ.injective.ne n.succ_ne_self), hy, hy]
    norm_num
  simp only [h3] at h2
  exact two_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- Some real number lies outside the spectrum of a symmetric operator with compact resolvent. -/
theorem HasCompactResolvent.exists_real [CompleteSpace H] (h : HasCompactResolvent T)
    (hT : T.IsFormalAdjoint T) : ∃ (c : ℝ) (R : H →L[𝕜] H), IsResolvent T (c : 𝕜) R := by
  obtain ⟨c, hc, hc'⟩ := (Set.Icc_infinite zero_lt_one).exists_notMem_finite
    (h.finite_eigenvalues hT 0 1)
  exact ⟨c, (h.exists_isResolvent_or (c : 𝕜)).resolve_right fun h1 => hc' ⟨hc, h1⟩⟩

/-- A symmetric operator with a real number outside its spectrum is self-adjoint. -/
theorem IsResolvent.isSelfAdjoint [CompleteSpace H] {c : ℝ} {R : H →L[𝕜] H}
    (h : IsResolvent T (c : 𝕜) R) (hT : T.IsFormalAdjoint T) : IsSelfAdjoint T := by
  have hc : ∀ x : T.domain, ∀ y,
      inner 𝕜 (T x - (c : 𝕜) • (x : H)) (R y) = inner 𝕜 (x : H) y := fun x y => by
    obtain ⟨hy, e⟩ := h.exists_apply_eq y
    have h1 := hT x ⟨R y, hy⟩
    rw [e, inner_add_right, inner_smul_right] at h1
    rw [inner_sub_left, inner_smul_left, RCLike.conj_ofReal, h1, add_sub_cancel_right]
  have hd : Dense (T.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hy', e⟩ := h.exists_apply_eq y
    have h1 : ∀ z, inner 𝕜 z (R y) = 0 := fun z => by
      obtain ⟨hz, e'⟩ := h.1 z
      rw [← e', hc ⟨R z, hz⟩ y]
      exact (Submodule.mem_orthogonal _ _).1 hy _ hz
    have h2 : R y = 0 := inner_self_eq_zero.1 (h1 (R y))
    have h3 : T ⟨R y, hy'⟩ = 0 := by
      rw [show (⟨R y, hy'⟩ : T.domain) = 0 from Subtype.ext h2, T.map_zero]
    rw [h3, h2, smul_zero, add_zero] at e
    exact e.symm
  refine le_antisymm ?_ (hT.le_adjoint hd)
  have h1 : ∀ y : T.adjoint.domain, R (T.adjoint y - (c : 𝕜) • (y : H)) = y := fun y => by
    refine ext_inner_left 𝕜 fun v => ?_
    obtain ⟨hv, e⟩ := h.1 v
    have h2 := LinearPMap.adjoint_isFormalAdjoint hd |>.symm ⟨R v, hv⟩ y
    conv_lhs => rw [← e]
    conv_rhs => rw [← e]
    rw [hc ⟨R v, hv⟩, inner_sub_right, ← h2, inner_sub_left, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal]
  refine ⟨fun y hy => ?_, fun y x hxy => ?_⟩
  · obtain ⟨hy', -⟩ := h.1 (T.adjoint ⟨y, hy⟩ - (c : 𝕜) • y)
    rwa [h1 ⟨y, hy⟩] at hy'
  · obtain ⟨hy', e⟩ := h.exists_apply_eq (T.adjoint y - (c : 𝕜) • (y : H))
    rw [show x = ⟨_, hy'⟩ from Subtype.ext (hxy.symm.trans (h1 y).symm), e, h1 y, sub_add_cancel]
    rfl

section Domain

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] [CompleteSpace H]
  {j S : W →L[𝕜] H}

/-- The resolvent of an operator whose domain is the image of a space `W` under `j`, and which is
`S` as a map on `W`. -/
theorem isResolvent_comp_inverse (hd : T.domain = j.range)
    (hT : ∀ w (hw : j w ∈ T.domain), T ⟨j w, hw⟩ = S w) {c : 𝕜}
    (hc : Function.Bijective (S - c • j)) : IsResolvent T c (j ∘L (S - c • j).inverse) := by
  let e := ContinuousLinearEquiv.ofBijective (S - c • j) (LinearMap.ker_eq_bot.2 hc.1)
    (LinearMap.range_eq_top.2 hc.2)
  have he : (S - c • j).inverse = e.symm := by
    rw [← ContinuousLinearMap.inverse_equiv]
    rfl
  have he' : ∀ w, e w = S w - c • j w := fun w => rfl
  rw [he]
  refine ⟨fun y => ⟨hd ▸ ⟨_, rfl⟩, ?_⟩, fun ⟨x, hx⟩ => ?_⟩
  · refine (congrArg (· - _) (hT _ _)).trans ?_
    exact (he' _).symm.trans (e.apply_symm_apply y)
  · obtain ⟨w, rfl⟩ := (hd ▸ hx : x ∈ j.range)
    refine (congrArg (fun v => j (e.symm (v - _))) (hT w hx)).trans ?_
    exact congrArg j (e.symm_apply_apply w)

/-- Let the domain of an operator `T` be a Banach space `W` of its own, with a compact inclusion
`j` in the Hilbert space `H`, and let `S` be `T` as a map on `W`. Then `T` is self-adjoint with
compact resolvent exactly when `S` is symmetric and `S - c` maps `W` bijectively to `H` for some
real number `c`. -/
theorem isSelfAdjoint_and_hasCompactResolvent_iff (hj : Function.Injective j)
    (hj' : IsCompactOperator j) (hd : T.domain = j.range)
    (hT : ∀ w (hw : j w ∈ T.domain), T ⟨j w, hw⟩ = S w) :
    IsSelfAdjoint T ∧ HasCompactResolvent T ↔
      (∀ v w, inner 𝕜 (S v) (j w) = inner 𝕜 (j v) (S w)) ∧
        ∃ c : ℝ, Function.Bijective (S - (c : 𝕜) • j) := by
  have hjd : ∀ w, j w ∈ T.domain := fun w => hd ▸ ⟨w, rfl⟩
  have hsymm : T.IsFormalAdjoint T ↔ ∀ v w, inner 𝕜 (S v) (j w) = inner 𝕜 (j v) (S w) := by
    refine ⟨fun h v w => ?_, fun h x y => ?_⟩
    · rw [← hT v (hjd v), ← hT w (hjd w)]
      exact h ⟨j v, hjd v⟩ ⟨j w, hjd w⟩
    · obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      obtain ⟨v, rfl⟩ := (hd ▸ hx : x ∈ j.range)
      obtain ⟨w, rfl⟩ := (hd ▸ hy : y ∈ j.range)
      exact (congrArg (fun z => inner 𝕜 z (j w)) (hT v hx)).trans
        ((h v w).trans (congrArg (fun z => inner 𝕜 (j v) z) (hT w hy)).symm)
  rw [← hsymm]
  constructor
  · rintro ⟨h, h'⟩
    have h1 : T.IsFormalAdjoint T := by
      have h2 := LinearPMap.adjoint_isFormalAdjoint h.dense_domain
      rwa [LinearPMap.isSelfAdjoint_def.1 h] at h2
    obtain ⟨c, R, hR⟩ := h'.exists_real h1
    refine ⟨h1, c, fun v w hvw => hj ?_, fun y => ?_⟩
    · have h2 := hR.2 ⟨j v, hjd v⟩
      have h3 := hR.2 ⟨j w, hjd w⟩
      rw [hT] at h2 h3
      exact h2.symm.trans ((congrArg R hvw).trans h3)
    · obtain ⟨hy, e⟩ := hR.1 y
      obtain ⟨w, hw⟩ := (hd ▸ hy : R y ∈ j.range)
      refine ⟨w, Eq.trans ?_ e⟩
      have h2 : T ⟨R y, hy⟩ = S w := by
        rw [← hT w (hjd w)]
        exact congrArg T (Subtype.ext hw.symm)
      rw [h2, ← hw]
      rfl
  · rintro ⟨h, c, hc⟩
    have h1 := isResolvent_comp_inverse hd hT hc
    exact ⟨h1.isSelfAdjoint h, _, _, h1, hj'.comp_clm _⟩

end Domain

section Diagonal

/-- Every injective bounded operator is the resolvent of some operator. -/
theorem exists_isResolvent {R : H →L[𝕜] H} (hR : Function.Injective R) (c : 𝕜) :
    ∃ T : H →ₗ.[𝕜] H, IsResolvent T c R := by
  let e := LinearEquiv.ofInjective R.toLinearMap hR
  have he : ∀ y, e y = R y := fun y => rfl
  refine ⟨⟨LinearMap.range R.toLinearMap, e.symm.toLinearMap + c • Submodule.subtype _⟩,
    fun y => ⟨⟨y, rfl⟩, ?_⟩, fun x => ?_⟩
  · change e.symm (e y) + c • R y - c • R y = y
    rw [e.symm_apply_apply, add_sub_cancel_right]
  · change R (e.symm x + c • (x : H) - c • (x : H)) = x
    rw [add_sub_cancel_right, ← he, e.apply_symm_apply]

/-- A Hilbert basis and real numbers `μ i` with summable `|μ i - c|⁻¹` give a self-adjoint operator
with compact resolvent that has the vectors of the basis as eigenvectors and the numbers `μ i` as
eigenvalues. -/
theorem exists_diagonal [CompleteSpace H] {ι : Type*} (b : HilbertBasis ι 𝕜 H) {μ : ι → ℝ} {c : ℝ}
    (hμ : ∀ i, μ i ≠ c) (hs : Summable fun i => |μ i - c|⁻¹) :
    ∃ T : H →ₗ.[𝕜] H, IsSelfAdjoint T ∧ HasCompactResolvent T ∧
      ∀ i, ∃ hi : b i ∈ T.domain, T ⟨b i, hi⟩ = (μ i : 𝕜) • b i := by
  classical
  let f : ι → H →L[𝕜] H := fun i =>
    (((μ i - c)⁻¹ : ℝ) : 𝕜) • InnerProductSpace.rankOne 𝕜 (b i) (b i)
  have hf : Summable f := by
    refine Summable.of_norm (hs.congr fun i => ?_)
    rw [norm_smul, InnerProductSpace.norm_rankOne, b.orthonormal.1 i, RCLike.norm_ofReal, abs_inv,
      mul_one, mul_one]
  obtain ⟨R, hR⟩ := hf
  have hRb : ∀ i y, inner 𝕜 (b i) (R y) = (((μ i - c)⁻¹ : ℝ) : 𝕜) * inner 𝕜 (b i) y := fun i y => by
    have h1 := hR.mapL ((innerSL 𝕜 (b i)).comp (ContinuousLinearMap.apply 𝕜 H y))
    refine h1.unique ?_
    convert! hasSum_ite_eq i ((((μ i - c)⁻¹ : ℝ) : 𝕜) * inner 𝕜 (b i) y) using 1
    ext k
    change inner 𝕜 (b i) ((((μ k - c)⁻¹ : ℝ) : 𝕜) • inner 𝕜 (b k) y • b k) = _
    rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal i k]
    obtain rfl | h := eq_or_ne i k
    · simp
    · simp [h, h.symm]
  have hb : ∀ x y : H, (∀ i, inner 𝕜 (b i) x = inner 𝕜 (b i) y) → x = y := fun x y h => by
    refine b.repr.injective (lp.ext (funext fun i => ?_))
    rw [b.repr_apply_apply, b.repr_apply_apply, h]
  have hμ' : ∀ i, (((μ i - c)⁻¹ : ℝ) : 𝕜) ≠ 0 := fun i =>
    RCLike.ofReal_ne_zero.2 (inv_ne_zero (sub_ne_zero.2 (hμ i)))
  have hinj : Function.Injective R := fun x y h => hb x y fun i =>
    mul_left_cancel₀ (hμ' i) (by rw [← hRb, ← hRb, h])
  have hc : IsCompactOperator R := isCompactOperator_of_tendsto hR (Eventually.of_forall fun s =>
    (compactOperator (RingHom.id 𝕜) H H).sum_mem fun i _ => by
      refine (compactOperator (RingHom.id 𝕜) H H).smul_mem _ ?_
      rw [InnerProductSpace.rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b i))).clm_comp
        (ContinuousLinearMap.toSpanSingleton 𝕜 (b i)))
  have hsymm : ∀ u v : H, inner 𝕜 u (R v) = inner 𝕜 (R u) v := fun u v => by
    rw [← b.tsum_inner_mul_inner u, ← b.tsum_inner_mul_inner (R u)]
    refine tsum_congr fun i => ?_
    rw [← inner_conj_symm (R u), hRb, hRb, map_mul, inner_conj_symm, RCLike.conj_ofReal]
    ring
  obtain ⟨T, hT⟩ := exists_isResolvent hinj (c : 𝕜)
  refine ⟨T, hT.isSelfAdjoint fun x y => ?_, ⟨c, R, hT, hc⟩, fun i => ?_⟩
  · have h1 := hsymm (T x - (c : 𝕜) • (x : H)) (T y - (c : 𝕜) • (y : H))
    rw [hT.2 x, hT.2 y, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal] at h1
    exact sub_left_injective h1
  · have h1 : R (((μ i - c : ℝ) : 𝕜) • b i) = b i := hb _ _ fun k => by
      rw [hRb, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal k i]
      obtain rfl | h := eq_or_ne k i
      · rw [if_pos rfl, mul_one, ← RCLike.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.2 (hμ k)),
          RCLike.ofReal_one]
      · rw [if_neg h, mul_zero, mul_zero]
    obtain ⟨hy, e⟩ := hT.exists_apply_eq (((μ i - c : ℝ) : 𝕜) • b i)
    refine ⟨h1 ▸ hy, ?_⟩
    rw [show T ⟨b i, h1 ▸ hy⟩ = T ⟨_, hy⟩ from congrArg T (Subtype.ext h1.symm), e, h1,
      RCLike.ofReal_sub]
    module

end Diagonal

end Hilbert

end Published3
