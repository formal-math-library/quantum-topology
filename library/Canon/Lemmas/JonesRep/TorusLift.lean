import Canon.Lemmas.JonesRep.LieClosure
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# A power of a unitary element lies on a one-parameter group

Let `g = ∑ μ j • Q j` in a complex Banach algebra, for orthogonal idempotents `Q j` with sum `1`
and scalars `μ j` of modulus one: a unitary element with its spectral decomposition. If a closed
set `H` contains the powers of `g`, then for some `m > 0` the power `g ^ m` is the exponential
of an element `∑ (i w j) • Q j` of `lieSet H`, with real `w j` as small as we like
(`exists_sum_smul_mem_lieSet`, `exp_sum_smul`). In a product of algebras this element is
not a scalar in a factor where `g` has two eigenvalues whose ratio is not a root of unity
(`exists_mem_lieSet_forall_ne_smul_one`), whatever `g` does in the other factors: no relation
between the eigenvalues of `g` in different factors is needed.

The proof works in the angular coordinates `x : ι → ℝ` of the torus of the elements
`∑ exp (i x j) • Q j`. The `x` that give integer powers of `g` form a subgroup, whose closure
`A` is mapped to `H`. A closed subgroup of a finite-dimensional real vector space contains the
line through each of its small elements (`exists_forall_smul_mem`): a sequence of elements of
`A` outside the largest subspace `W` contained in `A`, tending to `0`, would have, orthogonally
to `W`, a limit direction whose line lies in `A`. By simultaneous approximation
(`exists_pos_forall_abs_mul_sub_lt`, `exists_pos_exp_eq_pow`) some positive power of `g` has
small angles; they span a line in `A`.
-/

namespace JonesRep

open NormedSpace Filter Topology

/-- A closed subgroup of a finite-dimensional real inner product space contains the line
through each of its elements that are small enough. -/
theorem exists_forall_smul_mem_of_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (A : AddSubgroup V)
    (hA : IsClosed (A : Set V)) : ∃ ε > 0, ∀ x ∈ A, ‖x‖ < ε → ∀ t : ℝ, t • x ∈ A := by
  -- the largest subspace contained in `A`
  let W : Submodule ℝ V :=
    { carrier := {x | ∀ t : ℝ, t • x ∈ A}
      add_mem' := fun hx hy t => by rw [smul_add]; exact A.add_mem (hx t) (hy t)
      zero_mem' := fun t => by rw [smul_zero]; exact A.zero_mem
      smul_mem' := fun c x hx t => by rw [smul_smul]; exact hx _ }
  have hWA : ∀ x ∈ W, x ∈ A := fun x hx => by simpa using hx 1
  by_contra hne
  push Not at hne
  choose x hxA hxn hxt using fun n : ℕ => hne (1 / ((n : ℝ) + 1)) (by positivity)
  have hxW : ∀ n, x n ∉ W := fun n h => by
    obtain ⟨t, ht⟩ := hxt n
    exact ht (h t)
  -- the components orthogonal to `W`
  set y : ℕ → V := fun n => x n - W.starProjection (x n) with hy
  have hyA : ∀ n, y n ∈ A := fun n =>
    A.sub_mem (hxA n) (hWA _ (W.starProjection_apply_mem (x n)))
  have hyW : ∀ n, y n ∈ Wᗮ := fun n => W.sub_starProjection_mem_orthogonal (x n)
  have hy0 : ∀ n, y n ≠ 0 := fun n h => by
    refine hxW n ?_
    have : x n = W.starProjection (x n) := sub_eq_zero.1 h
    rw [this]
    exact W.starProjection_apply_mem (x n)
  have hyn : ∀ n, ‖y n‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    have h1 := norm_sub_le (x n) (W.starProjection (x n))
    have h2 := W.norm_starProjection_apply_le (x n)
    have h3 := (hxn n).le
    linarith
  have hylim : Tendsto (fun n => ‖y n‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      simpa using this
    exact squeeze_zero (fun n => norm_nonneg _) hyn h1
  -- a limit direction
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq
    (x := fun n => ‖y n‖⁻¹ • y n) (fun n => by simp [norm_smul, hy0 n])
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have huW' : u ∈ Wᗮ :=
    (Submodule.isClosed_orthogonal W).mem_of_tendsto hlim
      (Eventually.of_forall fun n => Wᗮ.smul_mem _ (hyW _))
  have huW : u ∈ W := by
    intro t
    have hb : Tendsto (fun n => ‖y (φ n)‖) atTop (𝓝 0) := hylim.comp hφ.tendsto_atTop
    have hc : Tendsto (fun n => (⌊t / ‖y (φ n)‖⌋ : ℝ) * ‖y (φ n)‖) atTop (𝓝 t) := by
      have hpos : ∀ n, 0 < ‖y (φ n)‖ := fun n => norm_pos_iff.2 (hy0 _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => t - ‖y (φ n)‖)
        (h := fun _ => t) ?_ tendsto_const_nhds (fun n => ?_) (fun n => ?_)
      · simpa using tendsto_const_nhds.sub hb
      · have h1 := Int.lt_floor_add_one (t / ‖y (φ n)‖)
        rw [div_lt_iff₀ (hpos n)] at h1
        simp only
        linarith
      · have h1 := Int.floor_le (t / ‖y (φ n)‖)
        rw [le_div_iff₀ (hpos n)] at h1
        exact h1
    have hz : Tendsto (fun n => ((⌊t / ‖y (φ n)‖⌋ : ℝ) * ‖y (φ n)‖) •
        (‖y (φ n)‖⁻¹ • y (φ n))) atTop (𝓝 (t • u)) := hc.smul hlim
    refine hA.mem_of_tendsto hz (Eventually.of_forall fun n => ?_)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hy0 _)), mul_one,
      Int.cast_smul_eq_zsmul]
    exact A.zsmul_mem (hyA _) _
  have h0 : u = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal huW huW'
    exact inner_self_eq_zero.1 this
  rw [h0, norm_zero] at hu1
  exact zero_ne_one hu1

/-- A closed subgroup of a finite-dimensional real normed space contains the line through each
of its elements that are small enough. -/
theorem exists_forall_smul_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : AddSubgroup V) (hA : IsClosed (A : Set V)) :
    ∃ ε > 0, ∀ x ∈ A, ‖x‖ < ε → ∀ t : ℝ, t • x ∈ A := by
  let e := toEuclidean (E := V)
  let e' : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := e
  let f : V →+ EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := e.toLinearEquiv.toLinearMap
  have hB : IsClosed (A.map f : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))) := by
    rw [AddSubgroup.coe_map]
    exact e.toHomeomorph.isClosedMap _ hA
  obtain ⟨ε, hε, h⟩ := exists_forall_smul_mem_of_inner _ hB
  refine ⟨ε / (‖e'‖ + 1), by positivity, fun x hx hxn t => ?_⟩
  have h1 : ‖e x‖ < ε := by
    have h2 : ‖e x‖ ≤ ‖e'‖ * ‖x‖ := e'.le_opNorm x
    rw [lt_div_iff₀ (by positivity)] at hxn
    nlinarith [norm_nonneg x, norm_nonneg e']
  obtain ⟨z, hz, hzt⟩ := h (e x) ⟨x, hx, rfl⟩ h1 t
  have : z = t • x := e.injective (by rw [map_smul]; exact hzt)
  rw [← this]
  exact hz

/-- Simultaneous approximation: a positive multiple of a real vector is close to a vector of
integers. -/
theorem exists_pos_forall_abs_mul_sub_lt {ι : Type*} [Fintype ι] (x : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ m : ℕ, 0 < m ∧ ∃ n : ι → ℤ, ∀ j, |m * x j - n j| < ε := by
  -- the fractional parts of the multiples have two terms close to each other
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).tendsto_subseq
    (x := fun (k : ℕ) (j : ι) => Int.fract (k * x j))
    (fun k => ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by positivity)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  have h3 : dist (fun j : ι => Int.fract (φ (N + 1) * x j)) (fun j : ι => Int.fract (φ N * x j))
      < ε := by
    have := dist_triangle_right (fun j : ι => Int.fract (φ (N + 1) * x j))
      (fun j : ι => Int.fract (φ N * x j)) a
    simp only [Function.comp_apply] at h1 h2
    linarith
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, Nat.sub_pos_of_lt hlt,
    fun j => ⌊(φ (N + 1) : ℝ) * x j⌋ - ⌊(φ N : ℝ) * x j⌋, fun j => ?_⟩
  have h4 := (dist_pi_lt_iff hε).1 h3 j
  rw [Real.dist_eq] at h4
  rw [Nat.cast_sub hlt.le]
  have e : ((φ (N + 1) : ℝ) - φ N) * x j - ((⌊(φ (N + 1) : ℝ) * x j⌋ - ⌊(φ N : ℝ) * x j⌋ : ℤ) : ℝ)
      = Int.fract (φ (N + 1) * x j) - Int.fract (φ N * x j) := by
    rw [Int.fract, Int.fract]
    push_cast
    ring
  rw [e]
  exact h4

/-- Simultaneous recurrence on the circle: some positive power brings finitely many complex
numbers of modulus one close to `1` at once. -/
theorem exists_pos_exp_eq_pow {ι : Type*} [Fintype ι] {μ : ι → ℂ} (hμ : ∀ j, ‖μ j‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (w : ι → ℝ), 0 < m ∧ (∀ j, |w j| < ε) ∧
      ∀ j, Complex.exp (w j * Complex.I) = μ j ^ m := by
  obtain ⟨m, hm, n, hn⟩ := exists_pos_forall_abs_mul_sub_lt
    (fun j => (μ j).arg / (2 * Real.pi)) (ε := ε / (2 * Real.pi)) (by positivity)
  refine ⟨m, fun j => m * (μ j).arg - n j * (2 * Real.pi), hm, fun j => ?_, fun j => ?_⟩
  · beta_reduce
    have h1 := hn j
    have h2 : (m : ℝ) * (μ j).arg - n j * (2 * Real.pi) =
        (m * ((μ j).arg / (2 * Real.pi)) - n j) * (2 * Real.pi) := by
      field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rwa [lt_div_iff₀ (by positivity)] at h1
  · beta_reduce
    have h1 : μ j = Complex.exp ((μ j).arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (μ j)
      rw [hμ j, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have h2 : (((m : ℝ) * (μ j).arg - n j * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        m * ((μ j).arg * Complex.I) - n j * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h2, Complex.exp_sub, Complex.exp_nat_mul, ← h1, Complex.exp_int_mul_two_pi_mul_I,
      div_one]

section Spectral

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Q : ι → 𝔸}

/-- A family of orthogonal idempotents `Q j` with sum `1` in a complex algebra gives the
homomorphism `c ↦ ∑ c j • Q j` from the functions on the index set. -/
def idempotentHom (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0) (hsum : ∑ j, Q j = 1) :
    (ι → ℂ) →ₐ[ℂ] 𝔸 where
  toFun c := ∑ j, c j • Q j
  map_one' := by simp [hsum]
  map_mul' c d := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_mul_smul_comm, hQ, smul_ite, smul_zero, Pi.mul_apply]
    rw [Finset.sum_ite_eq Finset.univ j, if_pos (Finset.mem_univ j)]
  map_zero' := by simp
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, ← Finset.smul_sum, hsum]

/-- The homomorphism of a family of orthogonal idempotents `Q j` with sum `1` sends a function `c`
to `∑ j, c j • Q j`. -/
theorem idempotentHom_apply (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0)
    (hsum : ∑ j, Q j = 1) (c : ι → ℂ) : idempotentHom hQ hsum c = ∑ j, c j • Q j :=
  rfl

/-- The homomorphism of a family of orthogonal idempotents with sum `1` is continuous. -/
theorem continuous_idempotentHom (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0)
    (hsum : ∑ j, Q j = 1) : Continuous (idempotentHom hQ hsum) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

/-- The exponential of a combination of orthogonal idempotents with sum `1`. -/
theorem exp_sum_smul (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0) (hsum : ∑ j, Q j = 1)
    (c : ι → ℂ) : exp (∑ j, c j • Q j) = ∑ j, Complex.exp (c j) • Q j := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  have h := map_exp (idempotentHom hQ hsum) (continuous_idempotentHom hQ hsum) c
  rw [idempotentHom_apply, idempotentHom_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The powers of a combination of orthogonal idempotents with sum `1`. -/
theorem sum_smul_pow (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0) (hsum : ∑ j, Q j = 1)
    (c : ι → ℂ) (k : ℕ) : (∑ j, c j • Q j) ^ k = ∑ j, c j ^ k • Q j := by
  rw [← idempotentHom_apply hQ hsum, ← map_pow]
  rfl

variable {μ : ι → ℂ} {g : 𝔸} {H : Set 𝔸}

/-- **A power of a unitary element lies on a one-parameter group of the closure of its
powers.** Let `g = ∑ μ j • Q j` for orthogonal idempotents `Q j` with sum `1` and scalars
`μ j` of modulus one, and let `H` be a closed set that contains the powers of `g`. Then for some
`m > 0` there are real numbers `w j`, as small as we like, with `exp (i w j) = (μ j) ^ m`, such
that `∑ (i w j) • Q j` lies in `lieSet H`: its exponential is `g ^ m`. -/
theorem exists_sum_smul_mem_lieSet (hcl : IsClosed H)
    (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0) (hsum : ∑ j, Q j = 1)
    (hμ : ∀ j, ‖μ j‖ = 1) (hg : g = ∑ j, μ j • Q j) (hH : ∀ k : ℕ, g ^ k ∈ H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (w : ι → ℝ), 0 < m ∧ (∀ j, |w j| < ε) ∧
      (∀ j, Complex.exp (w j * Complex.I) = μ j ^ m) ∧
      ∑ j, (w j * Complex.I) • Q j ∈ lieSet H := by
  have hμ0 : ∀ j, μ j ≠ 0 := fun j h => by simpa [h] using hμ j
  -- the points of the torus, in angular coordinates
  let E : (ι → ℝ) → 𝔸 := fun x => ∑ j, Complex.exp (x j * Complex.I) • Q j
  have hE : Continuous E :=
    continuous_finsetSum _ fun j _ => (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)).smul
      continuous_const
  -- the angles of the natural powers of `g`
  have key1 : ∀ x : ι → ℝ, ∀ k : ℕ, (∀ j, Complex.exp (x j * Complex.I) = μ j ^ k) →
      E x ∈ H := by
    intro x k hx
    have : E x = g ^ k := by
      rw [hg, sum_smul_pow hQ hsum]
      exact Finset.sum_congr rfl fun j _ => by rw [hx j]
    rw [this]
    exact hH k
  -- the angles of the integer powers of `g` form a subgroup
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {x | ∃ k : ℤ, ∀ j, Complex.exp (x j * Complex.I) = μ j ^ k}
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, fun j => ?_⟩
        rw [Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add, hk j, hl j,
          zpow_add₀ (hμ0 j)]
      zero_mem' := ⟨0, fun j => by simp⟩
      neg_mem' := by
        rintro x ⟨k, hk⟩
        refine ⟨-k, fun j => ?_⟩
        rw [Pi.neg_apply, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hk j, zpow_neg] }
  have key2 : ∀ x ∈ G, E x ∈ H := by
    rintro x ⟨k, hk⟩
    -- add small angles of large positive powers
    choose m w hm hw hexp using fun n : ℕ => exists_pos_exp_eq_pow hμ
      (ε := 1 / (((n : ℝ) + 1) * ((k.natAbs : ℝ) + 1))) (by positivity)
    have hlim : Tendsto (fun n => x + k.natAbs • w n) atTop (𝓝 x) := by
      have h0 : Tendsto (fun n => k.natAbs • w n) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Real.norm_natCast, Real.norm_eq_abs]
        have h1 := (hw n j).le
        have h2 : (k.natAbs : ℝ) * |w n j| ≤
            (k.natAbs : ℝ) * (1 / (((n : ℝ) + 1) * ((k.natAbs : ℝ) + 1))) := by gcongr
        refine h2.trans ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs, Nat.cast_nonneg (α := ℝ) n]
      simpa using tendsto_const_nhds.add h0
    refine hcl.mem_of_tendsto (hE.tendsto x |>.comp hlim) (Eventually.of_forall fun n => ?_)
    have hk0 : 0 ≤ k + k.natAbs * m n := by
      have h1 : (1 : ℤ) ≤ m n := by exact_mod_cast hm n
      have h2 : (0 : ℤ) ≤ k.natAbs := by positivity
      have h3 : -(k.natAbs : ℤ) ≤ k := by
        rw [Int.natCast_natAbs]
        exact neg_abs_le k
      nlinarith
    refine key1 _ (k + k.natAbs * m n).toNat fun j => ?_
    beta_reduce
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, add_mul, Complex.exp_add, hk j, mul_assoc, Complex.exp_nat_mul,
      hexp n j, ← zpow_natCast (μ j) (k + k.natAbs * m n).toNat, Int.toNat_of_nonneg hk0,
      zpow_add₀ (hμ0 j), ← pow_mul, mul_comm (m n), ← zpow_natCast (μ j) (k.natAbs * m n)]
    push_cast
    rfl
  -- the closure of this subgroup contains the lines through its small elements
  have key3 : ∀ x ∈ G.topologicalClosure, E x ∈ H := fun x hx =>
    closure_minimal (s := (G : Set (ι → ℝ))) (t := E ⁻¹' H) key2 (hcl.preimage hE) hx
  obtain ⟨ε₀, hε₀, hline⟩ := exists_forall_smul_mem G.topologicalClosure
    G.isClosed_topologicalClosure
  obtain ⟨m, w, hm, hw, hexp⟩ := exists_pos_exp_eq_pow hμ (ε := min ε ε₀) (lt_min hε hε₀)
  refine ⟨m, w, hm, fun j => (hw j).trans_le (min_le_left _ _), hexp, fun t => ?_⟩
  have hwG : w ∈ G.topologicalClosure :=
    G.le_topologicalClosure ⟨m, fun j => by rw [hexp j, zpow_natCast]⟩
  have hwn : ‖w‖ < ε₀ :=
    (pi_norm_lt_iff hε₀).2 fun j => (hw j).trans_le (min_le_right _ _)
  have h1 := key3 _ (hline w hwG hwn t)
  have h2 : t • ∑ j, (w j * Complex.I) • Q j = ∑ j, ((t • w) j * Complex.I) • Q j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul, smul_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      mul_assoc]
  rw [h2, exp_sum_smul hQ hsum]
  exact h1

/-- **A non-scalar element of the Lie algebra from two independent eigenvalues.** Let
`g = ∑ μ j • Q j` for orthogonal idempotents `Q j` with sum `1` and scalars `μ j` of modulus
one, let `H` be a closed set that contains the powers of `g`, and let `π` be a homomorphism to
another algebra, such as the projection to a factor of a product. If two of the idempotents,
`Q a` and `Q b`, are not killed by `π`, and `μ a / μ b` is not a root of unity, then `lieSet H`
contains an element `∑ (i w j) • Q j`, with real `w j`, whose image under `π` is not a
scalar. -/
theorem exists_mem_lieSet_forall_ne_smul_one {𝔹 : Type*} [Ring 𝔹] [Algebra ℂ 𝔹]
    (π : 𝔸 →ₐ[ℂ] 𝔹) (hcl : IsClosed H) (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0)
    (hsum : ∑ j, Q j = 1) (hμ : ∀ j, ‖μ j‖ = 1) (hg : g = ∑ j, μ j • Q j)
    (hH : ∀ k : ℕ, g ^ k ∈ H) {a b : ι} (ha : π (Q a) ≠ 0) (hb : π (Q b) ≠ 0)
    (hab : ∀ m : ℕ, 0 < m → μ a ^ m ≠ μ b ^ m) :
    ∃ w : ι → ℝ, ∑ j, (w j * Complex.I) • Q j ∈ lieSet H ∧
      ∀ c : ℂ, π (∑ j, (w j * Complex.I) • Q j) ≠ c • 1 := by
  obtain ⟨m, w, hm, -, hexp, hmem⟩ :=
    exists_sum_smul_mem_lieSet hcl hQ hsum hμ hg hH one_pos
  refine ⟨w, hmem, fun c hc => hab m hm ?_⟩
  -- a scalar image has the value `i w j` wherever `Q j` survives
  have key : ∀ j, π (Q j) ≠ 0 → c = w j * Complex.I := by
    intro j hj
    have h1 : (∑ k, (w k * Complex.I) • Q k) * Q j = (w j * Complex.I) • Q j := by
      rw [Finset.sum_mul]
      simp only [smul_mul_assoc, hQ, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    have h2 := congrArg π h1
    rw [map_mul, hc, map_smul, smul_mul_assoc, one_mul] at h2
    by_contra hne
    have h3 : (c - w j * Complex.I) • π (Q j) = 0 := by rw [sub_smul, h2, sub_self]
    exact hj ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne))
  rw [← hexp a, ← hexp b, ← key a ha, ← key b hb]

end Spectral

end JonesRep
