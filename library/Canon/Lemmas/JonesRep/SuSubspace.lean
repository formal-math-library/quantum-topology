import Canon.Lemmas.JonesRep.SuGenerate
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic

/-!
# Traceless skew-Hermitian matrices carried by a subspace

For a subspace `U` of `ℂ^N`, with the standard Hermitian inner product `star w ⬝ᵥ v`, the Lie
algebra `su(U)` is embedded in the matrices of size `N` as the traceless skew-Hermitian matrices
whose range lies in `U`; such a matrix vanishes on the orthogonal complement of `U`.

* `JonesRep.SuOn`: the predicate "`X` is a traceless skew-Hermitian matrix with range in `U`".
* `JonesRep.SuOn.conj_star`: conjugation by the adjoint of a unitary matrix `g` carries
  `su(g U)` into `su(U)`.
* `JonesRep.forall_mem_of_suOn_map`: if a real subspace `L` of matrices contains `su(U)` and is
  normalised by the unitary matrix `g`, it contains `su(g U)`.
* `JonesRep.suOn_vecMulVec_sub`, `JonesRep.suOn_smul_vecMulVec_add`,
  `JonesRep.suOn_smul_vecMulVec_sub`: the matrices `z y* - y z*`, `i (z y* + y z*)` for orthogonal
  `y`, `z` in `U`, and `i (c y y* - d z z*)` with `c |y|² = d |z|²`.
* `JonesRep.mem_span_suOn_mulVec`: `su(U)` acts irreducibly on `U` when `U` has dimension at
  least two: the images under `su(U)` of a vector that is not orthogonal to `U` span `U`.
* `JonesRep.suOn_span_single_iff`, `JonesRep.forall_suOn_span_single_mem_iff`: for the coordinate
  subspace of a set `T` of indices, `su` consists of the traceless skew-Hermitian matrices
  supported on `T`, and it lies in a subspace closed under commutators exactly when all pairs
  of `T` are linked there.
-/

namespace JonesRep

open Matrix

open scoped ComplexOrder

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The matrix `X` is traceless, skew-Hermitian and maps every vector into the subspace `U`; so
it vanishes on the orthogonal complement of `U` and is an element of `su(U)`. -/
def SuOn (U : Submodule ℂ (N → ℂ)) (X : Matrix N N ℂ) : Prop :=
  Xᴴ = -X ∧ X.trace = 0 ∧ ∀ v, X *ᵥ v ∈ U

variable {U U' : Submodule ℂ (N → ℂ)} {X Y : Matrix N N ℂ}

/-! ### Conjugation by a unitary matrix -/

/-- Conjugation by the adjoint of a unitary matrix `g` carries `su(g U)` into `su(U)`. -/
theorem SuOn.conj_star {g : Matrix N N ℂ} (hg : g ∈ unitaryGroup N ℂ)
    (hX : SuOn (U.map (Matrix.mulVecLin g)) X) : SuOn U (star g * X * g) := by
  have hg' : star g * g = 1 := mem_unitaryGroup_iff'.1 hg
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hX.1]
    noncomm_ring
  · rw [trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff.1 hg, one_mul, hX.2.1]
  · obtain ⟨u, hu, hux⟩ := Submodule.mem_map.1 (hX.2.2 (g *ᵥ v))
    rw [Matrix.mulVecLin_apply] at hux
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hux, mulVec_mulVec, hg', one_mulVec]
    exact hu

/-- If a real subspace `L` of matrices contains `su(U)` and is carried into itself by the
conjugation with the unitary matrix `g`, then `L` contains `su(g U)`. -/
theorem forall_mem_of_suOn_map {L : Submodule ℝ (Matrix N N ℂ)} (hsu : ∀ X, SuOn U X → X ∈ L)
    {g : Matrix N N ℂ} (hg : g ∈ unitaryGroup N ℂ) (hgL : ∀ X ∈ L, g * X * star g ∈ L)
    {X : Matrix N N ℂ} (hX : SuOn (U.map (Matrix.mulVecLin g)) X) : X ∈ L := by
  have hg1 : g * star g = 1 := mem_unitaryGroup_iff.1 hg
  have h := hgL _ (hsu _ (hX.conj_star hg))
  have e : g * (star g * X * g) * star g = X := by
    calc g * (star g * X * g) * star g = (g * star g) * X * (g * star g) := by noncomm_ring
      _ = X := by rw [hg1, one_mul, mul_one]
  rwa [e] at h

/-! ### Matrices of rank at most two -/

omit [DecidableEq N] in
/-- The matrix `z y* - y z*`, for orthogonal vectors `y`, `z` of `U`, lies in `su(U)`. -/
theorem suOn_vecMulVec_sub {y z : N → ℂ} (hy : y ∈ U) (hz : z ∈ U) (h : star y ⬝ᵥ z = 0) :
    SuOn U (vecMulVec z (star y) - vecMulVec y (star z)) := by
  have h' : star z ⬝ᵥ y = 0 := by
    have := congrArg star h
    rwa [star_dotProduct, star_star, star_zero] at this
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [conjTranspose_sub, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star,
      star_star, neg_sub]
  · rw [trace_sub, trace_vecMulVec, trace_vecMulVec, dotProduct_comm z, h,
      dotProduct_comm y, h', sub_zero]
  · rw [sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul]
    exact U.sub_mem (U.smul_mem _ hz) (U.smul_mem _ hy)

omit [DecidableEq N] in
/-- The matrix `i (z y* + y z*)`, for orthogonal vectors `y`, `z` of `U`, lies in `su(U)`. -/
theorem suOn_smul_vecMulVec_add {y z : N → ℂ} (hy : y ∈ U) (hz : z ∈ U)
    (h : star y ⬝ᵥ z = 0) :
    SuOn U (Complex.I • (vecMulVec z (star y) + vecMulVec y (star z))) := by
  have h' : star z ⬝ᵥ y = 0 := by
    have := congrArg star h
    rwa [star_dotProduct, star_star, star_zero] at this
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_vecMulVec, conjTranspose_vecMulVec,
      star_star, star_star, Complex.star_def, Complex.conj_I, neg_smul, add_comm]
  · rw [trace_smul, trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm z, h,
      dotProduct_comm y, h', add_zero, smul_zero]
  · rw [smul_mulVec, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      op_smul_eq_smul]
    exact U.smul_mem _ (U.add_mem (U.smul_mem _ hz) (U.smul_mem _ hy))

omit [DecidableEq N] in
/-- The matrix `i (c y y* - d z z*)`, for vectors `y`, `z` of `U` and real numbers `c`, `d` with
`c |y|² = d |z|²`, lies in `su(U)`. -/
theorem suOn_smul_vecMulVec_sub {y z : N → ℂ} (hy : y ∈ U) (hz : z ∈ U) {c d : ℝ}
    (h : (c : ℂ) * (star y ⬝ᵥ y) = d * (star z ⬝ᵥ z)) :
    SuOn U (Complex.I • ((c : ℂ) • vecMulVec y (star y) - (d : ℂ) • vecMulVec z (star z))) := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star, star_star, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_smul]
  · rw [trace_smul, trace_sub, trace_smul, trace_smul, trace_vecMulVec, trace_vecMulVec,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm y, dotProduct_comm z, h, sub_self,
      mul_zero]
  · rw [smul_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul]
    exact U.smul_mem _ (U.sub_mem (U.smul_mem _ (U.smul_mem _ hy))
      (U.smul_mem _ (U.smul_mem _ hz)))

/-! ### Irreducibility -/

omit [DecidableEq N] in
/-- A subspace of dimension at least two contains a nonzero vector orthogonal to a given
vector. -/
theorem exists_ne_zero_dotProduct_eq_zero (hU : 2 ≤ Module.finrank ℂ U) (y : N → ℂ) :
    ∃ z ∈ U, z ≠ 0 ∧ star y ⬝ᵥ z = 0 := by
  let φ : U →ₗ[ℂ] ℂ :=
    { toFun := fun z => star y ⬝ᵥ (z : N → ℂ)
      map_add' := fun a b => by simp [dotProduct_add]
      map_smul' := fun c a => by simp [dotProduct_smul] }
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have h3 : 0 < Module.finrank ℂ (LinearMap.ker φ) := by omega
  have hne : LinearMap.ker φ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h3
    exact lt_irrefl _ h3
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨(z : N → ℂ), z.2, fun h0 => hz0 (Subtype.ext h0), LinearMap.mem_ker.1 hz⟩

omit [DecidableEq N] in
/-- **`su(U)` acts irreducibly on `U`.**  If `U` has dimension at least two and the vector `w` is
not orthogonal to the vector `y` of `U`, then every vector of `U` is a complex combination of
the images of `w` under the matrices of `su(U)`. -/
theorem mem_span_suOn_mulVec (hU : 2 ≤ Module.finrank ℂ U) {w y : N → ℂ} (hy : y ∈ U)
    (hyw : star y ⬝ᵥ w ≠ 0) {z : N → ℂ} (hz : z ∈ U) :
    z ∈ Submodule.span ℂ {x | ∃ X, SuOn U X ∧ x = X *ᵥ w} := by
  set T := Submodule.span ℂ {x | ∃ X, SuOn U X ∧ x = X *ᵥ w} with hT
  have hmem : ∀ X, SuOn U X → X *ᵥ w ∈ T := fun X hX => Submodule.subset_span ⟨X, hX, rfl⟩
  -- a vector of `U` orthogonal to `y`
  have key : ∀ x ∈ U, star y ⬝ᵥ x = 0 → x ∈ T := by
    intro x hx hyx
    have hA := hmem _ (suOn_vecMulVec_sub hy hx hyx)
    have hB := hmem _ (suOn_smul_vecMulVec_add hy hx hyx)
    have e : (vecMulVec x (star y) - vecMulVec y (star x)) *ᵥ w -
        Complex.I • ((Complex.I • (vecMulVec x (star y) + vecMulVec y (star x))) *ᵥ w) =
        (2 * (star y ⬝ᵥ w)) • x := by
      rw [smul_mulVec, sub_mulVec, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, smul_smul,
        Complex.I_mul_I, op_smul_eq_smul, op_smul_eq_smul]
      module
    have h2 : (2 * (star y ⬝ᵥ w)) • x ∈ T := by
      rw [← e]
      exact T.sub_mem hA (T.smul_mem _ hB)
    have h3 := T.smul_mem (2 * (star y ⬝ᵥ w))⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hyw), one_smul] at h3
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyw
  have hyy : star y ⬝ᵥ y ≠ 0 := fun h => hy0 (dotProduct_star_self_eq_zero.1 h)
  -- the vector `y` itself
  have hyT : y ∈ T := by
    obtain ⟨z₀, hz₀, hz₀0, hyz₀⟩ := exists_ne_zero_dotProduct_eq_zero hU y
    have hre : ∀ v : N → ℂ, star v ⬝ᵥ v = (((star v ⬝ᵥ v).re : ℝ) : ℂ) := by
      intro v
      have h := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).2
      exact Complex.ext (by simp) (by simpa using h.symm)
    have hD := hmem _ (suOn_smul_vecMulVec_sub (c := (star z₀ ⬝ᵥ z₀).re)
      (d := (star y ⬝ᵥ y).re) hy hz₀ (by rw [← hre, ← hre, mul_comm]))
    rw [← hre, ← hre, smul_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul] at hD
    have hz₀T : z₀ ∈ T := key z₀ hz₀ hyz₀
    have h1 : (Complex.I * (star z₀ ⬝ᵥ z₀) * (star y ⬝ᵥ w)) • y ∈ T := by
      have h2 := T.add_mem hD
        (T.smul_mem (Complex.I * (star y ⬝ᵥ y) * (star z₀ ⬝ᵥ w)) hz₀T)
      have e : Complex.I • ((star z₀ ⬝ᵥ z₀) • (star y ⬝ᵥ w) • y -
          (star y ⬝ᵥ y) • (star z₀ ⬝ᵥ w) • z₀) +
          (Complex.I * (star y ⬝ᵥ y) * (star z₀ ⬝ᵥ w)) • z₀ =
          (Complex.I * (star z₀ ⬝ᵥ z₀) * (star y ⬝ᵥ w)) • y := by
        module
      rwa [e] at h2
    have hne : Complex.I * (star z₀ ⬝ᵥ z₀) * (star y ⬝ᵥ w) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        fun h => hz₀0 (dotProduct_star_self_eq_zero.1 h)) hyw
    have h3 := T.smul_mem (Complex.I * (star z₀ ⬝ᵥ z₀) * (star y ⬝ᵥ w))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
  -- a general vector of `U`
  have hsplit : z = ((star y ⬝ᵥ z) / (star y ⬝ᵥ y)) • y +
      (z - ((star y ⬝ᵥ z) / (star y ⬝ᵥ y)) • y) := by
    abel
  rw [hsplit]
  refine T.add_mem (T.smul_mem _ hyT) (key _ (U.sub_mem hz (U.smul_mem _ hy)) ?_)
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hyy, sub_self]

/-! ### Coordinate subspaces -/

omit [Fintype N] in
/-- The coordinate subspace of a set `T` of indices, spanned by the basis vectors of `T`,
consists of the vectors that vanish off `T`. -/
theorem mem_span_single_iff {T : Finset N} {v : N → ℂ} :
    v ∈ Submodule.span ℂ ((fun a : N => Pi.single a (1 : ℂ)) '' (T : Set N)) ↔
      ∀ a, a ∉ T → v a = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      intro a ha
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      simp [hab]
    | zero => simp
    | add x y _ _ hx hy =>
      intro a ha
      simp [hx a ha, hy a ha]
    | smul c x _ hx =>
      intro a ha
      simp [hx a ha]
  · intro hv
    have e : v = ∑ a ∈ T, v a • Pi.single a (1 : ℂ) := by
      funext b
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hb
      · rfl
      · exact hv b hb
    rw [e]
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

/-- The matrices of `su` of the coordinate subspace of a set `T` of indices are the traceless
skew-Hermitian matrices supported on `T`. -/
theorem suOn_span_single_iff {T : Finset N} {X : Matrix N N ℂ} :
    SuOn (Submodule.span ℂ ((fun a : N => Pi.single a (1 : ℂ)) '' (T : Set N))) X ↔
      Xᴴ = -X ∧ X.trace = 0 ∧ ∀ a b, X a b ≠ 0 → a ∈ T ∧ b ∈ T := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hrow : ∀ a, a ∉ T → ∀ b, X a b = 0 := by
      intro a ha b
      have h := mem_span_single_iff.1 (h3 (Pi.single b 1)) a ha
      simpa using h
    refine ⟨h1, h2, fun a b hab => ⟨?_, ?_⟩⟩
    · by_contra ha
      exact hab (hrow a ha b)
    · by_contra hb
      have h0 : X a b = -star (X b a) := by
        have h := congrFun (congrFun h1 a) b
        rw [conjTranspose_apply, Matrix.neg_apply] at h
        rw [h, neg_neg]
      rw [h0, hrow b hb a] at hab
      simp at hab
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun v => mem_span_single_iff.2 fun a ha => ?_⟩
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : X a b = 0 := by
      by_contra h
      exact ha (h3 a b h).1
    rw [this, zero_mul]

/-- A real subspace of matrices closed under commutators contains `su` of the coordinate
subspace of a set `T` of indices if and only if all pairs of different indices of `T` are linked
in it. -/
theorem forall_suOn_span_single_mem_iff {L : Submodule ℝ (Matrix N N ℂ)} (hL : LieClosed L)
    {T : Finset N} :
    (∀ X, SuOn (Submodule.span ℂ ((fun a : N => Pi.single a (1 : ℂ)) '' (T : Set N))) X →
      X ∈ L) ↔ ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k := by
  constructor
  · intro h j hj k hk hjk
    refine ⟨h _ (suOn_span_single_iff.2 ⟨suA_conjTranspose j k, suA_trace hjk, ?_⟩),
      h _ (suOn_span_single_iff.2 ⟨suS_conjTranspose j k, suS_trace hjk, ?_⟩)⟩
    · intro a b hab
      by_contra hcon
      apply hab
      simp only [suA, Matrix.sub_apply, Matrix.single_apply]
      by_cases h1 : j = a ∧ k = b
      · exact absurd ⟨h1.1 ▸ hj, h1.2 ▸ hk⟩ hcon
      · by_cases h2 : k = a ∧ j = b
        · exact absurd ⟨h2.1 ▸ hk, h2.2 ▸ hj⟩ hcon
        · simp [h1, h2]
    · intro a b hab
      by_contra hcon
      apply hab
      simp only [suS, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply]
      by_cases h1 : j = a ∧ k = b
      · exact absurd ⟨h1.1 ▸ hj, h1.2 ▸ hk⟩ hcon
      · by_cases h2 : k = a ∧ j = b
        · exact absurd ⟨h2.1 ▸ hk, h2.2 ▸ hj⟩ hcon
        · simp [h1, h2]
  · intro h X hX
    obtain ⟨h1, h2, h3⟩ := suOn_span_single_iff.1 hX
    exact mem_of_linked hL h h1 h2 h3

end JonesRep
