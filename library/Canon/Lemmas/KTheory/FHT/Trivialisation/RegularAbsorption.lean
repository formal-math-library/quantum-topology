/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.FHT.Trivialisation.TranslationL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Representations that absorb their square

A faithful strongly continuous unitary representation of a non-trivial compact metrisable group
without characters that is equivalent to its tensor square has infinitely many orthogonal
invariant vectors, and its matrix coefficients are dense in the continuous functions.  So it is
equivalent to the regular representation on `L²(Q, K)`.

## Main definitions

* `KTheory.TensorSquare`: a product of vectors that makes a representation its own square.

## Main results

* `KTheory.TensorSquare.exists_orthogonal_invariant`: invariant vectors.
* `KTheory.TensorSquare.closure_span_coeff`: matrix coefficients are dense.
* `KTheory.TensorSquare.exists_translate_equiv`: the regular representation.
-/

open MeasureTheory Topology InnerProductSpace

noncomputable section

namespace KTheory

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [T2Space Q] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A product of vectors with dense span that multiplies inner products and commutes with the
representation `π`, so that it is equivalent to its tensor square. -/
structure TensorSquare (π : Q →* unitary (K →L[ℂ] K)) where
  /-- The product. -/
  tensor : K →ₗ[ℂ] K →ₗ[ℂ] K
  /-- It multiplies inner products. -/
  inner_tensor : ∀ v v' w w',
    inner ℂ (tensor v w) (tensor v' w') = inner ℂ v v' * inner ℂ w w'
  /-- It commutes with the representation. -/
  map_tensor : ∀ g v w,
    (π g : K →L[ℂ] K) (tensor v w) = tensor ((π g : K →L[ℂ] K) v) ((π g : K →L[ℂ] K) w)

namespace TensorSquare

variable {π : Q →* unitary (K →L[ℂ] K)} (Θ : TensorSquare π)

omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- The norm of a product of vectors. -/
theorem norm_tensor (v w : K) : ‖Θ.tensor v w‖ = ‖v‖ * ‖w‖ := by
  refine (mul_self_inj (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  have h := Θ.inner_tensor v v w w
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  linarith

/-- The product of several vectors. -/
def multi : ∀ n : ℕ, MultilinearMap ℂ (fun _ : Fin (n + 1) => K) K
  | 0 => (MultilinearMap.ofSubsingleton ℂ K K (0 : Fin 1) LinearMap.id)
  | n + 1 => LinearMap.uncurryLeft
      { toFun := fun x => (Θ.tensor x).compMultilinearMap (multi n)
        map_add' := fun x y => MultilinearMap.ext fun v => by simp
        map_smul' := fun c x => MultilinearMap.ext fun v => by simp }

omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- The product of several vectors multiplies inner products. -/
theorem inner_multi : ∀ (n : ℕ) (v w : Fin (n + 1) → K),
    inner ℂ (Θ.multi n v) (Θ.multi n w) = ∏ i, inner ℂ (v i) (w i)
  | 0, v, w => by simp [multi]
  | n + 1, v, w => by
    rw [Fin.prod_univ_succ]
    simp only [multi, LinearMap.uncurryLeft_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compMultilinearMap_apply, Θ.inner_tensor, inner_multi n]
    rfl

omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- The product of several vectors commutes with the representation. -/
theorem map_multi (g : Q) : ∀ (n : ℕ) (v : Fin (n + 1) → K),
    (π g : K →L[ℂ] K) (Θ.multi n v) = Θ.multi n fun i => (π g : K →L[ℂ] K) (v i)
  | 0, v => by simp [multi]
  | n + 1, v => by
    simp only [multi, LinearMap.uncurryLeft_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compMultilinearMap_apply, Θ.map_tensor, map_multi g n]
    rfl

end TensorSquare

variable (π : Q →* unitary (K →L[ℂ] K))

/-- The matrix of the representation on orthonormal vectors with an invariant span. -/
def coeffMatrix {d : ℕ} (b : Fin d → K) (g : Q) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => inner ℂ (b i) ((π g : K →L[ℂ] K) (b j))

variable {π} (hπ : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
  (hchar : ∀ χ : Q →* Circle, Continuous χ → χ = 1)
  {d : ℕ} {b : Fin d → K} (hb : Orthonormal ℂ b)
  (hspan : ∀ g j, (π g : K →L[ℂ] K) (b j) ∈ Submodule.span ℂ (Set.range b))

omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- The adjoint of an operator of the representation is that of the inverse. -/
theorem inner_rep_left (g : Q) (x y : K) :
    inner ℂ ((π g : K →L[ℂ] K) x) y = inner ℂ x ((π g⁻¹ : K →L[ℂ] K) y) := by
  have h : (π g : K →L[ℂ] K) ((π g⁻¹ : K →L[ℂ] K) y) = y := by
    rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]
    rfl
  conv_lhs => rw [← h, Unitary.inner_map_map]

include hb hspan in
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
omit [TopologicalSpace Q] in
/-- The representation is given by its matrix. -/
theorem rep_eq_sum (g : Q) (j : Fin d) :
    (π g : K →L[ℂ] K) (b j) = ∑ i, coeffMatrix π b g i j • b i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan g j)
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffMatrix, ← hc, hb.inner_right_fintype]

include hb hspan in
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
omit [TopologicalSpace Q] in
/-- The matrices of the representation multiply. -/
theorem coeffMatrix_mul (g h : Q) :
    coeffMatrix π b (g * h) = coeffMatrix π b g * coeffMatrix π b h := by
  ext i j
  rw [Matrix.mul_apply, coeffMatrix, map_mul, Submonoid.coe_mul, mul_apply_eq_comp,
    rep_eq_sum hb hspan h j, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- The adjoint of the matrix is that of the inverse. -/
theorem star_coeffMatrix (g : Q) : star (coeffMatrix π b g) = coeffMatrix π b g⁻¹ := by
  ext i j
  simp [coeffMatrix, Matrix.star_apply, inner_rep_left]

include hπ in
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- The matrix depends continuously on the element. -/
theorem continuous_coeffMatrix : Continuous (coeffMatrix π b) :=
  continuous_matrix fun _ _ => Continuous.inner continuous_const (hπ _)

include hb hspan hπ hchar in
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- **The determinant of the matrices is one.** -/
theorem det_coeffMatrix (g : Q) : (coeffMatrix π b g).det = 1 := by
  have h1 : coeffMatrix π b (1 : Q) = 1 := by
    ext i j
    simp [coeffMatrix, Matrix.one_apply, orthonormal_iff_ite.1 hb]
  have hmul : ∀ g h, (coeffMatrix π b (g * h)).det =
      (coeffMatrix π b g).det * (coeffMatrix π b h).det := fun g h => by
    rw [coeffMatrix_mul hb hspan, Matrix.det_mul]
  have hnorm : ∀ g, ‖(coeffMatrix π b g).det‖ = 1 := fun g => by
    have h := hmul g g⁻¹
    rw [mul_inv_cancel, h1, Matrix.det_one, ← star_coeffMatrix, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj'] at h
    have h' : ‖(coeffMatrix π b g).det‖ ^ 2 = 1 := by exact_mod_cast h.symm
    exact (sq_eq_one_iff.1 h').resolve_right (by linarith [norm_nonneg (coeffMatrix π b g).det])
  let χ : Q →* Circle :=
    { toFun := fun g => ⟨_, mem_sphere_zero_iff_norm.2 (hnorm g)⟩
      map_one' := Subtype.ext (by simp [h1])
      map_mul' := fun g h => Subtype.ext (hmul g h) }
  exact congrArg Subtype.val (DFunLike.congr_fun
    (hchar χ ((continuous_coeffMatrix hπ).matrix_det.subtype_mk _)) g)

namespace TensorSquare

variable (Θ : TensorSquare π)

include Θ hb hspan hπ hchar in
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
/-- **Orthonormal vectors with an invariant span give an invariant vector**, orthogonal to a
vector orthogonal to them or to its square. -/
theorem exists_invariant (hd : d ≠ 0) :
    ∃ Ψ : K, Ψ ≠ 0 ∧ (∀ g, (π g : K →L[ℂ] K) Ψ = Ψ) ∧
      ∀ ω, (∀ i, inner ℂ ω (b i) = 0) → inner ℂ ω Ψ = 0 ∨ inner ℂ (Θ.tensor ω ω) Ψ = 0 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  let V : Submodule ℂ K := Submodule.span ℂ (Set.range b)
  let e : Module.Basis (Fin (n + 1)) ℂ V := Module.Basis.span hb.linearIndependent
  have he : ∀ i, (e i : K) = b i := fun i =>
    congrArg Subtype.val (Module.Basis.span_apply hb.linearIndependent i)
  let A : V [⋀^Fin (n + 1)]→ₗ[ℂ] K :=
    ((Θ.multi n).compLinearMap fun _ => V.subtype).alternatization
  have hA : ∀ v : Fin (n + 1) → V, A v =
      ∑ σ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign σ • Θ.multi n fun i => (v (σ i) : K) :=
    fun v => by
      rw [MultilinearMap.alternatization_apply]
      rfl
  refine ⟨A e, fun h0 => ?_, fun g => ?_, fun ω hω => ?_⟩
  · have h1 : inner ℂ (Θ.multi n fun i => (e i : K)) (A e) = 1 := by
      rw [hA, inner_sum, Finset.sum_eq_single 1 (fun σ _ hσ => ?_) (by simp)]
      · rw [Equiv.Perm.sign_one, one_smul, Θ.inner_multi]
        simp only [Equiv.Perm.one_apply, he]
        exact Finset.prod_eq_one fun i _ => inner_self_eq_one_of_norm_eq_one (hb.1 i)
      · obtain ⟨i, hi⟩ := not_forall.1 fun h => hσ (Equiv.ext h)
        rw [Units.smul_def, inner_smul_right_eq_smul, Θ.inner_multi,
          Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
        simp only [he]
        rw [orthonormal_iff_ite.1 hb, if_neg]
        exact fun h => hi h.symm
    simp [h0] at h1
  · have hmem : ∀ v ∈ V, (π g : K →L[ℂ] K) v ∈ V := fun v hv =>
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => hspan g j) :
        V ≤ V.comap ((π g : K →L[ℂ] K) : K →ₗ[ℂ] K)) hv
    let ρ : V →ₗ[ℂ] V := ((π g : K →L[ℂ] K) : K →ₗ[ℂ] K).restrict hmem
    have hdet : LinearMap.det ρ = 1 := by
      rw [← LinearMap.det_toMatrix e, ← det_coeffMatrix hπ hchar hb hspan g]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply]
      have : ρ (e j) = ∑ k, coeffMatrix π b g k j • e k := Subtype.ext <| by
        simp only [Submodule.coe_sum, Submodule.coe_smul, he]
        exact (congrArg _ (he j)).trans (rep_eq_sum hb hspan g j)
      rw [this, e.repr_sum_self]
    refine ext_inner_left ℂ fun y => ?_
    have h1 : (π g : K →L[ℂ] K) (A e) = A (ρ ∘ e) := by
      rw [hA, hA, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, Units.smul_def, map_zsmul, Θ.map_multi]
      rfl
    have h2 := congrArg (fun f => f (ρ ∘ e))
      (((innerSL ℂ y).toLinearMap.compAlternatingMap A).eq_smul_basis_det e)
    simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, e.det_self, hdet, mul_one,
      smul_eq_mul] at h2
    rw [h1]
    exact h2
  · cases n with
    | zero =>
      left
      rw [hA, inner_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Units.smul_def, inner_smul_right_eq_smul]
      simp [multi, he, hω]
    | succ n =>
      right
      rw [hA, inner_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Units.smul_def, inner_smul_right_eq_smul]
      simp [multi, he, hω, Θ.inner_tensor]

variable [Nontrivial K]

include Θ hπ hchar in
omit [T2Space Q] in
/-- **There are infinitely many orthogonal invariant vectors.** -/
theorem exists_orthogonal_invariant [Nontrivial Q] (hinj : Function.Injective π) :
    ∃ Ω : ℕ → K, Orthonormal ℂ Ω ∧ ∀ g n, (π g : K →L[ℂ] K) (Ω n) = Ω n := by
  let W : Q →* (K →L[ℂ] K) := (Submonoid.subtype _).comp π
  have hiso : ∀ g v, ‖W g v‖ = ‖v‖ := fun g v => Unitary.norm_map (π g) v
  have hdense := topologicalClosure_iSup_finiteInvariant (W := W) hπ hiso
  have hbasis : ∀ V : Submodule ℂ K, FiniteDimensional ℂ V →
      (∀ g, ∀ v ∈ V, (π g : K →L[ℂ] K) v ∈ V) → V ≠ ⊥ →
      ∃ (d : ℕ) (b : Fin d → K), d ≠ 0 ∧ Orthonormal ℂ b ∧ (∀ i, b i ∈ V) ∧
        ∀ g j, (π g : K →L[ℂ] K) (b j) ∈ Submodule.span ℂ (Set.range b) := by
    intro V _ hV hne
    let o := stdOrthonormalBasis ℂ V
    refine ⟨_, fun i => (o i : K), fun h => hne (Submodule.finrank_eq_zero.1 h),
      o.orthonormal.comp_linearIsometry V.subtypeₗᵢ, fun i => (o i).2, fun g j => ?_⟩
    have h := o.sum_repr ⟨_, hV g _ (o j).2⟩
    rw [← show ((∑ i, o.repr ⟨_, hV g _ (o j).2⟩ i • o i : V) : K) =
      (π g : K →L[ℂ] K) (o j) from congrArg Subtype.val h, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- one invariant vector
  obtain ⟨f, hf⟩ := exists_ne (0 : K)
  obtain ⟨V₁, hV₁⟩ : ∃ V : FiniteInvariant W, V.1 ≠ ⊥ := by
    by_contra hno
    push Not at hno
    simp only [hno, iSup_bot] at hdense
    have hz : f ∈ ((⊥ : Submodule ℂ K).topologicalClosure) := by rw [hdense]; trivial
    rw [(Submodule.closed_of_finiteDimensional (⊥ : Submodule ℂ K)).submodule_topologicalClosure_eq,
      Submodule.mem_bot] at hz
    exact hf hz
  obtain ⟨d₁, b₁, hd₁, ho₁, -, hs₁⟩ := hbasis V₁.1 V₁.2.1 V₁.2.2 hV₁
  obtain ⟨Ψ₁, hΨ₁, hinv₁, -⟩ := Θ.exists_invariant hπ hchar ho₁ hs₁ hd₁
  set ω : K := ((‖Ψ₁‖⁻¹ : ℝ) : ℂ) • Ψ₁ with hω
  have hω1 : ‖ω‖ = 1 := by
    rw [hω, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hΨ₁)]
  have hωinv : ∀ g, (π g : K →L[ℂ] K) ω = ω := fun g => by rw [hω, map_smul, hinv₁]
  have hωω : inner ℂ ω ω = (1 : ℂ) := inner_self_eq_one_of_norm_eq_one hω1
  -- the part orthogonal to it
  let R : K →ₗ[ℂ] K := LinearMap.id - (innerSL ℂ ω).toLinearMap.smulRight ω
  have hR : ∀ g v, (π g : K →L[ℂ] K) (R v) = R ((π g : K →L[ℂ] K) v) := fun g v => by
    have : inner ℂ ω ((π g : K →L[ℂ] K) v) = inner ℂ ω v := by
      conv_lhs => rw [← hωinv g, Unitary.inner_map_map]
    simp [R, hωinv, this]
  obtain ⟨V₂, hV₂⟩ : ∃ V : FiniteInvariant W, V.1.map R ≠ ⊥ := by
    by_contra hno
    push Not at hno
    have hker : ∀ v, R v = 0 := fun v => by
      have hle : (⨆ V : FiniteInvariant W, V.1).topologicalClosure ≤ LinearMap.ker R :=
        Submodule.topologicalClosure_minimal _
          (iSup_le fun V w hw => (Submodule.mem_bot ℂ).1 ((hno V) ▸ Submodule.mem_map_of_mem hw))
          (isClosed_eq (continuous_id.sub ((innerSL ℂ ω).continuous.smul continuous_const))
            continuous_const)
      exact hle (hdense ▸ trivial)
    obtain ⟨g, hg⟩ := exists_ne (1 : Q)
    refine hg (hinj ?_)
    rw [map_one]
    refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
    have hv : v = inner ℂ ω v • ω := by simpa [R, sub_eq_zero] using hker v
    rw [hv]
    simp [hωinv]
  obtain ⟨d₂, b₂, hd₂, ho₂, hmem₂, hs₂⟩ := hbasis (V₂.1.map R)
    (by have := V₂.2.1; infer_instance)
    (by rintro g _ ⟨v, hv, rfl⟩; exact ⟨_, V₂.2.2 g v hv, (hR g v).symm⟩) hV₂
  have horth : ∀ i, inner ℂ ω (b₂ i) = 0 := fun i => by
    obtain ⟨v, -, hv⟩ := hmem₂ i
    rw [← hv]
    simp [R, hω1]
  obtain ⟨Ψ₂, hΨ₂, hinv₂, hor⟩ := Θ.exists_invariant hπ hchar ho₂ hs₂ hd₂
  -- two orthogonal ones
  obtain ⟨p, q, hp, hq, hpq, hpi, hqi⟩ : ∃ p q : K, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ inner ℂ q p = 0 ∧
      (∀ g, (π g : K →L[ℂ] K) p = p) ∧ ∀ g, (π g : K →L[ℂ] K) q = q := by
    have hq : ‖((‖Ψ₂‖⁻¹ : ℝ) : ℂ) • Ψ₂‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hΨ₂)]
    have hqi : ∀ g, (π g : K →L[ℂ] K) (((‖Ψ₂‖⁻¹ : ℝ) : ℂ) • Ψ₂) = ((‖Ψ₂‖⁻¹ : ℝ) : ℂ) • Ψ₂ :=
      fun g => by rw [map_smul, hinv₂]
    rcases hor ω horth with h | h
    · exact ⟨ω, _, hω1, hq, by rw [inner_smul_left, inner_eq_zero_symm.1 h, mul_zero], hωinv, hqi⟩
    · exact ⟨Θ.tensor ω ω, _, by rw [Θ.norm_tensor, hω1, one_mul], hq,
        by rw [inner_smul_left, inner_eq_zero_symm.1 h, mul_zero],
        fun g => by rw [Θ.map_tensor, hωinv], hqi⟩
  let Ω : ℕ → K := fun n => (Θ.tensor q)^[n] (Θ.tensor p p)
  have hs : ∀ n, Ω (n + 1) = Θ.tensor q (Ω n) := fun n => Function.iterate_succ_apply' _ _ _
  have hn : ∀ n, ‖Ω n‖ = 1 := fun n => by
    induction n with
    | zero => simp [Ω, Θ.norm_tensor, hp]
    | succ n ih => rw [hs, Θ.norm_tensor, hq, ih, one_mul]
  have hz : ∀ n, inner ℂ (Ω (n + 1)) (Ω 0) = 0 := fun n => by
    rw [hs, show Ω 0 = Θ.tensor p p from rfl, Θ.inner_tensor, hpq, zero_mul]
  have hij : ∀ i j, i < j → inner ℂ (Ω j) (Ω i) = 0 := fun i => by
    induction i with
    | zero => intro j hj; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; exact hz n
    | succ i ih =>
      intro j hj
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hj))
      rw [hs, hs, Θ.inner_tensor, ih n (Nat.lt_of_succ_lt_succ hj), mul_zero]
  refine ⟨Ω, ⟨hn, fun i j hne => ?_⟩, fun g n => ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact inner_eq_zero_symm.1 (hij i j h)
    · exact hij j i h
  · induction n with
    | zero => simp [Ω, Θ.map_tensor, hpi]
    | succ n ih => rw [hs, Θ.map_tensor, hqi, ih]

/-- A matrix coefficient. -/
def coeff (_Θ : TensorSquare π) (hπ : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v) (x y : K) :
    C(Q, ℂ) :=
  ⟨fun k => inner ℂ x ((π k : K →L[ℂ] K) y), Continuous.inner continuous_const (hπ y)⟩

include hchar in
/-- **The matrix coefficients are dense in the continuous functions.** -/
theorem closure_span_coeff [Nontrivial Q] (hinj : Function.Injective π) :
    (Submodule.span ℂ (Set.range fun q : K × K => Θ.coeff hπ q.1 q.2)).topologicalClosure = ⊤ := by
  obtain ⟨Ω, hΩ, hΩi⟩ := Θ.exists_orthogonal_invariant hπ hchar hinj
  let S := Submodule.span ℂ (Set.range fun q : K × K => Θ.coeff hπ q.1 q.2)
  have h1 : (1 : C(Q, ℂ)) ∈ S := Submodule.subset_span ⟨(Ω 0, Ω 0), ContinuousMap.ext fun k => by
    simp [coeff, hΩi, hΩ.1 0]⟩
  have hmul : ∀ f f', f ∈ S → f' ∈ S → f * f' ∈ S := fun f f' hf hf' => by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hf
      induction hf' using Submodule.span_induction with
      | mem f' hf' =>
        obtain ⟨⟨x', y'⟩, rfl⟩ := hf'
        exact Submodule.subset_span ⟨(Θ.tensor x x', Θ.tensor y y'), ContinuousMap.ext fun k => by
          simp [coeff, Θ.map_tensor, Θ.inner_tensor]⟩
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add]; exact S.add_mem hu hv
      | smul c u _ hu => rw [mul_smul_comm]; exact S.smul_mem c hu
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact S.add_mem hu hv
    | smul c u _ hu => rw [smul_mul_assoc]; exact S.smul_mem c hu
  let A : Subalgebra ℂ C(Q, ℂ) := S.toSubalgebra h1 hmul
  have hAcl : ∀ f, f ∈ A.topologicalClosure ↔ f ∈ S.topologicalClosure := fun f => Iff.rfl
  have hcont : Continuous fun q : K × K => Θ.coeff hπ q.1 q.2 :=
    ContinuousMap.continuous_of_continuous_uncurry _ (show Continuous fun p : (K × K) × Q =>
      inner ℂ p.1.1 ((π p.2 : K →L[ℂ] K) p.1.2) from
      (continuous_fst.comp continuous_fst).inner (continuous_unitary_apply
        (U := fun p : (K × K) × Q => π p.2) (fun v => (hπ v).comp continuous_snd)
        (continuous_snd.comp continuous_fst)))
  -- conjugates
  let W : Q →* (K →L[ℂ] K) := (Submonoid.subtype _).comp π
  have hfin : ∀ V : FiniteInvariant W, ∀ x ∈ V.1, ∀ y ∈ V.1,
      star (Θ.coeff hπ x y) ∈ A.topologicalClosure := by
    intro V x hx y hy
    let o := stdOrthonormalBasis ℂ V.1
    let b : Fin (Module.finrank ℂ V.1) → K := fun i => (o i : K)
    have hb : Orthonormal ℂ b := o.orthonormal.comp_linearIsometry V.1.subtypeₗᵢ
    have hexp : ∀ z, ∀ hz : z ∈ V.1, z = ∑ i, o.repr ⟨z, hz⟩ i • b i := fun z hz => by
      conv_lhs => rw [← show ((∑ i, o.repr ⟨z, hz⟩ i • o i : V.1) : K) = z from
        congrArg Subtype.val (o.sum_repr ⟨z, hz⟩)]
      simp [b]
    have hspan : ∀ g j, (π g : K →L[ℂ] K) (b j) ∈ Submodule.span ℂ (Set.range b) := fun g j => by
      rw [show (π g : K →L[ℂ] K) (b j) = _ from hexp _ (V.2.2 g _ (o j).2)]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let M : Matrix (Fin (Module.finrank ℂ V.1)) (Fin (Module.finrank ℂ V.1)) A :=
      fun i j => ⟨Θ.coeff hπ (b i) (b j), Submodule.subset_span ⟨(b i, b j), rfl⟩⟩
    have hkey : ∀ i j, star (Θ.coeff hπ (b i) (b j)) ∈ A := fun i j => by
      convert! (M.adjugate j i).2
      refine ContinuousMap.ext fun k => ?_
      let ev : A →+* ℂ :=
        (ContinuousMap.evalStarAlgHom ℂ ℂ k).toAlgHom.toRingHom.comp A.val.toRingHom
      have hMk : ev.mapMatrix M = coeffMatrix π b k := rfl
      have hadj : ev.mapMatrix M.adjugate = (coeffMatrix π b k).adjugate := by
        rw [RingHom.map_adjugate, hMk]
      have hstar : (coeffMatrix π b k).adjugate = star (coeffMatrix π b k) := by
        have hd := det_coeffMatrix hπ hchar hb hspan k
        have hl : star (coeffMatrix π b k) * coeffMatrix π b k = 1 := by
          rw [star_coeffMatrix, ← coeffMatrix_mul hb hspan, inv_mul_cancel]
          ext i j
          simp [coeffMatrix, Matrix.one_apply, orthonormal_iff_ite.1 hb]
        calc (coeffMatrix π b k).adjugate
            = star (coeffMatrix π b k) * coeffMatrix π b k * (coeffMatrix π b k).adjugate := by
              rw [hl, one_mul]
          _ = star (coeffMatrix π b k) := by
              rw [mul_assoc, Matrix.mul_adjugate, hd, one_smul, mul_one]
      have := congrFun (congrFun (hadj.trans hstar) j) i
      exact this.symm
    have he : star (Θ.coeff hπ x y) = ∑ i, ∑ j, (o.repr ⟨x, hx⟩ i *
        (starRingEnd ℂ) (o.repr ⟨y, hy⟩ j)) • star (Θ.coeff hπ (b i) (b j)) := by
      refine ContinuousMap.ext fun k => ?_
      simp only [ContinuousMap.star_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, coeff, ContinuousMap.coe_mk, smul_eq_mul]
      conv_lhs => rw [hexp x hx, hexp y hy]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.star_def, map_mul, Complex.conj_conj]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [he]
    exact A.le_topologicalClosure
      (sum_mem fun i _ => sum_mem fun j _ => A.smul_mem (hkey i j) _)
  have hconj : ∀ x y, star (Θ.coeff hπ x y) ∈ A.topologicalClosure := fun x y => by
    have hd : Dense ((⨆ V : FiniteInvariant W, V.1 : Submodule ℂ K) : Set K) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2
        (topologicalClosure_iSup_finiteInvariant (W := W) hπ fun g v => Unitary.norm_map (π g) v)
    have hcl : IsClosed {q : K × K | star (Θ.coeff hπ q.1 q.2) ∈ A.topologicalClosure} :=
      A.isClosed_topologicalClosure.preimage hcont.star
    refine (hd.prod hd).induction
      (P := fun q => star (Θ.coeff hπ q.1 q.2) ∈ A.topologicalClosure) (fun q hq => ?_) hcl (x, y)
    have hdir : Directed (· ≤ ·) fun V : FiniteInvariant W => V.1 := FiniteInvariant.directed
    obtain ⟨V, hV⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hq.1
    obtain ⟨V', hV'⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hq.2
    obtain ⟨U, h₁, h₂⟩ := hdir V V'
    exact hfin U _ (h₁ hV) _ (h₂ hV')
  let B : StarSubalgebra ℂ C(Q, ℂ) :=
    { A.topologicalClosure with
      star_mem' := fun {f} hf => by
        refine (closure_minimal (s := (S : Set C(Q, ℂ))) (fun u hu => ?_)
          (A.isClosed_topologicalClosure.preimage continuous_star)) hf
        show star u ∈ A.topologicalClosure
        induction hu using Submodule.span_induction with
        | mem u hu => obtain ⟨q, rfl⟩ := hu; exact hconj q.1 q.2
        | zero => simp
        | add u v _ _ hu hv => rw [star_add]; exact add_mem hu hv
        | smul c u _ hu => rw [star_smul]; exact SMulMemClass.smul_mem _ hu }
  have hsep : B.toSubalgebra.SeparatesPoints := fun k k' hne => by
    by_contra hall
    push Not at hall
    refine hne (hinj (Subtype.ext (ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_)))
    exact hall (Θ.coeff hπ x y) ⟨Θ.coeff hπ x y,
      A.le_topologicalClosure (Submodule.subset_span ⟨(x, y), rfl⟩), rfl⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ B.topologicalClosure := htop ▸ trivial
  exact (hAcl f).1 (closure_minimal subset_rfl A.isClosed_topologicalClosure hf)

variable [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] (μ : Measure Q)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

open L2Group

include Θ hπ hchar in
/-- The regular representation embeds. -/
theorem exists_translate_isometry_scalar [Nontrivial Q] (hinj : Function.Injective π) :
    ∃ j : Lp ℂ 2 μ →ₗᵢ[ℂ] K, ∀ g f, j (translate μ g f) = (π g : K →L[ℂ] K) (j f) := by
  obtain ⟨Ω, hΩ, hΩi⟩ := Θ.exists_orthogonal_invariant hπ hchar hinj
  -- countably many coefficients
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    (Set.range fun q : K × K => Θ.coeff hπ q.1 q.2)
  obtain ⟨u, hu⟩ := hDc.exists_eq_range
    (hDd.nonempty_iff.2 ⟨⟨_, ⟨(0, 0), rfl⟩⟩⟩)
  choose P hP using fun n => (u n).2
  let T₀ : ℕ → K →L[ℂ] C(Q, ℂ) := fun n =>
    { toFun := fun y => ⟨fun k => inner ℂ ((π k : K →L[ℂ] K) (P n).2) y,
        Continuous.inner (hπ _) continuous_const⟩
      map_add' := fun y y' => ContinuousMap.ext fun k => inner_add_right _ _ _
      map_smul' := fun c y => ContinuousMap.ext fun k => by
        show inner ℂ _ (c • y) = c * inner ℂ _ y
        exact inner_smul_right _ _ _
      cont := ContinuousMap.continuous_of_continuous_uncurry _
        (show Continuous fun p : K × Q => inner ℂ ((π p.2 : K →L[ℂ] K) (P n).2) p.1 from
          ((hπ _).comp continuous_snd).inner continuous_fst) }
  let T : ℕ → K →L[ℂ] Lp ℂ 2 μ := fun n => (ofContinuous μ).comp (T₀ n)
  have hT : ∀ n g y, T n ((π g : K →L[ℂ] K) y) = translate μ g (T n y) := fun n g y => by
    show ofContinuous μ _ = translate μ g (ofContinuous μ _)
    rw [translate_ofContinuous]
    refine congrArg _ (ContinuousMap.ext fun k => ?_)
    show inner ℂ _ ((π g : K →L[ℂ] K) y) = inner ℂ ((π (g⁻¹ * k) : K →L[ℂ] K) _) y
    rw [map_mul, Submonoid.coe_mul, mul_apply_eq_comp, inner_rep_left g⁻¹, inv_inv]
  have hTa : ∀ n g f, ContinuousLinearMap.adjoint (T n) (translate μ g f) =
      (π g : K →L[ℂ] K) (ContinuousLinearMap.adjoint (T n) f) := fun n g f =>
    ext_inner_right ℂ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_rep_left,
        ContinuousLinearMap.adjoint_inner_left, hT, inner_translate_left]
  let R : ℕ → K →L[ℂ] K := fun n => LinearMap.mkContinuous (Θ.tensor.flip (Ω n)) 1 fun z => by
    rw [LinearMap.flip_apply, Θ.norm_tensor, hΩ.1, mul_one, one_mul]
  let c : ℕ → ℂ := fun n => (((1 / 2 : ℝ) ^ n / (1 + ‖T n‖) : ℝ) : ℂ)
  let F : ℕ → Lp ℂ 2 μ →L[ℂ] K := fun n => c n • (R n ∘L ContinuousLinearMap.adjoint (T n))
  have hsum : Summable F := by
    refine Summable.of_norm_bounded summable_geometric_two fun n => ?_
    have h1 : ‖R n ∘L ContinuousLinearMap.adjoint (T n)‖ ≤ 1 + ‖T n‖ :=
      ((R n).opNorm_comp_le _).trans <| by
        rw [LinearIsometryEquiv.norm_map]
        nlinarith [LinearMap.mkContinuous_norm_le (Θ.tensor.flip (Ω n)) zero_le_one
          (fun z => by rw [LinearMap.flip_apply, Θ.norm_tensor, hΩ.1, mul_one, one_mul]),
          norm_nonneg (T n), norm_nonneg (R n)]
    simp only [F, norm_smul, c, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (1 / 2 : ℝ) ^ n / (1 + ‖T n‖) * (1 + ‖T n‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let S : Lp ℂ 2 μ →L[ℂ] K := ∑' n, F n
  have hS : ∀ f, HasSum (fun n => F n f) (S f) := fun f =>
    hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ K f)
  have hF : ∀ g n f, (π g : K →L[ℂ] K) (F n f) = F n (translate μ g f) := fun g n f => by
    simp [F, R, hTa, Θ.map_tensor, hΩi]
  have hSi : ∀ g f, S (translate μ g f) = (π g : K →L[ℂ] K) (S f) := fun g f =>
    (hS _).unique (((hS f).mapL (π g : K →L[ℂ] K)).congr_fun fun n => (hF g n f).symm)
  have hinjS : Function.Injective S := (injective_iff_map_eq_zero S).2 fun f hf => by
    have h0 : ∀ m z, inner ℂ (T m z) f = 0 := fun m z => by
      have h := (hS f).mapL (innerSL ℂ (R m z))
      rw [hf, map_zero] at h
      have hs : HasSum (fun n => innerSL ℂ (R m z) (F n f)) (innerSL ℂ (R m z) (F m f)) := by
        refine hasSum_single m fun n hn => ?_
        simp [F, R, Θ.inner_tensor, hΩ.2 (Ne.symm hn)]
      have he := hs.unique h
      have hc : c m ≠ 0 := by simp only [c, ne_eq, Complex.ofReal_eq_zero]; positivity
      simpa [F, R, Θ.inner_tensor, hΩ.1, hc, ContinuousLinearMap.adjoint_inner_right] using he
    have hcoeff : ∀ q : K × K, inner ℂ (ofContinuous μ (star (Θ.coeff hπ q.1 q.2))) f = 0 := by
      intro q
      have hc : IsClosed {φ : Set.range fun q : K × K => Θ.coeff hπ q.1 q.2 |
          inner ℂ (ofContinuous μ (star φ.1)) f = 0} :=
        isClosed_eq (((ofContinuous μ).continuous.comp continuous_subtype_val.star).inner
          continuous_const) continuous_const
      refine hDd.induction (P := fun φ => inner ℂ (ofContinuous μ (star φ.1)) f = 0)
        (fun φ hφ => ?_) hc ⟨_, ⟨q, rfl⟩⟩
      obtain ⟨n, rfl⟩ := hu ▸ hφ
      rw [← hP n]
      convert h0 n (P n).1 using 2
      exact congrArg (ofContinuous μ) (ContinuousMap.ext fun k => by simp [coeff, T₀])
    let L : C(Q, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun φ => inner ℂ (ofContinuous μ (star φ)) f
        map_add' := fun φ φ' => by rw [star_add, map_add, inner_add_left]
        map_smul' := fun a φ => by
          rw [star_smul, map_smul, inner_smul_left, RingHom.id_apply, smul_eq_mul]
          simp }
    have hall : ∀ φ, inner ℂ (ofContinuous μ (star φ)) f = 0 := fun φ => by
      have hle := Submodule.topologicalClosure_minimal _
        (Submodule.span_le.2 (Set.range_subset_iff.2 hcoeff) : _ ≤ LinearMap.ker L)
        (isClosed_eq (((ofContinuous μ).continuous.comp continuous_star).inner continuous_const)
          continuous_const)
      exact hle (Θ.closure_span_coeff hπ hchar hinj ▸ (trivial : φ ∈ (⊤ : Submodule ℂ C(Q, ℂ))))
    refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
    exact (denseRange_ofContinuous μ).induction_on (p := fun v => inner ℂ v f = 0) f
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      fun φ => by simpa using hall (star φ)
  exact exists_linearIsometry_of_injective (A := fun g => (translate μ g).toContinuousLinearMap)
    (B := fun g => (π g : K →L[ℂ] K)) S hinjS hSi fun g y => ext_inner_right ℂ fun f => by
      show inner ℂ _ _ = inner ℂ (translate μ g _) f
      rw [ContinuousLinearMap.adjoint_inner_left, inner_rep_left, inner_translate_left,
        ContinuousLinearMap.adjoint_inner_left, hSi]

include Θ hπ hchar in
/-- **A faithful representation that is its own square is the regular one on `L²(Q, K)`.** -/
theorem exists_translate_equiv [Nontrivial Q] (hinj : Function.Injective π) :
    ∃ Φ : Lp K 2 μ ≃ₗᵢ[ℂ] K, ∀ g ξ, Φ (translate μ g ξ) = (π g : K →L[ℂ] K) (Φ ξ) := by
  obtain ⟨j, hj⟩ := Θ.exists_translate_isometry_scalar hπ hchar μ hinj
  have hπ' : ∀ v, Continuous fun k => (π k⁻¹ : K →L[ℂ] K) v := fun v =>
    (hπ v).comp continuous_inv
  -- into the functions
  let c : K →ₗ[ℂ] C(Q, K) :=
    { toFun := fun x => applyMap (fun k => π k⁻¹) hπ' (.const Q x)
      map_add' := fun x y => ContinuousMap.ext fun k => map_add ((π k⁻¹ : K →L[ℂ] K)) x y
      map_smul' := fun a x => ContinuousMap.ext fun k =>
        map_smul ((π k⁻¹ : K →L[ℂ] K)) a x }
  let J₁ : K →ₗᵢ[ℂ] Lp K 2 μ := ⟨(ofContinuous μ).toLinearMap.comp c, fun x => by
    rw [← mul_self_inj (norm_nonneg _) (norm_nonneg x)]
    show ‖ofContinuous μ (c x)‖ * ‖ofContinuous μ (c x)‖ = _
    have h := inner_ofContinuous μ (c x) (c x)
    have hint : ∀ k, inner ℂ (c x k) (c x k) = inner ℂ x x := fun k =>
      Unitary.inner_map_map (π k⁻¹) x x
    simp only [hint, integral_const, probReal_univ, one_smul, inner_self_eq_norm_sq_to_K] at h
    norm_cast at h
    linarith⟩
  -- and back
  have hdense : (Submodule.span ℂ (Set.range fun q : C(Q, ℂ) × K =>
      pointwise μ (fun k => π k⁻¹) hπ' (ofContinuous μ (smulConst q.1 q.2)))).topologicalClosure
      = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    have hs := span_ofContinuous_smul (Q := Q) μ (v := (id : K → K))
      (by simp [Submodule.topologicalClosure_eq_top_iff])
    rw [← Submodule.dense_iff_topologicalClosure_eq_top] at hs
    have h := (pointwise μ (fun k => π k⁻¹) hπ').surjective.denseRange.dense_image
      (pointwise μ (fun k => π k⁻¹) hπ').continuous hs
    refine h.mono ?_
    rintro _ ⟨v, hv, rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨q, rfl⟩ := hv; exact Submodule.subset_span ⟨q, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ a hu
  obtain ⟨J₂, hJ₂⟩ := exists_linearIsometry_of_inner_eq _
    (fun q : C(Q, ℂ) × K => Θ.tensor q.2 (j (ofContinuous μ q.1))) hdense fun q q' => by
      rw [LinearIsometryEquiv.inner_map_map, inner_ofContinuous_smulConst, Θ.inner_tensor,
        LinearIsometry.inner_map_map, mul_comm]
  have h₂ : ∀ g ξ, J₂ (translate μ g ξ) = (π g : K →L[ℂ] K) (J₂ ξ) := fun g => by
    refine congrFun (Continuous.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hdense)
      (by fun_prop) (by fun_prop) fun ξ hξ => ?_)
    induction hξ using Submodule.span_induction with
    | mem ξ hξ =>
      obtain ⟨q, rfl⟩ := hξ
      simp only
      rw [hJ₂ q, Θ.map_tensor, ← hj, translate_ofContinuous,
        ← hJ₂ (translateMap g q.1, (π g : K →L[ℂ] K) q.2)]
      refine congrArg J₂ ?_
      rw [pointwise_ofContinuous, pointwise_ofContinuous, translate_ofContinuous]
      refine congrArg _ (ContinuousMap.ext fun k => ?_)
      show (π (g⁻¹ * k)⁻¹ : K →L[ℂ] K) (q.1 (g⁻¹ * k) • q.2) =
        (π k⁻¹ : K →L[ℂ] K) (q.1 (g⁻¹ * k) • (π g : K →L[ℂ] K) q.2)
      rw [map_smul, map_smul, mul_inv_rev, inv_inv, map_mul π]
      rfl
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul a u _ hu => simp [hu]
  obtain ⟨Φ, hΦ⟩ := exists_linearIsometryEquiv_of_linearIsometry
    (A := fun g => (π g : K →L[ℂ] K)) (B := fun g => (translate μ g).toContinuousLinearMap) J₁ J₂
    (fun g => ⟨g⁻¹, inner_rep_left g⟩)
    (fun g x => by
      show ofContinuous μ _ = translate μ g (ofContinuous μ _)
      rw [translate_ofContinuous]
      refine congrArg _ (ContinuousMap.ext fun k => ?_)
      show (π k⁻¹ : K →L[ℂ] K) ((π g : K →L[ℂ] K) x) = (π (g⁻¹ * k)⁻¹ : K →L[ℂ] K) x
      rw [mul_inv_rev, inv_inv, map_mul π]
      rfl)
    h₂
  refine ⟨Φ.symm, fun g ξ => Φ.injective ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply, hΦ, LinearIsometryEquiv.apply_symm_apply]
  rfl

end TensorSquare

end KTheory
