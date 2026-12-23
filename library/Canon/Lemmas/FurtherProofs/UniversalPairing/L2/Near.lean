/-
Square summable cocycles are close to cocycles with values in functions on finite quotients.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Cocycle
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Isotropy

/-!
# Solutions in the finite quotients near a square summable solution

Finitely supported functions `d k` on `ι × Y` give linear equations for families of functions on a
group `Y`, and an integral matrix over each finite quotient of `Y`.  Finite parts of a square
summable solution are close to solutions in deep quotients.  The cocycles of a finitely presented
group are such solutions.

## Main definitions

* `Canon.ProfiniteBoundary.stencil φ d`: the integral matrices.

## Main results

* `Canon.ProfiniteBoundary.exists_near_ker`: solutions of linear equations.
* `Canon.ProfiniteBoundary.exists_near_restrictions`: cocycles.
-/

open Filter Module
open scoped RealInnerProductSpace

namespace Canon.ProfiniteBoundary

section Stencil

variable {J : Type*} {G : J → Type} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  {Y : Type*} [Group Y] (φ : ∀ j, Y →* G j)
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- The integral matrices over the quotients with given coefficients. -/
noncomputable def stencil (d : κ → ι × Y →₀ ℤ) (j : J) : Matrix (κ × G j) (ι × G j) ℤ :=
  ∑ k, (d k).sum fun a c => c • step φ a.1 k a.2⁻¹ j

variable {φ}

theorem stencil_mem (d : κ → ι × Y →₀ ℤ) : stencil φ d ∈ stencils φ := by
  have : stencil φ d = ∑ k, ∑ a ∈ (d k).support, d k a • step φ a.1 k a.2⁻¹ := by
    ext j : 1
    simp only [Finset.sum_apply, stencil, Finsupp.sum, Pi.smul_apply]
  rw [this]
  exact sum_mem fun k _ => sum_mem fun a _ => zsmul_mem (step_mem _ _ _) _

theorem op_sum {m n α : Type*} [Fintype n] [DecidableEq n] (s : Finset α) (D : α → Matrix m n ℤ) :
    op (∑ a ∈ s, D a) = ∑ a ∈ s, op (D a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, op_add, ih]

theorem op_zsmul {m n : Type*} [Fintype n] [DecidableEq n] (c : ℤ) (D : Matrix m n ℤ) :
    op (c • D) = (c : ℝ) • op D := by
  ext v p
  simp [op_apply, Finset.mul_sum, mul_assoc]

variable [∀ j, Fintype (G j)] [Fintype ι]

theorem op_stencil_apply (d : κ → ι × Y →₀ ℤ) (j : J) (v : EuclideanSpace ℝ (ι × G j))
    (a : κ × G j) : op (stencil φ d j) v a = (d a.1).sum fun b c => c * v (b.1, a.2 * φ j b.2) := by
  rw [stencil, op_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single a.1]
  · rw [Finsupp.sum, op_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [op_zsmul, LinearMap.smul_apply, PiLp.smul_apply, op_step_apply, if_pos rfl, map_inv,
      inv_inv, smul_eq_mul]
  · intro k _ hk
    rw [Finsupp.sum, op_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [op_zsmul, LinearMap.smul_apply, PiLp.smul_apply, op_step_apply, if_neg hk.symm, smul_zero]
  · simp

end Stencil

section Finitary

variable {Y : Type*} [Group Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- The operator of the matrices on finitely supported functions on the group. -/
noncomputable def forward (d : κ → ι × Y →₀ ℤ) : (ι × Y →₀ ℝ) →ₗ[ℝ] κ × Y →₀ ℝ :=
  Finsupp.linearCombination ℝ fun n => ∑ k, (d k).sum fun a c =>
    if n.1 = a.1 then Finsupp.single (k, n.2 * a.2⁻¹) (c : ℝ) else 0

/-- The adjoint operator on finitely supported functions on the group. -/
noncomputable def backward (d : κ → ι × Y →₀ ℤ) : (κ × Y →₀ ℝ) →ₗ[ℝ] ι × Y →₀ ℝ :=
  Finsupp.linearCombination ℝ fun n =>
    (d n.1).sum fun a c => Finsupp.single (a.1, n.2 * a.2) (c : ℝ)

variable {J : Type*} {G : J → Type} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  [∀ j, Fintype (G j)] [Fintype ι] {φ : ∀ j, Y →* G j}

theorem op_stencil_pushVec (d : κ → ι × Y →₀ ℤ) (j : J) (y : ι × Y →₀ ℝ) :
    op (stencil φ d j) (pushVec (Prod.map id (φ j)) y) =
      pushVec (Prod.map id (φ j)) (forward d y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single n a =>
    rw [pushVec_single, map_smul, forward, Finsupp.linearCombination_single, map_smul, stencil,
      op_sum, LinearMap.sum_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.sum, op_sum, LinearMap.sum_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [op_zsmul, LinearMap.smul_apply, Prod.map_apply, id_eq, op_step_single]
    by_cases h : n.1 = b.1
    · rw [if_pos h, if_pos h, pushVec_single, Prod.map_apply, map_mul, id_eq]
    · rw [if_neg h, if_neg h, smul_zero, map_zero]

omit [Fintype ι] in
theorem op_transpose_stencil_pushVec (d : κ → ι × Y →₀ ℤ) (j : J) (s : κ × Y →₀ ℝ) :
    op (stencil φ d j).transpose (pushVec (Prod.map id (φ j)) s) =
      pushVec (Prod.map id (φ j)) (backward d s) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single n a =>
    rw [pushVec_single, map_smul, backward, Finsupp.linearCombination_single, map_smul, stencil,
      Matrix.transpose_sum, op_sum, LinearMap.sum_apply, Finset.sum_eq_single n.1]
    · congr 1
      rw [Finsupp.sum, Matrix.transpose_sum, op_sum, LinearMap.sum_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.transpose_smul, transpose_step, op_zsmul, LinearMap.smul_apply, Prod.map_apply,
        id_eq, op_step_single, if_pos rfl, inv_inv, pushVec_single, Prod.map_apply, map_mul, id_eq]
    · intro k _ hk
      rw [Finsupp.sum, Matrix.transpose_sum, op_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Matrix.transpose_smul, transpose_step, op_zsmul, LinearMap.smul_apply, Prod.map_apply,
        id_eq, op_step_single, if_neg hk.symm, smul_zero]
    · simp

/-- A power of `1 - DᵀD / K` moves a finitely supported function by the image of one under the
adjoint operator. -/
theorem exists_pow_pushVec_eq (d : κ → ι × Y →₀ ℤ) (K : ℝ) (q : ℕ) (y : ι × Y →₀ ℝ) :
    ∃ s : κ × Y →₀ ℝ, ∀ j, ((1 - K⁻¹ • op ((stencil φ d j).transpose * stencil φ d j)) ^ q :
      End ℝ (EuclideanSpace ℝ (ι × G j))) (pushVec (Prod.map id (φ j)) y) =
        pushVec (Prod.map id (φ j)) (y - backward d s) := by
  induction q with
  | zero => exact ⟨0, fun j => by simp⟩
  | succ q ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + K⁻¹ • forward d (y - backward d s), fun j => ?_⟩
    rw [pow_succ', Module.End.mul_apply, hs, LinearMap.sub_apply, LinearMap.smul_apply, op_mul,
      LinearMap.comp_apply, op_stencil_pushVec, op_transpose_stencil_pushVec, Module.End.one_apply,
      ← map_smul, ← map_sub, map_add, map_smul, sub_sub]

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] [Fintype ι] in
/-- A solution of the equations is orthogonal to the image of the adjoint operator. -/
theorem linearCombination_backward {d : κ → ι × Y →₀ ℤ} {z : ι × Y → ℝ}
    (hz : ∀ k x, ((d k).sum fun a c => c * z (a.1, x * a.2)) = 0) (s : κ × Y →₀ ℝ) :
    Finsupp.linearCombination ℝ z (backward d s) = 0 := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  | single n a =>
    rw [backward, Finsupp.linearCombination_single, map_smul, Finsupp.sum, map_sum]
    refine smul_eq_zero_of_right _ ((Finset.sum_congr rfl fun b _ => ?_).trans (hz n.1 n.2))
    rw [Finsupp.linearCombination_single, smul_eq_mul]

end Finitary

/-- Square summable functions are limits of finitely supported ones. -/
theorem exists_length_sub_finsupp_le {U : Type*} (z : U → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ y : U →₀ ℝ, length (z - ⇑y) ≤ η := by
  classical
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero fun x => z x ^ 2).eventually
    (ge_mem_nhds (sq_pos_of_pos hη))).exists
  refine ⟨Finsupp.indicator s fun x _ => z x,
    (Real.sqrt_le_left hη.le).2 (le_trans (le_of_eq ?_) hs)⟩
  refine (tsum_congr fun x => ?_).trans (tsum_subtype {x | x ∉ s} fun x => z x ^ 2).symm
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx]

section Near

variable {Y : Type*} [Group Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  {G : ℕ → Type} [∀ k, Group (G k)] [∀ k, DecidableEq (G k)] [∀ k, Fintype (G k)]
  {φ : ∀ k, Y →* G k} [Fintype ι]

/-- **Finite parts of a square summable solution are close to solutions in the quotients.** -/
theorem exists_near_ker (hφ : ∀ y ≠ 1, ∀ᶠ k in atTop, φ k y ≠ 1) {d : κ → ι × Y →₀ ℤ}
    {z : ι × Y → ℝ} (hz : Summable fun x => z x ^ 2)
    (hdz : ∀ k x, ((d k).sum fun a c => c * z (a.1, x * a.2)) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ y : ι × Y →₀ ℝ, length (z - ⇑y) ≤ η ∧ ∀ᶠ k in atTop,
      ‖pushVec (Prod.map id (φ k)) y - (LinearMap.ker (op (stencil φ d k))).starProjection
        (pushVec (Prod.map id (φ k)) y)‖ ≤ η := by
  obtain ⟨y, hy⟩ := exists_length_sub_finsupp_le z (half_pos hη)
  refine ⟨y, hy.trans (half_le_self hη.le), ?_⟩
  obtain ⟨C, hC, hDC⟩ := exists_norm_op_le (stencil_mem (φ := φ) d)
  set K : ℝ := C ^ 2 + 1
  set t : ℝ := ∑ n ∈ y.support, |y n| with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Λ : ℝ := length y with hΛ
  have hΛ0 : 0 ≤ Λ := length_nonneg _
  -- the error
  set δ : ℝ := η ^ 2 / (2 * (η + Λ)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨q, hq⟩ := exists_norm_starProjection_ker_sub_le (stencil_mem (φ := φ) d) (K := K)
    (by simp only [K]; nlinarith) (fun j v => by
      calc ‖op (stencil φ d j) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by gcongr; exact hDC j v
        _ ≤ K * ‖v‖ ^ 2 := by rw [mul_pow]; gcongr; simp [K])
    (show 0 < δ / (t + 1) by positivity)
  replace hq := hq q le_rfl
  obtain ⟨s, hs⟩ := exists_pow_pushVec_eq (φ := φ) d K q y
  have key (k : ℕ) : ‖(LinearMap.ker (op (stencil φ d k))).starProjection
      (pushVec (Prod.map id (φ k)) y) - pushVec (Prod.map id (φ k)) (y - backward d s)‖ ≤ δ := by
    rw [← hs]
    have h1 := map_eq_sum_smul_single
      (((LinearMap.ker (op (stencil φ d k))).starProjection.toLinearMap - (1 - K⁻¹ •
        op ((stencil φ d k).transpose * stencil φ d k)) ^ q) ∘ₗ pushVec (Prod.map id (φ k)))
      (subset_refl y.support)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      pushVec_single, one_smul] at h1
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ n ∈ y.support, |y n| * (δ / (t + 1)) := Finset.sum_le_sum fun n _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hq k n.1 (φ k n.2)) (abs_nonneg _)
      _ = t * (δ / (t + 1)) := by rw [← Finset.sum_mul]
      _ ≤ (t + 1) * (δ / (t + 1)) := by gcongr; linarith
      _ = δ := by field_simp
  classical
  filter_upwards [eventually_injOn_prodMap hφ (y.support ∪ (backward d s).support)] with k hk
  have hkey := key k
  set v := pushVec (Prod.map id (φ k)) y with hv
  set p := (LinearMap.ker (op (stencil φ d k))).starProjection v with hp
  set e := pushVec (Prod.map id (φ k)) (backward d s) with he
  rw [map_sub] at hkey
  have h1 : ⟪v - p, p⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  have h2 : ⟪e, v⟫ ≤ length (backward d s) * (η / 2) := by
    have hb := summable_sq_finsupp (backward d s)
    have e1 : ⟪e, v⟫ = ∑' n, backward d s n * y n := by
      rw [he, hv, inner_pushVec hk Finset.subset_union_right Finset.subset_union_left]
      refine (tsum_eq_sum fun n hn => ?_).symm
      rw [Finsupp.notMem_support_iff.1 (Finset.notMem_union.1 hn).2, zero_mul]
    have e2 : ∑' n, backward d s n * z n = 0 := by
      rw [← linearCombination_backward hdz s, Finsupp.linearCombination_apply, Finsupp.sum,
        tsum_eq_sum fun n hn => by rw [Finsupp.notMem_support_iff.1 hn, zero_mul]]
      rfl
    have e3 := abs_tsum_mul_le hb (summable_sq_sub hz (summable_sq_finsupp y))
    have e4 : ∑' n, backward d s n * (z - ⇑y) n = -⟪e, v⟫ := by
      simp only [Pi.sub_apply, mul_sub]
      rw [(abs_tsum_mul_le hb hz).1.tsum_sub (abs_tsum_mul_le hb (summable_sq_finsupp y)).1, e1, e2,
        zero_sub]
    rw [e4, abs_neg] at e3
    exact (le_abs_self _).trans (e3.2.trans (mul_le_mul_of_nonneg_left hy (length_nonneg _)))
  have h3 : ‖e‖ = length (backward d s) :=
    norm_pushVec (hk.mono (Finset.coe_subset.2 Finset.subset_union_right))
  have h4 : ‖v‖ = Λ := norm_pushVec (hk.mono (Finset.coe_subset.2 Finset.subset_union_left))
  have h5 : p - (v - e) = e - (v - p) := by abel
  rw [h5] at hkey
  have h6 : ‖e‖ ≤ ‖v - p‖ + δ := by
    have := norm_le_norm_add_norm_sub (v - p) e
    rw [norm_sub_rev (v - p) e] at this
    linarith
  have h7 : ‖v - p‖ ^ 2 ≤ ‖e‖ * (η / 2) + δ * Λ := by
    have e1 : ‖v - p‖ ^ 2 = ⟪e, v⟫ - ⟪e - (v - p), v⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left e, sub_sub_cancel, inner_sub_right (v - p),
        h1, sub_zero]
    have e2 : -⟪e - (v - p), v⟫ ≤ δ * Λ := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [h4]
      exact mul_le_mul_of_nonneg_right hkey hΛ0
    rw [h3]
    linarith
  have h8 : δ * (2 * (η + Λ)) = η ^ 2 := div_mul_cancel₀ _ (by positivity)
  by_contra! hlt
  nlinarith [mul_le_mul_of_nonneg_right h6 (half_pos hη).le, mul_pos hδ0 hη]

end Near

section Fox

/-- The value of the cocycle of a free group at a word is a linear function of the values at the
generators, the same for all groups of values. -/
theorem exists_freeCocycle_eq_sum {Y : Type} [Group Y] {ι : Type} (p : FreeGroup ι →* Y)
    (w : FreeGroup ι) : ∃ d : ι × Y →₀ ℤ,
      ∀ {G : Type} [Group G] (f : Y →* G) (c : ι × G → ℝ) (x : G),
        freeCocycle (fun i => f (p (FreeGroup.of i))) c w x =
          d.sum fun a n => n * c (a.1, x * f a.2) := by
  classical
  have hlift {G : Type} [Group G] (f : Y →* G) :
      FreeGroup.lift (fun i => f (p (FreeGroup.of i))) = f.comp p :=
    FreeGroup.ext_hom _ _ fun i => by simp
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun f c x => by simp [freeCocycle]⟩
  | of i => exact ⟨Finsupp.single (i, 1) 1, fun f c x => by simp⟩
  | inv_of i _ =>
    refine ⟨Finsupp.single (i, (p (FreeGroup.of i))⁻¹) (-1), fun f c x => ?_⟩
    rw [Finsupp.sum_single_index (by simp)]
    simp [freeCocycle, affinePerm]
  | mul v w hv hw =>
    obtain ⟨d, hd⟩ := hv
    obtain ⟨e, he⟩ := hw
    refine ⟨d + e.mapDomain fun a => (a.1, p v * a.2), fun f c x => ?_⟩
    rw [isCocycle_freeCocycle, hd, he, hlift, Finsupp.sum_add_index' (by simp)
      (by intros; push_cast; ring), Finsupp.sum_mapDomain_index (by simp)
      (by intros; push_cast; ring)]
    simp [mul_assoc]

/-- A cocycle of a group with generators is given by its values at the generators. -/
theorem freeCocycle_eq {Y ι G : Type*} [Group Y] [Group G] {f : Y →* G} {z : Y → G → ℝ}
    (hz : IsCocycle f z) (p : FreeGroup ι →* Y) (u : FreeGroup ι) (x : G) :
    freeCocycle (fun i => f (p (FreeGroup.of i))) (fun a => z (p (FreeGroup.of a.1)) a.2) u x =
      z (p u) x := by
  have h := isCocycle_freeCocycle (fun i => f (p (FreeGroup.of i)))
    fun a => z (p (FreeGroup.of a.1)) a.2
  have hlift : FreeGroup.lift (fun i => f (p (FreeGroup.of i))) = f.comp p :=
    FreeGroup.ext_hom _ _ fun i => by simp
  rw [hlift] at h
  exact h.ext_free (hz.comp p) (fun i x => by simp) u x

/-- A finite family of square summable functions is square summable. -/
theorem summable_sq_of_forall {ι U : Type*} [Finite ι] {c : ι × U → ℝ}
    (h : ∀ i, Summable fun x => c (i, x) ^ 2) : Summable fun a => c a ^ 2 := by
  have := Fintype.ofFinite ι
  rw [summable_prod_of_nonneg fun _ => sq_nonneg _]
  exact ⟨h, (hasSum_fintype fun i => ∑' x, c (i, x) ^ 2).summable⟩

/-- Restriction to a part of the coordinates. -/
theorem pushVec_comapDomain_apply {Y G ι κ : Type*} [Group Y] [Group G] (f : Y →* G)
    (y : (ι ⊕ κ) × Y →₀ ℝ) (a : κ × G) :
    pushVec (Prod.map id f) (y.comapDomain (Prod.map Sum.inr id)
      (Sum.inr_injective.prodMap Function.injective_id).injOn) a =
        pushVec (Prod.map id f) y (Sum.inr a.1, a.2) := by
  classical
  have hinj : (Prod.map Sum.inr id : κ × Y → (ι ⊕ κ) × Y).Injective :=
    Sum.inr_injective.prodMap Function.injective_id
  change pushVec (Prod.map id f) (Finsupp.lcomapDomain (R := ℝ) _ hinj y) a = _
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, PiLp.add_apply, hy, hz]
  | single n r =>
    obtain ⟨i | k, x⟩ := n
    · have : Finsupp.lcomapDomain (R := ℝ) _ hinj (Finsupp.single ((Sum.inl i : ι ⊕ κ), x) r) = 0 :=
        Finsupp.comapDomain_single_of_not_mem_range
          (fun ⟨y, hy⟩ => by simpa using congrArg Prod.fst hy) r hinj.injOn
      rw [this, pushVec_single_apply]
      simp
    · have : Finsupp.lcomapDomain (R := ℝ) _ hinj (Finsupp.single ((Sum.inr k : ι ⊕ κ), x) r) =
          Finsupp.single (k, x) r := Finsupp.comapDomain_single (Prod.map Sum.inr id) (k, x) r _
      rw [this, pushVec_single_apply, pushVec_single_apply]
      simp [Prod.ext_iff]

/-- Coefficients of the equations which say that a family of functions, indexed by generators and
further elements of a group, vanishes at relators and has the right values at the elements. -/
theorem exists_coefficients {Y ι κ ρ : Type} [Group Y] (p : FreeGroup ι →* Y)
    (r : ρ → FreeGroup ι) (w : κ → FreeGroup ι) :
    ∃ D : ρ ⊕ κ → (ι ⊕ κ) × Y →₀ ℤ, ∀ (G : Type) [Group G] (f : Y →* G) (c : (ι ⊕ κ) × G → ℝ),
      (∀ k x, ((D (Sum.inl k)).sum fun a n => n * c (a.1, x * f a.2)) =
        freeCocycle (fun i => f (p (FreeGroup.of i))) (fun a => c (Sum.inl a.1, a.2)) (r k) x) ∧
      ∀ k x, ((D (Sum.inr k)).sum fun a n => n * c (a.1, x * f a.2)) = c (Sum.inr k, x) -
        freeCocycle (fun i => f (p (FreeGroup.of i))) (fun a => c (Sum.inl a.1, a.2)) (w k) x := by
  classical
  have h (u : FreeGroup ι) : ∃ d : (ι ⊕ κ) × Y →₀ ℤ, ∀ (G : Type) [Group G] (f : Y →* G)
      (c : (ι ⊕ κ) × G → ℝ) (x : G), (d.sum fun a n => n * c (a.1, x * f a.2)) =
        freeCocycle (fun i => f (p (FreeGroup.of i))) (fun a => c (Sum.inl a.1, a.2)) u x := by
    obtain ⟨d, hd⟩ := exists_freeCocycle_eq_sum p u
    refine ⟨d.mapDomain (Prod.map Sum.inl id), fun G _ f c x => ?_⟩
    rw [hd, Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
    simp
  choose d hd using h
  refine ⟨Sum.elim (fun k => d (r k)) fun k => Finsupp.single (Sum.inr k, 1) 1 - d (w k),
    fun G _ f c => ⟨fun k x => hd _ _ _ _ _, fun k x => ?_⟩⟩
  rw [Sum.elim_inr, Finsupp.sum_sub_index (by intros; push_cast; ring), hd]
  simp



/-- The orthogonal projection is the closest point. -/
theorem norm_sub_starProjection_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : Submodule ℝ V} [U.HasOrthogonalProjection] (v : V) {e : V} (he : e ∈ U) :
    ‖v - U.starProjection v‖ ≤ ‖v - e‖ := by
  rw [U.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨e, he⟩ : U)

/-- **Finite parts of a square summable cocycle are close to cocycles in the quotients**, for a
finitely presented group. -/
theorem exists_near_restrictions {Y : Type} [Group Y] [Group.IsFinitelyPresented Y] {κ I : Type}
    [Fintype κ] {G : ℕ → Type} [∀ k, Group (G k)]
    [∀ k, Fintype (G k)] {φ : ∀ k, Y →* G k} (hφ : ∀ y ≠ 1, ∀ᶠ k in atTop, φ k y ≠ 1) (b : κ → Y)
    (i : κ → I) {z : Y → Y → ℝ} (hz : IsCocycle (MonoidHom.id Y) z)
    (hz2 : ∀ g, Summable fun x => z g x ^ 2) {η : ℝ} (hη : 0 < η) :
    ∃ y : κ × Y →₀ ℝ, length ((fun a => z (b a.1) a.2) - ⇑y) ≤ η ∧ ∀ᶠ k in atTop,
      ‖pushVec (Prod.map id (φ k)) y - (restrictions (φ k) b i).starProjection
        (pushVec (Prod.map id (φ k)) y)‖ ≤ η := by
  classical
  obtain ⟨n, p, hp, S, hS, hSp⟩ := Group.IsFinitelyPresented.out (G := Y)
  obtain ⟨m, r, hr⟩ : ∃ (m : ℕ) (r : Fin m → FreeGroup (Fin n)), Set.range r = S := by
    have := hS.fintype
    exact ⟨_, fun k => ((Fintype.equivFin S).symm k : FreeGroup (Fin n)), by
      rw [Set.range_comp' Subtype.val, (Fintype.equivFin S).symm.surjective.range_eq]; simp⟩
  choose w hw using fun k => hp (b k)
  obtain ⟨D, hD⟩ := exists_coefficients p r w
  have hc := summable_sq_of_forall
    (c := fun a : (Fin n ⊕ κ) × Y => z (Sum.elim (fun j => p (FreeGroup.of j)) b a.1) a.2)
    fun j => hz2 (Sum.elim (fun j => p (FreeGroup.of j)) b j)
  have hinj : (Prod.map Sum.inr id : κ × Y → (Fin n ⊕ κ) × Y).Injective :=
    Sum.inr_injective.prodMap Function.injective_id
  have hDc : ∀ k x, ((D k).sum fun a n => n *
      z (Sum.elim (fun i => p (FreeGroup.of i)) b a.1) (x * a.2)) = 0 := by
    have h := hD Y (MonoidHom.id Y) fun a => z (Sum.elim (fun i => p (FreeGroup.of i)) b a.1) a.2
    have hv := freeCocycle_eq hz p
    rintro (k | k) x
    · refine (h.1 k x).trans ((hv _ _).trans ?_)
      rw [MonoidHom.mem_ker.1 (hSp ▸ Subgroup.subset_normalClosure (hr ▸ Set.mem_range_self k)),
        hz.map_one]
    · refine (h.2 k x).trans (sub_eq_zero.2 ?_)
      exact ((hv _ _).trans (by rw [hw]; rfl)).symm
  obtain ⟨y, hy, hyk⟩ := exists_near_ker hφ hc hDc hη
  refine ⟨y.comapDomain (Prod.map Sum.inr id) hinj.injOn, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((length_comp_le (summable_sq_sub hc (summable_sq_finsupp y))
      hinj).trans hy)
    rfl
  · filter_upwards [hyk] with k hk
    set v := pushVec (Prod.map id (φ k)) y with hv
    set e := (LinearMap.ker (op (stencil φ D k))).starProjection v with he
    have heD : op (stencil φ D k) e = 0 :=
      LinearMap.mem_ker.1 (Submodule.starProjection_apply_mem _ _)
    -- the values of the solution at the elements `b k`
    have hmem : (WithLp.toLp 2 fun a => e (Sum.inr a.1, a.2) : EuclideanSpace ℝ (κ × G k)) ∈
        restrictions (φ k) b i := by
      have h := hD (G k) (φ k) e.ofLp
      have h0 : ∀ a x, ((D a).sum fun a n => n * e (a.1, x * φ k a.2)) = 0 := fun a x => by
        rw [← op_stencil_apply D k e (a, x), heD]
        rfl
      have hc := isCocycle_freeCocycle (fun i => φ k (p (FreeGroup.of i)))
        fun a => e (Sum.inl a.1, a.2)
      have hlift : FreeGroup.lift (fun i => φ k (p (FreeGroup.of i))) = (φ k).comp p :=
        FreeGroup.ext_hom _ _ fun i => by simp
      rw [hlift] at hc
      obtain ⟨z', hz', hzv⟩ := hc.exists_of_forall_relator hp hSp fun u hu x => by
        obtain ⟨a, rfl⟩ := hr.symm ▸ hu
        exact (h.1 a x).symm.trans (h0 _ x)
      refine ⟨z', hz', 0, fun a x => ?_⟩
      rw [← hw a, hzv, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero, sub_zero]
      exact sub_eq_zero.1 ((h.2 a x).symm.trans (h0 _ x))
    refine (norm_sub_starProjection_le _ hmem).trans (le_trans ?_ hk)
    rw [norm_eq_length_ofLp, norm_eq_length_ofLp]
    refine le_trans (le_of_eq ?_) (length_comp_le (summable_sq_of_finite (v - e).ofLp)
      (Sum.inr_injective.prodMap Function.injective_id : (Prod.map Sum.inr id :
        κ × G k → (Fin n ⊕ κ) × G k).Injective))
    congr 1
    ext a
    rw [WithLp.ofLp_sub, Pi.sub_apply, pushVec_comapDomain_apply]
    rfl

end Fox

end Canon.ProfiniteBoundary
