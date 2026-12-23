import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The truncated shift on two strings and its evaluation map

`Amb N` is the hermitian space with orthonormal basis `e a j`, `a < 2`, `j < N`. The lowering map
`lower` sends `e a (j + 1)` to `e a j` and kills `e a 0`; its adjoint on the vectors without top
coordinate is `raise`; `eval` sends `e a j` to the `a`-th basis vector of `ℂ²`.

For a subspace `L`, killed by a power of `lower` below `N` and mapped into itself by `lower`, the
evaluation restricts to an isometry from `(lower⁻¹ L) ⊓ Lᗮ` onto `ℂ²` (Cautis–Kamnitzer). This is
the input of the homeomorphism between the `(n, n)` Springer fibre and a union of tori of spheres.
-/

noncomputable section

open Module

namespace Khovanov.SpringerFibre

/-- The hermitian plane `ℂ²`. -/
abbrev Plane : Type := EuclideanSpace ℂ (Fin 2)

/-- The hermitian space with orthonormal basis `e a j`, `a < 2`, `j < N`. -/
abbrev Amb (N : ℕ) : Type := EuclideanSpace ℂ (Fin 2 × Fin N)

variable {N : ℕ}

/-- The coordinate at `e a j`, extended by zero for `j ≥ N`. -/
def coeff (w : Amb N) (a : Fin 2) (j : ℕ) : ℂ :=
  if h : j < N then w (a, ⟨j, h⟩) else 0

/-- The coefficient at an index below `N` is the coordinate. -/
theorem coeff_apply (w : Amb N) (a : Fin 2) (j : Fin N) : coeff w a j = w (a, j) := by
  simp [coeff]

/-- The coefficients from `N` on vanish. -/
theorem coeff_of_le (w : Amb N) (a : Fin 2) {j : ℕ} (h : N ≤ j) : coeff w a j = 0 :=
  dif_neg h.not_gt

/-- The coefficients of zero vanish. -/
@[simp]
theorem coeff_zero (a : Fin 2) (j : ℕ) : coeff (0 : Amb N) a j = 0 := by
  unfold coeff
  split_ifs <;> rfl

/-- Coefficients are additive. -/
theorem coeff_add (v w : Amb N) (a : Fin 2) (j : ℕ) :
    coeff (v + w) a j = coeff v a j + coeff w a j := by
  unfold coeff
  split_ifs <;> simp

/-- Coefficients are homogeneous. -/
theorem coeff_smul (c : ℂ) (w : Amb N) (a : Fin 2) (j : ℕ) :
    coeff (c • w) a j = c * coeff w a j := by
  unfold coeff
  split_ifs <;> simp

/-- A vector is determined by its coefficients. -/
theorem coeff_ext {v w : Amb N} (h : ∀ a j, coeff v a j = coeff w a j) : v = w := by
  ext ⟨a, j⟩
  simpa [coeff_apply] using h a j

/-- The lowering map `z`: `e a (j + 1) ↦ e a j`, `e a 0 ↦ 0`. -/
def lower (N : ℕ) : Amb N →ₗ[ℂ] Amb N where
  toFun w := WithLp.toLp 2 fun p => coeff w p.1 (p.2 + 1)
  map_add' v w := by ext p; simp [coeff_add]
  map_smul' c w := by ext p; simp [coeff_smul]

/-- The raising map: `e a j ↦ e a (j + 1)`, the top vectors `↦ 0`. -/
def raise (N : ℕ) : Amb N →ₗ[ℂ] Amb N where
  toFun w := WithLp.toLp 2 fun p => if (p.2 : ℕ) = 0 then 0 else coeff w p.1 (p.2 - 1)
  map_add' v w := by ext p; simp [coeff_add]; split_ifs <;> simp
  map_smul' c w := by ext p; simp [coeff_smul]

/-- The evaluation: `e a j ↦` the `a`-th basis vector of `ℂ²`. -/
def eval (N : ℕ) : Amb N →ₗ[ℂ] Plane where
  toFun w := WithLp.toLp 2 fun a => ∑ j : Fin N, w (a, j)
  map_add' v w := by ext a; simp [Finset.sum_add_distrib]
  map_smul' c w := by ext a; simp [Finset.mul_sum]

/-- Evaluation adds up the coordinates of each string. -/
theorem eval_apply (w : Amb N) (a : Fin 2) : eval N w a = ∑ j : Fin N, w (a, j) := rfl

/-- Lowering shifts the coefficients down by one. -/
@[simp]
theorem coeff_lower (w : Amb N) (a : Fin 2) (j : ℕ) :
    coeff (lower N w) a j = coeff w a (j + 1) := by
  by_cases h : j < N
  · simp [coeff, lower, h]
  · rw [coeff_of_le _ _ (not_lt.1 h), coeff_of_le _ _ (Nat.le_succ_of_le (not_lt.1 h))]

/-- Raising leaves nothing at index zero. -/
theorem coeff_raise_zero (w : Amb N) (a : Fin 2) : coeff (raise N w) a 0 = 0 := by
  simp [coeff, raise]

/-- Raising shifts the coefficients up by one, below the top. -/
theorem coeff_raise_succ (w : Amb N) (a : Fin 2) {j : ℕ} (h : j + 1 < N) :
    coeff (raise N w) a (j + 1) = coeff w a j := by
  simp [coeff, raise, h, Nat.lt_of_succ_lt h]

/-- The subspace spanned by the `e a j` with `j < k`. -/
def low (N k : ℕ) : Submodule ℂ (Amb N) where
  carrier := {w | ∀ a j, k ≤ j → coeff w a j = 0}
  add_mem' {v w} hv hw a j h := by rw [coeff_add, hv a j h, hw a j h, add_zero]
  zero_mem' _ _ _ := coeff_zero _ _
  smul_mem' c w hw a j h := by rw [coeff_smul, hw a j h, mul_zero]

/-- The low subspace consists of the vectors with coefficients vanishing from its bound on. -/
theorem mem_low {k : ℕ} {w : Amb N} : w ∈ low N k ↔ ∀ a j, k ≤ j → coeff w a j = 0 := Iff.rfl

/-- The low subspace of bound zero is trivial. -/
theorem low_zero : low N 0 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hw => coeff_ext fun a j => by simp [hw a j j.zero_le]

/-- The low subspaces increase with the bound. -/
theorem low_mono {k l : ℕ} (h : k ≤ l) : low N k ≤ low N l :=
  fun _ hw a j hj => hw a j (h.trans hj)

/-- The preimage of `low k` under the lowering map is `low (k + 1)`. -/
theorem comap_low (k : ℕ) : (low N k).comap (lower N) = low N (k + 1) := by
  ext w
  simp only [Submodule.mem_comap, mem_low, coeff_lower]
  refine ⟨fun h a j hj => ?_, fun h a j hj => h a (j + 1) (by omega)⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact h a i (by omega)

/-- Raising is a right inverse of lowering on vectors without top coordinate. -/
theorem lower_raise {k : ℕ} (hk : k < N) {w : Amb N} (hw : w ∈ low N k) :
    lower N (raise N w) = w := by
  refine coeff_ext fun a j => ?_
  rw [coeff_lower]
  by_cases h : j + 1 < N
  · exact coeff_raise_succ w a h
  · rw [coeff_of_le _ _ (not_lt.1 h), hw a j (by omega)]

/-- The kernel of lowering is the low subspace of bound one. -/
theorem mem_ker_lower {w : Amb N} : w ∈ LinearMap.ker (lower N) ↔ w ∈ low N 1 := by
  rw [← comap_low, low_zero, LinearMap.ker]

/-- The kernel of lowering is the plane of the bottom vectors. -/
theorem finrank_ker_lower (hN : 0 < N) : finrank ℂ (LinearMap.ker (lower N)) = 2 := by
  let f : LinearMap.ker (lower N) →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi fun a => (PiLp.projₗ 2 (fun _ : Fin 2 × Fin N => ℂ) (a, ⟨0, hN⟩)).comp
      (LinearMap.ker (lower N)).subtype
  have hf : ∀ (w : LinearMap.ker (lower N)) a, f w a = coeff (w : Amb N) a 0 := fun w a => by
    simp [f, coeff, hN]
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun w hw => Subtype.ext (coeff_ext fun a j => ?_),
      fun v => ⟨⟨WithLp.toLp 2 fun p => if (p.2 : ℕ) = 0 then v p.1 else 0, ?_⟩, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa [hf] using congrFun hw a
      · simpa using mem_low.1 (mem_ker_lower.1 w.2) a j hj
    · refine mem_ker_lower.2 fun a j hj => ?_
      unfold coeff
      split_ifs
      · simp [Nat.pos_iff_ne_zero.1 hj]
      · rfl
    · funext a
      simp [hf, coeff, hN]
  rw [(LinearEquiv.ofBijective f hbij).finrank_eq, finrank_fin_fun]

/-- The preimage under lowering of a subspace without top coordinates has two dimensions more. -/
theorem finrank_comap_lower {k : ℕ} (hk : k < N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N k) :
    finrank ℂ (L.comap (lower N)) = finrank ℂ L + 2 := by
  let f : L.comap (lower N) →ₗ[ℂ] L := (lower N).restrict fun _ h => h
  have hsurj : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun l =>
    ⟨⟨raise N l, by simp [lower_raise hk (hL l.2)]⟩,
      Subtype.ext (lower_raise hk (hL l.2))⟩
  have hker : LinearMap.ker f =
      (LinearMap.ker (lower N)).comap (L.comap (lower N)).subtype := by
    ext w; simp [f, Subtype.ext_iff]
  have h := f.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, hker, (Submodule.comapSubtypeEquivOfLe (fun w hw => by
    simp [Submodule.mem_comap, LinearMap.mem_ker.1 hw] :
      LinearMap.ker (lower N) ≤ L.comap (lower N))).finrank_eq,
    finrank_ker_lower (Nat.zero_lt_of_lt hk)] at h
  omega

/-- The preimage under lowering is injective on subspaces without top coordinates. -/
theorem comap_lower_injective {k : ℕ} (hk : k < N) {L L' : Submodule ℂ (Amb N)}
    (hL : L ≤ low N k) (hL' : L' ≤ low N k) (h : L.comap (lower N) = L'.comap (lower N)) :
    L = L' := by
  refine le_antisymm (fun l hl => ?_) fun l hl => ?_
  · have h1 : raise N l ∈ L.comap (lower N) := by simpa [lower_raise hk (hL hl)] using hl
    rw [h] at h1
    simpa [lower_raise hk (hL hl)] using h1
  · have h1 : raise N l ∈ L'.comap (lower N) := by simpa [lower_raise hk (hL' hl)] using hl
    rw [← h] at h1
    simpa [lower_raise hk (hL' hl)] using h1

/-- The sum of the coordinates strictly above, coordinate by coordinate: `z + z² + ⋯`. -/
def tail (w : Amb N) : Amb N :=
  WithLp.toLp 2 fun p => ∑ j : Fin N, if p.2 < j then w (p.1, j) else 0

/-- A coordinate sum above `j` splits off its first term. -/
theorem tail_eq (w : Amb N) : tail w = lower N (w + tail w) := by
  refine coeff_ext fun a j => ?_
  rw [coeff_lower, coeff_add]
  by_cases h : j + 1 < N
  · simp only [coeff, dif_pos h, dif_pos (Nat.lt_of_succ_lt h), tail]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j + 1, h⟩ : Fin N)),
      if_pos (by simp [Fin.lt_def])]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨j + 1, h⟩ : Fin N)), if_neg (lt_irrefl _),
      add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℕ) ≠ j + 1 := fun e => Finset.ne_of_mem_erase hi (Fin.ext e)
    simp only [Fin.lt_def]
    rcases lt_trichotomy (i : ℕ) (j + 1) with h1 | h1 | h1
    · rw [if_neg (by omega), if_neg (by omega)]
    · omega
    · rw [if_pos (by omega), if_pos h1]
  · rw [coeff_of_le w a (not_lt.1 h), coeff_of_le (tail w) a (not_lt.1 h), add_zero]
    unfold coeff
    split_ifs
    · show (∑ i : Fin N, if (⟨j, ‹j < N›⟩ : Fin N) < i then w (a, i) else 0) = 0
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      simp only [Fin.lt_def]
      omega
    · rfl

/-- If lowering maps `L` into itself and `w` into `L`, then all the `z^d w` add up in `L`. -/
theorem tail_mem {L : Submodule ℂ (Amb N)} (hinv : L ≤ L.comap (lower N)) {w : Amb N}
    (hw : lower N w ∈ L) : tail w ∈ L := by
  suffices h : ∀ d i, N ≤ i + d → ((lower N) ^ i) (tail w) ∈ L by simpa using h N 0 (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    have h0 : ((lower N) ^ i) (tail w) = 0 := by
      refine coeff_ext fun a j => ?_
      suffices h : ∀ (i : ℕ) (v : Amb N) (j : ℕ),
          coeff (((lower N) ^ i) v) a j = coeff v a (j + i) by
        rw [h, coeff_of_le _ _ (by omega), coeff_zero]
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro v j
        rw [pow_succ', Module.End.mul_apply, coeff_lower, ih, Nat.add_right_comm, Nat.add_assoc]
    rw [h0]
    exact zero_mem _
  | succ d ih =>
    intro i hi
    rw [tail_eq w, map_add, map_add]
    refine add_mem ?_ ?_
    · clear ih hi
      induction i with
      | zero => simpa using hw
      | succ i ih' => rw [pow_succ', Module.End.mul_apply]; exact hinv ih'
    · rw [← Module.End.mul_apply, ← pow_succ]
      exact ih (i + 1) (by omega)

/-- The inner product of two evaluations. -/
theorem inner_eval (v w : Amb N) : inner ℂ (eval N v) (eval N w) =
    inner ℂ v w + inner ℂ v (tail w) + inner ℂ (tail v) w := by
  simp only [PiLp.inner_apply, eval_apply, tail, Fintype.sum_prod_type, RCLike.inner_apply,
    map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ∀ i j : Fin N, w (a, j) * (starRingEnd ℂ) (v (a, i)) =
      (if i = j then w (a, j) * (starRingEnd ℂ) (v (a, i)) else 0) +
      (if i < j then w (a, j) * (starRingEnd ℂ) (v (a, i)) else 0) +
      (if j < i then w (a, j) * (starRingEnd ℂ) (v (a, i)) else 0) := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  calc _ = ∑ i, ∑ j, w (a, j) * (starRingEnd ℂ) (v (a, i)) := rfl
    _ = _ := by
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp

/-- The two-dimensional space `z⁻¹ L ⊖ L` of the possible next steps of a flag through `L`. -/
def steps (L : Submodule ℂ (Amb N)) : Submodule ℂ (Amb N) := L.comap (lower N) ⊓ Lᗮ

/-- `eval` is isometric on `steps L` when lowering maps `L` into itself. -/
theorem inner_eval_of_mem_steps {L : Submodule ℂ (Amb N)} (hinv : L ≤ L.comap (lower N))
    {v w : Amb N} (hv : v ∈ steps L) (hw : w ∈ steps L) :
    inner ℂ (eval N v) (eval N w) = inner ℂ v w := by
  rw [inner_eval, Submodule.inner_left_of_mem_orthogonal (tail_mem hinv hw.1) hv.2,
    Submodule.inner_right_of_mem_orthogonal (tail_mem hinv hv.1) hw.2, add_zero, add_zero]

/-- The space of steps over an invariant subspace below the top is two-dimensional. -/
theorem finrank_steps {k : ℕ} (hk : k < N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N k)
    (hinv : L ≤ L.comap (lower N)) : finrank ℂ (steps L) = 2 := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal hinv
  rw [finrank_comap_lower hk hL, inf_comm] at h
  unfold steps
  omega

/-- `eval` restricted to `steps L`. -/
def evalSteps (L : Submodule ℂ (Amb N)) : steps L →ₗ[ℂ] Plane :=
  (eval N).comp (steps L).subtype

/-- `eval` maps `steps L` bijectively onto `ℂ²`. -/
theorem evalSteps_bijective {k : ℕ} (hk : k < N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N k)
    (hinv : L ≤ L.comap (lower N)) : Function.Bijective (evalSteps L) := by
  have hinj : Function.Injective (evalSteps L) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext ?_
    have h := inner_eval_of_mem_steps hinv w.2 w.2
    rw [show eval N (w : Amb N) = 0 from hw, inner_zero_left] at h
    exact inner_self_eq_zero.1 h.symm
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [finrank_steps hk hL hinv, finrank_euclideanSpace_fin]

/-- Raising a vector without top coordinate keeps its evaluation. -/
theorem eval_raise {k : ℕ} (hk : k < N) {w : Amb N} (hw : w ∈ low N k) :
    eval N (raise N w) = eval N w := by
  ext a
  have h : ∀ v : Amb N, eval N v a = ∑ j ∈ Finset.range N, coeff v a j := fun v => by
    simp [eval_apply, Finset.sum_range, coeff_apply]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [h, h, Finset.sum_range_succ', Finset.sum_range_succ, coeff_raise_zero, add_zero,
    hw a M (by omega), add_zero]
  exact Finset.sum_congr rfl fun j hj =>
    coeff_raise_succ w a (Nat.succ_lt_succ (Finset.mem_range.1 hj))

/-- Raising is adjoint to lowering. -/
theorem inner_raise (v w : Amb N) : inner ℂ v (raise N w) = inner ℂ (lower N v) w := by
  have h : ∀ x y : Amb N, inner ℂ x y =
      ∑ a, ∑ j ∈ Finset.range N, coeff y a j * (starRingEnd ℂ) (coeff x a j) := fun x y => by
    simp [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply, Finset.sum_range,
      coeff_apply]
  rw [h, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', coeff_raise_zero, zero_mul, add_zero, Finset.sum_range_succ]
  simp only [coeff_lower, coeff_of_le v a le_rfl, map_zero, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun j hj => by
    rw [coeff_raise_succ w a (Nat.succ_lt_succ (Finset.mem_range.1 hj))]

end Khovanov.SpringerFibre
