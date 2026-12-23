import Canon.Lemmas.FurtherNotions.FredholmK.Copies

/-!
# Rows of copies

Infinitely many copies of a Hilbert space are infinitely many rows of infinitely many copies, the
sites being pairs of numbers.

## Main definitions

* `FurtherNotions.Copies.push`: the values of a function moved to other sites.
* `FurtherNotions.Copies.row`: the values at the sites of a row.
* `FurtherNotions.Copies.rowwise`: an operator applied to every row.
* `FurtherNotions.Copies.toFirst`, `FurtherNotions.Copies.toNext`: all copies moved to the first row, and
  all rows moved to the next ones.

## Main results

* `FurtherNotions.Copies.toFirst_add_toNext`: these are complementary.
* `FurtherNotions.Copies.rowwise_eq`: an operator on every row is that on the first row and on the
  others.
-/

noncomputable section

open scoped InnerProductSpace

namespace FurtherNotions

namespace Copies

section Push

variable {ι κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {j : ι → κ} (hj : Function.Injective j)

/-- The values of a function moved to the images of the sites under an injective map. -/
def push : Copies ι V →L[ℂ] Copies κ V := (pull j hj).adjoint

/-- Moving to other sites is adjoint to moving back. -/
lemma inner_push (f : Copies ι V) (g : Copies κ V) : ⟪push hj f, g⟫_ℂ = ⟪f, pull j hj g⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

omit [CompleteSpace V] in
lemma inner_single [DecidableEq ι] (f : Copies ι V) (i : ι) (v : V) :
    ⟪f, single i v⟫_ℂ = ⟪f i, v⟫_ℂ :=
  lp.inner_single_right (𝕜 := ℂ) (G := fun _ : ι => V) i v f

@[simp]
lemma push_apply (f : Copies ι V) (i : ι) : push hj f (j i) = f i := by
  classical
  refine ext_inner_right ℂ fun v => ?_
  rw [← inner_single, inner_push, ← inner_single]
  congr 1
  ext k
  simp [single_apply, hj.eq_iff]

lemma push_of_ne (f : Copies ι V) {k : κ} (hk : ∀ i, k ≠ j i) : push hj f k = 0 := by
  classical
  refine ext_inner_right ℂ fun v => ?_
  rw [← inner_single, inner_push, inner_zero_left]
  convert inner_zero_right _
  ext i
  exact (single_apply k v (j i)).trans (if_neg (hk i).symm)

lemma push_mapC (A : V →L[ℂ] V) (f : Copies ι V) : push hj (mapC A f) = mapC A (push hj f) := by
  ext k
  by_cases hk : ∃ i, k = j i
  · obtain ⟨i, rfl⟩ := hk
    rw [push_apply, mapC_apply, mapC_apply, push_apply]
  · rw [mapC_apply, push_of_ne hj _ (not_exists.1 hk), push_of_ne hj _ (not_exists.1 hk), map_zero]

lemma pull_push (f : Copies ι V) : pull j hj (push hj f) = f := ext fun i => push_apply hj f i

end Push

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma pair_injective (m : ℕ) : Function.Injective (Nat.pair m) := fun _ _ h =>
  (Nat.pair_eq_pair.1 h).2

/-- The values at the sites of a row, the sites being pairs of numbers. -/
abbrev row (m : ℕ) : Copies ℕ V →L[ℂ] Copies ℕ V := pull (Nat.pair m) (pair_injective m)

lemma ext_row {f g : Copies ℕ V} (h : ∀ m, row m f = row m g) : f = g := by
  ext i
  have := DFunLike.congr_fun (h i.unpair.1) i.unpair.2
  simpa using this

/-- The inner product is the sum over the rows. -/
lemma hasSum_inner_row (f g : Copies ℕ V) : HasSum (fun m => ⟪row m f, row m g⟫_ℂ) ⟪f, g⟫_ℂ :=
  ((Nat.pairEquiv.hasSum_iff).2 (hasSum_inner f g)).prod_fiberwise fun m =>
    hasSum_inner (row m f) (row m g)

/-- The square of the norm is the sum over the rows. -/
lemma hasSum_norm_row_sq (f : Copies ℕ V) : HasSum (fun m => ‖row m f‖ ^ 2) (‖f‖ ^ 2) :=
  ((Nat.pairEquiv.hasSum_iff).2 (hasSum_norm_sq f)).prod_fiberwise fun m => hasSum_norm_sq (row m f)

omit [InnerProductSpace ℂ V] in
lemma summable_ofRows {g : ℕ → Copies ℕ V} (hg : Summable fun m => ‖g m‖ ^ 2)
    (h : ∀ m, HasSum (fun i => ‖g m i‖ ^ 2) (‖g m‖ ^ 2)) :
    Summable fun i : ℕ => ‖g i.unpair.1 i.unpair.2‖ ^ 2 :=
  (Nat.pairEquiv.symm.summable_iff (f := fun p : ℕ × ℕ => ‖g p.1 p.2‖ ^ 2)).2
    ((summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun m => (h m).summable,
      hg.congr fun m => (h m).tsum_eq.symm⟩)

/-- The function with given rows. -/
def ofRows (g : ℕ → Copies ℕ V) (hg : Summable fun m => ‖g m‖ ^ 2) : Copies ℕ V :=
  mk (fun i => g i.unpair.1 i.unpair.2) (summable_ofRows hg fun m => hasSum_norm_sq (g m))

lemma row_ofRows (g : ℕ → Copies ℕ V) (hg : Summable fun m => ‖g m‖ ^ 2) (m : ℕ) :
    row m (ofRows g hg) = g m := by
  ext n
  have e (F : ℕ → V) (hF) : row m (mk F hF) n = F (Nat.pair m n) := rfl
  rw [ofRows, e, Nat.unpair_pair]

/-- A bound for the norm from bounds for the rows. -/
lemma norm_ofRows_le {g : ℕ → Copies ℕ V} (hg : Summable fun m => ‖g m‖ ^ 2) {f : Copies ℕ V}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ m, ‖g m‖ ≤ c * ‖row m f‖) : ‖ofRows g hg‖ ≤ c * ‖f‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun m => ?_) ((hasSum_norm_row_sq (ofRows g hg)).congr_fun fun m => by
    rw [row_ofRows]) ((hasSum_norm_row_sq f).mul_left (c ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h m) 2

lemma summable_row (A : Copies ℕ V →L[ℂ] Copies ℕ V) (f : Copies ℕ V) :
    Summable fun m => ‖A (row m f)‖ ^ 2 :=
  .of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2)
    ((hasSum_norm_row_sq f).summable.mul_left (‖A‖ ^ 2))

/-- An operator applied to every row, as a linear map. -/
def rowwiseₗ (A : Copies ℕ V →L[ℂ] Copies ℕ V) : Copies ℕ V →ₗ[ℂ] Copies ℕ V where
  toFun f := ofRows (fun m => A (row m f)) (summable_row A f)
  map_add' f g := ext_row fun m => by
    rw [map_add, row_ofRows, row_ofRows, row_ofRows, map_add, map_add]
  map_smul' c f := ext_row fun m => by
    rw [map_smul, row_ofRows, row_ofRows, map_smul, map_smul]
    rfl

/-- An operator applied to every row. -/
def rowwise (A : Copies ℕ V →L[ℂ] Copies ℕ V) : Copies ℕ V →L[ℂ] Copies ℕ V :=
  (rowwiseₗ A).mkContinuous ‖A‖ fun f =>
    norm_ofRows_le (summable_row A f) (norm_nonneg A) fun _ => A.le_opNorm _

lemma norm_rowwise_le (A : Copies ℕ V →L[ℂ] Copies ℕ V) : ‖rowwise A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

@[simp]
lemma row_rowwise (A : Copies ℕ V →L[ℂ] Copies ℕ V) (f : Copies ℕ V) (m : ℕ) :
    row m (rowwise A f) = A (row m f) := row_ofRows _ (summable_row A f) m

/-- Acting on every row is continuous in the operator. -/
lemma continuous_rowwise :
    Continuous (rowwise : (Copies ℕ V →L[ℂ] Copies ℕ V) → (Copies ℕ V →L[ℂ] Copies ℕ V)) :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (rowwise : (Copies ℕ V →L[ℂ] Copies ℕ V) → (Copies ℕ V →L[ℂ] Copies ℕ V))
      fun A B => ContinuousLinearMap.ext fun f => ext_row fun m => by
        show row m (rowwise (A + B) f) = row m (rowwise A f + rowwise B f)
        rw [map_add, row_rowwise, row_rowwise, row_rowwise]
        rfl) 1 fun A => (norm_rowwise_le A).trans_eq (one_mul _).symm

lemma rowwise_one : rowwise (1 : Copies ℕ V →L[ℂ] Copies ℕ V) = 1 :=
  ContinuousLinearMap.ext fun _ => ext_row fun _ => row_rowwise _ _ _

lemma rowwise_mul (A B : Copies ℕ V →L[ℂ] Copies ℕ V) : rowwise (A * B) = rowwise A * rowwise B :=
  ContinuousLinearMap.ext fun f => ext_row fun m => by
    show row m (rowwise (A * B) f) = row m (rowwise A (rowwise B f))
    rw [row_rowwise, row_rowwise, row_rowwise]
    rfl

variable [CompleteSpace V]

lemma rowwise_star (A : Copies ℕ V →L[ℂ] Copies ℕ V) : rowwise (star A) = star (rowwise A) :=
  ContinuousLinearMap.ext fun f => ext_inner_right ℂ fun g => by
    refine HasSum.unique ((hasSum_inner_row _ g).congr_fun fun m => ?_)
      (ContinuousLinearMap.adjoint_inner_left (rowwise A) g f ▸ hasSum_inner_row f (rowwise A g))
    rw [row_rowwise, row_rowwise]
    exact (ContinuousLinearMap.adjoint_inner_left A _ _).symm

lemma star_rowwise_mul {A : Copies ℕ V →L[ℂ] Copies ℕ V} (h : star A * A = 1) :
    star (rowwise A) * rowwise A = 1 := by
  rw [← rowwise_star, ← rowwise_mul, h, rowwise_one]

lemma rowwise_mul_star {A : Copies ℕ V →L[ℂ] Copies ℕ V} (h : A * star A = 1) :
    rowwise A * star (rowwise A) = 1 := by
  rw [← rowwise_star, ← rowwise_mul, h, rowwise_one]

/-- All copies moved to the first row. -/
abbrev toFirst : Copies ℕ V →L[ℂ] Copies ℕ V := push (pair_injective 0)

/-- The next site in a column. -/
def next (i : ℕ) : ℕ := Nat.pair (i.unpair.1 + 1) i.unpair.2

lemma next_pair (m n : ℕ) : next (Nat.pair m n) = Nat.pair (m + 1) n := by simp [next]

lemma next_injective : Function.Injective next := fun i k h => by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  rw [← Nat.pair_unpair i, ← Nat.pair_unpair k, Nat.succ_injective h₁, h₂]

/-- All rows moved to the next ones. -/
abbrev toNext : Copies ℕ V →L[ℂ] Copies ℕ V := push next_injective

lemma row_zero_toFirst (f : Copies ℕ V) : row 0 (toFirst f) = f := pull_push _ f

lemma row_succ_toFirst (f : Copies ℕ V) (m : ℕ) : row (m + 1) (toFirst f) = 0 := ext fun _ =>
  push_of_ne _ f fun i h => by simpa using (Nat.pair_eq_pair.1 h).1

lemma row_zero_toNext (f : Copies ℕ V) : row 0 (toNext f) = 0 := ext fun _ =>
  push_of_ne _ f fun i h => by simpa using (Nat.pair_eq_pair.1 h).1

lemma row_succ_toNext (f : Copies ℕ V) (m : ℕ) : row (m + 1) (toNext f) = row m f := ext fun n => by
  rw [pull_apply, pull_apply, ← next_pair, push_apply]

omit [CompleteSpace V] in
lemma row_pull_next (f : Copies ℕ V) (m : ℕ) : row m (pull next next_injective f) = row (m + 1) f :=
  ext fun n => by rw [pull_apply, pull_apply, pull_apply, next_pair]

/-- A function is its first row and the others. -/
lemma toFirst_add_toNext (f : Copies ℕ V) :
    toFirst (row 0 f) + toNext (pull next next_injective f) = f := ext_row fun m => by
  cases m with
  | zero => rw [map_add, row_zero_toFirst, row_zero_toNext, add_zero]
  | succ m => rw [map_add, row_succ_toFirst, row_succ_toNext, row_pull_next, zero_add]

/-- An operator on every row is that on the first row and on the others. -/
lemma rowwise_eq (A : Copies ℕ V →L[ℂ] Copies ℕ V) (f : Copies ℕ V) :
    toFirst (A (row 0 f)) + toNext (rowwise A (pull next next_injective f)) = rowwise A f :=
  ext_row fun m => by
    cases m with
    | zero => rw [map_add, row_zero_toFirst, row_zero_toNext, add_zero, row_rowwise]
    | succ m => rw [map_add, row_succ_toFirst, row_succ_toNext, row_rowwise, row_rowwise,
        row_pull_next, zero_add]

end Copies

end FurtherNotions
