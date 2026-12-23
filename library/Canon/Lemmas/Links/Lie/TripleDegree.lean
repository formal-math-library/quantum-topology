import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.CartanPart
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Existence
import Canon.Published.Lie.TrigonometricOperator

/-!
# The operators of a triple and of its trigonometric r-matrix

Heights modulo the Coxeter number split a simple Lie algebra `g` into pieces. The operator of a
trigonometric r-matrix in the degree `n`, `Published.Lie.trigonometricOperator`, acts on the piece
of degree `n` and is zero on the other pieces. The operator of a triple,
`LieAlgebra.BelavinDrinfeld.tripleOperator`, is the same on the piece of degree `n`; on the other
pieces it is the identity for `n ≥ 0` and zero for `n < 0`.

## Main results

* `Published.Links.TrigonometricOperator.trigonometricOperator_eq_mul_gradingProj` and
  `Published.Links.TrigonometricOperator.tripleOperator_eq_add`: each of the two operators in terms
  of the other one, for compatible Cartan parts.
* `Published.Links.TrigonometricOperator.tripleOperator_comm_sub` and
  `Published.Links.TrigonometricOperator.trigonometricOperator_eq_mul`: the same for every Cartan
  part.
* `Published.Links.TrigonometricOperator.tensorOperator_iterateTensor`: the terms of the r-matrix
  with iterates of `ϑ` are the powers of one operator.
-/

noncomputable section

open TensorProduct Module LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling
open Published.Lie (iterateTensor trigonometricOperator)

namespace Published.Links.TrigonometricOperator

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
  (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target)

/-- The projection of `g` onto the piece of degree `n`: the sum of the root spaces of the roots of
height `n` modulo the Coxeter number, and the Cartan subalgebra if this number divides `n`. -/
abbrev pieceProj (b : (rootSystem H).Base) (θ : H.root) (n : ℤ) : Module.End ℂ g :=
  gradingProj (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) n

variable {T e ϑ}

/-- The official operator in a positive degree. -/
theorem trigonometricOperator_natCast_succ (r₀ : H ⊗[ℂ] H) (n : ℕ) :
    trigonometricOperator T e ϑ r₀ (n + 1 : ℕ) = Published.Lie.tensorOperator B
        (coxeterCasimir B b e (extendedPeriod b θ) (-(n + 1 : ℕ) : ℤ)) +
      Published.Lie.tensorOperator B (iterateTensor T e ϑ (n + 1)) := by
  rw [← map_add, show ((-(n + 1 : ℕ) : ℤ) : ZMod (extendedPeriod b θ)) = -(n + 1) by push_cast; rfl]
  rfl

section Normalised

variable {E F : Option b.support → g} (he : IsNormalisedRootVectors B H e)
  (hϑ : IsTripleIsomorphism T E F ϑ)
include hϑ

/-- An operator whose adjoint has values of degree `-n` vanishes on the pieces of degree other than
`n`. -/
theorem mul_pieceProj_eq {n : ℤ} {f f' : Module.End ℂ g} (h : ∀ x y, B (f x) y = B x (f' y))
    (hf' : ∀ y, f' y ∈ heightPart b (extendedPeriod b θ) (-n)) : f * pieceProj b θ n = f := by
  have hV : IsPeriodicGrading B (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) :=
    isPeriodicGrading_heightPart hθ hϑ.2.1
  refine LinearMap.ext fun x => (LinearMap.BilinForm.toDual B hϑ.1).injective
    (LinearMap.ext fun y => ?_)
  change B (f (pieceProj b θ n x)) y = B (f x) y
  rw [h, h, hV.form_gradingProj hϑ.1, hV.gradingProj_apply_self hϑ.1 (hf' y)]

/-- The projection onto a piece is the identity there. -/
theorem pieceProj_mul_self (n : ℤ) :
    pieceProj b θ n * pieceProj b θ n = (pieceProj b θ n : Module.End ℂ g) :=
  LinearMap.ext fun x => (isPeriodicGrading_heightPart hθ hϑ.2.1).gradingProj_apply_self hϑ.1
    (gradingProj_mem _ _ n x)

include he

/-- The terms of the r-matrix with iterates of `ϑ` in one degree are the powers of the step of the
triple. -/
theorem tensorOperator_iterateTensor (n : ℕ) :
    Published.Lie.tensorOperator B (iterateTensor T e ϑ n) =
      ∑ k ∈ Finset.range (finrank ℂ g), tripleStep T e ϑ n ^ (k + 1) := by
  classical
  obtain ⟨a, -, ha⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  have hs : B.IsSymm := ⟨fun x y => by simp [ha, LieModule.traceForm_comm ℂ g g x y]⟩
  have hbound := le_finrank_of_isSourceChain hθ he hϑ.2.2.1 hϑ hs hϑ.2.1
  have hfin := finite_chainIndex T hbound
  rw [← sum_chainOperator_eq_sum_pow T ϑ ha he (fun _ => hfin.mem_toFinset)
    (fun n β hβ k => tripleStep_pow_apply_root hθ he hϑ.2.2.1 hϑ hs hϑ.2.1 hβ k) hbound n,
    ← Finset.sum_filter]
  have hset : {p : ℕ × (T.source → ℕ) | 1 ≤ p.1 ∧ ∑ γ, p.2 γ = n ∧
      (∃ β : H.root, sourceSum T p.2 = (rootSystem H).root β) ∧
      IsSourceChain T p.1 (sourceSum T p.2)} =
      ↑(hfin.toFinset.filter fun p => sourceDegree T p.2 = n) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset, sourceDegree, ← Nat.cast_sum,
      Nat.cast_inj]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  change Published.Lie.tensorOperator B (∑ᶠ p ∈ {p : ℕ × (T.source → ℕ) | 1 ≤ p.1 ∧ ∑ γ, p.2 γ = n ∧
      (∃ β : H.root, sourceSum T p.2 = (rootSystem H).root β) ∧
      IsSourceChain T p.1 (sourceSum T p.2)},
    e (-sourceSum T p.2) ⊗ₜ[ℂ] iterateOn ϑ p.1 (e (sourceSum T p.2))) = _
  rw [hset, finsum_mem_coe_finset, map_sum]
  rfl

/-- The same for the adjoints. -/
theorem tensorOperator_comm_iterateTensor (n : ℕ) :
    Published.Lie.tensorOperator B (TensorProduct.comm ℂ g g (iterateTensor T e ϑ n)) =
      ∑ k ∈ Finset.range (finrank ℂ g), tripleBackStep T e ϑ (-n) ^ (k + 1) := by
  obtain ⟨a, -, ha⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  have hs : B.IsSymm := ⟨fun x y => by simp [ha, LieModule.traceForm_comm ℂ g g x y]⟩
  refine LinearMap.ext fun x => (LinearMap.BilinForm.toDual B hϑ.1).injective
    (LinearMap.ext fun y => ?_)
  change B _ y = B _ y
  refine (LinearMap.BilinForm.apply_tensorOperator_comm hs _ x y).trans ?_
  change B x (Published.Lie.tensorOperator B _ y) = _
  rw [tensorOperator_iterateTensor he hϑ, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs.eq, form_tripleStep_pow T e ϑ hs, hs.eq]

/-- The operator of the component `t_{-n}` of the Casimir tensor is the projection onto the piece of
degree `n`. -/
theorem tensorOperator_coxeterCasimir (n : ℤ) : Published.Lie.tensorOperator B
    (coxeterCasimir B b e (extendedPeriod b θ) (-n : ℤ)) = pieceProj b θ n := by
  obtain ⟨a, ha, hB⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  obtain ⟨-, hs, -⟩ := nondegenerate_of_eq_mul ha hB
  have hV : IsPeriodicGrading B (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) :=
    isPeriodicGrading_heightPart hθ hϑ.2.1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -n % extendedPeriod b θ :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hV.ne_zero))⟩
  have hd : (extendedPeriod b θ : ℤ) ∣ -n - j := hj ▸ Int.dvd_self_sub_emod
  have hz : ((-n : ℤ) : ZMod (extendedPeriod b θ)) = j := by
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
    exact hd
  refine LinearMap.ext fun y => (LinearMap.BilinForm.toDual B hϑ.1).injective
    (LinearMap.ext fun x => ?_)
  change B _ x = B _ x
  rw [hz, hs.eq, hs.eq (pieceProj b θ n y)]
  change B x (B.tensorOperator _ y) = _
  rw [← LinearMap.BilinForm.apply_tensorOperator_comm hs,
    tensorOperator_comm_coxeterCasimir ha hB he hV, hV.form_gradingProj hϑ.1,
    hV.gradingProj_eq_of_dvd hϑ.1 (by rwa [show -(j : ℤ) - n = -n - j by ring])]

/-- The operator of the proofs from the official one: in the degrees `n ≥ 0` the identity on the
pieces of other degrees is added. This holds for every Cartan part `r₀`; in the place of `r₀` stands
`(Ω₀ - r₀)²¹`, which is `r₀` for a compatible Cartan part. -/
theorem tripleOperator_comm_sub (r₀ : H ⊗[ℂ] H) (n : ℤ) :
    tripleOperator T e ϑ (TensorProduct.comm ℂ H H (cartanCasimir B H - r₀)) n =
      trigonometricOperator T e ϑ r₀ n + if 0 ≤ n then 1 - pieceProj b θ n else 0 := by
  rw [← tensorOperator_coxeterCasimir he hϑ]
  match n with
  | 0 =>
    have h0 : coxeterCasimir B b e (extendedPeriod b θ) ((-0 : ℤ) : ZMod _) = TensorProduct.map
        (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H) := by
      rw [neg_zero, Int.cast_zero]
      exact coxeterCasimir_zero hθ
    rw [tripleOperator, if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos le_rfl, h0,
      ← TensorProduct.map_comm, TensorProduct.comm_comm, map_sub, map_sub]
    exact (sub_sub_eq_add_sub _ _ _).trans (by rw [add_comm, add_sub_assoc]; rfl)
  | (n + 1 : ℕ) =>
    rw [tripleOperator, if_pos (by positivity), if_pos (by positivity), Finset.sum_range_succ',
      ← tensorOperator_iterateTensor he hϑ, pow_zero, trigonometricOperator_natCast_succ]
    abel
  | .negSucc n =>
    rw [tripleOperator, if_neg (by omega), if_pos (by omega), if_neg (by omega), add_zero,
      Int.negSucc_eq, ← Nat.cast_succ, ← tensorOperator_comm_iterateTensor he hϑ, ← map_neg]
    rfl

/-- The official operator of degree `n` vanishes on the pieces of other degrees. -/
theorem trigonometricOperator_mul_pieceProj (r₀ : H ⊗[ℂ] H) (n : ℤ) :
    trigonometricOperator T e ϑ r₀ n * pieceProj b θ n = trigonometricOperator T e ϑ r₀ n := by
  obtain ⟨a, -, ha⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  have hs : B.IsSymm := ⟨fun x y => by simp [ha, LieModule.traceForm_comm ℂ g g x y]⟩
  have hpow {f : Module.End ℂ g} (hf : f * pieceProj b θ n = f) (m : ℕ) :
      (∑ k ∈ Finset.range m, f ^ (k + 1)) * pieceProj b θ n =
        ∑ k ∈ Finset.range m, f ^ (k + 1) := by
    simp only [Finset.sum_mul, pow_succ, mul_assoc, hf]
  have h := tripleOperator_comm_sub he hϑ r₀ n
  rcases lt_trichotomy 0 n with hn | rfl | hn
  · rw [if_pos hn.le, tripleOperator, if_pos hn, Finset.sum_range_succ', pow_zero,
      add_sub_left_comm, add_comm, add_right_inj, eq_sub_iff_add_eq] at h
    rw [← h, add_mul, hpow, pieceProj_mul_self hϑ]
    refine mul_pieceProj_eq hϑ (form_tripleStep T e ϑ hs n) fun y => ?_
    rw [tripleBackStep, LinearMap.coe_sum, Finset.sum_apply]
    refine sum_mem fun β hβ => Submodule.smul_mem _ _ ?_
    obtain ⟨c, -, -, hsum, hls, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
    refine rootSpace_labelSum_le_heightPart hθ (c := -c) (by simp [hsum]) ?_
    rw [labelSum_neg, hls]
    exact mem_rootSpace_neg_normalised he β
  · refine mul_pieceProj_eq hϑ (f' := cartanOperator B r₀) (fun x y => ?_) fun y => ?_
    · rw [hs.eq, hs.eq x]
      exact (LinearMap.BilinForm.apply_tensorOperator_comm hs _ y x).symm
    · rw [neg_zero]
      exact mem_heightPart_zero _ (cartanOperator_mem r₀ y)
  · rw [if_neg (by omega), add_zero, tripleOperator, if_neg (by omega), if_pos hn] at h
    rw [← h, neg_mul, hpow]
    refine mul_pieceProj_eq hϑ (fun x y => ?_)
      (tripleStep_mem_heightPart hθ he hϑ.2.2.1 hϑ (-n))
    rw [hs.eq, hs.eq x, form_tripleStep T e ϑ hs, neg_neg]

/-- The official operator from the one of the proofs: its restriction to the piece of degree `n`.
This holds for every Cartan part `r₀`; in the place of `r₀` stands `(Ω₀ - r₀)²¹`, which is `r₀` for
a compatible Cartan part. -/
theorem trigonometricOperator_eq_mul (r₀ : H ⊗[ℂ] H) (n : ℤ) :
    trigonometricOperator T e ϑ r₀ n =
      tripleOperator T e ϑ (TensorProduct.comm ℂ H H (cartanCasimir B H - r₀)) n *
        pieceProj b θ n := by
  rw [tripleOperator_comm_sub he hϑ, add_mul, trigonometricOperator_mul_pieceProj he hϑ]
  split_ifs
  · rw [sub_mul, one_mul, pieceProj_mul_self hϑ, sub_self, add_zero]
  · rw [zero_mul, add_zero]

variable {r₀ : H ⊗[ℂ] H} (hr₀ : IsCompatibleCartanPart T r₀)
include hr₀

/-- For a compatible Cartan part the operator of the r-matrix in the degree `n` is the one of the
triple on the piece of degree `n`, and it vanishes on the other pieces. -/
theorem trigonometricOperator_eq_mul_gradingProj (n : ℤ) : trigonometricOperator T e ϑ r₀ n =
    tripleOperator T e ϑ r₀ n *
      gradingProj (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) n := by
  have h := trigonometricOperator_eq_mul he hϑ r₀ n
  rwa [← hr₀.1, add_sub_cancel_left, TensorProduct.comm_comm] at h

/-- For a compatible Cartan part the operator of the triple in the degree `n` is the one of the
r-matrix, plus the identity on the pieces of other degrees if `n ≥ 0`. -/
theorem tripleOperator_eq_add (n : ℤ) : tripleOperator T e ϑ r₀ n =
    trigonometricOperator T e ϑ r₀ n + if 0 ≤ n then
      1 - gradingProj (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) n else 0 := by
  have h := tripleOperator_comm_sub he hϑ r₀ n
  rwa [← hr₀.1, add_sub_cancel_left, TensorProduct.comm_comm] at h

end Normalised

end Published.Links.TrigonometricOperator

end
