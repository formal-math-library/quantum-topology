import Canon.Lemmas.HigherFusion.GappedBoundary.HalfSpaceChart

/-!
# The product with a half-interval pushed along a function

Let `M` be a framed manifold in `ℝ^r × ℝ^n` and insert a new direction `t_k`.  At the time `τ`
the pushed product is the part `x₀ = t_k - c + τ R` over the points of `M` translated by `τ η`,
for a function `R` and a translation `η` that is invariant under its own values.  At the time
`0` it is the product with a half-interval.

## Main definitions

* `HigherFusion.Push`: the data `R` and `η`.
* `HigherFusion.Push.pos`, `HigherFusion.Push.coord`: the parametrisation and its inverse.

## Main results

* `HigherFusion.Push.deriv_apply`: the derivative of the parametrisation at a fixed time.
* `HigherFusion.Push.linearIndependent_frame`: the pushed frame.
-/

open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherBord

/-- A function and a translation on `ℝ^r × ℝ^n`, the translation moving only the second factor
and unchanged along its values. -/
structure Push (n r : ℕ) where
  /-- The translation. -/
  shift : (Fin r → ℝ) × (Fin n → ℝ) → Fin n → ℝ
  /-- The function. -/
  height : (Fin r → ℝ) × (Fin n → ℝ) → ℝ
  contDiff_shift : ContDiff ℝ ∞ shift
  contDiff_height : ContDiff ℝ ∞ height
  shift_shift : ∀ y z (s : ℝ), shift (y.1, y.2 + s • shift z) = shift y

namespace Push

variable {n r : ℕ} (P : Push n r) (k : Fin (n + 1)) (c : ℝ)

/-- The parametrisation of the pushed product at all times. -/
def pos (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) :
    (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (Fin.cons (q.2.2 - c + q.1 * P.height q.2.1) q.2.1.1,
    k.insertNth q.2.2 (q.2.1.2 + q.1 • P.shift q.2.1))

/-- Its left inverse. -/
def coord (q : ℝ × (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ :=
  ((Fin.tail q.2.1,
      k.removeNth q.2.2 - q.1 • P.shift (Fin.tail q.2.1, k.removeNth q.2.2)), q.2.2 k)

/-- The inverse undoes the parametrisation. -/
theorem coord_pos (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) :
    P.coord k (q.1, P.pos k c q) = q.2 := by
  simp [coord, pos, P.shift_shift q.2.1 q.2.1 q.1]

/-- The parametrisation is smooth. -/
theorem contDiff_pos : ContDiff ℝ ∞ (P.pos k c) := by
  have hη := P.contDiff_shift
  have hR := P.contDiff_height
  refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_pi.2 fun i => ?_)
  · cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ]; fun_prop
  · cases i using k.succAboveCases with
    | x => simp only [Fin.insertNth_apply_same]; fun_prop
    | p i =>
      simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop

/-- The inverse is smooth. -/
theorem contDiff_coord : ContDiff ℝ ∞ (P.coord k) := by
  have hη := P.contDiff_shift
  unfold coord Fin.tail Fin.removeNth
  fun_prop

/-- The derivative of the parametrisation at a fixed time. -/
def deriv (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) :
    ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ →L[ℝ] (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (fderiv ℝ (P.pos k c) q).comp (ContinuousLinearMap.inr ℝ ℝ _)

/-- The derivative, written out. -/
theorem deriv_apply (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ)
    (v : ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) :
    P.deriv k c q v = (Fin.cons (v.2 + q.1 * fderiv ℝ P.height q.2.1 v.1) v.1.1,
      k.insertNth v.2 (v.1.2 + q.1 • fderiv ℝ P.shift q.2.1 v.1)) := by
  refine (fderiv_apply_eq_of_hasDerivAt_line ((P.contDiff_pos k c).differentiable (by simp) q) ?_ :
    fderiv ℝ (P.pos k c) q (0, v) = _)
  have hy : HasDerivAt (fun ε : ℝ => q.2.1 + ε • v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add q.2.1
  have ha : HasDerivAt (fun ε : ℝ => q.2.2 + ε * v.2) v.2 0 :=
    (hasDerivAt_mul_const v.2).const_add q.2.2
  have hR : HasDerivAt (fun ε : ℝ => P.height (q.2.1 + ε • v.1))
      (fderiv ℝ P.height q.2.1 v.1) 0 :=
    (P.contDiff_height.differentiable (by simp) q.2.1).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy
      (by simp)
  have hη : HasDerivAt (fun ε : ℝ => P.shift (q.2.1 + ε • v.1))
      (fderiv ℝ P.shift q.2.1 v.1) 0 :=
    (P.contDiff_shift.differentiable (by simp) q.2.1).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy
      (by simp)
  refine (hasDerivAt_pi.2 fun i => ?_).prodMk (hasDerivAt_pi.2 fun i => ?_)
  · cases i using Fin.cases with
    | zero =>
      refine (((ha.sub_const c).add (hR.const_mul q.1)).congr_of_eventuallyEq
        (.of_forall fun ε => ?_)).congr_deriv ?_
      · simp
      · simp
    | succ i => simpa [pos] using (hasDerivAt_mul_const (v.1.1 i)).const_add (q.2.1.1 i)
  · cases i using k.succAboveCases with
    | x => simpa [pos] using ha
    | p i =>
      refine ((((hasDerivAt_mul_const (v.1.2 i)).const_add (q.2.1.2 i)).add
        ((hasDerivAt_pi.1 hη i).const_mul q.1)).congr_of_eventuallyEq
        (.of_forall fun ε => ?_)).congr_deriv ?_
      · simp
      · simp

/-- The derivative is injective. -/
theorem deriv_injective (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) :
    Function.Injective (P.deriv k c q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : HasFDerivAt (fun q' : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ =>
      P.coord k (q'.1, P.pos k c q'))
      ((fderiv ℝ (P.coord k) (q.1, P.pos k c q)).comp
        ((ContinuousLinearMap.fst ℝ ℝ _).prod (fderiv ℝ (P.pos k c) q))) q :=
    ((P.contDiff_coord k).differentiable (by simp) _).hasFDerivAt.comp q
      (hasFDerivAt_fst.prodMk ((P.contDiff_pos k c).differentiable (by simp) q).hasFDerivAt)
  have he := hd.unique (hasFDerivAt_snd.congr_of_eventuallyEq (.of_forall (P.coord_pos k c)))
  have h := DFunLike.congr_fun he ((0 : ℝ), v)
  change fderiv ℝ (P.coord k) (q.1, P.pos k c q) ((0 : ℝ), P.deriv k c q v) = v at h
  rw [hv, Prod.mk_zero_zero, map_zero] at h
  exact h.symm

/-- The pushed frame of a frame: its vectors keep the height over the hyperplane, and the last
one is the new direction. -/
def frame (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ)
    (v : Fin n → (Fin r → ℝ) × (Fin n → ℝ)) (i : Fin (n + 1)) :
    (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  P.deriv k c q (Fin.lastCases (0, 1) (fun i => (v i, -(q.1 * fderiv ℝ P.height q.2.1 (v i)))) i)

/-- The height of a combination of the pushed frame is its last coefficient. -/
theorem sum_frame_zero (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ)
    (v : Fin n → (Fin r → ℝ) × (Fin n → ℝ)) (a : Fin (n + 1) → ℝ) :
    (∑ i, a i • P.frame k c q v i).1 0 = a (Fin.last n) := by
  simp [Fin.sum_univ_castSucc, frame, deriv_apply, Prod.fst_sum, Finset.sum_apply]

/-- The pushed frame is independent. -/
theorem linearIndependent_frame (q : ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ)
    {v : Fin n → (Fin r → ℝ) × (Fin n → ℝ)} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (P.frame k c q v) := by
  refine LinearIndependent.map' ?_ (P.deriv k c q).toLinearMap
    (LinearMap.ker_eq_bot.2 (P.deriv_injective k c q))
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  have h₁ := congrArg Prod.fst hg
  simp [Prod.fst_sum] at h₁
  have h := Fintype.linearIndependent_iff.1 hv _ h₁
  have h₂ := congrArg Prod.snd hg
  simp [h] at h₂
  intro i
  cases i using Fin.lastCases with
  | last => exact h₂
  | cast i => exact h i

end Push

end HigherFusion
