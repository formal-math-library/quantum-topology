import Canon.Published2.CuntzAlgebra
import Canon.Published2.CuntzWords
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The Cuntz algebras are not zero

The isometries that prepend a letter to the infinite words are a Cuntz family, so the Cuntz algebra acts on
the Hilbert space of the infinite words.
-/

noncomputable section

open scoped lp InnerProductSpace

universe u

namespace Published2.CuntzWords

variable {ι : Type u}

open Classical in
/-- The basis vector of a word. -/
def single (w : ℕ → ι) : ℓ²(ℕ → ι, ℂ) := lp.single 2 w (1 : ℂ)

theorem single_apply_self (w : ℕ → ι) : single w w = 1 := by
  classical exact lp.single_apply_self _ _ _

theorem single_apply_ne {v w : ℕ → ι} (h : v ≠ w) : single w v = 0 := by
  classical exact lp.single_apply_ne _ _ _ h

theorem inner_single (w : ℕ → ι) (f : ℓ²(ℕ → ι, ℂ)) : ⟪single w, f⟫_ℂ = f w := by
  classical
  simp [single, lp.inner_single_left]

theorem prepend_single (i : ι) (w : ℕ → ι) :
    prepend i (single w) = single fun n => n.casesOn i w := by
  classical
  refine lp.ext (funext fun v => ?_)
  change (if v 0 = i then single w (fun n => v (n + 1)) else 0) = _
  by_cases h : v = fun n => n.casesOn i w
  · subst h
    rw [single_apply_self]
    exact (if_pos rfl).trans (single_apply_self _).symm
  · rw [single_apply_ne h]
    refine ite_eq_right_iff.2 fun h0 => single_apply_ne fun h1 => h (funext fun n => ?_)
    cases n with
    | zero => exact h0
    | succ n => exact congrFun h1 n

/-- The adjoint reads a function at the longer word. -/
theorem strip_apply (i : ι) (f : ℓ²(ℕ → ι, ℂ)) (w : ℕ → ι) :
    strip i f w = f (fun n => n.casesOn i w) := by
  rw [← inner_single, strip, ContinuousLinearMap.adjoint_inner_right, ← inner_single]
  exact congrArg (⟪·, f⟫_ℂ) (prepend_single i w)

theorem isCuntzFamily_prepend [Fintype ι] :
    IsCuntzFamily fun i : ι => (prepend i).toContinuousLinearMap := by
  refine .of_isometry (fun i => ?_) (ContinuousLinearMap.ext fun f => lp.ext (funext fun w => ?_))
  · exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (prepend i).norm_map
  · classical
    have h1 : ∀ i, (prepend i (strip i f) : ℓ²(ℕ → ι, ℂ)) w = if w 0 = i then f w else 0 := fun i => by
      change (if w 0 = i then strip i f (fun n => w (n + 1)) else 0) = _
      split_ifs with h
      · rw [strip_apply]
        refine congrArg f (funext fun n => ?_)
        cases n with
        | zero => exact h.symm
        | succ n => rfl
      · rfl
    have h2 : (∑ i : ι, (prepend i).toContinuousLinearMap * star (prepend i).toContinuousLinearMap) f =
        ∑ i, prepend i (strip i f) := by
      simp
      rfl
    rw [h2, lp.coeFn_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _)]
    rfl

end Published2.CuntzWords

namespace Published2.CuntzAlgebra

instance nontrivial {ι : Type u} [Fintype ι] [Nonempty ι] : Nontrivial (CuntzAlgebra ι) := by
  refine ⟨1, 0, fun h => ?_⟩
  have h1 := congrArg (lift (CuntzWords.isCuntzFamily_prepend (ι := ι))) h
  rw [map_one, map_zero] at h1
  have h2 := congrArg (fun f : ℓ²(ℕ → ι, ℂ) => f fun _ => Classical.arbitrary ι)
    (DFunLike.congr_fun h1 (CuntzWords.single fun _ => Classical.arbitrary ι))
  exact one_ne_zero ((CuntzWords.single_apply_self _).symm.trans h2)

end Published2.CuntzAlgebra
