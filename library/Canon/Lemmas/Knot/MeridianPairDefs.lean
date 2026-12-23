/-
The pair of meridians of a tube.
-/
import Canon.Lemmas.Knot.TubeFlip

/-!
# The pair of meridians of a tube
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link with two components formed by the `i`-th component of a link and its meridian with
respect to a tube `T`: the component labelled `0` is the `i`-th component `t ↦ T i (t, 0)` of the
link, and the component labelled `1` is the meridian `θ ↦ T i (0, e^{iθ})`, the knot
`T.meridian i`. -/
def meridianPair (T : Tube L) (i : Fin n) : Link (𝓡 3) M 2 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun j := if j = 0 then L i else T.meridian i 0
  contMDiff' j := by
    split_ifs
    exacts [L.contMDiff i, (T.meridian i).contMDiff 0]
  periodic' j := by
    split_ifs
    exacts [L.periodic i, (T.meridian i).periodic 0]
  mfderiv_ne_zero' j t := by
    by_cases hj : j = 0
    · rw [if_pos hj]
      exact L.mfderiv_ne_zero i t
    · rw [if_neg hj]
      exact (T.meridian i).mfderiv_ne_zero 0 t
  injective' j j' s t h := by
    have hcross : ∀ s t : ℝ, L i s ≠ T.meridian i 0 t := by
      intro s t h
      have h1 : T i (s, 0) = T i (0, Complex.exp (t * Complex.I)) := by
        rw [T.core]
        exact h
      exact Complex.exp_ne_zero _ (T.disc_eq_of_apply_eq h1).symm
    by_cases hj : j = 0 <;> by_cases hj' : j' = 0
    · rw [if_pos hj, if_pos hj'] at h
      exact ⟨hj.trans hj'.symm, (L.injective h).2⟩
    · rw [if_pos hj, if_neg hj'] at h
      exact absurd h (hcross s t)
    · rw [if_neg hj, if_pos hj'] at h
      exact absurd h.symm (hcross t s)
    · rw [if_neg hj, if_neg hj'] at h
      refine ⟨?_, ((T.meridian i).injective h).2⟩
      omega

/-- The component `0` of the meridian pair is the component of the link. -/
@[simp] theorem meridianPair_zero (T : Tube L) (i : Fin n) (t : ℝ) :
    T.meridianPair i 0 t = L i t := rfl

/-- The component `1` of the meridian pair is the meridian. -/
@[simp] theorem meridianPair_one (T : Tube L) (i : Fin n) (t : ℝ) :
    T.meridianPair i 1 t = T i (0, Complex.exp (t * Complex.I)) := rfl

/-- The meridian pair of the conjugate tube is the meridian pair of the tube with the meridian
reversed. -/
theorem meridianPair_conj (T : Tube L) (i : Fin n) :
    T.conj.meridianPair i = (T.meridianPair i).reorient ![false, true] := by
  refine Link.ext fun j t => ?_
  revert j
  refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
  change T i (0, (starRingEnd ℂ) (Complex.exp (t * Complex.I))) =
    T i (0, Complex.exp (((-t : ℝ) : ℂ) * Complex.I))
  rw [← Complex.exp_conj]
  simp

end Tube

end Knot
