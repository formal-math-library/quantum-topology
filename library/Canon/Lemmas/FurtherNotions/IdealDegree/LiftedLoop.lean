/-
Log-parameters along paths that lift to closed paths.
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace

/-!
# Log-parameters along paths that lift to closed paths

The real part of a log-parameter in the link of a vertex of a degree-one ideal triangulation is the
logarithm of the factor by which the triangles in the link grow along the path. It is zero for a path
that is covered by a closed path in hyperbolic space.

## Main results

* `Hyperbolic.DegreeOneTriangulation.LiftsToLoop.re_linkLogParam`
-/

noncomputable section

open StrongFlattening RogersSheets FlattenedBloch
open scoped MatrixGroups

namespace Hyperbolic

/-- The logarithm of the length of the side opposite the corner `l` of an ideal triangle, as seen from
that corner. -/
def sideLength (P : Fin 3 → OnePoint ℂ) (l : Fin 3) : ℝ :=
  Real.log ‖PreBloch.det (P (l + 1)) (P (l + 2))‖ - Real.log ‖PreBloch.det (P l) (P (l + 1))‖ -
    Real.log ‖PreBloch.det (P l) (P (l + 2))‖

/-- The real part of the logarithm of a side of a flattened tetrahedron is the length of the side, up
to a constant of the corner. -/
theorem exists_re_sideLog_eq {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v) {F : Flattening}
    (hF : F.z.1 = PreBloch.crossRatio (v 0) (v 1) (v 2) (v 3)) :
    ∃ C : Fin 4 → ℝ, ∀ i l, (sideLog F (i.succAbove l) i).re =
      sideLength (v ∘ i.succAbove) l + C (i.succAbove l) := by
  let N : Fin 4 → Fin 4 → ℝ := fun i j => Real.log ‖PreBloch.det (v i) (v j)‖
  have hN : ∀ i j, N i j = N j i := fun i j => by
    simp only [N]
    rw [← norm_neg]
    congr 2
    simp only [PreBloch.det]
    ring
  have hne : ∀ i j, i ≠ j → ‖PreBloch.det (v i) (v j)‖ ≠ 0 := fun i j hij =>
    norm_ne_zero_iff.2 fun e => hij (hv ((PreBloch.det_eq_zero_iff _ _).1 e))
  have hz : Real.log ‖F.z.1‖ = N 0 3 + N 1 2 - N 1 3 - N 0 2 := by
    rw [hF, PreBloch.crossRatio, norm_div, norm_mul, norm_mul, Real.log_div, Real.log_mul,
      Real.log_mul]
    · show N 3 0 + N 2 1 - (N 3 1 + N 2 0) = _
      rw [hN 3 0, hN 2 1, hN 3 1, hN 2 0]
      ring
    all_goals first | exact mul_ne_zero (hne _ _ (by decide)) (hne _ _ (by decide)) |
      exact hne _ _ (by decide)
  have hz' : Real.log ‖1 - F.z.1‖ = N 0 1 + N 2 3 - N 1 3 - N 0 2 := by
    have h : Function.Injective ![v 0, v 1, v 2, v 3] := by
      rwa [show ![v 0, v 1, v 2, v 3] = v from funext fun i => by fin_cases i <;> rfl]
    rw [hF, (PreBloch.crossRatio_spec h).2.2, norm_div, norm_mul, norm_mul, Real.log_div,
      Real.log_mul, Real.log_mul]
    · show N 0 1 + N 2 3 - (N 3 1 + N 2 0) = _
      rw [hN 3 1, hN 2 0]
      ring
    all_goals first | exact mul_ne_zero (hne _ _ (by decide)) (hne _ _ (by decide)) |
      exact hne _ _ (by decide)
  have h0 : (flatFst F.z F.p).re = Real.log ‖F.z.1‖ := by
    simp [flatFst, Complex.log_re]
  have h1 : (flatSnd F.z F.q).re = -Real.log ‖1 - F.z.1‖ := by
    simp [flatSnd, Complex.log_re]
  refine ⟨fun a => ∑ x ∈ Finset.univ.erase a, N a x - (N 0 1 + N 2 3), fun i l => ?_⟩
  have hs : sideLength (v ∘ i.succAbove) l = N (i.succAbove (l + 1)) (i.succAbove (l + 2)) -
      N (i.succAbove l) (i.succAbove (l + 1)) - N (i.succAbove l) (i.succAbove (l + 2)) := rfl
  have hp : ∀ k, (pairLog (flatFst F.z F.p) (flatSnd F.z F.q) k).re =
      (![0, N 0 2 + N 1 3 - N 0 1 - N 2 3, N 0 3 + N 1 2 - N 0 1 - N 2 3] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k <;> simp [pairLog, h0, h1, hz, hz'] <;> ring
  rw [hs, sideLog, hp]
  clear_value N
  have e : ∀ a : Fin 4, ∑ x ∈ Finset.univ.erase a, N a x = ∑ x, N a x - N a a := fun a => by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a)]
  simp only [e, Fin.sum_univ_four]
  fin_cases i <;> fin_cases l <;> simp [pair, Fin.succAbove] <;>
    linarith [hN 0 1, hN 0 2, hN 0 3, hN 1 2, hN 1 3, hN 2 3]

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {R : DegreeOneTriangulation Γ}

/-- **The log-parameter along a path that lifts to a closed path** has real part zero. -/
theorem DegreeOneTriangulation.LiftsToLoop.re_linkLogParam {m : ℕ}
    {γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4} {a : Fin (m + 1) → Fin 4}
    (h : R.LiftsToLoop γ) (hγ : R.gluing.IsLinkCurve γ a)
    {F : Fin R.gluing.numTet → Flattening} (hF : ∀ t, (F t).z = R.idealization.shape t) :
    (FurtherNotions.linkLogParam R.gluing R.sign F γ a).re = 0 := by
  obtain ⟨g, -, hg⟩ := h
  choose hai l hl hl' using hγ.2
  let v : Fin (m + 1) → Fin 4 → OnePoint ℂ := fun k i =>
    moebiusAtInfinity (g k) (R.idealization.point (γ k).1 i)
  have hv : ∀ k, Function.Injective (v k) := fun k =>
    (Function.LeftInverse.injective (moebiusAtInfinity_inv_apply (g k))).comp (R.idealization.distinct _)
  choose C hC using fun k => exists_re_sideLog_eq (hv k) (F := F (γ k).1) (by
    rw [hF]
    exact (crossRatio_moebiusAtInfinity _ _ _ _ _).symm)
  let u : Fin (m + 1) → ℝ := fun k => sideLength (v k ∘ (γ k).2.1.succAbove) (l (k - 1))
  have hs : ∀ k, (OrderedGluing.cornerSign (R.sign (γ k).1) (a k) (γ k).2.1 (γ k).2.2 •
      R.sign (γ k).1 • (F (γ k).1).edgeParam (a k)
        (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2)).re = u (k + 1) - u k := fun k => by
    have h1 := hC k (γ k).2.2 (l k)
    have h2 := hC k (γ k).2.1 (l (k - 1))
    have h3 := hl' (k - 1)
    simp only [sub_add_cancel] at h3
    rw [← hl k] at h1
    rw [← h3] at h2
    have h4 : u (k + 1) = sideLength (v k ∘ (γ k).2.2.succAbove) (l k) := by
      simp only [u, add_sub_cancel_right]
      exact congrArg (sideLength · (l k)) (funext fun j => (hg k j).symm)
    rw [h4, cornerSign_smul_smul (R.isOrientation.1 _)]
    rcases eq_or_ne (γ k).2.1 (γ k).2.2 with hij | hij
    · rw [← hij] at h1 ⊢
      simp [OrderedGluing.cornerSign]
      linarith
    · rw [cornerSign_smul_edgeParam _ (hai k) (by rw [hl k]; exact Fin.succAbove_ne _ _) hij,
        Complex.sub_re]
      linarith
  rw [FurtherNotions.linkLogParam, Complex.re_sum, Finset.sum_congr rfl fun k _ => hs k,
    Finset.sum_sub_distrib, show ∑ k, u (k + 1) = ∑ k, u k from
      Equiv.sum_comp (Equiv.addRight 1) u, sub_self]

end Hyperbolic

end
