/-
The unit disc with a pyramid on it.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.Flattening

/-!
# The creased disc

The unit disc with a pyramid of height `1 / 2` raised on it is a topological disc in `ℝ³` that is
not a smooth surface at the top of the pyramid.

## Main results

* `Knot.not_isSurfaceAt_creasedDisc_apex`: it is not a smooth surface at the apex.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- No chart of `ℝ³` flattens the creased disc at its apex: four edge rays leave it in
directions that span `ℝ³`. -/
theorem not_isSurfaceAt_creasedDisc_apex :
    ¬ IsSurfaceAt {x : EuclideanSpace ℝ (Fin 3) |
        x 2 = max 0 (1 / 2 - |x 0| - |x 1|) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} !₂[0, 0, 1 / 2] := by
  rintro ⟨φ, hφ, hpφ, hF⟩
  obtain ⟨h1, h2⟩ := differentiableAt_of_mem_maximalAtlas hφ hpφ
  set p : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1 / 2] with hp_def
  set ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).comp (fderiv ℝ φ p) with hℓ
  have hzero : ∀ a b : ℝ, |a| + |b| = 1 → ℓ !₂[a, b, -1] = 0 := fun a b hab => by
    set v : EuclideanSpace ℝ (Fin 3) := !₂[a, b, -1] with hv
    have hline : HasDerivWithinAt (fun t : ℝ => p + t • v) v (Set.Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t : ℝ => φ (p + t • v) 0) (ℓ v) (Set.Ici 0) 0 :=
      HasFDerivAt.comp_hasDerivWithinAt_of_eq 0
        ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
          h1.hasFDerivAt) hline (by simp)
    have h0 : ∀ᶠ t : ℝ in 𝓝[Set.Ici 0] 0, φ (p + t • v) 0 = 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
        hline.continuousWithinAt.preimage_mem_nhdsWithin
          (φ.open_source.mem_nhds (show p + (0 : ℝ) • v ∈ φ.source by simpa using hpφ))]
        with t (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) hts
      have e : t * |a| + t * |b| = t := by rw [← mul_add, hab, mul_one]
      refine (hF ▸ Set.mem_image_of_mem φ ⟨hts, ?_, ?_⟩ :
        φ (p + t • v) ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}).2
      · simp [hp_def, hv, abs_mul, abs_of_nonneg ht]
        rw [max_eq_right (by linarith)]
        linarith
      · simp [hp_def, hv]
        have ha : |t * a| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg ht]; nlinarith [abs_nonneg a, abs_nonneg b]
        have hb : |t * b| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg ht]; nlinarith [abs_nonneg a, abs_nonneg b]
        nlinarith [sq_abs (t * a), sq_abs (t * b), abs_nonneg (t * a), abs_nonneg (t * b)]
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) hcomp
      ((hasDerivWithinAt_const 0 (Set.Ici 0) (0 : ℝ)).congr_of_eventuallyEq h0
        (h0.self_of_nhdsWithin Set.self_mem_Ici))
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ φ p w = EuclideanSpace.single 0 1 := by
    have hr : HasFDerivAt (φ ∘ φ.symm) ((fderiv ℝ φ p).comp (fderiv ℝ φ.symm (φ p))) (φ p) := by
      refine HasFDerivAt.comp (φ p) ?_ h2.hasFDerivAt
      rw [φ.left_inv hpφ]
      exact h1.hasFDerivAt
    exact ⟨fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1),
      DFunLike.congr_fun (hr.unique ((hasFDerivAt_id (φ p)).congr_of_eventuallyEq
        (φ.eventually_right_inverse (φ.map_source hpφ)))) (EuclideanSpace.single 0 1)⟩
  have hw1 : ℓ w = 1 := by simp [hℓ, hw]
  have hdec : w = ((w 0 - w 2) / 2) • (!₂[1, 0, -1] : EuclideanSpace ℝ (Fin 3)) +
      ((-w 0 - w 2) / 2) • (!₂[-1, 0, -1] : EuclideanSpace ℝ (Fin 3)) +
      (w 1 / 2) • (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3)) +
      (-w 1 / 2) • (!₂[0, -1, -1] : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [hdec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    hzero 1 0 (by simp), hzero (-1) 0 (by simp), hzero 0 1 (by simp), hzero 0 (-1) (by simp)]
    at hw1
  simp at hw1

end Knot
