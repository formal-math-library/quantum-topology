import Canon.Lemmas.Links2.Morse.BirthDeathPoint
import Canon.Lemmas.Links2.Morse.Separable

/-!
# Birth–death points of sums of functions of one coordinate

A family `x ↦ ∑ i, h t i (x i)` of functions on Euclidean space has a birth–death point where one of
the summands has a birth–death point and the others have non-degenerate critical points.
-/

open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {m : ℕ}

/-- Birth–death points of a family `x ↦ ∑ i, h t i (x i)`. -/
theorem isBirthDeathPoint_sum_coord_iff {h h' : ℝ → Fin m → ℝ → ℝ} {h'' : Fin m → ℝ → ℝ}
    {h''' : Fin m → ℝ} {s : ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (h0 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) => ∑ i, h q.1 i (q.2 i)) (s, p))
    (h1 : ∀ t i x, HasDerivAt (h t i) (h' t i x) x)
    (h2 : ∀ i x, HasDerivAt (h' s i) (h'' i x) x)
    (h3 : ∀ i, HasDerivAt (h'' i) (h''' i) (p i)) :
    IsBirthDeathPoint (𝓡 m) (fun t (x : EuclideanSpace ℝ (Fin m)) => ∑ i, h t i (x i)) s p ↔
      (∀ i, h' s i (p i) = 0) ∧ ∃ j, (∀ i, h'' i (p i) = 0 ↔ i = j) ∧ h''' j ≠ 0 ∧
        deriv (fun t => h' t j (p j)) s ≠ 0 := by
  have hk (u : EuclideanSpace ℝ (Fin m)) :
      u ∈ LinearMap.ker (fderiv ℝ (fderiv ℝ fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h s i (x i))
        p : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ↔
      ∀ i, h'' i (p i) * u i = 0 := by
    rw [LinearMap.mem_ker]
    refine ⟨fun hu i => ?_, fun hu => ?_⟩
    · have := DFunLike.congr_fun hu (EuclideanSpace.single i 1)
      rw [ContinuousLinearMap.coe_coe, Morse.fderiv_fderiv_sum_coord (h1 s) h2] at this
      simpa [Finset.sum_ite_eq, Pi.single_apply] using this
    · ext v
      rw [ContinuousLinearMap.coe_coe, Morse.fderiv_fderiv_sum_coord (h1 s) h2]
      simp [← mul_assoc, hu]
  have hl (v : EuclideanSpace ℝ (Fin m)) :
      iteratedDeriv 3 (fun r : ℝ => ∑ i, h s i ((p + r • v) i)) 0 = ∑ i, h''' i * v i ^ 3 := by
    have hc (i : Fin m) (r : ℝ) : HasDerivAt (fun r : ℝ => (p + r • v) i) (v i) r := by
      simpa using ((hasDerivAt_id' r).mul_const (v i)).const_add (p i)
    have d1 : deriv (fun r : ℝ => ∑ i, h s i ((p + r • v) i)) =
        fun r => ∑ i, h' s i ((p + r • v) i) * v i :=
      funext fun r => (HasDerivAt.fun_sum fun i _ => (h1 s i _).comp r (hc i r)).deriv
    have d2 : deriv (fun r : ℝ => ∑ i, h' s i ((p + r • v) i) * v i) =
        fun r => ∑ i, h'' i ((p + r • v) i) * v i * v i :=
      funext fun r => (HasDerivAt.fun_sum fun i _ =>
        ((h2 i _).comp r (hc i r)).mul_const (v i)).deriv
    have d3 : HasDerivAt (fun r : ℝ => ∑ i, h'' i ((p + r • v) i) * v i * v i)
        (∑ i, h''' i * v i * v i * v i) 0 := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.mul_const (HasDerivAt.mul_const ?_ _) _
      exact HasDerivAt.comp (0 : ℝ) (by simpa using h3 i) (hc i 0)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3.deriv]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd (t : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h t i (x i)) p v =
        ∑ i, h' t i (p i) * v i := by
    rw [(Morse.hasFDerivAt_sum_coord fun i => h1 t i _).fderiv]
    simp
  rw [isBirthDeathPoint_iff_fderiv, and_iff_right h0]
  refine and_congr ⟨fun h4 i => ?_, fun h4 => ?_⟩ ⟨?_, ?_⟩
  · simpa [hd, Finset.sum_ite_eq, Pi.single_apply] using
      DFunLike.congr_fun h4 (EuclideanSpace.single i (1 : ℝ))
  · ext v
    simp [hd, h4]
  · rintro ⟨v, hv, h5, h6, h7⟩
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h8
      exact hv (by ext i; simpa using h8 i)
    have hvk : v ∈ ℝ ∙ v := Submodule.mem_span_singleton_self v
    rw [← h5, hk] at hvk
    have hj0 : h'' j (p j) = 0 := (mul_eq_zero.1 (hvk j)).resolve_right hj
    have h9 (i : Fin m) (hi : h'' i (p i) = 0) : ∃ c : ℝ, c • v = EuclideanSpace.single i 1 := by
      rw [← Submodule.mem_span_singleton, ← h5, hk]
      intro i'
      by_cases h10 : i' = i
      · rw [h10, hi, zero_mul]
      · simp [h10]
    have h11 (i : Fin m) (hi : i ≠ j) : v i = 0 := by
      obtain ⟨c, hc⟩ := h9 j hj0
      have h12 := congrArg (fun u : EuclideanSpace ℝ (Fin m) => u j) hc
      have h13 := congrArg (fun u : EuclideanSpace ℝ (Fin m) => u i) hc
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, hi, if_true, if_false]
        at h12 h13
      exact (mul_eq_zero.1 h13).resolve_left fun h14 => by simp [h14] at h12
    refine ⟨j, fun i => ⟨fun hi => ?_, fun hi => hi ▸ hj0⟩, fun h14 => h6 ?_, fun h14 => h7 ?_⟩
    · by_contra h15
      obtain ⟨c, hc⟩ := h9 i hi
      have h12 := congrArg (fun u : EuclideanSpace ℝ (Fin m) => u i) hc
      simp [h11 i h15] at h12
    · rw [hl, Finset.sum_eq_single j (fun i _ hi => by simp [h11 i hi]) (by simp), h14, zero_mul]
    · have h15 (t : ℝ) : ∑ i, h' t i (p i) * v i = h' t j (p j) * v j :=
        Finset.sum_eq_single j (fun i _ hi => by simp [h11 i hi]) (by simp)
      simp [hd, h15, h14]
  · rintro ⟨j, h5, h6, h7⟩
    refine ⟨EuclideanSpace.single j 1, by simp, ?_, ?_, ?_⟩
    · ext u
      rw [hk, Submodule.mem_span_singleton]
      refine ⟨fun h8 => ⟨u j, ?_⟩, ?_⟩
      · ext i
        by_cases hi : i = j
        · simp [hi]
        · simp [hi, (mul_eq_zero.1 (h8 i)).resolve_left fun h9 => hi ((h5 i).1 h9)]
      · rintro ⟨c, rfl⟩ i
        by_cases hi : i = j
        · rw [(h5 i).2 hi, zero_mul]
        · simp [hi]
    · rw [hl]
      simpa [Pi.single_apply, ite_pow, Finset.sum_ite_eq] using h6
    · simpa [hd, Pi.single_apply, Finset.sum_ite_eq] using h7

end Published2.BirthDeath
