/-
The flat level of the model of a bend, and the half balls beside it.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendPush

/-!
# The flat disc and the half balls

Space contracts to the origin along rays that multiply the function `flat` of the model of a bend by
squares and do not increase the norm.  So local cocycles have potentials on the flat disc and on the
half balls beside it, and the rings of the flat level are connected.

## Main results

* `FurtherProofs.FloerNaturality.exists_follows_flat`: potentials.
* `FurtherProofs.FloerNaturality.isPreconnected_flat_ring`: the rings.
-/

noncomputable section

open Set Filter Canon.BirthModel IsLocalCocycle FloerAnalysis FloerAnalysis.MOV
open scoped Topology unitInterval

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The rays -/

/-- The root of the cubic is increasing. -/
theorem monotone_cubicRoot : Monotone cubicRoot := fun _ _ h => by
  rwa [cubicRoot_le_iff, cubicRoot_spec]

/-- The root of the cubic is zero at zero. -/
theorem cubicRoot_zero : cubicRoot 0 = 0 := by simpa using cubicRoot_eq 0

/-- The point at the time `s` on the ray through `p`. -/
def flatRay (s : ℝ) (p : E3) : E3 :=
  !₂[cubicRoot (s ^ 2 * (p 0 ^ 3 / 3 + p 0)), s * p 1, s * p 2]

/-- Along the rays the function `flat` is multiplied by squares. -/
theorem flat_flatRay (s : ℝ) (p : E3) : flat 1 (-1) (flatRay s p) = s ^ 2 * flat 1 (-1) p := by
  simp only [flat, flatRay]
  simp [cubicRoot_spec]
  ring

/-- The ray through a point is there at the time one. -/
theorem flatRay_one (p : E3) : flatRay 1 p = p := by
  ext i
  fin_cases i <;> simp [flatRay, cubicRoot_eq]

/-- The rays begin at the origin. -/
theorem flatRay_zero (p : E3) : flatRay 0 p = 0 := by
  ext i
  fin_cases i <;> simp [flatRay, cubicRoot_zero]

/-- The rays are continuous in the time and the point. -/
theorem continuous_flatRay : Continuous fun q : ℝ × E3 => flatRay q.1 q.2 := by
  have := contDiff_cubicRoot.continuous
  unfold flatRay
  fun_prop

/-- The norm does not decrease along the rays. -/
theorem norm_flatRay_mono (p : E3) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖flatRay s p‖ ≤ ‖flatRay t p‖ := by
  have h1 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have h2 : cubicRoot (s ^ 2 * (p 0 ^ 3 / 3 + p 0)) ^ 2 ≤
      cubicRoot (t ^ 2 * (p 0 ^ 3 / 3 + p 0)) ^ 2 := by
    rcases le_total 0 (p 0 ^ 3 / 3 + p 0) with hc | hc
    · refine pow_le_pow_left₀ ?_ (monotone_cubicRoot (mul_le_mul_of_nonneg_right h1 hc)) 2
      exact cubicRoot_zero.symm.trans_le (monotone_cubicRoot (by positivity))
    · have h3 := monotone_cubicRoot (mul_le_mul_of_nonpos_right h1 hc)
      have h4 := (monotone_cubicRoot
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hc)).trans_eq cubicRoot_zero
      nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [flatRay]
  simp
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-! ### Half balls -/

/-- Local cocycles have potentials on the flat disc and on the half balls beside it. -/
theorem exists_follows_flat {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}
    (hφ : IsLocalCocycle φ) {J : Set ℝ} (hJ : StarConvex ℝ 0 J) {R : ℝ}
    {g : {p : E3 | flat 1 (-1) p ∈ J ∧ ‖p‖ < R} → X} (hg : Continuous g) :
    ∃ ν : {p : E3 | flat 1 (-1) p ∈ J ∧ ‖p‖ < R} → G, Follows φ g ν := by
  have hm : ∀ q : I × {p : E3 | flat 1 (-1) p ∈ J ∧ ‖p‖ < R},
      flatRay q.1 q.2 ∈ {p : E3 | flat 1 (-1) p ∈ J ∧ ‖p‖ < R} := fun q => by
    refine ⟨?_, (norm_flatRay_mono _ q.1.2.1 q.1.2.2).trans_lt ?_⟩
    · rw [flat_flatRay]
      exact hJ.smul_mem q.2.2.1 (sq_nonneg _) (pow_le_one₀ q.1.2.1 q.1.2.2)
    · rw [flatRay_one]
      exact q.2.2.2
  have hK : Continuous fun q : I × {p : E3 | flat 1 (-1) p ∈ J ∧ ‖p‖ < R} =>
      g ⟨flatRay q.1 q.2, hm q⟩ :=
    hg.comp ((continuous_flatRay.comp (f := fun q : I × {p : E3 | flat 1 (-1) p ∈ J ∧ ‖p‖ < R} =>
      ((q.1 : ℝ), (q.2 : E3))) (by fun_prop)).subtype_mk hm)
  obtain ⟨μ, hμ⟩ := exists_follows_of_homotopy hφ hK (ν := fun _ => 1) fun z =>
    Eventually.of_forall fun z' => by
      simp only [Icc.coe_zero, flatRay_zero, hφ.self, smul_eq_mul, mul_one]
  exact ⟨μ, by simpa [flatRay_one] using hμ⟩

/-! ### Rings -/

/-- The rings of the flat level are connected. -/
theorem isPreconnected_flat_ring {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {p : E3 | flat 1 (-1) p = 0 ∧ r < ‖p‖ ∧ ‖p‖ < R} := by
  rcases le_or_gt R r with hR | hR
  · convert isPreconnected_empty
    exact eq_empty_of_forall_notMem fun p hp => by linarith [hp.2.1, hp.2.2]
  -- the points of the level above the unit circle of the plane
  obtain ⟨c, hc⟩ : ∃ c : ℝ → E3, c = fun θ =>
      !₂[cubicRoot (Real.sin θ ^ 2 - Real.cos θ ^ 2), Real.cos θ, Real.sin θ] := ⟨_, rfl⟩
  have hcc : Continuous c := by
    have := contDiff_cubicRoot.continuous
    rw [hc]
    fun_prop
  have hflat : ∀ θ, flat 1 (-1) (c θ) = 0 := fun θ => by
    simp [hc, flat, cubicRoot_spec]
    ring
  have hray : ∀ p : E3, flat 1 (-1) p = 0 → ∃ s, 0 ≤ s ∧ ∃ θ, flatRay s (c θ) = p := fun p hp => by
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨p 1, p 2⟩ := ⟨_, rfl⟩
    have h1 : ‖w‖ * Real.cos w.arg = p 1 := by rw [Complex.norm_mul_cos_arg, hw]
    have h2 : ‖w‖ * Real.sin w.arg = p 2 := by rw [Complex.norm_mul_sin_arg, hw]
    have h3 : ‖w‖ ^ 2 * (Real.sin w.arg ^ 2 - Real.cos w.arg ^ 2) = p 0 ^ 3 / 3 + p 0 := by
      simp only [flat] at hp
      linear_combination (‖w‖ * Real.sin w.arg + p 2) * h2 -
        (‖w‖ * Real.cos w.arg + p 1) * h1 - hp
    refine ⟨‖w‖, norm_nonneg w, w.arg, ?_⟩
    ext i
    fin_cases i
    · simp [flatRay, hc, cubicRoot_spec, h3, cubicRoot_eq]
    · simpa [flatRay, hc] using h1
    · simpa [flatRay, hc] using h2
  have hn : Continuous fun q : ℝ × ℝ => ‖flatRay q.1 (c q.2)‖ :=
    (continuous_flatRay.comp (f := fun q : ℝ × ℝ => (q.1, c q.2)) (by fun_prop)).norm
  -- a loop in the ring that meets all rays of the level
  have hord : ∀ θ, OrdConnected {s : ℝ | 0 ≤ s ∧ ‖flatRay s (c θ)‖ ∈ Ioo r R} := fun θ =>
    ⟨fun s hs t ht u hu => ⟨hs.1.trans hu.1, hs.2.1.trans_le (norm_flatRay_mono _ hs.1 hu.1),
      (norm_flatRay_mono _ (hs.1.trans hu.1) hu.2).trans_lt ht.2.2⟩⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun θ => (hord θ).convex) fun θ => by
      have h1 : R ≤ ‖flatRay R (c θ)‖ := by
        rw [← sq_le_sq₀ (hr.trans hR.le) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        simp only [flatRay, hc]
        simp
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg R]
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc (hr.trans hR.le)
        (hn.comp (by fun_prop : Continuous fun s => (s, θ))).continuousOn
        (show (r + R) / 2 ∈ Icc ‖flatRay 0 (c θ)‖ ‖flatRay R (c θ)‖ from
          ⟨by rw [flatRay_zero, norm_zero]; linarith, by linarith⟩)
      have h2 : ‖flatRay s (c θ)‖ ∈ Ioo r R := by
        rw [show ‖flatRay s (c θ)‖ = (r + R) / 2 from e]
        constructor <;> linarith
      refine ⟨s, ?_⟩
      filter_upwards [(hn.comp (by fun_prop : Continuous fun θ => (s, θ))).continuousAt
        (isOpen_Ioo.mem_nhds h2)] with θ' h using ⟨hs.1, h⟩
  have hσ : IsPreconnected (range fun θ => flatRay (g θ) (c θ)) :=
    isPreconnected_range (continuous_flatRay.comp (f := fun θ => (g θ, c θ)) (by fun_prop))
  have hmem : ∀ θ s, ‖flatRay s (c θ)‖ ∈ Ioo r R →
      flatRay s (c θ) ∈ {p : E3 | flat 1 (-1) p = 0 ∧ r < ‖p‖ ∧ ‖p‖ < R} := fun θ s h =>
    ⟨by rw [flat_flatRay, hflat, mul_zero], h⟩
  refine isPreconnected_of_forall (flatRay (g 0) (c 0)) fun p hp => ?_
  obtain ⟨s, hs, θ, rfl⟩ := hray p hp.1
  exact ⟨(range fun θ => flatRay (g θ) (c θ)) ∪ (fun u => flatRay u (c θ)) '' uIcc s (g θ),
    union_subset (range_subset_iff.2 fun θ => hmem _ _ (hg θ).2) (image_subset_iff.2 fun u hu =>
      hmem _ _ ((hord θ).uIcc_subset ⟨hs, hp.2⟩ (hg θ) hu).2),
    Or.inl (mem_range_self _), Or.inr (mem_image_of_mem _ left_mem_uIcc),
    hσ.union _ (mem_range_self θ) (mem_image_of_mem _ right_mem_uIcc) (isPreconnected_uIcc.image _
      (continuous_flatRay.comp (f := fun u => (u, c θ)) (by fun_prop)).continuousOn)⟩

end FurtherProofs.FloerNaturality
