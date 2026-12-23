/-
Two discs with a common boundary circle are a sphere.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.GlueChart
import Canon.Lemmas.Surface.TorusType

/-!
# Two discs with a common boundary

The upper and the lower half of the sphere are discs, so two discs in a space which share exactly
their boundary circle make up a sphere.

## Main result

* `FurtherTheorems.MaximalMarkings.isOfType_two_discs`: two discs are a sphere.
-/

open Metric Set Surface

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- **Two discs with a common boundary circle are a sphere.** -/
theorem isOfType_two_discs {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f f' : ℂ → Y}
    (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1))
    (hf' : ContinuousOn f' (closedBall 0 1)) (hi' : InjOn f' (closedBall 0 1))
    (hS : f '' sphere 0 1 = f' '' sphere 0 1)
    (hd : Disjoint (f '' closedBall 0 1) (f' '' ball 0 1)) :
    IsOfType ↥(f '' closedBall 0 1 ∪ f' '' closedBall 0 1) 0 0 0 := by
  obtain ⟨G, hGn, hGf, -⟩ := exists_coneHomeo one_pos (hf.mono sphere_subset_closedBall)
    (hi.mono sphere_subset_closedBall) (hf'.mono sphere_subset_closedBall)
    (hi'.mono sphere_subset_closedBall) hS
  simp only [sub_zero] at hGn
  let Q := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let p : Q → ℂ := fun q => ⟨q.1 0, q.1 1⟩
  have hsum : ∀ q : Q, q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := fun q => by
    have := mem_sphere_zero_iff_norm.1 q.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [Fin.sum_univ_three] using this
  have hpn : ∀ q : Q, ‖p q‖ ^ 2 = 1 - q.1 2 ^ 2 := fun q => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith [hsum q]
  have hle : ∀ q, p q ∈ closedBall (0 : ℂ) 1 := fun q => mem_closedBall_zero_iff.2 <|
    (sq_le_one_iff₀ (norm_nonneg _)).1 (by rw [hpn]; linarith [sq_nonneg (q.1 2)])
  have hle' : ∀ q, G (p q) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, hGn]
    exact mem_closedBall_zero_iff.1 (hle q)
  have hc : ∀ i, Continuous fun q : Q => q.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  have hpc : Continuous p := by
    simp only [p, Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)
  have hp : ∀ q q' : Q, p q = p q' → 0 ≤ q.1 2 * q'.1 2 → q = q' := fun q q' e h => by
    have h0 : q.1 0 = q'.1 0 := congrArg Complex.re e
    have h1 : q.1 1 = q'.1 1 := congrArg Complex.im e
    have h2 : q.1 2 ^ 2 = q'.1 2 ^ 2 := by
      have := hsum q
      rw [h0, h1] at this
      linarith [hsum q']
    have h2' : q.1 2 = q'.1 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact h3
      · rw [h3] at h
        nlinarith
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [h0, h1, h2']
  have hsph : ∀ q : Q, q.1 2 = 0 → p q ∈ sphere (0 : ℂ) 1 := fun q hq => by
    have := hpn q
    rw [hq, zero_pow two_ne_zero, sub_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      at this
    exact mem_sphere_zero_iff_norm.2 this
  let F : Q → Y := fun q => if q.1 2 ≤ 0 then f (p q) else f' (G (p q))
  have hF : Continuous F :=
    (hf.comp_continuous hpc hle).if_le (hf'.comp_continuous (G.continuous.comp hpc) hle')
      (hc 2) continuous_const fun q hq => (hGf _ (hsph q hq)).symm
  have hball : ∀ q : Q, 0 < q.1 2 → G (p q) ∈ ball (0 : ℂ) 1 := fun q hq => by
    rw [mem_ball_zero_iff, hGn, ← sq_lt_one_iff₀ (norm_nonneg _), hpn]
    linarith [sq_pos_of_pos hq]
  have hFle : ∀ q : Q, q.1 2 ≤ 0 → F q = f (p q) := fun q h => if_pos h
  have hFgt : ∀ q : Q, 0 < q.1 2 → F q = f' (G (p q)) := fun q h => if_neg h.not_ge
  have hne : ∀ q q' : Q, q.1 2 ≤ 0 → 0 < q'.1 2 → F q ≠ F q' := fun q q' h h' e => by
    rw [hFle q h, hFgt q' h'] at e
    exact disjoint_left.1 hd (mem_image_of_mem f (hle q)) (e ▸ mem_image_of_mem f' (hball q' h'))
  have hFi : Function.Injective F := fun q q' e => by
    rcases le_or_gt (q.1 2) 0 with h | h <;> rcases le_or_gt (q'.1 2) 0 with h' | h'
    · rw [hFle q h, hFle q' h'] at e
      exact hp q q' (hi (hle q) (hle q') e) (mul_nonneg_of_nonpos_of_nonpos h h')
    · exact absurd e (hne q q' h h')
    · exact absurd e.symm (hne q' q h' h)
    · rw [hFgt q h, hFgt q' h'] at e
      exact hp q q' (G.injective (hi' (hle' q) (hle' q') e)) (mul_pos h h').le
  have hlift : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t : ℝ, t ^ 2 = 1 - ‖z‖ ^ 2 →
      ∃ q : Q, p q = z ∧ q.1 2 = t := fun z hz t ht => by
    refine ⟨⟨!₂[z.re, z.im, t], mem_sphere_zero_iff_norm.2 ?_⟩, rfl, rfl⟩
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at ht
    simp [Fin.sum_univ_three]
    linarith
  have hFr : range F = f '' closedBall 0 1 ∪ f' '' closedBall 0 1 := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨q, rfl⟩
      rcases le_or_gt (q.1 2) 0 with h | h
      · exact Or.inl (hFle q h ▸ mem_image_of_mem f (hle q))
      · exact Or.inr (hFgt q h ▸ mem_image_of_mem f' (hle' q))
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := (sq_le_one_iff₀ (norm_nonneg z)).2 (mem_closedBall_zero_iff.1 hz)
      obtain ⟨q, rfl, hq⟩ := hlift z hz (-√(1 - ‖z‖ ^ 2)) (by
        rw [neg_sq, Real.sq_sqrt (by linarith)])
      exact ⟨q, hFle q (by rw [hq]; simp)⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, rfl⟩ := G.surjective w
      have hz : z ∈ closedBall (0 : ℂ) 1 := by rwa [mem_closedBall_zero_iff, hGn,
        ← mem_closedBall_zero_iff] at hw
      have hz' := (sq_le_one_iff₀ (norm_nonneg z)).2 (mem_closedBall_zero_iff.1 hz)
      obtain ⟨q, rfl, hq⟩ := hlift z hz √(1 - ‖z‖ ^ 2) (Real.sq_sqrt (by linarith))
      rcases (hq.symm ▸ Real.sqrt_nonneg _ : 0 ≤ q.1 2).eq_or_lt with h | h
      · exact ⟨q, (hFle q h.ge).trans (hGf _ (hsph q h.symm)).symm⟩
      · exact ⟨q, hFgt q h⟩
  rw [← hFr]
  exact isOfType_of_homeomorph_standard
    ((hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph.symm.trans
      (Homeomorph.setCongr standard_zero_eq_sphere.symm))

end FurtherTheorems.MaximalMarkings
