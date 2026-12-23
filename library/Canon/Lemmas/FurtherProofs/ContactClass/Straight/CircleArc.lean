/-
Arcs of smooth circles, parametrised along the circle.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.StraightEnds

/-!
# Arcs of smooth circles

An arc of a page that lies in a smoothly embedded circle is continuous only.  Its angle on the
circle runs monotonically from one end to the other, and so does a fractional linear function with
the same values at the ends and in the middle, which is smooth.

## Main results

* `FurtherProofs.ContactClass.exists_contDiffOn_of_values`: the smooth function.
* `FurtherProofs.ContactClass.exists_isPageArc_of_circle`: the smooth arc.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- **A smooth function with given values** at the ends and in the middle of the unit interval. -/
theorem exists_contDiffOn_of_values {a b c : ℝ} (h : c ∈ Ioo a b ∨ c ∈ Ioo b a) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Icc 0 1) ∧ InjOn θ (Icc 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, deriv θ s ≠ 0) ∧ θ 0 = a ∧ θ 1 = b ∧ θ (1 / 2) = c := by
  have hab : b - a ≠ 0 := fun h' => by
    obtain rfl := sub_eq_zero.1 h'
    simp at h
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, a + (b - a) * τ = c := by
    refine ⟨(c - a) / (b - a), ?_, by field_simp; ring⟩
    rcases h with h | h
    · exact ⟨div_pos (by linarith [h.1]) (by linarith [h.1, h.2]),
        (div_lt_one (by linarith [h.1, h.2])).2 (by linarith [h.2])⟩
    · exact ⟨div_pos_of_neg_of_neg (by linarith [h.2]) (by linarith [h.1, h.2]),
        (div_lt_one_of_neg (by linarith [h.1, h.2])).2 (by linarith [h.1])⟩
  have hden : ∀ s ∈ Icc (0 : ℝ) 1, 0 < τ * s + (1 - τ) * (1 - s) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hs0
    · linarith
    · nlinarith [mul_pos h0 hs0, mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 hs.2)]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s => a + (b - a) * (τ * s / (τ * s + (1 - τ) * (1 - s))))
      ((b - a) * (τ * (1 - τ) / (τ * s + (1 - τ) * (1 - s)) ^ 2)) s := fun s hs => by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id s).const_mul τ).div
      (((hasDerivAt_id s).const_mul τ).add (((hasDerivAt_id s).const_sub 1).const_mul (1 - τ)))
        (hden s hs).ne').const_mul (b - a)).const_add a) ?_
    simp only [Pi.add_apply, id]
    congr 2
    ring
  refine ⟨fun s => a + (b - a) * (τ * s / (τ * s + (1 - τ) * (1 - s))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_const.add (contDiffOn_const.mul ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div
      (by fun_prop : ContDiff ℝ ∞ _).contDiffOn fun s hs => (hden s hs).ne'))
  · intro s hs t ht hst
    have h2 := mul_left_cancel₀ hab (add_left_cancel hst)
    rw [div_eq_div_iff (hden s hs).ne' (hden t ht).ne'] at h2
    have h3 : τ * (1 - τ) * (s - t) = 0 := by linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_pos h0 (sub_pos.2 h1)).ne')
  · intro s hs
    rw [(hd s (Ioo_subset_Icc_self hs)).deriv]
    exact mul_ne_zero hab (div_pos (mul_pos h0 (sub_pos.2 h1))
      (pow_pos (hden s (Ioo_subset_Icc_self hs)) 2)).ne'
  · simp
  · simp [h0.ne']
  · dsimp only
    ring_nf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- **Arcs of smooth circles.**  An arc of a page that lies in a smooth circle has a smooth
parametrisation along the circle with the same ends and the same middle. -/
theorem exists_isPageArc_of_circle {γ : Circle → M}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ) {f : ℝ → M} (hf : ContinuousOn f (Icc 0 1))
    (hfi : InjOn f (Icc 0 1)) (hfγ : f '' Icc 0 1 ⊆ range γ)
    (hpage : ∀ s ∈ Ioo (0 : ℝ) 1, π (f s) = -1 ∧ f s ∉ ⋃ j, range (L j)) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Icc 0 1) ∧ IsPageArc L π (fun s => γ (Circle.exp (θ s))) ∧
      (fun s => γ (Circle.exp (θ s))) '' Icc 0 1 = f '' Icc 0 1 ∧ γ (Circle.exp (θ 0)) = f 0 ∧
      γ (Circle.exp (θ 1)) = f 1 ∧ γ (Circle.exp (θ (1 / 2))) = f (1 / 2) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    norm_num
  obtain ⟨hsm, -, hne, -⟩ := hγ.comp_circleExp (by simp)
  -- the angle
  obtain ⟨ψ, hψ, hψf⟩ : ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      γ (Circle.exp (ψ s)) = f s := by
    choose! g hg using fun s (hs : s ∈ Icc (0 : ℝ) 1) => hfγ (mem_image_of_mem f hs)
    have hgc : ContinuousOn g (Icc 0 1) :=
      hγ.isEmbedding.isInducing.continuousOn_iff.2 (hf.congr hg)
    obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      ⟨_, continuousOn_iff_continuous_domRestrict.1 hgc⟩ (Complex.arg (g 0)) (by simp)
    refine ⟨fun s => Γ (projIcc 0 1 zero_le_one s), by fun_prop, fun s hs => ?_⟩
    dsimp only
    rw [← hg s hs, projIcc_of_mem _ hs]
    exact congrArg γ (congrFun hΓ ⟨s, hs⟩)
  have hψi : InjOn ψ (Icc 0 1) := fun s hs t ht hst =>
    hfi hs ht (by rw [← hψf s hs, ← hψf t ht, hst])
  have himg : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) → InjOn φ (Icc 0 1) →
      φ '' Icc 0 1 = uIcc (φ 0) (φ 1) := fun φ hφ hφi => by
    have h1 := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at h1
    refine Subset.antisymm ?_ h1
    have h2 := hφ.strictMonoOn_of_injOn_Icc' zero_le_one hφi
    rw [← uIcc_of_le zero_le_one] at h2 ⊢
    exact h2.elim (fun h => h.monotoneOn.image_uIcc_subset) fun h => h.antitoneOn.image_uIcc_subset
  obtain ⟨θ, hθ, hθi, hθd, h0, h1, h2⟩ := exists_contDiffOn_of_values (a := ψ 0) (b := ψ 1)
    (c := ψ (1 / 2)) <| by
      rcases hψ.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hψi with h | h
      · exact Or.inl ⟨h h01.1 (Ioo_subset_Icc_self h01.2.2) h01.2.2.1,
          h (Ioo_subset_Icc_self h01.2.2) h01.2.1 h01.2.2.2⟩
      · exact Or.inr ⟨h (Ioo_subset_Icc_self h01.2.2) h01.2.1 h01.2.2.2,
          h h01.1 (Ioo_subset_Icc_self h01.2.2) h01.2.2.1⟩
  -- the values are those of the angle
  have hθψ : θ '' Icc 0 1 = ψ '' Icc 0 1 := by
    rw [himg θ hθ.continuousOn hθi, himg ψ hψ.continuousOn hψi, h0, h1]
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, θ s = ψ t ∧ γ (Circle.exp (θ s)) = f t :=
    fun s hs => by
      obtain ⟨t, ht, hst⟩ := hθψ.le (mem_image_of_mem θ hs)
      exact ⟨t, ht, hst.symm, by rw [← hst, hψf t ht]⟩
  have hsmooth : ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ θ s := fun s hs =>
    hθ.contDiffAt (Icc_mem_nhds hs.1 hs.2)
  refine ⟨θ, hθ, ⟨hsm.continuous.comp_continuousOn hθ.continuousOn, fun s hs s' hs' hss => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht, hst, hft⟩ := hval s hs
    obtain ⟨t', ht', hst', hft'⟩ := hval s' hs'
    obtain rfl := hfi ht ht' (hft.symm.trans (hss.trans hft'))
    exact hθi hs hs' (hst.trans hst'.symm)
  · exact (hsm.contMDiffAt.comp s (hsmooth s hs).contMDiffAt).contMDiffWithinAt
  · have hd := ((hsm.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
      (γ ∘ Circle.exp) (θ s)).hasMFDerivAt.comp s
        ((hsmooth s hs).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).mfderiv
    let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ ∘ Circle.exp) (θ s)
    have hA : Injective A :=
      Manifold.injective_of_ne_zero_of_finrank_eq_one (by simp) (A := A) (hne (θ s))
    have hB : Injective (fderiv ℝ θ s) :=
      Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ) (by simp) fun h =>
        hθd s hs (by rw [← fderiv_apply_one_eq_deriv, h]; rfl)
    change Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((γ ∘ Circle.exp) ∘ θ) s)
    rw [hd]
    exact hA.comp hB
  · obtain ⟨t, ht, hst, hft⟩ := hval s (Ioo_subset_Icc_self hs)
    rw [hft]
    refine hpage t ⟨ht.1.lt_of_ne fun h => ?_, ht.2.lt_of_ne fun h => ?_⟩
    · subst h
      exact hs.1.ne (hθi h01.1 (Ioo_subset_Icc_self hs) (h0.trans hst.symm))
    · subst h
      exact hs.2.ne (hθi (Ioo_subset_Icc_self hs) h01.2.1 (hst.trans h1.symm))
  · have h3 : (fun s => γ (Circle.exp (θ s))) '' Icc 0 1 =
        (γ ∘ Circle.exp) '' (θ '' Icc 0 1) := by rw [image_image]; rfl
    rw [h3, hθψ, image_image]
    exact image_congr hψf
  · rw [h0, hψf 0 h01.1]
  · rw [h1, hψf 1 h01.2.1]
  · rw [h2, hψf _ (Ioo_subset_Icc_self h01.2.2)]

end FurtherProofs.ContactClass
