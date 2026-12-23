/-
Homotopies of functions near given ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Places
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ThinRegions

/-!
# Homotopies of near functions

A homotopy between complex functions whose zeros stay in a compact set gives such homotopies between
all near functions.

## Main result

* `FurtherProofs.PropertyP.exists_homotopy_near`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [T2Space M] {G : Type*} [Group G] [Finite G] [MulAction G M]

/-- **Homotopies between near functions.**  The homotopy `h` in the open set `D` ends with the
product of a function `p` and a function `u` without zeros. -/
theorem exists_homotopy_near (hG : ∀ g : G, ContMDiff I I ∞ (g • · : M → M)) {D : Set M}
    (hD : IsOpen D) (hDG : ∀ (g : G), ∀ x ∈ D, g • x ∈ D) {h : ℝ × M → ℂ} {p u : M → ℂ}
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ h (univ ×ˢ D)) (hu : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ u D)
    (h1 : ∀ x ∈ D, u x ≠ 0 ∧ h (1, x) = u x * p x)
    (hZ : IsCompact {z : ℝ × M | z.1 ∈ Icc 0 1 ∧ z.2 ∈ D ∧ h z = 0}) :
    ∃ (V L : Set M) (δ : ℝ), (IsOpen V ∧ (∀ (g : G), ∀ x ∈ V, g • x ∈ V) ∧ IsCompact (closure V) ∧
      closure V ⊆ D) ∧ (IsCompact L ∧ L ⊆ V) ∧ 0 < δ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, h (t, x) = 0 → x ∈ V) ∧ ∀ f f' : M → ℂ,
      ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ContMDiff I 𝓘(ℝ, ℂ) ∞ f' → (∀ x ∈ V, ‖f x - h (0, x)‖ < δ) →
      (∀ x ∈ V, ‖f' x - p x‖ < δ) → ∃ (φ : ℝ × M → ℂ) (v : M → ℂ),
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ φ ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ v ∧ (∀ x ∈ V, v x ≠ 0) ∧
          (∀ x, φ (0, x) = f x ∧ φ (1, x) = v x * f' x) ∧
            ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, φ (t, x) = 0 → x ∈ L := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  -- the zeros of the homotopy
  set Z : Set M := Prod.snd '' {z : ℝ × M | z.1 ∈ Icc 0 1 ∧ z.2 ∈ D ∧ h z = 0}
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, h (t, x) = 0 → x ∈ Z := fun t ht x hx h0 =>
    ⟨(t, x), ⟨ht, hx, h0⟩, rfl⟩
  have hZD : Z ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2.1
  have hZc : IsCompact Z := hZ.image continuous_snd
  obtain ⟨V, hV, hZV, hVG, hVc, hVD⟩ := exists_invariant_nhds (I := I) hG hZc hD hZD hDG
  obtain ⟨L, hL, hZL, hLV⟩ := exists_compact_between hZc hV hZV
  -- extensions to the manifold
  obtain ⟨Φ, hΦ, hΦh⟩ := exists_contMDiff_eq_of_mem hD hVc hVD hh
  obtain ⟨U, hU, hUu⟩ := exists_contMDiff_eq_of_mem (Z := ℝ) hD hVc hVD
    (f := fun y : ℝ × M => u y.2) (hu.comp contMDiffOn_snd fun y hy => hy.2)
  obtain ⟨δ, hδ, hδL⟩ := exists_forall_mem_of_norm_lt isCompact_Icc hVc
    (isOpen_interior (s := L)) hΦ.continuous fun t ht x hx h0 => hZL
      (hmem t ht x (hVD hx) ((hΦh t x hx).symm.trans h0))
  obtain ⟨b, hb⟩ := hVc.exists_bound_of_continuousOn (f := fun x => U (0, x))
    (hU.continuous.comp (Continuous.prodMk_right 0)).continuousOn
  refine ⟨V, L, δ / (1 + max b 0), ⟨hV, hVG, hVc, hVD⟩, ⟨hL, hLV⟩, by positivity,
    fun t ht x hx h0 => hZV (hmem t ht x hx h0), fun f f' hf hf' hfδ hfδ' =>
      ⟨fun y => Φ y + (1 - y.1 : ℂ) * (f y.2 - Φ (0, y.2)) +
          y.1 * (U (0, y.2) * f' y.2 - Φ (1, y.2)), fun x => U (0, x), ?_,
        hU.comp (contMDiff_const.prodMk contMDiff_id), fun x hx => ?_, fun x => ⟨by simp, by simp⟩,
          fun t ht x hx h0 => interior_subset (hδL t ht x (subset_closure hx) ?_)⟩⟩
  · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun y : ℝ × M => (y.1 : ℂ) :=
      Complex.ofRealCLM.contMDiff.comp contMDiff_fst
    have h3 : ∀ {f : ℝ × M → ℂ} (t : ℝ), ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ f →
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun y : ℝ × M => f (t, y.2) := fun t hf =>
      hf.comp (contMDiff_const.prodMk contMDiff_snd)
    have h4 : ∀ {f g : ℝ × M → ℂ}, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ f →
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ g →
          ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun y => f y * g y := fun hf hg =>
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hf.prodMk_space hg)
    exact (hΦ.add (h4 (contMDiff_const.sub h2) ((hf.comp contMDiff_snd).sub (h3 0 hΦ)))).add
      (h4 h2 ((h4 (h3 0 hU) (hf'.comp contMDiff_snd)).sub (h3 1 hΦ)))
  · exact (hUu 0 x (subset_closure hx)).trans_ne (h1 x (hVD (subset_closure hx))).1
  · have hx' := subset_closure hx
    have h2 : ‖f x - Φ (0, x)‖ < δ / (1 + max b 0) := by
      rw [hΦh 0 x hx']
      exact hfδ x hx
    have h3 : ‖U (0, x) * f' x - Φ (1, x)‖ ≤ max b 0 * ‖f' x - p x‖ := by
      rw [hΦh 1 x hx', (h1 x (hVD hx')).2, ← hUu 0 x hx', ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hb x hx').trans (le_max_left b 0)) (norm_nonneg _)
    have h4 : Φ (t, x) = -((1 - t : ℂ) * (f x - Φ (0, x)) + t * (U (0, x) * f' x - Φ (1, x))) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h0)
    have h5 : ‖(1 - t : ℂ)‖ = 1 - t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    have h6 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
    have h7 := le_max_right b 0
    have h8 := hfδ' x hx
    rw [lt_div_iff₀ (by positivity)] at h2 h8
    rw [h4, norm_neg]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, h5, h6]
    set m := max ‖f x - Φ (0, x)‖ ‖U (0, x) * f' x - Φ (1, x)‖
    have h9 : m < δ := max_lt (by nlinarith [norm_nonneg (f x - Φ (0, x))])
      (by nlinarith [norm_nonneg (f' x - p x)])
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left ‖f x - Φ (0, x)‖ ‖U (0, x) * f' x - Φ (1, x)‖)
      (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left (le_max_right ‖f x - Φ (0, x)‖
        ‖U (0, x) * f' x - Φ (1, x)‖) ht.1]

end FurtherProofs.PropertyP
