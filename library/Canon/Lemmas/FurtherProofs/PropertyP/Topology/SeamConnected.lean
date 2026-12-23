/-
When the double of a map to the circle is connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# Connectedness of a double by a fibre

The double of the complement of a connected fibre is connected as soon as some connected set comes
near both seams.  Such a set is a connected fibre of a map that turns at both seams.

## Main results

* `FurtherProofs.PropertyP.IsCollar.connectedSpace_double`
* `FurtherProofs.PropertyP.IsCollar.connectedSpace_of_fibre`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ r : ℝ}

/-- A crossing map takes every value. -/
theorem IsCrossing.exists_eq {g b : S → ℂ} (hg : IsCrossing g b) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ s, g s = z := by
  obtain ⟨c, -, θ, hθ, h1, h2⟩ := hg.exists_degree_one
  let φ : ℝ := toIcoMod one_pos (θ 0) (arg z / (2 * Real.pi))
  have hφ : φ ∈ Icc (θ 0) (θ 1) := by
    rw [show θ 1 = θ 0 + 1 by simpa using h1 0]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico one_pos _ _)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hθ.continuousOn hφ
  refine ⟨c t, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, φ = arg z / (2 * Real.pi) - m := ⟨_, by
    simp only [φ, toIcoMod, zsmul_eq_mul, mul_one]
    rfl⟩
  have h3 := norm_mul_exp_arg_mul_I z
  rw [hz, ofReal_one, one_mul] at h3
  rw [h2, ht, hm, ← h3, exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  simp only [h3]
  ring

/-- **The double is connected** when it has a connected set that comes near both seams. -/
theorem IsCollar.connectedSpace_double [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N] [ConnectedSpace S]
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (H : IsFold 3 E r) (hr : Real.pi - ρ < r)
    {C : Set H.Double} (hC : IsConnected C) (h₁ : ∃ y ∈ C, ∃ s, ∃ t ∈ Ioo 0 ρ, H.proj y = J (s, t))
    (h₂ : ∃ y ∈ C, ∃ s, ∃ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t)) : ConnectedSpace H.Double := by
  have hr2 := H.mem_Ioo
  have hR : ∀ x, |arg (-E x)| ≤ r ↔ Real.cos r ≤ -(E x).re := fun x =>
    abs_arg_neg_le_iff (Ioo_subset_Icc_self hr2) (H.norm_eq_one x)
  -- the region in the collar
  have hre : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, -(E (J (s, t))).re = Real.cos (Real.pi - |t|) := by
    intro s t ht
    rw [hJ.apply_eq s t ht, exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_abs]
  have hmem : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, |arg (-E (J (s, t)))| ≤ r ↔ Real.pi - r ≤ |t| := by
    intro s t ht
    have : |t| < ρ := abs_lt.2 ht
    rw [hR, hre s t ht, Real.strictAntiOn_cos.le_iff_ge ⟨hr2.1.le, hr2.2.le⟩
      ⟨by linarith, by linarith [abs_nonneg t]⟩]
    constructor <;> intro h <;> linarith
  let A : Set N := J '' (univ ×ˢ Ico (Real.pi - r) ρ)
  let A' : Set N := J '' (univ ×ˢ Ioc (-ρ) (r - Real.pi))
  have hA : IsPreconnected A := (isPreconnected_univ.prod isPreconnected_Ico).image _
    hJ.contMDiff.continuous.continuousOn
  have hA' : IsPreconnected A' := (isPreconnected_univ.prod isPreconnected_Ioc).image _
    hJ.contMDiff.continuous.continuousOn
  obtain ⟨y₁, hy₁, s₁, t₁, ht₁, h₁⟩ := h₁
  obtain ⟨y₂, hy₂, s₂, t₂, ht₂, h₂⟩ := h₂
  have hy₁A : H.proj y₁ ∈ A := by
    have h3 := H.abs_arg_le y₁
    rw [h₁, hmem s₁ t₁ ⟨by linarith [ht₁.1, ht₁.2], ht₁.2⟩, abs_of_pos ht₁.1] at h3
    exact ⟨(s₁, t₁), ⟨mem_univ _, h3, ht₁.2⟩, h₁.symm⟩
  have hy₂A : H.proj y₂ ∈ A' := by
    have h3 := H.abs_arg_le y₂
    rw [h₂, hmem s₂ t₂ ⟨ht₂.1, by linarith [ht₂.1, ht₂.2]⟩, abs_of_neg ht₂.2] at h3
    exact ⟨(s₂, t₂), ⟨mem_univ _, ht₂.1, by linarith⟩, h₂.symm⟩
  have hZ : IsPreconnected (H.proj '' C ∪ A ∪ A') := by
    have hproj : Continuous H.proj := H.regularZero.contMDiff_proj.continuous
    exact ((hC.isPreconnected.image _ hproj.continuousOn).union _ (mem_image_of_mem _ hy₁) hy₁A
      hA).union _ (Or.inl (mem_image_of_mem _ hy₂)) hy₂A hA'
  have hZR : H.proj '' C ∪ A ∪ A' ⊆ {x | |arg (-E x)| ≤ r} := by
    rintro x ((⟨y, -, rfl⟩ | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩) | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩)
    · exact H.abs_arg_le y
    · have h0 : 0 < t := by linarith [ht.1, hr2.2]
      exact (hmem s t ⟨by linarith [ht.2], ht.2⟩).2 (by rw [abs_of_pos h0]; exact ht.1)
    · have h0 : t < 0 := by linarith [ht.2, hr2.2]
      exact (hmem s t ⟨ht.1, by linarith [ht.1]⟩).2 (by rw [abs_of_neg h0]; linarith [ht.2])
  -- the boundary is in the collar
  have hbd : ∀ x, |arg (-E x)| ≤ r → ¬ Real.cos r < -(E x).re → x ∈ A ∪ A' := fun x hx hx' => by
    have h3 : -(E x).re = Real.cos r := le_antisymm (not_lt.1 hx') ((hR x).1 hx)
    have h4 : Real.cos |arg (E x)| = (E x).re := by
      rw [Real.cos_abs, cos_arg (norm_pos_iff.1 (H.norm_eq_one x ▸ one_pos)), H.norm_eq_one,
        div_one]
    have h5 : |arg (E x)| = Real.pi - r := Real.injOn_cos ⟨abs_nonneg _, abs_arg_le_pi _⟩
      ⟨by linarith [hr2.2], by linarith [hr2.1]⟩ (by rw [h4, Real.cos_pi_sub, ← h3, neg_neg])
    obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [h5]; linarith)
    rcases le_total 0 (arg (E x)) with h6 | h6
    · rw [abs_of_nonneg h6] at h5
      exact Or.inl ⟨_, ⟨mem_univ _, h5.ge, by linarith⟩, hs⟩
    · rw [abs_of_nonpos h6] at h5
      exact Or.inr ⟨_, ⟨mem_univ _, by linarith, by linarith⟩, hs⟩
  have hcont : Continuous fun x => -(E x).re := (continuous_re.comp H.contMDiff.continuous).neg
  have key : ∀ u v : Set N, IsOpen u → IsOpen v → {x | |arg (-E x)| ≤ r} ⊆ u ∪ v →
      {x | |arg (-E x)| ≤ r} ∩ (u ∩ v) = ∅ → H.proj '' C ∪ A ∪ A' ⊆ u →
      {x | |arg (-E x)| ≤ r} ⊆ u := fun u v hu hv huv hd h => by
    let W : Set N := {x | |arg (-E x)| ≤ r} ∩ v
    have hW : IsClopen W := by
      constructor
      · have : W = {x | Real.cos r ≤ -(E x).re} ∩ uᶜ := by
          ext x
          refine ⟨fun hx => ⟨(hR x).1 hx.1, fun hxu => hd.subset ⟨hx.1, hxu, hx.2⟩⟩, fun hx => ?_⟩
          have h3 := (hR x).2 hx.1
          exact ⟨h3, (huv h3).resolve_left hx.2⟩
        rw [this]
        exact (isClosed_le continuous_const hcont).inter hu.isClosed_compl
      · have : W = {x | Real.cos r < -(E x).re} ∩ v := by
          ext x
          refine ⟨fun hx => ⟨by_contra fun hx' => ?_, hx.2⟩, fun hx => ⟨(hR x).2 hx.1.le, hx.2⟩⟩
          exact hd.subset
            ⟨hx.1, h ((hbd x hx.1 hx').elim (fun h => Or.inl (Or.inr h)) Or.inr), hx.2⟩
        rw [this]
        exact (isOpen_lt continuous_const hcont).inter hv
    rcases isClopen_iff.1 hW with h3 | h3
    · intro x hx
      exact (huv hx).resolve_right fun hxv => h3.subset ⟨hx, hxv⟩
    · have h4 : J (s₁, 0) ∈ W := h3 ▸ mem_univ _
      have h5 := (hmem s₁ 0 ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩).1 h4.1
      rw [abs_zero] at h5
      linarith [hr2.2]
  refine H.connectedSpace ⟨⟨_, H.abs_arg_le y₁⟩, isPreconnected_iff_subset_of_disjoint.2 ?_⟩ ?_
  · intro u v hu hv huv hd
    rcases isPreconnected_iff_subset_of_disjoint.1 hZ u v hu hv (hZR.trans huv)
      (subset_empty_iff.1 ((inter_subset_inter_left _ hZR).trans hd.subset)) with h | h
    · exact Or.inl (key u v hu hv huv hd h)
    · exact Or.inr (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h)
  · refine ⟨J (s₁, Real.pi - r), ?_⟩
    have h0 : Real.pi - r ∈ Ioo (-ρ) ρ := ⟨by linarith [hr2.2, hJ.pos], by linarith⟩
    have h3 := hre s₁ _ h0
    rw [abs_of_pos (by linarith [hr2.2]), sub_sub_cancel] at h3
    have h4 : Real.cos |arg (-E (J (s₁, Real.pi - r)))| = Real.cos r := by
      rw [Real.cos_abs, cos_arg_neg (H.norm_eq_one _), h3]
    exact Real.injOn_cos ⟨abs_nonneg _, abs_arg_le_pi _⟩ ⟨hr2.1.le, hr2.2.le⟩ h4

/-- A point of a seam. -/
private theorem exists_seam [IsManifold (𝓡 3) ∞ N] (H : IsFold 3 E r) {x : N} {u : ℝ}
    (hx : arg (-E x) = u) (hu : |u| = r) :
    ∃ y : H.Double, H.proj y = x ∧ H.angle y = (u / r : ℝ) * I := by
  refine ⟨H.pointOf x 0 (by rw [hx, ← hu, sq_abs, zero_pow two_ne_zero, zero_add]), rfl, ?_⟩
  refine Complex.ext ?_ ?_
  · show 0 / r = _
    simp
  · show arg (-E x) / r = _
    simp [hx]

/-- The double is connected when it has a map with a connected fibre that turns at both seams. -/
theorem IsCollar.connectedSpace_of_fibre [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N]
    [ConnectedSpace S] (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (H : IsFold 3 E r)
    (hr : Real.pi - ρ < r) {g g' b b' : S → ℂ} (hg : IsCrossing g b) (hg' : IsCrossing g' b')
    {n : ℕ} {G : H.Double → ℂ} (hG : IsConnected {y | G y = 1})
    (h₁ : ∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = g s * H.angle y ^ n)
    (h₂ : ∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g' s * H.angle y ^ n) :
    ConnectedSpace H.Double := by
  have hr2 := H.mem_Ioo
  have harg : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, ∀ u ∈ Ioo (-Real.pi) Real.pi,
      t = u + Real.pi ∨ t = u - Real.pi → arg (-E (J (s, t))) = u := fun s t ht u hu htu => by
    have h3 : -exp (t * I) = exp (u * I) := by
      rcases htu with rfl | rfl
      · rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg_one, neg_neg]
      · rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one, neg_neg]
    rw [hJ.apply_eq s t ht, h3, arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨hu.1, by linarith [hu.2]⟩
  have hpow : ∀ z : ℂ, ‖z‖ = 1 → ‖(z ^ n)⁻¹‖ = 1 ∧ (z ^ n)⁻¹ * z ^ n = 1 := fun z hz =>
    ⟨by rw [norm_inv, norm_pow, hz, one_pow, inv_one],
      inv_mul_cancel₀ (pow_ne_zero n (norm_pos_iff.1 (hz ▸ one_pos)))⟩
  refine hJ.connectedSpace_double hρ H hr hG ?_ ?_
  · have ht : Real.pi - r ∈ Ioo 0 ρ := ⟨by linarith [hr2.2], by linarith⟩
    have hI : ‖((-r / r : ℝ) * I : ℂ)‖ = 1 := by
      rw [neg_div, div_self hr2.1.ne']
      simp
    obtain ⟨s, hs⟩ := hg.exists_eq (hpow _ hI).1
    obtain ⟨y, hy, hya⟩ := exists_seam H (harg s _ ⟨by linarith [ht.1, hJ.pos], ht.2⟩ (-r)
      ⟨by linarith [hr2.2], by linarith [hr2.1, Real.pi_pos]⟩ (Or.inl (by ring)))
      (by rw [abs_neg, abs_of_pos hr2.1])
    exact ⟨y, (h₁ y s _ ht hy).trans (by rw [hya, hs, (hpow _ hI).2]), s, _, ht, hy⟩
  · have ht : r - Real.pi ∈ Ioo (-ρ) 0 := ⟨by linarith, by linarith [hr2.2]⟩
    have hI : ‖((r / r : ℝ) * I : ℂ)‖ = 1 := by
      rw [div_self hr2.1.ne']
      simp
    obtain ⟨s, hs⟩ := hg'.exists_eq (hpow _ hI).1
    obtain ⟨y, hy, hya⟩ := exists_seam H (harg s _ ⟨ht.1, by linarith [ht.2, hJ.pos]⟩ r
      ⟨by linarith [hr2.1, Real.pi_pos], hr2.2⟩ (Or.inr rfl)) (abs_of_pos hr2.1)
    exact ⟨y, (h₂ y s _ ht hy).trans (by rw [hya, hs, (hpow _ hI).2]), s, _, ht, hy⟩

end FurtherProofs.PropertyP
