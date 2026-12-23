/-
A collar of a surface that keeps away from a closed set.
-/
import Canon.Lemmas.Knot.SeifertAlexanderModule

/-!
# Collars away from a closed set

The two-sided collar of `F \ C` can be chosen so narrow that every point moves by less than half
of its distance to a given closed set `D ⊇ C` that misses `F \ C`.  Two surfaces that meet in
`C` only thus get disjoint collars, and small push-offs of either keep to one side of the other.

## Main results

* `Knot.exists_bicollar_real_away`.
* `Knot.add_smul_mem_and_sub_smul_mem_of_eventually`.
* `Knot.eventually_curveLinkingNumber_sub_smul`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A two-sided collar of `F \ C` that moves no point by as much as half of its distance to `D`
or by more than `ε₀`. -/
theorem exists_bicollar_real_away (hC : IsClosed C) (hCne : C.Nonempty)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsClosed D) (hCD : C ⊆ D)
    (hdisj : ∀ p ∈ F \ C, p ∉ D) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ Φ : ↥(F \ C) × ℝ → ↥(Cᶜ), Topology.IsOpenEmbedding Φ ∧
      (∀ p, ((Φ (p, 0) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) = p) ∧
      (∀ p t, ‖((Φ (p, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) - p‖ <
        Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D / 2) ∧
      (∀ p : ↥(F \ C), ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ s < Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D ∧
        ((Φ (p, 1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (p : EuclideanSpace ℝ (Fin 3)) + s • ν p) ∧
      ∀ p : ↥(F \ C), ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ s < Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D ∧
        ((Φ (p, -1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (p : EuclideanSpace ℝ (Fin 3)) - s • ν p := by
  have h := fun b => exists_isNormalPushBox_of_surface hC hint hν hunit ho b
  let δ : ↥(F \ C) → ℝ := fun b => min ε₀ (Metric.infDist (b : EuclideanSpace ℝ (Fin 3)) D)
  have hδc : Continuous δ :=
    continuous_const.min ((Metric.continuous_infDist_pt D).comp continuous_subtype_val)
  have hδpos : ∀ b, 0 < δ b := fun b =>
    lt_min hε₀ ((hD.notMem_iff_infDist_pos (hCne.mono hCD)).1 (hdisj _ b.2))
  have hδC : ∀ b : ↥(F \ C), ∀ c ∈ C, δ b ≤ dist (b : EuclideanSpace ℝ (Fin 3)) c :=
    fun b c hc => (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem (hCD hc))
  have hemb := isOpenEmbedding_normalCollar h hδc hδpos hunit hν.continuous
  obtain ⟨σ, hσ0, hσ⟩ := exists_homeomorph_Ioo_strictMono
  let Φ₀ : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1 → ↥(Cᶜ) :=
    fun q => ⟨normalCollar F C ν δ q, normalCollar_notMem h hδpos hunit hδC q⟩
  have hΦ₀ : Topology.IsOpenEmbedding Φ₀ := by
    refine ⟨hemb.isEmbedding.codRestrict Cᶜ (normalCollar_notMem h hδpos hunit hδC), ?_⟩
    have hrange : range Φ₀ = Subtype.val ⁻¹' range (normalCollar F C ν δ) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, rfl⟩
      · rintro ⟨q, hq⟩
        exact ⟨q, Subtype.ext hq⟩
    rw [hrange]
    exact hemb.isOpen_range.preimage continuous_subtype_val
  have hσ1 : 0 < (σ 1 : ℝ) := by
    have h1 := hσ (show (0 : ℝ) < 1 by norm_num)
    rw [← Subtype.coe_lt_coe, hσ0] at h1
    exact h1
  have hσm : (σ (-1) : ℝ) < 0 := by
    have h1 := hσ (show (-1 : ℝ) < 0 by norm_num)
    rw [← Subtype.coe_lt_coe, hσ0] at h1
    exact h1
  have hw : ∀ (p : ↥(F \ C)) (t : Set.Ioo (-1 : ℝ) 1),
      |(t : ℝ) * normalCollarWidth F C ν δ p| < δ p / 2 := fun p t =>
    lt_of_lt_of_le (abs_mul_normalCollarWidth_lt h hδpos (p, t)) (normalCollarWidth_le p)
  refine ⟨fun q => Φ₀ (q.1, σ q.2),
    hΦ₀.comp ((Homeomorph.refl _).prodCongr σ).isOpenEmbedding, fun p => ?_, fun p t => ?_,
    fun p => ?_, fun p => ?_⟩
  · show normalCollar F C ν δ (p, σ 0) = p
    rw [normalCollar, hσ0, zero_mul, zero_smul, add_zero]
  · show ‖normalCollar F C ν δ (p, σ t) - p‖ < _
    rw [normalCollar, add_sub_cancel_left, norm_smul, hunit _ p.2.1, mul_one, Real.norm_eq_abs]
    have h1 := min_le_right ε₀ (Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D)
    exact lt_of_lt_of_le (hw p (σ t)) (div_le_div_of_nonneg_right h1 zero_le_two)
  · refine ⟨(σ 1 : ℝ) * normalCollarWidth F C ν δ p,
      mul_pos hσ1 (normalCollarWidth_pos h hδpos p), ?_, ?_, rfl⟩
    all_goals
      have h1 := lt_of_le_of_lt (le_abs_self _) (hw p (σ 1))
      have h2 := hδpos p
      simp only [δ] at h1 h2 ⊢
      linarith [min_le_left ε₀ (Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D),
        min_le_right ε₀ (Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D)]
  · refine ⟨-(σ (-1) : ℝ) * normalCollarWidth F C ν δ p,
      mul_pos (neg_pos.2 hσm) (normalCollarWidth_pos h hδpos p), ?_, ?_, ?_⟩
    · have h1 := lt_of_le_of_lt (neg_le_abs _) (hw p (σ (-1)))
      have h2 := hδpos p
      simp only [δ] at h1 h2 ⊢
      linarith [min_le_left ε₀ (Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D)]
    · have h1 := lt_of_le_of_lt (neg_le_abs _) (hw p (σ (-1)))
      have h2 := hδpos p
      simp only [δ] at h1 h2 ⊢
      linarith [min_le_right ε₀ (Metric.infDist (p : EuclideanSpace ℝ (Fin 3)) D)]
    · show normalCollar F C ν δ (p, σ (-1)) = _
      rw [normalCollar, neg_mul, neg_smul, sub_neg_eq_add]

/-- If the small pushes of the points of `F \ C` lie in the open set `W` along `ν` and in the
disjoint open set `O` against `ν`, so do all pushes that are smaller than `ε₁` and than the
distance to `D`, where `W ∪ O` is the complement of `F ∪ D`. -/
theorem add_smul_mem_and_sub_smul_mem_of_eventually {D W O : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : IsOpen W) (hO : IsOpen O) (hWO : Disjoint W O) (hcov : W ∪ O = (F ∪ D)ᶜ)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1) {ε₁ : ℝ}
    (hoffp : ∀ t : ℝ, 0 < t → t ≤ ε₁ → ∀ p ∈ F, p + t • ν p ∉ F)
    (hoffm : ∀ t : ℝ, 0 < t → t ≤ ε₁ → ∀ p ∈ F, p - t • ν p ∉ F)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F)
    (hside : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • ν p ∈ W ∧ p - ε • ν p ∈ O)
    {s : ℝ} (hs : 0 < s) (hsε : s ≤ ε₁) (hsD : s < Metric.infDist p D) :
    p + s • ν p ∈ W ∧ p - s • ν p ∈ O := by
  obtain ⟨e, ⟨he1, he2⟩, he0, hes⟩ : ∃ e, (p + e • ν p ∈ W ∧ p - e • ν p ∈ O) ∧ 0 < e ∧ e < s :=
    (hside.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hs)))).exists
  have hmem : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ t ∈ Icc e s, p + (σ * t) • ν p ∈ W ∪ O := by
    intro σ hσ t ht
    rw [hcov, mem_compl_iff, mem_union, not_or]
    have ht0 : 0 < t := lt_of_lt_of_le he0 ht.1
    refine ⟨?_, fun hD' => ?_⟩
    · rcases hσ with rfl | rfl
      · rw [one_mul]
        exact hoffp t ht0 (ht.2.trans hsε) p hp
      · rw [neg_one_mul, neg_smul, ← sub_eq_add_neg]
        exact hoffm t ht0 (ht.2.trans hsε) p hp
    · have h := Metric.infDist_le_dist_of_mem (x := p) hD'
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hunit p hp, mul_one,
        Real.norm_eq_abs, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul,
        abs_of_pos ht0] at h
      linarith [ht.2]
  have hpre : ∀ σ : ℝ, IsPreconnected ((fun t : ℝ => p + (σ * t) • ν p) '' Icc e s) := fun σ =>
    isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
  constructor
  · have hsub := (hpre 1).subset_left_of_subset_union hW hO hWO
      (by rintro _ ⟨t, ht, rfl⟩; exact hmem 1 (Or.inl rfl) t ht)
      ⟨p + (1 * e) • ν p, mem_image_of_mem (fun t : ℝ => p + (1 * t) • ν p) (left_mem_Icc.2 hes.le),
        by simpa using he1⟩
    simpa using hsub (mem_image_of_mem _ (right_mem_Icc.2 hes.le))
  · have hsub := (hpre (-1)).subset_right_of_subset_union hW hO hWO
      (by rintro _ ⟨t, ht, rfl⟩; exact hmem (-1) (Or.inr rfl) t ht)
      ⟨p + (-1 * e) • ν p, mem_image_of_mem (fun t : ℝ => p + (-1 * t) • ν p) (left_mem_Icc.2 hes.le),
        by simpa [← sub_eq_add_neg] using he2⟩
    simpa [← sub_eq_add_neg] using hsub (mem_image_of_mem _ (right_mem_Icc.2 hes.le))

/-- The linking numbers of curves of a surface with their push-offs against the normal field are
the transposed matrix of those with the push-offs along it. -/
theorem eventually_curveLinkingNumber_sub_smul (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {r : ℕ} {c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} (hsm : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Function.Periodic (c i) (2 * Real.pi)) (hcF : ∀ i t, c i t ∈ F)
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OfCurves ν c S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S j i = curveLinkingNumber (c i) (fun t => c j t - ε • ν (c j t)) := by
  obtain ⟨ε₁, hε₁, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul hF hint hedge
    hν.continuous.continuousOn hunit ho
  filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε₁)]
    with ε hε (h0 : 0 < ε) (h1 : ε < ε₁) i j
  have hsymm : linkingIntegral (c i) (fun t => c j t - ε • ν (c j t)) =
      linkingIntegral (c j) (fun t => c i t + ε • ν (c i t)) := by
    rw [linkingIntegral_add_smul_eq_sub_smul hν (hcol ε h0 h1) (hsm j) (hsm i) (hper j)
      (hper i) (hcF j) (hcF i)]
    refine linkingIntegral_symm ((hsm i).of_le (by simp))
      (((hsm j).sub ((hν.comp (hsm j)).const_smul ε)).of_le (by simp)) fun s t h => ?_
    have h' := hcol ε h0 h1 1 ⟨zero_le_one, le_rfl⟩ _ (hcF j t) _ (hcF i s)
    simp at h'
    exact h' h.symm
  rw [hε j i, curveLinkingNumber, curveLinkingNumber, hsymm]
  rfl

end Knot
