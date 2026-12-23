/-
Changing a dotted surface in a window.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Relations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Changing a dotted surface in a window

The part of a dotted surface in a window may be replaced by any other surface that agrees with it
outside a compact set, with any finite set of dots.  In particular the two surfaces exist into which
a neck is cut.

## Main results

* `FurtherNotions.AnnularCobordism.DottedSurface.exists_implant`: the replacement.
* `FurtherNotions.AnnularCobordism.exists_neckCut`: the two surfaces into which a neck is cut.
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- The inverse of a window. -/
theorem IsWindow.exists_inverse {O : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow O e) :
    IsOpen (range e) ∧ ∃ g : ℂ × ℝ → ℂ × ℝ, ContDiffOn ℝ ∞ g (range e) ∧ (∀ q, g (e q) = q) ∧
      ∀ p ∈ range e, Surjective (fderiv ℝ g p) := by
  obtain ⟨hro, hg⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ he.contDiff.contDiffOn
    he.injective.injOn fun q _ => he.bijective_fderiv q
  rw [image_univ] at hro hg
  have hge : ∀ q, invFunOn e univ (e q) = q := fun q =>
    he.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  refine ⟨hro, _, hg, hge, ?_⟩
  rintro _ ⟨q, rfl⟩
  have h1 := fderiv_comp q ((hg.contDiffAt (hro.mem_nhds (mem_range_self q))).differentiableAt
    (by simp)) (he.contDiff.differentiable (by simp) q)
  rw [show invFunOn e univ ∘ e = id from funext hge, fderiv_id] at h1
  exact fun v => ⟨fderiv ℝ e q v, (DFunLike.congr_fun h1 v).symm⟩

/-- **Changing a dotted surface in a window.**  If the surface looks in the window like `A`, then
`A` may be replaced by a surface `A'` that agrees with it outside a compact set, with any finite set
of dots. -/
theorem DottedSurface.exists_implant (W : DottedSurface C D) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab M) e) {A A' K P : Set (ℂ × ℝ)} (hW : e ⁻¹' W.carrier = A)
    (hA : IsClosed A') (hs : ∀ p ∈ A', IsSurfaceAt A' p) (hK : IsCompact K)
    (hAA : ∀ q ∉ K, q ∈ A' ↔ q ∈ A) (hP : P.Finite) (hPA : P ⊆ A') :
    ∃ W' : DottedSurface C D, W'.LooksLike e A' P ∧ W.AgreeOff e W' := by
  obtain ⟨hro, g, hg, hge, hgd⟩ := he.exists_inverse
  set F := W.carrier \ range e ∪ e '' A'
  have hin : ∀ q, e q ∈ F ↔ q ∈ A' := fun q => by
    simp [F, he.injective.mem_set_image]
  have hout : ∀ p ∉ e '' K, p ∈ F ↔ p ∈ W.carrier := fun p hp => by
    by_cases hpe : p ∈ range e
    · obtain ⟨q, rfl⟩ := hpe
      rw [hin, hAA q fun h => hp (mem_image_of_mem e h), ← hW, mem_preimage]
    · simp only [F, mem_union, mem_sdiff, hpe, not_false_eq_true, and_true, or_iff_left_iff_imp]
      exact fun h => absurd (image_subset_range _ _ h) hpe
  have hKc : IsCompact (e '' K) := hK.image he.contDiff.continuous
  have hKs : e '' K ⊆ slab M := (image_subset_range _ _).trans he.range_subset
  refine ⟨{
    carrier := F
    dots := W.dots \ range e ∪ e '' P
    isClosed := ?_
    isSurfaceAt := fun p hp => ?_
    exists_isCompact := ?_
    exists_collar := ?_
    finite_dots := W.finite_dots.sdiff.union (hP.image e)
    dots_subset := ?_ }, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- the complement is open in the window and outside it
    have h1 : Fᶜ = (range e ∩ g ⁻¹' A'ᶜ) ∪ (W.carrier ∪ e '' K)ᶜ := by
      ext p
      by_cases hpe : p ∈ range e
      · obtain ⟨q, rfl⟩ := hpe
        simp only [mem_compl_iff, hin, mem_union, mem_inter_iff, mem_range_self, mem_preimage, hge,
          true_and, he.injective.mem_set_image]
        refine ⟨Or.inl, fun h => h.elim id fun h hq => h ?_⟩
        by_cases hqK : q ∈ K
        exacts [Or.inr hqK, Or.inl (hW.symm.subset ((hAA q hqK).1 hq))]
      · have hpK : p ∉ e '' K := fun h => hpe (image_subset_range _ _ h)
        simp [hout p hpK, hpe, hpK]
    rw [← isOpen_compl_iff, h1]
    exact (hg.continuousOn.isOpen_inter_preimage hro hA.isOpen_compl).union
      (W.isClosed.union hKc.isClosed).isOpen_compl
  · by_cases hpe : p ∈ range e
    · have h1 : ∀ x ∈ range e, x ∈ F ↔ x ∈ g ⁻¹' A' := by
        rintro _ ⟨q, rfl⟩
        rw [hin, mem_preimage, hge]
      exact ((hs _ ((h1 p hpe).1 hp)).preimage hro hpe hg (hgd p hpe)).congr hro hpe h1
    · have hpK : p ∉ e '' K := fun h => hpe (image_subset_range _ _ h)
      exact (W.isSurfaceAt p ((hout p hpK).1 hp)).congr hKc.isClosed.isOpen_compl hpK hout
  · obtain ⟨L, hL, hLM, hWL⟩ := W.exists_isCompact
    refine ⟨L ∪ Prod.fst '' (e '' K), hL.union (hKc.image continuous_fst),
      union_subset hLM ?_, fun p hp => ⟨?_, mem_univ _⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hKs hp).1
    · by_cases hpK : p ∈ e '' K
      exacts [Or.inr (mem_image_of_mem _ hpK), Or.inl (hWL ((hout p hpK).1 hp)).1]
  · obtain ⟨ε, hε, hcol⟩ := W.exists_collar
    obtain ⟨δ, hδ, hδK⟩ := (hKc.image continuous_snd).exists_cthickening_subset_open isOpen_Ioo
      (show Prod.snd '' (e '' K) ⊆ Ioo 0 1 by
        rintro _ ⟨p, hp, rfl⟩
        exact (hKs hp).2)
    have h1 : ∀ p ∈ e '' K, δ < p.2 ∧ p.2 < 1 - δ := fun p hp => by
      have h2 := hδK (Metric.mem_cthickening_of_dist_le (p.2 - δ) p.2 δ _
        (mem_image_of_mem _ hp) (by simp [abs_of_pos hδ]))
      have h3 := hδK (Metric.mem_cthickening_of_dist_le (p.2 + δ) p.2 δ _
        (mem_image_of_mem _ hp) (by simp [abs_of_pos hδ]))
      exact ⟨by linarith [h2.1], by linarith [h3.2]⟩
    refine ⟨min ε δ, lt_min hε hδ, fun z t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [hout (z, t) fun h => absurd (h1 _ h).1 (ht.trans_le (min_le_right _ _)).not_gt]
      exact (hcol z t).1 (ht.trans_le (min_le_left _ _))
    · have h2 := min_le_left ε δ
      have h3 := min_le_right ε δ
      rw [hout (z, t) fun h => absurd (h1 _ h).2 (by
        show ¬ t < 1 - δ
        linarith)]
      exact (hcol z t).2 (by linarith)
  · rintro p (⟨hp, hpe⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨Or.inl ⟨(W.dots_subset hp).1, hpe⟩, (W.dots_subset hp).2⟩
    · exact ⟨(hin q).2 (hPA hq), mem_univ _, (he.range_subset (mem_range_self q)).2⟩
  · exact ext hin
  · ext q
    simp [he.injective.mem_set_image]
  · ext p
    simp only [F, mem_sdiff, mem_union]
    exact ⟨fun h => ⟨Or.inl h, h.2⟩, fun h => h.1.elim id fun h' =>
      absurd (image_subset_range _ _ h') h.2⟩
  · ext p
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => ⟨Or.inl h, h.2⟩, fun h => h.1.elim id fun h' =>
      absurd (image_subset_range _ _ h') h.2⟩

/-! ### The caps -/

/-- A surface of revolution about the axis `{0} × ℝ` is smooth if the square of its radius has only
simple zeros. -/
theorem isSurfaceAt_revolution {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ t, f t = 0 → deriv f t ≠ 0) {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 = f p.2) :
    IsSurfaceAt {q | ‖q.1‖ ^ 2 = f q.2} p := by
  have hd : ∀ v : ℂ × ℝ, fderiv ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - f q.2) p v =
      2 * inner ℝ p.1 v.1 - v.2 * deriv f p.2 := fun v => by
    have h1 : HasFDerivAt (fun q : ℂ × ℝ => f q.2) _ p :=
      ((hf.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_snd
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - f q.2) _ p :=
      (hasFDerivAt_fst (p := p)).norm_sq.sub h1
    rw [h2.fderiv]
    simp
    ring
  refine ⟨univ, fun q => ‖q.1‖ ^ 2 - f q.2, isOpen_univ, mem_univ p,
    (((contDiff_norm_sq ℝ).comp contDiff_fst).sub (hf.comp contDiff_snd)).contDiffOn,
    fun q _ => sub_eq_zero.symm, fun h => ?_⟩
  by_cases hz : p.1 = 0
  · have h1 := hd (0, 1)
    rw [h] at h1
    simp only [hz, norm_zero] at hp h1
    exact h0 p.2 (by simpa using hp.symm) (by simpa using h1.symm)
  · have h1 := hd (p.1, 0)
    rw [h] at h1
    simp at h1
    exact hz h1

/-- The squared radius of the caps is a smooth function of the level. -/
theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile :=
  contDiff_const.add ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _))).mul
      ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))

/-- Near the middle level the squared radius of the caps is a quadratic function. -/
theorem capProfile_of_le {t : ℝ} (h : t ^ 2 ≤ 9 / 64) : capProfile t = 16 * t ^ 2 - 1 := by
  rw [capProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Away from the middle level the caps are the neck. -/
theorem capProfile_of_ge {t : ℝ} (h : 1 / 4 ≤ t ^ 2) : capProfile t = 1 := by
  rw [capProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- From the levels `t` with `1 / 8 ≤ t ^ 2` on, the squared radius of the caps is at least `1`. -/
theorem one_le_capProfile_of_eighth_le {t : ℝ} (h : 1 / 8 ≤ t ^ 2) : 1 ≤ capProfile t :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (by linarith))

/-- The squared radius of the caps is nowhere larger than `3`. -/
theorem capProfile_le_three (t : ℝ) : capProfile t ≤ 3 := by
  rcases le_total (1 / 4) (t ^ 2) with h | h
  · rw [capProfile_of_ge h]
    norm_num
  · have h1 := Real.smoothTransition.nonneg ((64 * t ^ 2 - 9) / 7)
    have h2 := Real.smoothTransition.le_one ((64 * t ^ 2 - 9) / 7)
    rw [capProfile]
    nlinarith

/-- The caps meet the axis at the levels `± 1 / 4`, transversally. -/
theorem sq_eq_of_capProfile_eq_zero {t : ℝ} (h : capProfile t = 0) : t ^ 2 = 1 / 16 := by
  rcases le_total (1 / 8) (t ^ 2) with h1 | h1
  · linarith [one_le_capProfile_of_eighth_le h1]
  · rw [capProfile_of_le (by linarith)] at h
    linarith

/-- For `t ^ 2 < 9 / 64` the squared radius of the caps has the derivative `32 * t`. -/
theorem deriv_capProfile {t : ℝ} (h : t ^ 2 < 9 / 64) : deriv capProfile t = 32 * t := by
  have h1 : capProfile =ᶠ[𝓝 t] fun t => 16 * t ^ 2 - 1 := by
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds h] with s hs
    exact capProfile_of_le (le_of_lt hs)
  rw [h1.deriv_eq]
  simp
  ring

/-- The squared radius of the caps has a nonzero derivative at each of its zeros. -/
theorem deriv_capProfile_ne_zero {t : ℝ} (h : capProfile t = 0) : deriv capProfile t ≠ 0 := by
  have h1 := sq_eq_of_capProfile_eq_zero h
  rw [deriv_capProfile (by rw [h1]; norm_num)]
  rintro h2
  rw [mul_eq_zero] at h2
  rcases h2 with h2 | rfl
  · norm_num at h2
  · norm_num at h1

/-- The two caps form a closed set. -/
theorem isClosed_caps : IsClosed caps :=
  isClosed_eq ((continuous_norm.comp continuous_fst).pow 2)
    (contDiff_capProfile.continuous.comp continuous_snd)

/-- The caps are a smooth surface. -/
theorem isSurfaceAt_caps {p : ℂ × ℝ} (hp : p ∈ caps) : IsSurfaceAt caps p :=
  isSurfaceAt_revolution contDiff_capProfile (fun _ => deriv_capProfile_ne_zero) hp

/-- The caps agree with the neck outside a compact set. -/
theorem mem_caps_iff {q : ℂ × ℝ}
    (hq : q ∉ Metric.closedBall (0 : ℂ) 2 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) : q ∈ caps ↔ q ∈ neck := by
  show ‖q.1‖ ^ 2 = capProfile q.2 ↔ ‖q.1‖ = 1
  rw [mem_prod, not_and_or, mem_closedBall_zero_iff, not_le, mem_Icc, not_and_or, not_le,
    not_le] at hq
  rcases hq with h | h
  · exact iff_of_false (by nlinarith [capProfile_le_three q.2]) (by linarith)
  · rw [capProfile_of_ge (by rcases h with h | h <;> nlinarith),
      pow_eq_one_iff_of_nonneg (norm_nonneg q.1) two_ne_zero]

/-- **Cutting a neck.**  The two surfaces exist into which a neck is cut, with the dots at any
points of the upper and the lower cap, and the surface is their sum. -/
theorem exists_neckCut (W : DottedSurface C D) {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e)
    (hW : W.LooksLike e neck ∅) {p q : ℂ × ℝ} (hp : p ∈ caps) (hp0 : 0 < p.2) (hq : q ∈ caps)
    (hq0 : q.2 < 0) :
    ∃ W₁ W₂ : DottedSurface C D, W₁.LooksLike e caps {p} ∧ W₂.LooksLike e caps {q} ∧
      W.AgreeOff e W₁ ∧ W.AgreeOff e W₂ ∧ cls k W = cls k W₁ + cls k W₂ := by
  have key : ∀ x ∈ caps, ∃ W' : DottedSurface C D, W'.LooksLike e caps {x} ∧ W.AgreeOff e W' :=
    fun x hx => W.exists_implant he hW.1 isClosed_caps (fun _ => isSurfaceAt_caps)
      ((isCompact_closedBall _ _).prod isCompact_Icc) (fun _ => mem_caps_iff) (finite_singleton x)
      (singleton_subset_iff.2 hx)
  obtain ⟨W₁, h₁, a₁⟩ := key p hp
  obtain ⟨W₂, h₂, a₂⟩ := key q hq
  exact ⟨W₁, W₂, h₁, h₂, a₁, a₂, cls_eq_add_of_neck he hp0 hq0 hW h₁ h₂ a₁ a₂⟩

end FurtherNotions.AnnularCobordism
