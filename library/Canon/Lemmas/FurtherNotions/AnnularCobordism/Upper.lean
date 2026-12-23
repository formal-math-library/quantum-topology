/-
Dotted surfaces with a given lower part span a finite-dimensional space.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.ClosedPart

/-!
# Surfaces with a given part below a slice

Let a window be divided by a slice.  The dotted surfaces which agree below the slice and in which
the part above the slice is compact span a space of morphisms of dimension at most `2 ^ n`, where
`n` is the number of circles in which they meet the slice: cut along the discs bounded by the
circles, such a surface is a closed surface above the slice and one of `2 ^ n` dotted surfaces
below it.

## Main results

* `FurtherNotions.AnnularCobordism.exists_span_below`
-/

open Set TopologicalSpace Function Manifold Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- In the window `e` the surface `W` is compact above the slice at height `0`. -/
def IsCompactAbove (e : ℂ × ℝ → ℂ × ℝ) (W : DottedSurface C D) : Prop :=
  ∃ K : Set (ℂ × ℝ), IsCompact K ∧ ∀ q, 0 ≤ q.2 → e q ∈ W.carrier → q ∈ K

/-- The part of a window above the slice at height `0` is a window. -/
theorem isWindow_exp {O : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow O e) :
    IsWindow O fun q => e (q.1, Real.exp q.2) where
  contDiff := he.contDiff.comp (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd))
  injective q q' h := by
    have h1 := Prod.mk.inj (he.injective h)
    exact Prod.ext h1.1 (Real.exp_injective h1.2)
  bijective_fderiv q := by
    obtain ⟨z, t⟩ := q
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => Real.exp q.2)
        (Real.exp t • ContinuousLinearMap.snd ℝ ℂ ℝ) (z, t) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) (f := Prod.snd) (z, t) (Real.hasDerivAt_exp t)
        hasFDerivAt_snd
    have h4 := (he.contDiff.differentiable (by simp) (z, Real.exp t)).hasFDerivAt.comp (z, t)
      (hasFDerivAt_fst.prodMk h2)
    have h6 : Bijective ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
        (Real.exp t • ContinuousLinearMap.snd ℝ ℂ ℝ)) := by
      constructor
      · rintro ⟨v, r⟩ ⟨v', r'⟩ h
        have h7 : v = v' := congrArg Prod.fst h
        have h8 : Real.exp t * r = Real.exp t * r' := congrArg Prod.snd h
        exact Prod.ext h7 (mul_left_cancel₀ (Real.exp_pos t).ne' h8)
      · rintro ⟨v, r⟩
        refine ⟨(v, r / Real.exp t), Prod.ext rfl ?_⟩
        show Real.exp t * (r / Real.exp t) = r
        exact mul_div_cancel₀ r (Real.exp_pos t).ne'
    rw [show (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) =
      e ∘ fun q : ℂ × ℝ => (q.1, Real.exp q.2) from rfl, h4.fderiv]
    exact (he.bijective_fderiv _).comp h6
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact he.range_subset (mem_range_self _)

/-- The window that consists of the heights above `0` in a given window. -/
theorem mem_range_exp_iff {e : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ} :
    p ∈ range (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) ↔ p ∈ e '' {q | 0 < q.2} := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, Real.exp_pos q.2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1, Real.log q.2), by simp only [Real.exp_log hq]⟩

/-- If a surface misses the slice, its part above is compact in the part of the window above. -/
theorem isCompact_preimage_exp {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e) {δ : ℝ} (hδ : 0 < δ)
    {W : DottedSurface C D} (hW : IsProductNear e ∅ δ W) (hc : IsCompactAbove e W) :
    IsCompact ((fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) ⁻¹' W.carrier) := by
  obtain ⟨K, hK, hKW⟩ := hc
  have h1 : IsCompact (e '' (K ∩ {q | δ ≤ q.2}) ∩ W.carrier) :=
    ((hK.inter_right (isClosed_le continuous_const continuous_snd)).image
      he.contDiff.continuous).inter_right W.isClosed
  have h2 : (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) ⁻¹' W.carrier =
      (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) ⁻¹' (e '' (K ∩ {q | δ ≤ q.2}) ∩ W.carrier) := by
    ext q
    refine ⟨fun hq => ⟨⟨_, ⟨hKW _ (Real.exp_pos q.2).le hq, ?_⟩, rfl⟩, hq⟩, fun hq => hq.2⟩
    by_contra h
    exact ((hW q.1 (Real.exp q.2) (by rw [abs_of_pos (Real.exp_pos _)]; exact not_le.1 h)).1.1 hq)
  rw [h2, (isWindow_exp he).isOpenEmbedding.isInducing.isCompact_preimage_iff]
  · exact h1
  · rintro _ ⟨⟨q, hq, rfl⟩, -⟩
    exact mem_range_exp_iff.2 ⟨q, hδ.trans_le hq.2, rfl⟩

/-- **Surfaces with a given lower part.** -/
theorem exists_span_below {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e) {𝒞 : Set (Set ℂ)}
    (hf : 𝒞.Finite) (hd : 𝒞.PairwiseDisjoint id) (h : ∀ K ∈ 𝒞, IsSmoothCircle K)
    (W₀ : DottedSurface C D) {δ : ℝ} (hδ : 0 < δ) (hW₀ : IsProductNear e (⋃₀ 𝒞) δ W₀) :
    ∃ a : Set (Mor k C D), a.Finite ∧ a.ncard ≤ 2 ^ 𝒞.ncard ∧ ∀ W : DottedSurface C D,
      AgreeBelow e δ W₀ W → IsCompactAbove e W → cls k W ∈ Submodule.span k a := by
  have hsame : ∀ {δ : ℝ} {X : Set ℂ} {W V : DottedSurface C D}, IsProductNear e X δ W →
      AgreeBelow e δ W V → IsProductNear e X δ V := fun {δ X W V} hW hV x s hs => by
    have h1 : e (x, s) ∉ e '' {q | δ ≤ q.2} := by
      rintro ⟨y, hy, hyx⟩
      rw [he.injective hyx] at hy
      exact not_lt.2 hy (abs_lt.1 hs).2
    rw [← (hV _ h1).1, ← (hV _ h1).2]
    exact hW x s hs
  induction hn : 𝒞.ncard generalizing 𝒞 W₀ δ with
  | zero =>
    rw [(ncard_eq_zero hf).1 hn, sUnion_empty] at hW₀
    by_cases hex : ∃ W : DottedSurface C D, AgreeBelow e δ W₀ W ∧ IsCompactAbove e W
    · obtain ⟨W₁, hW₁, hc₁⟩ := hex
      have hlow : ∀ W : DottedSurface C D, AgreeBelow e δ W₀ W → IsCompactAbove e W →
          ∃ V : DottedSurface C D, V.LooksLike (fun q => e (q.1, Real.exp q.2)) ∅ ∅ ∧
            W.AgreeOff (fun q => e (q.1, Real.exp q.2)) V := fun W hW hc =>
        W.exists_implant (isWindow_exp he) rfl isClosed_empty (fun _ h => h.elim)
          (isCompact_preimage_exp he hδ (hsame hW₀ hW) hc)
          (fun q hq => iff_of_false (notMem_empty q) hq) finite_empty (empty_subset _)
      obtain ⟨V₁, hV₁, ha₁⟩ := hlow W₁ hW₁ hc₁
      refine ⟨{cls k V₁}, finite_singleton _, by simp, fun W hW hc => ?_⟩
      obtain ⟨V, hV, ha⟩ := hlow W hW hc
      have hVV : V = V₁ := by
        have key : ∀ (A : DottedSurface C D → Set (ℂ × ℝ)),
            (∀ p ∉ e '' {q | δ ≤ q.2}, (p ∈ A W₀ ↔ p ∈ A W) ∧ (p ∈ A W₀ ↔ p ∈ A W₁)) →
            (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) ⁻¹' A V = ∅ →
            (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) ⁻¹' A V₁ = ∅ →
            A W \ range (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) =
              A V \ range (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) →
            A W₁ \ range (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) =
              A V₁ \ range (fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) → A V = A V₁ := by
          intro A h1 h2 h3 h4 h5
          ext p
          by_cases hp : p ∈ range fun q : ℂ × ℝ => e (q.1, Real.exp q.2)
          · obtain ⟨q, rfl⟩ := hp
            exact iff_of_false (fun h => (h2 ▸ h : q ∈ (∅ : Set (ℂ × ℝ))))
              fun h => (h3 ▸ h : q ∈ (∅ : Set (ℂ × ℝ)))
          · have h6 := Set.ext_iff.1 h4 p
            have h7 := Set.ext_iff.1 h5 p
            simp only [mem_sdiff, hp, not_false_eq_true, and_true] at h6 h7
            have h8 := h1 p fun h => hp (mem_range_exp_iff.2
              (image_mono (fun q hq => hδ.trans_le hq) h))
            rw [← h6, ← h7, ← h8.1, h8.2]
        exact DottedSurface.ext (key carrier (fun p hp => ⟨(hW p hp).1, (hW₁ p hp).1⟩) hV.1 hV₁.1
          ha.1 ha₁.1) (key dots (fun p hp => ⟨(hW p hp).2, (hW₁ p hp).2⟩) hV.2 hV₁.2 ha.2 ha₁.2)
      rw [← hVV]
      exact cls_mem_span_of_isCompact (isWindow_exp he)
        (isCompact_preimage_exp he hδ (hsame hW₀ hW) hc) hV ha
    · exact ⟨∅, finite_empty, by simp, fun W hW hc => absurd ⟨W, hW, hc⟩ hex⟩
  | succ n ih =>
    obtain ⟨K, hK, hKd⟩ := exists_innermost hf (nonempty_of_ncard_ne_zero (by omega)) hd h
    have hcl : IsClosed (⋃₀ (𝒞 \ {K})) :=
      (isCurveAt_sUnion hf.sdiff (hd.subset sdiff_subset) fun L hL => h L hL.1).1.isClosed
    have hU : ⋃₀ 𝒞 = ⋃₀ (𝒞 \ {K}) ∪ K := by
      rw [union_comm _ K, ← sUnion_insert K, insert_sdiff_singleton, insert_eq_of_mem hK]
    rw [hU] at hW₀
    obtain ⟨f, η, hf', hfe, hη, hηδ, hfη, hfW⟩ := exists_neckWindow (C := C) (D := D) he hcl
      (h K hK) hKd hδ
    have hn' : (𝒞 \ {K}).ncard = n := by
      rw [ncard_sdiff_singleton_of_mem hK, hn, Nat.add_sub_cancel]
    -- cutting preserves agreement below the slice, and compactness above it
    have hoff : ∀ {W W' : DottedSurface C D}, W.AgreeOff f W' → ∀ p ∉ range f,
        (p ∈ W.carrier ↔ p ∈ W'.carrier) ∧ (p ∈ W.dots ↔ p ∈ W'.dots) := fun {W W'} hW p hp => by
      have h1 := Set.ext_iff.1 hW.1 p
      have h2 := Set.ext_iff.1 hW.2 p
      simp only [mem_sdiff, hp, not_false_eq_true, and_true] at h1 h2
      exact ⟨h1, h2⟩
    have hcut : ∀ {p : ℂ × ℝ} {W V W' V' : DottedSurface C D}, AgreeBelow e δ W V →
        W'.LooksLike f caps {p} → V'.LooksLike f caps {p} → W.AgreeOff f W' → V.AgreeOff f V' →
        AgreeBelow e η W' V' := fun {p W V W' V'} hWV hW' hV' hW hV x hx => by
      by_cases hxf : x ∈ range f
      · obtain ⟨q, rfl⟩ := hxf
        exact ⟨(Set.ext_iff.1 hW'.1 q).trans (Set.ext_iff.1 hV'.1 q).symm,
          (Set.ext_iff.1 hW'.2 q).trans (Set.ext_iff.1 hV'.2 q).symm⟩
      · have h1 := hWV x fun h => hx (image_mono (fun q hq => hηδ.le.trans hq) h)
        have h2 := hoff hW x hxf
        have h3 := hoff hV x hxf
        exact ⟨h2.1.symm.trans (h1.1.trans h3.1), h2.2.symm.trans (h1.2.trans h3.2)⟩
    have habove : ∀ {p : ℂ × ℝ} {W W' : DottedSurface C D}, IsCompactAbove e W →
        W.LooksLike f neck ∅ → W'.LooksLike f caps {p} → W.AgreeOff f W' →
        IsCompactAbove e W' := fun {p W W'} ⟨L, hL, hLW⟩ hW hW' hWW' => by
      have hB : IsCompact (f '' (Metric.closedBall (0 : ℂ) 2 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))) :=
        ((isCompact_closedBall _ _).prod isCompact_Icc).image hf'.contDiff.continuous
      refine ⟨L ∪ e ⁻¹' _, hL.union ((he.isOpenEmbedding.isInducing.isCompact_preimage_iff
        ((image_subset_range _ _).trans hfe)).2 hB), fun q hq0 hq => ?_⟩
      by_cases hqf : e q ∈ range f
      · obtain ⟨r, hr⟩ := hqf
        by_cases hrB : r ∈ Metric.closedBall (0 : ℂ) 2 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
        · exact Or.inr ⟨r, hrB, hr⟩
        · refine Or.inl (hLW q hq0 ?_)
          rw [← hr] at hq ⊢
          exact (Set.ext_iff.1 hW.1 r).2 ((mem_caps_iff hrB).1 ((Set.ext_iff.1 hW'.1 r).1 hq))
      · exact Or.inl (hLW q hq0 ((hoff hWW' _ hqf).1.2 hq))
    obtain ⟨hneck, hprod⟩ := hfW W₀ hW₀
    obtain ⟨V₁, V₂, h₁, h₂, a₁, a₂, -⟩ := exists_neckCut (k := k) W₀ hf' hneck capCentre_mem.1
      (by norm_num) capCentre_mem.2 (by norm_num)
    obtain ⟨b₁, hb₁, hc₁, hs₁⟩ := ih hf.sdiff (hd.subset sdiff_subset) (fun L hL => h L hL.1) V₁ hη
      (hprod V₁ _ (by norm_num) h₁ a₁) hn'
    obtain ⟨b₂, hb₂, hc₂, hs₂⟩ := ih hf.sdiff (hd.subset sdiff_subset) (fun L hL => h L hL.1) V₂ hη
      (hprod V₂ _ (by norm_num) h₂ a₂) hn'
    refine ⟨b₁ ∪ b₂, hb₁.union hb₂, (ncard_union_le b₁ b₂).trans (by rw [pow_succ]; omega),
      fun W hW hc => ?_⟩
    have hneckW := (hfW W (hsame hW₀ hW)).1
    obtain ⟨W₁, W₂, h₁', h₂', a₁', a₂', hsum⟩ := exists_neckCut (k := k) W hf' hneckW
      capCentre_mem.1 (by norm_num) capCentre_mem.2 (by norm_num)
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.span_mono subset_union_left
        (hs₁ W₁ (hcut hW h₁ h₁' a₁ a₁') (habove hc hneckW h₁' a₁')))
      (Submodule.span_mono subset_union_right
        (hs₂ W₂ (hcut hW h₂ h₂' a₂ a₂') (habove hc hneckW h₂' a₂')))

end FurtherNotions.AnnularCobordism
