/-
Compact smooth curves of the punctured plane, up to isotopy.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.CornerCurve
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCircle

/-!
# Compact smooth curves of the punctured plane

Up to isotopy off the origin, every compact smooth curve of the punctured plane arises from
concentric circles about the origin by adding, one after the other, round circles that bound discs
off the origin and off the rest of the curve.

The curve consists of finitely many disjoint Jordan curves.  If one of them does not go around the
origin, one with the smallest cell bounds a disc that misses the origin and the other curves, and
this disc shrinks to a round one.  If all of them go around the origin, they are nested, and are
made round from the outermost on.

## Main results

* `FurtherNotions.AnnularCobordism.exists_isSupportedFamily_circles`: disjoint smooth Jordan curves
  around the origin are isotopic to concentric circles.
* `FurtherNotions.AnnularCobordism.curve_induction`: the induction principle for curves.
-/

open Set Metric Function Manifold Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- A smooth Jordan curve. -/
def IsSmoothCircle (C : Set ℂ) : Prop :=
  IsJordanCurve C ∧ ∀ p ∈ C, PlaneCurve.IsCurveAt C p

/-- A stage of a supported family is a homeomorphism that is smooth both ways. -/
theorem exists_homeomorph {O : Set ℂ} {Θ : ℝ → ℂ → ℂ} (h : IsSupportedFamily O Θ) (t : ℝ) :
    ∃ e : ℂ ≃ₜ ℂ, ⇑e = Θ t ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  exact ⟨⟨⟨Θ t, Θ' t, fun x => (hinv t x).1, fun x => (hinv t x).2⟩, (h.contDiff t).continuous,
    (hΘ'.contDiff t).continuous⟩, rfl, h.contDiff t, hΘ'.contDiff t⟩

/-- A diffeomorphism of the plane carries smooth Jordan curves to smooth Jordan curves. -/
theorem IsSmoothCircle.image {C : Set ℂ} (hC : IsSmoothCircle C) (e : ℂ ≃ₜ ℂ)
    (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm) : IsSmoothCircle (e '' C) := by
  obtain ⟨⟨γ, hγ, hinj, rfl⟩, hs⟩ := hC
  refine ⟨⟨e ∘ γ, e.continuous.comp hγ, e.injective.comp hinj, range_comp _ _⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact FurtherTheory.CurveFloer.isCurveAt_image (hs p hp) e
    (.of_forall fun x => ⟨he.contDiffAt, he'.contDiffAt⟩)

/-- A round disc is a smooth disc. -/
theorem isSmoothDisc_round (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSmoothDisc (fun z => p + r • z) ∧ (fun z : ℂ => p + r • z) '' sphere 0 1 = sphere p r ∧
      (fun z : ℂ => p + r • z) '' closedBall 0 1 = closedBall p r := by
  have hi : ∀ w : ℂ, p + r • (r⁻¹ • (w - p)) = w := fun w => by
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hn : ∀ z : ℂ, dist (p + r • z) p = r * ‖z‖ := fun z => by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
  have himage : ∀ (S : Set ℂ) (T : Set ℂ), (∀ z, p + r • z ∈ T ↔ z ∈ S) →
      (fun z : ℂ => p + r • z) '' S = T := fun S T h => by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (h z).2 hz
    · exact fun hw => ⟨r⁻¹ • (w - p), (h _).1 (by rwa [hi]), hi w⟩
  refine ⟨⟨univ, isOpen_univ, subset_univ _,
    (contDiff_const.add (contDiff_id.const_smul r)).contDiffOn,
    fun z _ w _ h => smul_right_injective ℂ hr.ne' (add_left_cancel h), fun z _ => ?_⟩,
    himage _ _ fun z => ?_, himage _ _ fun z => ?_⟩
  · have h1 : fderiv ℝ (fun z : ℂ => p + r • z) z = r • ContinuousLinearMap.id ℝ ℂ :=
      (((hasFDerivAt_id z).const_smul r).const_add p).fderiv
    rw [h1]
    exact (Units.mk0 r hr.ne' • LinearEquiv.refl ℝ ℂ : ℂ ≃ₗ[ℝ] ℂ).bijective
  · rw [mem_sphere, hn, mem_sphere_zero_iff_norm, mul_eq_left₀ hr.ne']
  · rw [mem_closedBall, hn, mem_closedBall_zero_iff, mul_le_iff_le_one_right hr]

/-- A round disc is an open cell. -/
theorem exists_range_eq_ball (p : ℂ) {b : ℝ} (hb : 0 < b) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ z, Bijective (fderiv ℝ φ z)) ∧ φ 0 = p ∧
      range φ = ball p b := by
  set φ : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall p b
  have hφ : ContDiff ℝ ∞ φ := OpenPartialHomeomorph.contDiff_univBall
  have hsrc : φ.source = univ := OpenPartialHomeomorph.univBall_source p b
  have htgt : φ.target = ball p b := OpenPartialHomeomorph.univBall_target p hb
  have hl : ∀ z, φ.symm (φ z) = z := fun z => φ.left_inv (hsrc ▸ mem_univ z)
  refine ⟨φ, hφ, HasLeftInverse.injective ⟨φ.symm, hl⟩, fun z => ?_,
    OpenPartialHomeomorph.univBall_apply_zero p b, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ φ.symm (φ z) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (htgt ▸ φ.map_source (hsrc ▸ mem_univ z)))
    have h2 : (fderiv ℝ φ.symm (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z (h1.differentiableAt (by simp)) (hφ.differentiable (by simp) z),
        show φ.symm ∘ φ = id from funext hl, fderiv_id]
    have h3 : Injective (fderiv ℝ φ z) :=
      HasLeftInverse.injective ⟨fderiv ℝ φ.symm (φ z), DFunLike.congr_fun h2⟩
    exact ⟨h3, (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ))).1 h3⟩
  · rw [← image_univ, ← hsrc, φ.image_source_eq_target, htgt]

/-- The union of `n` concentric circles about the origin. -/
def circles (n : ℕ) : Set ℂ := {z | ∃ i < n, ‖z‖ = i + 1}

/-- One more circle. -/
theorem circles_succ (n : ℕ) : circles (n + 1) = circles n ∪ sphere 0 (n + 1) := by
  ext z
  simp only [circles, mem_ofPred_eq, mem_union, mem_sphere_zero_iff_norm, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨i, hi | rfl, h⟩
    exacts [Or.inl ⟨i, hi, h⟩, Or.inr h]
  · rintro (⟨i, hi, h⟩ | h)
    exacts [⟨i, Or.inl hi, h⟩, ⟨n, Or.inr rfl, h⟩]

/-- The cell of a compact subset of a round disc about the origin lies in the disc. -/
theorem cell_subset_ball {C : Set ℂ} (hC : IsCompact C) (hne : C.Nonempty) {b : ℝ}
    (hb : C ⊆ ball 0 b) : cell C ⊆ ball 0 b := by
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : C ⊆ closedBall 0 ‖z‖ := fun w hw => mem_closedBall_zero_iff.2 (hmax hw)
  exact (union_subset (inside_subset_closedBall h1) h1).trans
    (closedBall_subset_ball (mem_ball_zero_iff.1 (hb hz)))

/-- Of two disjoint Jordan curves around the origin one lies inside the other. -/
theorem subset_inside_or_cell_subset {C K : Set ℂ} (hC : IsJordanCurve C) (hK : IsJordanCurve K)
    (hd : Disjoint K C) (h0C : 0 ∈ inside C) (h0K : 0 ∈ inside K) :
    K ⊆ inside C ∨ cell C ⊆ inside K := by
  by_cases h : Disjoint (inside K) C
  · left
    have h1 : inside K ⊆ inside C :=
      subset_inside_of_isPreconnected hK.isConnected_inside.isPreconnected h h0K h0C
    have h2 : cell K ⊆ cell C := by
      rw [hK.cell_eq_closure, hC.cell_eq_closure]
      exact closure_mono h1
    exact fun z hz => (h2 (subset_cell K hz)).resolve_right fun hzC => hd.le_bot ⟨hz, hzC⟩
  · right
    obtain ⟨x, hxK, hxC⟩ := not_disjoint_iff.1 h
    exact hK.cell_subset_inside_of_mem hC hd.symm hxC (Or.inl hxK)

/-- **Disjoint smooth Jordan curves around the origin are isotopic to concentric circles.**  If the
curves lie in a round disc about the origin, the isotopy may be taken there, off the origin. -/
theorem exists_isSupportedFamily_circles (n : ℕ) : ∀ (𝒞 : Set (Set ℂ)) (b : ℝ), 𝒞.Finite →
    𝒞.ncard = n → n < b → 𝒞.PairwiseDisjoint id →
    (∀ C ∈ 𝒞, IsSmoothCircle C ∧ 0 ∈ inside C ∧ C ⊆ ball 0 b) →
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily (ball 0 b \ {0}) Θ ∧ Θ 1 '' circles n = ⋃₀ 𝒞 := by
  induction n with
  | zero =>
    intro 𝒞 b hf hn _ _ _
    rw [(ncard_eq_zero hf).1 hn]
    exact ⟨fun _ z => z, .refl _, by simp [circles]⟩
  | succ n ih =>
    intro 𝒞 b hf hn hb hd h𝒞
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    -- the outermost curve
    obtain ⟨C, hC, hmax⟩ := hf.exists_maximalFor cell 𝒞
      (nonempty_of_ncard_ne_zero (by rw [hn]; exact n.succ_ne_zero))
    obtain ⟨hCs, hC0, hCb⟩ := h𝒞 C hC
    have hin : ∀ K ∈ 𝒞, K ≠ C → K ⊆ inside C := fun K hK hne => by
      obtain ⟨hKs, hK0, -⟩ := h𝒞 K hK
      refine (subset_inside_or_cell_subset hCs.1 hKs.1 (hd hK hC hne) hC0 hK0).resolve_right
        fun h => ?_
      obtain ⟨z, hz⟩ := hKs.1.nonempty
      exact (disjoint_inside K).le_bot
        ⟨h (hmax hK (h.trans (inside_subset_cell K)) (subset_cell K hz)), hz⟩
    obtain ⟨⟨⟨γ, hγ, hγi, rfl⟩, hγs⟩, -, -⟩ := h𝒞 C hC
    obtain ⟨β, hβ, hβs, hβc, hβ0⟩ := exists_smoothDisc_center hγ hγi hγs hC0
    have hb' : (n : ℝ) + 1 < b := by exact_mod_cast hb
    -- make the outermost curve round
    obtain ⟨φ, hφ, hφi, hφd, hφ0, hφr⟩ := exists_range_eq_ball 0 (hn0.trans hb')
    obtain ⟨h1, h1s, h1c⟩ := isSmoothDisc_round 0 hn0
    obtain ⟨Ψ, hΨ, hΨs⟩ := h1.exists_isSupportedFamily hφ hφi hφd hβ (by simp [hφ0])
      (hβ0.trans hφ0.symm) (by rw [h1c, hφr]; exact closedBall_subset_ball hb')
      (by rw [hβc, hφr]; exact cell_subset_ball hCs.1.isCompact hCs.1.nonempty hCb)
    rw [hφr, hφ0] at hΨ
    rw [h1s, hβs] at hΨs
    obtain ⟨e, he, hes, hes'⟩ := exists_homeomorph hΨ 1
    rw [← he] at hΨs
    have he0 : e 0 = 0 := by
      rw [he]
      exact hΨ.eq_of_notMem 1 fun h => h.2 rfl
    -- make the other curves round
    have h𝒞' : ∀ K ∈ (fun K => e.symm '' K) '' (𝒞 \ {range γ}),
        IsSmoothCircle K ∧ 0 ∈ inside K ∧ K ⊆ ball 0 (n + 1) := by
      rintro _ ⟨K, hK, rfl⟩
      obtain ⟨hKs, hK0, -⟩ := h𝒞 K hK.1
      refine ⟨hKs.image e.symm hes' hes, ?_, ?_⟩
      · rw [inside_image]
        exact ⟨0, hK0, by rw [e.symm_apply_eq, he0]⟩
      · have h2 := hin K hK.1 hK.2
        rw [← hΨs, inside_image, inside_sphere hn0] at h2
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, rfl⟩ := h2 hz
        rwa [e.symm_apply_apply]
    have hd' : ((fun K => e.symm '' K) '' (𝒞 \ {range γ})).PairwiseDisjoint id := by
      rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩ hne
      exact (disjoint_image_iff e.symm.injective).2 (hd hK.1 hL.1 fun h => hne (by rw [h]))
    obtain ⟨Θ, hΘ, hΘs⟩ := ih _ (n + 1) (hf.sdiff.image _)
      (by
        rw [ncard_image_of_injective _ e.symm.injective.image_injective,
          ncard_sdiff_singleton_of_mem hC, hn, Nat.add_sub_cancel]) (lt_add_one _) hd' h𝒞'
    refine ⟨fun t z => Ψ t (Θ t z),
      hΨ.comp (hΘ.mono (sdiff_subset_sdiff_left (ball_subset_ball hb'.le))), ?_⟩
    have h2 : Θ 1 '' sphere 0 (n + 1) = sphere 0 (n + 1) :=
      (image_congr fun z hz => hΘ.eq_of_notMem 1 fun h =>
        (mem_ball_zero_iff.1 h.1).ne (mem_sphere_zero_iff_norm.1 hz)).trans (image_id' _)
    rw [← image_image (Ψ 1) (Θ 1), circles_succ, image_union, hΘs, h2, image_union, ← he, hΨs,
      sUnion_image, image_iUnion₂]
    have h3 : ∀ K : Set ℂ, e '' (e.symm '' K) = K := fun K => e.image_symm_image K
    simp only [h3, ← sUnion_eq_biUnion]
    rw [union_comm, ← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hC]

/-- Disjoint smooth Jordan curves, finitely many, form a compact smooth curve. -/
theorem isCurveAt_sUnion {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite) (hd : 𝒞.PairwiseDisjoint id)
    (h : ∀ C ∈ 𝒞, IsSmoothCircle C) :
    IsCompact (⋃₀ 𝒞) ∧ ∀ p ∈ ⋃₀ 𝒞, PlaneCurve.IsCurveAt (⋃₀ 𝒞) p := by
  refine ⟨hf.isCompact_sUnion fun C hC => (h C hC).1.isCompact, ?_⟩
  rintro p ⟨C, hC, hp⟩
  have hcl : IsClosed (⋃₀ (𝒞 \ {C})) :=
    (hf.sdiff.isCompact_sUnion fun K hK => (h K hK.1).1.isCompact).isClosed
  have hdis : ∀ z ∈ C, z ∉ ⋃₀ (𝒞 \ {C}) := by
    rintro z hz ⟨K, hK, hzK⟩
    exact (hd hK.1 hC hK.2).le_bot ⟨hzK, hz⟩
  refine ((h C hC).2 p hp).of_inter_eq hcl.isOpen_compl (hdis p hp) ?_
  ext z
  constructor
  · exact fun hz => ⟨⟨C, hC, hz.1⟩, hz.2⟩
  · rintro ⟨⟨K, hK, hzK⟩, hz⟩
    by_cases hKC : K = C
    · exact ⟨hKC ▸ hzK, hz⟩
    · exact (hz ⟨K, ⟨hK, hKC⟩, hzK⟩).elim

/-- **Induction over the compact smooth curves of the punctured plane.**  A property of such curves
holds for all of them if it is invariant under isotopy, holds for concentric circles and is kept
when a round circle is added whose concentric disc of twice the radius misses the origin and the
curve. -/
theorem curve_induction {P : Set ℂ → Prop} (hround : ∀ n, P (circles n))
    (hcircle : ∀ (X : Set ℂ) (p : ℂ) (r : ℝ), IsCompact X → (∀ x ∈ X, PlaneCurve.IsCurveAt X x) →
      0 < r → Disjoint (closedBall p (2 * r)) (insert 0 X) → P X → P (X ∪ sphere p r))
    (hiso : ∀ (X : Set ℂ) (Θ : ℝ → ℂ → ℂ), IsSupportedFamily {0}ᶜ Θ → P X → P (Θ 1 '' X))
    {X : Set ℂ} (hX : IsCompact X) (h : ∀ p ∈ X, PlaneCurve.IsCurveAt X p) (h0 : 0 ∉ X) : P X := by
  obtain ⟨𝒞, hf, rfl, hd, h𝒞⟩ := PlaneCurve.exists_circles hX h
  clear hX h
  replace h𝒞 : ∀ C ∈ 𝒞, IsSmoothCircle C := h𝒞
  induction hn : 𝒞.ncard generalizing 𝒞 with
  | zero =>
    rw [(ncard_eq_zero hf).1 hn, sUnion_empty]
    convert hround 0
    simp [circles]
  | succ n ih =>
    by_cases hall : ∀ C ∈ 𝒞, 0 ∈ inside C
    · -- all the curves go around the origin
      obtain ⟨R, hR⟩ := (isCurveAt_sUnion hf hd h𝒞).1.isBounded.subset_ball 0
      obtain ⟨Θ, hΘ, hΘs⟩ := exists_isSupportedFamily_circles (n + 1) 𝒞 (max R (n + 2)) hf hn
        (lt_max_of_lt_right (by push_cast; linarith)) hd fun C hC => ⟨h𝒞 C hC, hall C hC,
          (subset_sUnion_of_mem hC).trans (hR.trans (ball_subset_ball (le_max_left _ _)))⟩
      exact hΘs ▸ hiso _ Θ (hΘ.mono fun z hz => hz.2) (hround (n + 1))
    · -- an innermost curve that does not go around the origin
      push Not at hall
      obtain ⟨C, ⟨hC, hC0⟩, hmin⟩ :=
        (hf.subset (sep_subset 𝒞 fun C => 0 ∉ inside C)).exists_minimalFor cell _ hall
      have hCs := h𝒞 C hC
      have h0C : ∀ K ∈ 𝒞, (0 : ℂ) ∉ K := fun K hK h => h0 ⟨K, hK, h⟩
      have hfree : ∀ K ∈ 𝒞 \ {C}, Disjoint (cell C) K := fun K hK => by
        refine disjoint_left.2 fun x hx hxK => ?_
        have h1 : cell K ⊆ inside C :=
          hCs.1.cell_subset_inside_of_mem (h𝒞 K hK.1).1 (hd hK.1 hC hK.2) hxK hx
        obtain ⟨z, hz⟩ := hCs.1.nonempty
        exact (disjoint_inside C).le_bot ⟨h1 (hmin ⟨hK.1, fun h => hC0 (h1 (Or.inl h))⟩
          (h1.trans (inside_subset_cell C)) (subset_cell C hz)), hz⟩
      set Y := ⋃₀ (𝒞 \ {C})
      obtain ⟨hY, hYs⟩ := isCurveAt_sUnion hf.sdiff (hd.subset sdiff_subset) fun K hK => h𝒞 K hK.1
      have hYC : Disjoint (cell C) (insert 0 Y) := by
        rw [disjoint_insert_right, disjoint_sUnion_right]
        exact ⟨fun h => h.elim hC0 (h0C C hC), hfree⟩
      have hPY : P Y := ih (𝒞 \ {C}) hf.sdiff (fun ⟨K, hK, h⟩ => h0C K hK.1 h)
        (hd.subset sdiff_subset) (fun K hK => h𝒞 K hK.1)
        (by rw [ncard_sdiff_singleton_of_mem hC, hn, Nat.add_sub_cancel])
      -- the disc that it bounds, and a cell around this disc
      obtain ⟨γ, hγ, hγi, hγC⟩ := hCs.1
      obtain ⟨q, hq⟩ := hCs.1.isConnected_inside.nonempty
      obtain ⟨β, hβ, hβs, hβc, -⟩ := exists_smoothDisc_center hγ hγi (by rw [hγC]; exact hCs.2)
        (hγC ▸ hq)
      rw [hγC] at hβs hβc
      obtain ⟨O, hO, hOb, hβd, hβi, hβf⟩ := hβ
      have hclosed : IsClosed (insert 0 Y) := (hY.insert 0).isClosed
      obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
        (hβd.continuousOn.isOpen_inter_preimage hO hclosed.isOpen_compl)
        (subset_inter hOb fun z hz h => hYC.le_bot ⟨hβc ▸ mem_image_of_mem β hz, h⟩)
      rw [cthickening_closedBall hδ.le zero_le_one] at hδO
      obtain ⟨φ, hφ, hφi, hφd, hφ0, hφr⟩ := exists_range_eq_ball 0 (add_pos hδ one_pos)
      have hmem : ∀ z, φ z ∈ O ∧ β (φ z) ∉ insert 0 Y := fun z =>
        hδO (ball_subset_closedBall (hφr ▸ mem_range_self z))
      have hψ : ContDiff ℝ ∞ (β ∘ φ) := contDiff_iff_contDiffAt.2 fun z =>
        (hβd.contDiffAt (hO.mem_nhds (hmem z).1)).comp z hφ.contDiffAt
      have hψi : Injective (β ∘ φ) := fun z w e => hφi (hβi (hmem z).1 (hmem w).1 e)
      have hψd : ∀ z, Bijective (fderiv ℝ (β ∘ φ) z) := fun z => by
        rw [fderiv_comp z ((hβd.contDiffAt (hO.mem_nhds (hmem z).1)).differentiableAt (by simp))
          (hφ.differentiable (by simp) z)]
        exact (hβf _ (hmem z).1).comp (hφd z)
      have hψo : IsOpen (range (β ∘ φ)) := image_univ ▸
        (contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hψ.contDiffOn hψi.injOn
          fun z _ => hψd z).1
      have hψr : Disjoint (range (β ∘ φ)) (insert 0 Y) := by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, rfl⟩ h
        exact (hmem z).2 h
      -- a round disc in the cell is isotopic to the disc
      obtain ⟨s, hs, hsψ⟩ := nhds_basis_closedBall.mem_iff.1 (hψo.mem_nhds (mem_range_self 0))
      have hr : 0 < s / 2 := half_pos hs
      obtain ⟨h1, h1s, h1c⟩ := isSmoothDisc_round ((β ∘ φ) 0) hr
      obtain ⟨Θ, hΘ, hΘs⟩ := h1.exists_isSupportedFamily hψ hψi hψd ⟨O, hO, hOb, hβd, hβi, hβf⟩
        (by simp) (by simp [hφ0])
        (h1c ▸ (closedBall_subset_closedBall (half_le_self hs.le)).trans hsψ)
        (by
          rw [range_comp, hφr]
          exact image_mono (closedBall_subset_ball (by linarith)))
      rw [h1s, hβs] at hΘs
      have h2 := hiso _ Θ (hΘ.mono fun z hz h => hψr.le_bot ⟨hz.1, Or.inl h⟩)
        (hcircle Y _ _ hY hYs hr (hψr.mono_left (by rwa [mul_div_cancel₀ s two_ne_zero])) hPY)
      have h3 : Θ 1 '' Y = Y := (image_congr fun z hz => hΘ.eq_of_notMem 1 fun h =>
        hψr.le_bot ⟨h.1, Or.inr hz⟩).trans (image_id' _)
      rwa [image_union, h3, hΘs, union_comm, ← sUnion_insert, insert_sdiff_singleton,
        insert_eq_of_mem hC] at h2

end FurtherNotions.AnnularCobordism
