/-
The ordered function whose lower side is the complement of a lens.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Crossing.OrbitMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.HoleContraction
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensBoundary
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.SumCritical
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side

/-!
# The function of a lens

The time of the collar of a surface is folded over a height on the surface. The folded function is
the old one below the collar and decreases above it. Its critical points in the collar are those of
the height, at the maximum of the fold: the minimum is low, the others are not. So it is ordered.

## Main results

* `FurtherProofs.FloerNaturality.IsCollared.exists_foot`: the coordinates of the collar;
* `FurtherProofs.FloerNaturality.IsCollared.critical_of_fold`: the critical points in the collar;
* `FurtherProofs.FloerNaturality.exists_lensFunction`: the ordered function.
-/

open FurtherProofs.DInvariant

noncomputable section

open Set Function Canon FloerAnalysis FurtherTheory.FloerNaturality HandleCalculus
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {F : BasedSurface} {i : C(F, X.carrier)} {f : X.carrier → ℝ}
  {Z : X.carrier → E3} {Φ : ℝ → X.carrier → X.carrier} {a : ℝ → ℝ} {e : F → ℝ} {m : F}

/-- The critical point of a fold. -/
theorem IsFold.eq_one_of_deriv_eq_zero (ha : IsFold a) {s : ℝ} (h : deriv a s = 0) : s = 1 := by
  have h1 : deriv a s = -deriv a (2 - s) := by
    rw [← deriv_comp_const_sub, funext ha.apply_two_sub]
  rcases lt_trichotomy s 1 with hs | hs | hs
  · exact absurd h (ha.deriv_pos s hs).ne'
  · exact hs
  · linarith [ha.deriv_pos (2 - s) (by linarith)]

section Collar

variable (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hf : IsCollared f Z Φ)
  (hr : range i = {x | f x = 0})
include hf hr

/-- The points of the collar lie on the orbits through the surface. -/
theorem IsCollared.exists_flow_eq {y : X.carrier} (hy : f y ∈ Icc (-16 : ℝ) 16) :
    ∃ x, Φ (f y) (i x) = y := by
  obtain ⟨x, hx⟩ := hr.symm.subset (hf.apply_foot y hy)
  exact ⟨x, by rw [hx, ← hf.isFlowOf.map_add, add_neg_cancel, hf.isFlowOf.map_zero]⟩

/-- The time of a point of the collar. -/
theorem IsCollared.apply_flow_of_mem {t : ℝ} (ht : t ∈ Icc (-16 : ℝ) 16) (x : F) :
    f (Φ t (i x)) = t :=
  hf.apply_flow _ (hr.subset (mem_range_self x)) t ht

include hi

/-- The surface is a section of the flow. -/
theorem IsCollared.isLevelSection : IsLevelSection (m := 2) Z f i where
  isFlowCut := hf.isOrdered.splitting.cut
  contMDiff := hi.contMDiff
  injective := hi.isEmbedding.injective
  injective_mfderiv := hi.isImmersion.injective_mfderiv (by simp)
  range_eq := hr

/-- The foot of a point of the collar. -/
theorem IsCollared.exists_foot : ∃ r : X.carrier → F,
    (∀ y, f y ∈ Ioo (-16 : ℝ) 16 → ContMDiffAt (𝓡 3) (𝓡 2) ∞ r y) ∧
      ∀ x, ∀ t ∈ Icc (-16 : ℝ) 16, r (Φ t (i x)) = x := by
  have : Nonempty F := ⟨F.point⟩
  have h : ∀ x, ∀ t ∈ Icc (-16 : ℝ) 16, invFun i (Φ (-f (Φ t (i x))) (Φ t (i x))) = x :=
    fun x t ht => by
      rw [hf.apply_flow_of_mem hr ht, ← hf.isFlowOf.map_add, neg_add_cancel, hf.isFlowOf.map_zero,
        leftInverse_invFun hi.isEmbedding.injective]
  refine ⟨fun y => invFun i (Φ (-f y) y), fun y hy => ?_, h⟩
  obtain ⟨x, hx⟩ := hf.exists_flow_eq hr (Ioo_subset_Icc_self hy)
  rw [← hx]
  refine ((hf.isLevelSection hi hr).isLocalDiffeomorph_orbitMap hf.isFlowOf rfl
    (f y, x)).contMDiffAt_comp_iff.1 (contMDiffAt_snd.congr_of_eventuallyEq ?_)
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy)] with q hq
  exact h q.2 q.1 (Ioo_subset_Icc_self hq)

/-- The critical points of a fold over a height. -/
theorem IsCollared.critical_of_fold (ha : IsFold a) (he : IsLensHeight F e m) {g : X.carrier → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (h : ∀ x, ∀ t ∈ Icc (-5 : ℝ) 5, g (Φ t (i x)) = a (t - e x) + e x) {p : X.carrier}
    (hp : f p ∈ Ioo (-5 : ℝ) 5) (hc : IsCriticalPoint (𝓡 3) g p) :
    IsNondegenerateCriticalPoint (𝓡 3) g p ∧
      (g p < 0 ∧ IsLowCritical g p ∨ 0 < g p ∧ ¬IsLowCritical g p) := by
  have he0 := he.isMorseFunction.1
  obtain ⟨x, hx⟩ := hf.exists_flow_eq hr (Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (by norm_num) (by norm_num)) hp)
  let σ : (ℝ × F) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × F) :=
    { toFun := fun q => (q.1 + e q.2, q.2)
      invFun := fun q => (q.1 - e q.2, q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      contMDiff_toFun := (contMDiff_fst.add (he0.comp contMDiff_snd)).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_fst.sub (he0.comp contMDiff_snd)).prodMk contMDiff_snd }
  set q : ℝ × F := (f p - e x, x)
  have hq : σ q = (f p, x) := Prod.ext (sub_add_cancel _ _) rfl
  have hκ := IsLocalDiffeomorphAt.comp (𝓡 3) X.carrier (σ.isLocalDiffeomorph q)
    ((hf.isLevelSection hi hr).isLocalDiffeomorph_orbitMap hf.isFlowOf rfl (σ q))
  have hqp : (orbitMap Φ i ∘ σ) q = p := by rw [comp_apply, hq]; exact hx
  have hgκ : g ∘ orbitMap Φ i ∘ σ =ᶠ[𝓝 q] fun q => a q.1 + e q.2 := by
    have h1 : σ q ∈ Prod.fst ⁻¹' Ioo (-5 : ℝ) 5 := by rwa [hq]
    filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp σ.continuous)).mem_nhds h1] with z hz
    exact (h z.2 _ (Ioo_subset_Icc_self hz)).trans
      (congrArg (a · + e z.2) (add_sub_cancel_right z.1 (e z.2)))
  rw [← hqp] at hc ⊢
  obtain ⟨h1, h2⟩ := (isCriticalPoint_iff_of_eq_add hgκ (ha.contDiff.differentiable (by simp) _)
    (he0.mdifferentiableAt (by simp))).1 ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff hκ
      (hg.mdifferentiableAt (by simp))).2 hc)
  have h3 : q.1 = 1 := ha.eq_one_of_deriv_eq_zero h1
  obtain ⟨k, hk⟩ := exists_hasMorseIndex_two he.isMorseFunction h2
  obtain ⟨h4, h5⟩ := isNondegenerate_and_isLowCritical_iff hκ hg ha.contDiff he.isMorseFunction hgκ
    hc (h3 ▸ ha.deriv_deriv_neg) hk
  refine ⟨h4, ?_⟩
  rw [h5, show g ((orbitMap Φ i ∘ σ) q) = a q.1 + e q.2 from hgκ.eq_of_nhds, h3]
  by_cases hxm : x = m
  · refine .inl ⟨?_, index_eq_zero_of_isLocalMin hk (.of_forall fun y => ?_)⟩
    · have := he.apply_lt
      have := ha.apply_one_le
      change a 1 + e x < 0
      rw [hxm]
      linarith
    · change e x ≤ e y
      exact hxm ▸ he.apply_le y
  · obtain ⟨h6, h7⟩ := he.critical x h2 hxm
    refine .inr ⟨?_, fun h => h7 (h ▸ hk)⟩
    have h8 := ha.strictMonoOn (show (1 / 2 : ℝ) ∈ Iic 1 by norm_num) self_mem_Iic (by norm_num)
    rw [ha.apply_of_le _ le_rfl] at h8
    change 0 < a 1 + e x
    linarith

/-- **The ordered function of the complement of a lens.** -/
theorem exists_lensFunction (ha : IsFold a) (he : IsLensHeight F e m) :
    ∃ (g : X.carrier → ℝ) (Z' : X.carrier → E3), IsOrdered g Z' ∧ (∀ x, f x ≤ -4 → g x = f x) ∧
      (∀ x, 4 ≤ f x → g x < 0) ∧
        ∀ x, ∀ t ∈ Icc (-4 : ℝ) 4, g (Φ t (i x)) = a (t - e x) + e x := by
  obtain ⟨r, hr1, hr2⟩ := hf.exists_foot hi hr
  have hfc := hf.isOrdered.morse.1
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((15 - t) / 10)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  set E : X.carrier → ℝ := fun y => χ (f y) * e (r y)
  have hE : ∀ y, E y ∈ Icc (-5 / 4 : ℝ) (1 / 4) := fun y => by
    have h1 := he.mem_Icc (r y)
    have h2 : 0 ≤ χ (f y) := Real.smoothTransition.nonneg _
    have h3 : χ (f y) ≤ 1 := Real.smoothTransition.le_one _
    constructor <;> nlinarith [h1.1, h1.2]
  have hE0 : ∀ y, 15 ≤ f y → E y = 0 := fun y hy => by
    simp only [E, χ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  set g : X.carrier → ℝ := fun y => a (f y - E y) + E y
  have hlow : ∀ y, f y ≤ -3 / 4 → g y = f y := fun y hy => by
    simp only [g]
    rw [ha.apply_of_le _ (by linarith [(hE y).1]), sub_add_cancel]
  have hhigh : ∀ y, 7 / 4 ≤ f y → g y = 2 - f y + 2 * E y := fun y hy => by
    simp only [g]
    rw [← ha.apply_two_sub, ha.apply_of_le _ (by linarith [(hE y).2])]
    ring
  have hfold : ∀ x, ∀ t ∈ Icc (-5 : ℝ) 5, g (Φ t (i x)) = a (t - e x) + e x := fun x t ht => by
    have ht' := Icc_subset_Icc (by norm_num : (-16 : ℝ) ≤ -5) (by norm_num : (5 : ℝ) ≤ 16) ht
    simp only [g, E, χ]
    rw [hf.apply_flow_of_mem hr ht', hr2 x t ht',
      Real.smoothTransition.one_of_one_le (by linarith [ht.2]), one_mul]
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun y => by
    rcases lt_or_ge (f y) (-3 / 4) with hy | hy
    · refine hfc.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hfc.continuous continuous_const).mem_nhds hy] with z hz
      exact hlow z (le_of_lt hz)
    rcases lt_or_ge (f y) 16 with hy' | hy'
    · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ E y :=
        (hχ.contMDiff.contMDiffAt.comp y hfc.contMDiffAt).mul
          (he.isMorseFunction.1.contMDiffAt.comp y (hr1 y ⟨by linarith, hy'⟩))
      exact (ha.contDiff.contMDiff.contMDiffAt.comp y (hfc.contMDiffAt.sub h1)).add h1
    · refine (contMDiffAt_const.sub hfc.contMDiffAt).congr_of_eventuallyEq (f₁ := g)
        (f := fun y => 2 - f y) ?_
      filter_upwards [(isOpen_lt continuous_const hfc.continuous).mem_nhds
        (show 15 < f y by linarith)] with z hz
      rw [hhigh z (by linarith [show 15 < f z from hz]), hE0 z (le_of_lt hz), mul_zero, add_zero]
  have hcr : ∀ p, IsCriticalPoint (𝓡 3) g p → IsNondegenerateCriticalPoint (𝓡 3) g p ∧
      (g p < 0 ∧ IsLowCritical g p ∨ 0 < g p ∧ ¬IsLowCritical g p) := fun p hp => by
    rcases lt_or_ge (f p) (-3 / 4) with h | h
    · have h1 : g =ᶠ[𝓝 p] f := by
        filter_upwards [(isOpen_lt hfc.continuous continuous_const).mem_nhds h] with z hz
        exact hlow z (le_of_lt hz)
      have h2 := (isCriticalPoint_iff_of_eventuallyEq h1).1 hp
      have h3 : g p < 0 := by rw [hlow p h.le]; linarith
      exact ⟨(hf.isOrdered.morse.2 p h2).congr_of_eventuallyEq h1, .inl ⟨h3,
        (isLowCritical_iff_of_eventuallyEq h1).2 ((hf.isOrdered.splitting.neg_iff p h2).1
          (by linarith))⟩⟩
    rcases lt_or_ge (f p) 5 with h' | h'
    · exact hf.critical_of_fold hi hr ha he hg hfold ⟨by linarith, h'⟩ hp
    rcases lt_or_ge 15 (f p) with h'' | h''
    · have h1 : g =ᶠ[𝓝 p] fun z => 2 + -1 * f z := by
        filter_upwards [(isOpen_lt continuous_const hfc.continuous).mem_nhds h''] with z hz
        rw [hhigh z (by linarith [show 15 < f z from hz]), hE0 z (le_of_lt hz)]
        ring
      have h2 := (isCriticalPoint_affine_iff (hfc.mdifferentiableAt (by simp)) 2 (by norm_num)).1
        ((isCriticalPoint_iff_of_eventuallyEq h1).1 hp)
      have h3 : g p < 0 := by rw [h1.eq_of_nhds]; linarith
      refine ⟨(isNondegenerateCriticalPoint_affine (hf.isOrdered.morse.2 p h2) 2
        (by norm_num)).congr_of_eventuallyEq h1, .inl ⟨h3, ?_⟩⟩
      refine (isLowCritical_iff_of_eventuallyEq h1).2 ?_
      simp only [neg_one_mul]
      refine (isLowCritical_const_add_iff hf.isOrdered.morse.neg.1 2 p).2
        ((isLowCritical_neg_iff hf.isOrdered.morse h2).2 ?_)
      rw [← hf.isOrdered.splitting.neg_iff p h2]
      linarith
    · exfalso
      obtain ⟨x, hx⟩ := hf.exists_flow_eq hr (y := p) ⟨by linarith, by linarith⟩
      have h1 := hf.isFlowOf.hasDerivAt_comp (hg.mdifferentiable (by simp)) (i x) (f p)
      set c := deriv Real.smoothTransition ((15 - f p) / 10)
      have h2 : HasDerivAt χ (c * (-1 / 10)) (f p) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp (f p)
          (((hasDerivAt_id (f p)).const_sub 15).div_const 10)
      have h3 := (((hasDerivAt_id (f p)).const_sub 2).add ((h2.mul_const (e x)).const_mul 2))
      have h4 : (fun s => g (Φ s (i x))) =ᶠ[𝓝 (f p)] fun s => 2 - s + 2 * (χ s * e x) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show f p ∈ Ioo (2 : ℝ) 16 from ⟨by linarith,
          by linarith⟩)] with s hs
        have hs' : s ∈ Icc (-16 : ℝ) 16 := ⟨by linarith [hs.1], hs.2.le⟩
        have h5 := hf.apply_flow_of_mem hr hs' x
        rw [hhigh _ (by linarith [hs.1]), h5]
        simp only [E]
        rw [h5, hr2 x s hs']
      have h5 := (h1.congr_of_eventuallyEq h4.symm).unique h3
      have h6 : differential (𝓡 3) 𝓘(ℝ, ℝ) g (Φ (f p) (i x)) (Z (Φ (f p) (i x))) = 0 := by
        rw [hx]
        exact DFunLike.congr_fun hp.2 (Z p)
      rw [h6] at h5
      have h7 := he.mem_Icc x
      have h8 : 0 ≤ c := Real.smoothTransition.monotone.deriv_nonneg
      have h9 : c ≤ 2 := deriv_smoothTransition_le_two _
      nlinarith [h7.1, h7.2]
  obtain ⟨Z', hZ'⟩ := IsMorseFunction.exists_isPseudoGradient ⟨hg, fun p hp => (hcr p hp).1⟩
  refine ⟨g, Z', ⟨⟨hg, fun p hp => (hcr p hp).1⟩, hZ', ⟨hg, fun x hx => hZ'.pos x fun hc => ?_⟩,
    fun p hp => ?_⟩, fun x hx => hlow x (by linarith), fun x hx => ?_,
      fun x t ht => hfold x t (Icc_subset_Icc (by norm_num) (by norm_num) ht)⟩
  · rcases (hcr x hc).2 with h | h
    · exact h.1.ne hx
    · exact h.1.ne' hx
  · rcases (hcr p hp).2 with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.not_gt h.2
  · rw [hhigh x (by linarith)]
    linarith [(hE x).2]

end Collar

end FurtherProofs.FloerNaturality

end
