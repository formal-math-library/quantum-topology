/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Insert

/-!
# Existence of coupons near the ends of an upright graph

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.exists_beads`: there are coupons near any ends of the arcs of
  an upright graph.
-/

open Set Metric RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The point with other first and second coordinates. -/
def stretch (σ τ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (σ p.1, τ p.2.1, p.2.2)

theorem contDiff_stretch {σ τ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (stretch σ τ) :=
  (hσ.comp contDiff_fst).prodMk (ContDiff.prodMk (hτ.comp (by fun_prop)) (by fun_prop))

theorem det_fderiv_stretch {σ τ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ)
    (p : ℝ × ℝ × ℝ) : (fderiv ℝ (stretch σ τ) p).det = deriv σ p.1 * deriv τ p.2.1 := by
  have h : HasFDerivAt (stretch σ τ) ((deriv σ p.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((deriv τ p.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    ((hσ.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst).prodMk
      (((hτ.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord]

/-- The height of a new coupon near the end `e` of an arc. -/
def beadHeight (e : Bool) (t : ℝ) : ℝ :=
  t / 6 + cond e (2 / 3) (1 / 6)

theorem hasDerivAt_beadHeight (e : Bool) (t : ℝ) : HasDerivAt (beadHeight e) (1 / 6) t :=
  ((hasDerivAt_id t).div_const 6).add_const _

theorem deriv_beadHeight_pos (e : Bool) (t : ℝ) : 0 < deriv (beadHeight e) t := by
  rw [(hasDerivAt_beadHeight e t).deriv]
  norm_num

theorem contDiff_beadHeight (e : Bool) : ContDiff ℝ ∞ (beadHeight e) := by
  unfold beadHeight
  fun_prop

namespace UprightGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W)

/-- The part of an arc near an end at the heights of a new coupon. -/
def slabAt (i : Γ.Arc × Bool) : Set W.W :=
  Γ.arc i.1 '' (Icc 0 1 ×ˢ (beadHeight i.2 '' Icc 0 1) ×ˢ Icc (-1) 1)

theorem beadHeight_mem (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    beadHeight e t ∈ Ioo (0 : ℝ) 1 := by
  cases e <;> constructor <;> norm_num [beadHeight] <;> linarith [ht.1, ht.2]

theorem isCompact_slab (e : Bool) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ (beadHeight e '' Icc 0 1) ×ˢ Icc (-1 : ℝ) 1) :=
  isCompact_Icc.prod ((isCompact_Icc.image (contDiff_beadHeight e).continuous).prod isCompact_Icc)

theorem slab_subset_box (e : Bool) :
    Icc (0 : ℝ) 1 ×ˢ (beadHeight e '' Icc 0 1) ×ˢ Icc (-1 : ℝ) 1 ⊆ box := by
  rintro ⟨s, _, z⟩ ⟨hs, ⟨t, ht, rfl⟩, hz⟩
  exact ⟨hs, Ioo_subset_Icc_self (beadHeight_mem e ht), hz⟩

/-- The parts near different ends have disjoint neighbourhoods that meet no other stratum. -/
theorem exists_slab_nhds : ∃ O : Γ.Arc × Bool → Set W.W, (∀ i, IsOpen (O i)) ∧
    (∀ i, Γ.slabAt i ⊆ O i) ∧ (Pairwise fun i j => Disjoint (O i) (O j)) ∧
    (∀ i c, Disjoint (O i) (Γ.coupon c '' box)) ∧
    ∀ i r, r ≠ i.1 → Disjoint (O i) (Γ.arc r '' box) := by
  have hK : ∀ i, IsCompact (Γ.slabAt i) := fun i =>
    (isCompact_slab i.2).image_of_continuousOn ((Γ.continuousOn_arc i.1).mono (slab_subset_box i.2))
  have hKb : ∀ i, Γ.slabAt i ⊆ Γ.arc i.1 '' box := fun i => image_mono (slab_subset_box i.2)
  set R : Γ.Arc × Bool → Set W.W := fun i =>
    (⋃ c, Γ.coupon c '' box) ∪ ⋃ r, ⋃ _ : r ≠ i.1, Γ.arc r '' box with hR
  have hRc : ∀ i, IsClosed (R i) := fun i => (isClosed_iUnion_of_finite fun c =>
      (isCompact_box.image_of_continuousOn (Γ.continuousOn_coupon c)).isClosed).union
    (isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ =>
      (isCompact_box.image_of_continuousOn (Γ.continuousOn_arc r)).isClosed)
  have hKR : ∀ i, Disjoint (Γ.slabAt i) (R i) := fun i => by
    refine disjoint_union_right.2 ⟨disjoint_iUnion_right.2 fun c => disjoint_left.2 ?_,
      disjoint_iUnion₂_right.2 fun r hr => (Γ.arc_disjoint i.1 r hr.symm).mono_left (hKb i)⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain ⟨top, -, -, ht⟩ := Γ.arc_coupon i.1 c p (slab_subset_box i.2 hp) q hq h.symm
    obtain ⟨t, ht', h'⟩ := hp.2.1
    have := beadHeight_mem i.2 ht'
    rw [h', ht] at this
    cases top <;> simp [level] at this
  have hKK : Pairwise fun i j => Disjoint (Γ.slabAt i) (Γ.slabAt j) := fun i j hij => by
    by_cases h : i.1 = j.1
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      rw [h] at e
      have := (Γ.isThick_arc _).injOn_box (slab_subset_box _ hq) (slab_subset_box _ hp) e
      obtain ⟨t, ht, h₁⟩ := hp.2.1
      obtain ⟨t', ht', h₂⟩ := hq.2.1
      have h₃ : beadHeight j.2 t' = beadHeight i.2 t := by rw [h₁, h₂, this]
      have h₄ : i.2 ≠ j.2 := fun e => hij (Prod.ext h e)
      cases hi : i.2 <;> cases hj : j.2 <;> rw [hi, hj] at h₃ h₄
      · exact h₄ rfl
      · norm_num [beadHeight] at h₃
        linarith [ht.2, ht'.1]
      · norm_num [beadHeight] at h₃
        linarith [ht.1, ht'.2]
      · exact h₄ rfl
    · exact (Γ.arc_disjoint _ _ h).mono (hKb i) (hKb j)
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (Γ.slabAt i))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hKK hij))
  have hd : ∀ i, Disjoint (interior (O i) ∩ (R i)ᶜ) (R i) := fun i =>
    disjoint_compl_left.mono_left inter_subset_right
  refine ⟨fun i => interior (O i) ∩ (R i)ᶜ, fun i => isOpen_interior.inter (hRc i).isOpen_compl,
    fun i => subset_inter (subset_interior_iff_mem_nhdsSet.2 (hO i))
      (subset_compl_iff_disjoint_right.2 (hKR i)),
    fun i j hij => (hOd hij).mono (inter_subset_left.trans interior_subset)
      (inter_subset_left.trans interior_subset),
    fun i c => (hd i).mono_right (subset_union_of_subset_left
      (subset_iUnion (fun c => Γ.coupon c '' box) c) _),
    fun i r hr => (hd i).mono_right (subset_union_of_subset_right
      (subset_iUnion₂ (s := fun r (_ : r ≠ i.1) => Γ.arc r '' box) r hr) _)⟩

/-- **There are coupons near any ends of arcs.** -/
theorem exists_beads (T : Set (Γ.Arc × Bool)) : ∃ B : Γ.Beads, B.tips = T := by
  obtain ⟨O, hO, hsO, hOO, hOc, hOa⟩ := Γ.exists_slab_nhds
  have key : ∀ i : Γ.Arc × Bool, ∃ ε > 0, ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ → (∀ s, 0 < deriv σ s) →
      (∀ s, σ s ∈ Ioo (-ε) (1 + ε)) → IsThick W ∅ (Γ.arc i.1 ∘ stretch σ (beadHeight i.2)) ∧
        (Γ.arc i.1 ∘ stretch σ (beadHeight i.2)) '' box ⊆ O i ∧
        ∀ p ∈ box, ∀ q ∈ box, Γ.arc i.1 p = Γ.arc i.1 (stretch σ (beadHeight i.2) q) →
          p = stretch σ (beadHeight i.2) q := by
    intro i
    obtain ⟨U₁, hU₁, hb₁, H⟩ := exists_isThick_comp (Γ.isThick_arc i.1)
    obtain ⟨U, hU, hbU, hs, hi, -⟩ := Γ.isThick_arc i.1
    set S : Set (ℝ × ℝ × ℝ) := U ∩ U₁ ∩ {p | p.2.1 ∈ Ioo (0 : ℝ) 1} with hS
    have hSo : IsOpen S := (hU.inter hU₁).inter (isOpen_Ioo.preimage (by fun_prop))
    have hSw : S ⊆ U ∩ within {e | i.1 ∉ range (Γ.leg !e)} := fun p hp =>
      ⟨hp.1.1, fun _ => hp.2.1.le, fun _ => hp.2.2.le⟩
    obtain ⟨ε, hε, hεS⟩ := (isCompact_slab i.2).exists_thickening_subset_open
      ((hs.continuousOn.mono hSw).isOpen_inter_preimage hSo (hO i)) fun p hp => by
        have hpb := slab_subset_box i.2 hp
        obtain ⟨t, ht, h⟩ := hp.2.1
        exact ⟨⟨⟨hbU hpb, hb₁ hpb⟩, show p.2.1 ∈ Ioo (0 : ℝ) 1 from h ▸ beadHeight_mem i.2 ht⟩,
          hsO i ⟨p, hp, rfl⟩⟩
    refine ⟨ε, hε, fun σ hσ hσd hσr => ?_⟩
    have hA : ∀ p ∈ box, stretch σ (beadHeight i.2) p ∈ S ∩ Γ.arc i.1 ⁻¹' O i := fun p hp => by
      obtain ⟨y, hy, hy'⟩ := exists_mem_Icc_abs_lt hε zero_le_one (by simpa using hσr p.1)
      refine hεS (mem_thickening_iff.2 ⟨(y, beadHeight i.2 p.2.1, p.2.2),
        ⟨hy, ⟨_, hp.2.1, rfl⟩, hp.2.2⟩, ?_⟩)
      simpa [stretch, Prod.dist_eq, Real.dist_eq, hε] using hy'
    have hβ := contDiff_beadHeight i.2
    have hβm := strictMono_of_deriv_pos (deriv_beadHeight_pos i.2)
    have hσm := strictMono_of_deriv_pos hσd
    refine ⟨H (V := {p | beadHeight i.2 p.2.1 ∈ Ioo (0 : ℝ) 1})
      (isOpen_Ioo.preimage (hβ.continuous.comp (by fun_prop)))
      (fun p hp => beadHeight_mem i.2 hp.2.1) (contDiff_stretch hσ hβ).contDiffOn ?_
      (fun p _ => ?_) (fun p hp => (hA p hp).1.1.2) fun p hp => ⟨⟨fun _ => hp.1.1.le,
        fun _ => hp.1.2.le⟩, ?_⟩, ?_, fun p hp q hq h => ?_⟩
    · rintro ⟨s, t, z⟩ - ⟨s', t', z'⟩ - h
      obtain ⟨h₁, h⟩ := Prod.mk.inj h
      obtain ⟨h₂, rfl⟩ := Prod.mk.inj h
      obtain rfl := hσm.injective h₁
      obtain rfl := hβm.injective h₂
      rfl
    · rw [det_fderiv_stretch hσ hβ]
      exact mul_pos (hσd _) (deriv_beadHeight_pos _ _)
    · simp only [mem_empty_iff_false, false_and, exists_false, iff_false]
      rintro ⟨e, -, h⟩
      have hp : (stretch σ (beadHeight i.2) p).2.1 ∈ Ioo (0 : ℝ) 1 := hp.1
      rw [h] at hp
      cases e <;> simp [level] at hp
    · rintro _ ⟨p, hp, rfl⟩
      exact (hA p hp).2
    · exact hi ⟨hbU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩ (hSw (hA q hq).1) h
  choose ε hε hε' using key
  choose σ hσ hσd hσl hσr using fun i => exists_widen (hε i)
  refine ⟨{
    tips := T
    coupon i := Γ.arc i.1.1 ∘ stretch (σ i.1) (beadHeight i.1.2)
    isThick i := (hε' i.1 _ (hσ _) (hσd _) (hσr _)).1
    height i := beadHeight i.1.2
    contDiff_height i := contDiff_beadHeight _
    deriv_height_pos i := deriv_beadHeight_pos _
    height_mem i e := by
      cases i.1.2 <;> cases e <;> norm_num [beadHeight, inward, level]
    coupon_eq i := ⟨1, one_pos, fun s hs z _ t _ => ?_⟩
    disjoint i j h := (hOO fun e => h (Subtype.ext e)).mono
      (hε' i.1 _ (hσ _) (hσd _) (hσr _)).2.1 (hε' j.1 _ (hσ _) (hσd _) (hσr _)).2.1
    disjoint_coupon i c := (hOc i.1 c).mono_left (hε' i.1 _ (hσ _) (hσd _) (hσr _)).2.1
    exists_of_arc_eq r i p hp q hq h := ?_ }, rfl⟩
  · refine congrArg (Γ.arc i.1.1) (Prod.ext ?_ rfl)
    refine (hσl _ _ ?_).trans ?_
    · constructor <;> norm_num [portPlace] <;> linarith [hs.1, hs.2]
    · norm_num [portPlace]
      ring
  · obtain ⟨-, h₁, h₂⟩ := hε' i.1 _ (hσ _) (hσd _) (hσr _)
    obtain rfl : r = i.1.1 := by_contra fun hr => (hOa i.1 r hr).ne_of_mem
      (h₁ ⟨q, hq, rfl⟩) ⟨p, hp, rfl⟩ h.symm
    exact ⟨rfl, q.2.1, hq.2.1, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (h₂ p hp q hq h)⟩

end UprightGraph

end FurtherTheorems.GraphHQFT

end
