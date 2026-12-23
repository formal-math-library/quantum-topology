/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Join
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bisection
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.InsertExists

/-!
# Existence of beads on every arc

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.exists_bisection`: there are beads on the arcs of an upright
  graph, at any heights.
-/

open Set Function RibbonGraphB Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FurtherTheory.GraphHQFT (IsThick within mem_interior_within)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W)

theorem slab_subset {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) : slab m m ⊆ box :=
  prod_mono Subset.rfl (prod_mono (Icc_subset_Icc hm.1.le hm.2.le) Subset.rfl)

/-- A bead on an arc, near the height `m`. -/
theorem exists_bead (r : Γ.Arc) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : a < m)
    (hb : m < b) {O : Set W.W} (hO : IsOpen O) (h : Γ.arc r '' slab m m ⊆ O) :
    ∃ (c : ℝ × ℝ × ℝ → W.W) (δ : ℝ), 0 < δ ∧ 0 < m - δ ∧ m + δ < 1 ∧ a < m - δ ∧ m + δ < b ∧
      IsThick W ∅ c ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ t z,
        c (portPlace 1 0 s, t, z) = Γ.arc r (s, m - δ + 2 * δ * t, z)) ∧
      c '' box ⊆ O ∧ ∀ p ∈ box, ∀ q ∈ box, Γ.arc r p = c q → q.1 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  obtain ⟨U', hU', hbU', H⟩ := exists_isThick_comp (Γ.isThick_arc r)
  obtain ⟨U, hU, hbU, hs, hi, -⟩ := Γ.isThick_arc r
  set F : Set Bool := {e | r ∉ range (Γ.leg !e)}
  have hN : IsOpen ((U ∩ interior (within F)) ∩ Γ.arc r ⁻¹' O) :=
    (hs.continuousOn.mono (inter_subset_inter_right _ interior_subset)).isOpen_inter_preimage
      (hU.inter isOpen_interior) hO
  have hK : slab m m ⊆ U' ∩ ((U ∩ interior (within F)) ∩ Γ.arc r ⁻¹' O) := fun p hp => by
    have hp' := slab_subset hm hp
    refine ⟨hbU' hp', ⟨hbU hp', mem_interior_within ⟨fun _ => hp'.2.1.1, fun _ => hp'.2.1.2⟩
      fun e _ he => ?_⟩, h (mem_image_of_mem _ hp)⟩
    cases e
    exacts [(hm.1.trans_le hp.2.1.1).ne' he, (hp.2.1.2.trans_lt hm.2).ne he]
  obtain ⟨ε, hε, hεN⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (slab m m)).exists_thickening_subset_open (hU'.inter hN) hK
  obtain ⟨δ, hδ, h₁, h₂, h₃⟩ : ∃ δ > 0, δ < ε ∧ (δ < m ∧ δ < 1 - m) ∧ δ < m - a ∧ δ < b - m := by
    have : 0 < min ε (min (min m (1 - m)) (min (m - a) (b - m))) :=
      lt_min hε (lt_min (lt_min hm.1 (sub_pos.2 hm.2)) (lt_min (sub_pos.2 ha) (sub_pos.2 hb)))
    obtain ⟨δ, hδ, h⟩ := exists_between this
    simp only [lt_min_iff] at h
    exact ⟨δ, hδ, h⟩
  obtain ⟨σ, hσ, hσd, hσ₁, hσ₂⟩ := exists_widen hε
  have hσm := strictMono_of_deriv_pos hσd
  let τ : ℝ → ℝ := fun t => m - δ + 2 * δ * t
  have hτ : ContDiff ℝ ∞ τ := by fun_prop
  have hτd : ∀ t, deriv τ t = 2 * δ := fun t => HasDerivAt.deriv (by
    simpa [τ] using ((hasDerivAt_id t).const_mul (2 * δ)).const_add (m - δ))
  have hτm : ∀ t ∈ Icc (0 : ℝ) 1, |τ t - m| ≤ δ := fun t ht => by
    rw [abs_le]
    constructor <;> simp only [τ] <;> nlinarith [ht.1, ht.2]
  have hA : MapsTo (stretch σ τ) box (U' ∩ ((U ∩ interior (within F)) ∩ Γ.arc r ⁻¹' O)) :=
    fun p hp => by
      obtain ⟨s, hs, hs'⟩ := exists_mem_Icc_abs_lt hε zero_le_one (by simpa using hσ₂ p.1)
      exact hεN (mem_thickening_iff.2 ⟨(s, m, p.2.2), ⟨hs, by simp, hp.2.2⟩,
        max_lt hs' (max_lt ((hτm _ hp.2.1).trans_lt h₁) (by simpa [stretch] using hε))⟩)
  refine ⟨Γ.arc r ∘ stretch σ τ, δ, hδ, by linarith, by linarith, by linarith, by linarith, H
    (V := {p | τ p.2.1 ∈ Ioo (0 : ℝ) 1}) (isOpen_Ioo.preimage (by fun_prop)) (fun p hp => ?_)
      (contDiff_stretch hσ hτ).contDiffOn ?_ (fun p _ => ?_) (fun p hp => (hA hp).1) ?_,
    fun s hs t z => ?_, ?_, fun p hp q hq e => ?_⟩
  · have := abs_le.1 (hτm _ hp.2.1)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨s, t, z⟩ - ⟨s', t', z'⟩ - h
    obtain ⟨h₁, h₂, rfl⟩ : σ s = σ s' ∧ τ t = τ t' ∧ z = z' := by
      simpa only [stretch, Prod.mk.injEq] using h
    rw [hσm.injective h₁, mul_left_cancel₀ (by positivity) (add_left_cancel h₂)]
  · rw [det_fderiv_stretch hσ hτ, hτd]
    exact mul_pos (hσd _) (by positivity)
  · rintro p ⟨⟨h₀, h₁⟩, -⟩
    refine ⟨⟨fun _ => h₀.le, fun _ => h₁.le⟩, iff_of_false ?_ fun ⟨_, h, _⟩ => h⟩
    rintro ⟨e, -, he⟩
    cases e
    exacts [h₀.ne' he, h₁.ne he]
  · refine congrArg (fun s => Γ.arc r (s, τ t, z)) ?_
    have h : portPlace 1 0 s = (1 + s) / 3 := by norm_num [portPlace]
    rw [h, hσ₁ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    ring
  · rintro _ ⟨p, hp, rfl⟩
    exact (hA hp).2.2
  · have h := hi ⟨hbU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩
      ⟨(hA hq).2.1.1, interior_subset (hA hq).2.1.2⟩ e
    have h₁ : p.1 = σ q.1 := congrArg Prod.fst h
    have h₂ := hσ₁ (1 / 3) (by norm_num)
    have h₃ := hσ₁ (2 / 3) (by norm_num)
    exact ⟨hσm.le_iff_le.1 (by linarith [hp.1.1]), hσm.le_iff_le.1 (by linarith [hp.1.2])⟩

/-- The thickened parts of the graph other than an arc. -/
def others (r : Γ.Arc) : Set W.W :=
  (⋃ c, Γ.coupon c '' box) ∪ ⋃ r' ≠ r, Γ.arc r' '' box

theorem isClosed_others (r : Γ.Arc) : IsClosed (Γ.others r) :=
  (isClosed_iUnion_of_finite fun c => (isCompact_box.image_of_continuousOn
    (Γ.continuousOn_coupon c)).isClosed).union <| isClosed_iUnion_of_finite fun r' =>
      isClosed_iUnion_of_finite fun _ => (isCompact_box.image_of_continuousOn
        (Γ.continuousOn_arc r')).isClosed

/-- An arc is off the other parts of the graph between its ends. -/
theorem arc_slab_subset (r : Γ.Arc) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    Γ.arc r '' slab m m ⊆ (Γ.others r)ᶜ := by
  rintro _ ⟨p, hp, rfl⟩ (he | he) <;> simp only [mem_iUnion] at he
  · obtain ⟨c, q, hq, e⟩ := he
    obtain ⟨top, -, -, ht⟩ := Γ.arc_coupon r c p (slab_subset hm hp) q hq e.symm
    cases top
    exacts [(hp.2.1.2.trans_lt hm.2).ne ht, (hm.1.trans_le hp.2.1.1).ne' ht]
  · obtain ⟨r', hr, q, hq, e⟩ := he
    exact (Γ.arc_disjoint r' r hr).ne_of_mem (mem_image_of_mem _ hq)
      (mem_image_of_mem _ (slab_subset hm hp)) e

/-- **There are beads** on every arc, near any heights. -/
theorem exists_bisection {m a b : Γ.Arc → ℝ} (hm : ∀ r, m r ∈ Ioo (0 : ℝ) 1) (ha : ∀ r, a r < m r)
    (hb : ∀ r, m r < b r) {O : Γ.Arc → Set W.W} (hO : ∀ r, IsOpen (O r))
    (h : ∀ r, Γ.arc r '' slab (m r) (m r) ⊆ O r) : ∃ B : Γ.Bisection, ∀ r,
      B.bead r '' box ⊆ O r ∧ ∀ p ∈ box, B.height r p ∈ Ioo (a r) (b r) := by
  have hK : ∀ r, IsCompact (Γ.arc r '' slab (m r) (m r)) := fun r =>
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
      ((Γ.continuousOn_arc r).mono (slab_subset (hm r)))
  obtain ⟨N, hN, hNd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun r => 𝓝ˢ (Γ.arc r '' slab (m r) (m r))) fun r r' hr =>
      (SeparatedNhds.of_isCompact_isCompact (hK r) (hK r') ((Γ.arc_disjoint r r' hr).mono
        (image_mono (slab_subset (hm r))) (image_mono (slab_subset (hm r'))))).disjoint_nhdsSet
  choose c δ hδ hδ₀ hδ₁ hδa hδb hc hc₁ hc₂ hc₃ using fun r => Γ.exists_bead r (hm r) (ha r) (hb r)
    ((hO r).inter (isOpen_interior.inter (Γ.isClosed_others r).isOpen_compl))
      (subset_inter (h r) (subset_inter (subset_interior_iff_mem_nhdsSet.2 (hN r))
        (Γ.arc_slab_subset r (hm r))))
  have hh : ∀ r, ∀ p ∈ box, m r - δ r + 2 * δ r * p.2.1 ∈ Icc (m r - δ r) (m r + δ r) :=
    fun r p hp => by constructor <;> nlinarith [hp.2.1.1, hp.2.1.2, hδ r]
  refine ⟨{
    bead := c
    height r p := m r - δ r + 2 * δ r * p.2.1
    isThick := hc
    height_mem r p hp := Icc_subset_Ioo (hδ₀ r) (hδ₁ r) (hh r p hp)
    exists_eq_arc r := ⟨1, one_pos, ⟨?_, fun p _ => ?_⟩, fun s hs t _ z _ => hc₁ r s hs t z⟩
    disjoint_bead r r' hr := (hNd hr).mono (fun q hq => interior_subset (hc₂ r hq).2.1)
      fun q hq => interior_subset (hc₂ r' hq).2.1
    disjoint_coupon r d := ?_
    eq_of_arc r' r p hp q hq e := ?_ }, fun r => ⟨fun q hq => (hc₂ r hq).1, fun p hp =>
      Icc_subset_Ioo (hδa r) (hδb r) (hh r p hp)⟩⟩
  · exact ContDiff.contDiffOn (by fun_prop)
  · have hd : HasDerivAt (fun t => m r - δ r + 2 * δ r * t) (2 * δ r) p.2.1 := by
      simpa using ((hasDerivAt_id p.2.1).const_mul (2 * δ r)).const_add (m r - δ r)
    rw [fderiv_up (by fun_prop) hd]
    linarith [hδ r]
  · exact disjoint_left.2 fun q hq hq' => (hc₂ r hq).2.2 (.inl (mem_iUnion.2 ⟨d, hq'⟩))
  · obtain rfl : r' = r := by
      by_contra hr
      exact (hc₂ r (mem_image_of_mem _ hq)).2.2 (.inr (mem_iUnion₂.2 ⟨r', hr, p, hp, e⟩))
    exact ⟨rfl, hc₃ r' p hp q hq e⟩

end FurtherTheorems.GraphHQFT.UprightGraph

end
