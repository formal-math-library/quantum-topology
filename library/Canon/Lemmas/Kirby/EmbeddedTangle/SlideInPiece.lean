/-
Slides in a flat piece of a surface.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.CarriedParallel
import Canon.Lemmas.Kirby.EmbeddedTangle.ParallelAnnulus
import Canon.Lemmas.Kirby.EmbeddedTangle.PieceBox
import Canon.Lemmas.Kirby.EmbeddedTangle.PlanarGerm
import Canon.Lemmas.Kirby.EmbeddedTangle.WideTurns

/-!
# Slides in a flat piece of a surface

In a slide of Kirby tangles the closed component, its parallel and the component that slides are
vertical lines in a box.  More generally they may be lines in a piece of a surface to which the
blackboard framing is normal.  An isotopy carries this piece to a box.

## Main definitions

* `Kirby.CubeTangle.IsSlideIn`: slides in a flat piece of a surface.

## Main results

* `Kirby.CubeTangle.IsParallel.reverse`: the annulus of a parallel is run through backwards.
* `Kirby.CubeTangle.IsSlideIn.exists_isSlide`: slides in a piece become slides in a box.
-/

open Set Function Filter Manifold TangleB Metric
open scoped ContDiff Topology

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y} {a b : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The turns keep a distance from the middle. -/
theorem half_le_abs_snd_of_mem_turns {p : ℝ × ℝ} (hp : p ∈ turns) : 1 / 2 ≤ |p.2| := by
  obtain ⟨t, -, rfl | rfl⟩ := hp
  · have h := bendMap_snd_le id (C := 0) (p := (-1, t)) (by norm_num)
    rw [le_abs]
    right
    simp only [Prod.snd_sub] at h ⊢
    linarith
  · have h := bendMap_snd_le id (C := 0) (p := (-1, t)) (by norm_num)
    rw [le_abs]
    left
    simp only [Prod.snd_sub] at h ⊢
    linarith

/-- The minimum of the turns is the mirror image of the maximum. -/
theorem neg_snd_mem_turns {p : ℝ × ℝ} (hp : p ∈ turns) : (p.1, -p.2) ∈ turns := by
  have key : ∀ t, bendMap id 0 (-1, 1 - t) =
      (-(bendMap id 0 (-1, t)).1, (bendMap id 0 (-1, t)).2) := fun t => by
    simp only [bendMap, Curve.smoothStep_one_sub, Curve.smoothHump_one_sub, mul_sub, mul_one,
      Real.cos_pi_sub, Real.sin_pi_sub, id]
    refine Prod.ext ?_ rfl
    ring
  obtain ⟨t, ht, rfl | rfl⟩ := hp
  · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, Or.inr ?_⟩
    rw [key]
    simp
  · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, Or.inl ?_⟩
    rw [key]
    simp

/-- The annulus between a closed component and its parallel is compact. -/
theorem IsParallel.isCompact_image (ha : K.IsParallel a) :
    IsCompact (a '' (univ ×ˢ Icc 0 1)) := by
  have h : a '' (univ ×ˢ Icc 0 1) = a '' (Icc (-1) 3 ×ˢ Icc 0 1) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
    obtain ⟨t', ht', e⟩ := Function.Periodic.exists_mem_Ico (f := fun t => a (t, u))
      (fun t => ha.2.1 t u) four_pos t (-1)
    exact ⟨(t', u), ⟨⟨ht'.1, by linarith [ht'.2]⟩, hu⟩, e.symm⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image ha.1.1.continuous

/-- The annulus between a closed component and its parallel may be run through in the other
direction. -/
theorem IsParallel.reverse (ha : K.IsParallel a) :
    K.IsParallel fun q => a (-q.1, q.2) := by
  have hinj := fun t {u} hu => ha.injective_fderiv t (u := u) hu
  obtain ⟨⟨hs, -, -, -⟩, hper, hC, hK, hr, hd⟩ := id ha
  let ρ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hρ : ∀ q, ρ q = (-q.1, q.2) := fun _ => rfl
  have hρi : Injective ρ := fun p q e => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact Prod.ext (neg_injective h1) h2
  have hi : (fun q : ℝ × ℝ => a (-q.1, q.2)) '' (univ ×ˢ Icc 0 1) = a '' (univ ×ˢ Icc 0 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
      exact ⟨(-t, u), ⟨mem_univ _, hu⟩, rfl⟩
    · rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
      exact ⟨(-t, u), ⟨mem_univ _, hu⟩, by simp⟩
  have hrange : (range fun t => a (-t, 0)) = range fun t => a (t, 0) :=
    (Equiv.neg ℝ).surjective.range_comp fun t => a (t, 0)
  refine ⟨⟨hs.comp ρ.contDiff, fun q hq q' hq' e => ?_, fun q hq => ?_, fun q hq => ?_⟩,
    fun t u => ?_, hrange ▸ hC, by rw [hi, hK, ← hrange], by rwa [hi], fun i w hw t u hu e => ?_⟩
  · obtain ⟨h1, n, h2⟩ := ha.eq_of_apply_eq hq.2 hq'.2 e
    have h3 : (n : ℝ) < 1 := by linarith [hq.1.2, hq'.1.1]
    have h4 : (-1 : ℝ) < n := by linarith [hq.1.1, hq'.1.2]
    obtain rfl : n = 0 := by
      norm_cast at h3 h4
      omega
    refine Prod.ext ?_ h1
    simpa using h2.symm
  · exact ha.image_subset ⟨(-q.1, q.2), ⟨mem_univ _, hq.2⟩, rfl⟩
  · have hφ : ContDiff ℝ ∞ (proj ∘ a) := (contDiff_fst.prodMk contDiff_snd.snd).comp hs
    rw [show (proj ∘ fun q : ℝ × ℝ => a (-q.1, q.2)) = (proj ∘ a) ∘ ρ from rfl,
      fderiv_comp _ (hφ.differentiable (by simp) _) ρ.differentiableAt, ρ.fderiv]
    exact (hinj (-q.1) hq.2).comp hρi
  · have h1 := hper (-(t + 4)) u
    rw [neg_add, neg_add_cancel_right] at h1
    simp only [neg_add]
    exact h1.symm
  · obtain ⟨h1, h2⟩ := hd i w hw (-t) u hu e
    refine ⟨fun h3 => h1 ?_, fun v hv => h2 v hv⟩
    rw [show (fun q : ℝ × ℝ => a (-q.1, q.2)) = a ∘ ρ from rfl,
      fderiv_comp _ (hs.differentiable (by simp) _) ρ.differentiableAt, ρ.fderiv] at h3
    obtain ⟨v, hv⟩ := h3
    refine ⟨-v, ?_⟩
    rw [map_neg, hv]
    simp only [ContinuousLinearMap.comp_apply, hρ]
    rw [← map_neg]
    simp

/-- **Slides in a flat piece of a surface.**  The piece `b` contains parts of a closed component of
`K`, of its parallel and of the component that slides: these are the lines `x = -3`, `x = -1` and
`x = 1`.  In `K'` the last two are joined by a maximum and a minimum. -/
structure IsSlideIn (K K' : CubeTangle X Y) (a b : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  isParallel : K.IsParallel a
  isFlatPiece : IsFlatPiece b (Icc (-5, -3) (5, 3))
  disjoint : ∀ Δ ∈ K.disks, Disjoint Δ (b '' Icc (-5, -3) (5, 3))
  isClosed : IsClosed (K.undotted \ b '' (Ioo (-5) 5 ×ˢ Ioo (-3) 3))
  mem_undotted_iff : ∀ q ∈ Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2), b q ∈ K.undotted ↔ q.1 = -3 ∨ q.1 = 1
  apply_eq : ∀ t, |t| ≤ 3 / 2 → ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) = b (2 * u - 3, 2 * t)
  apply_notMem : ∀ t ∈ Ioo (3 / 2 : ℝ) (5 / 2), ∀ u ∈ Icc (0 : ℝ) 1,
    a (t, u) ∉ b '' Icc (-5, -3) (5, 3)
  disks_eq : K'.disks = K.disks
  undotted_eq : K'.undotted = (K.undotted ∪ range fun t => a (t, 1)) \ b '' Icc (-4, -2) (4, 2) ∪
    b '' {q ∈ Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2) | q.1 = -3 ∨ q ∈ turns}

namespace IsSlideIn

/-- The annulus meets the piece only between the lines `x = -3` and `x = -1`. -/
theorem exists_eq_of_mem (h : IsSlideIn K K' a b) {t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (5, 3)) (e : a (t, u) = b q) :
    ∃ t', |t'| ≤ 3 / 2 ∧ q = (2 * u - 3, 2 * t') ∧ a (t, u) = a (t', u) := by
  obtain ⟨t', ht', e'⟩ := Function.Periodic.exists_mem_Ico (f := fun t => a (t, u))
    (fun t => h.isParallel.2.1 t u) four_pos t (-(3 / 2))
  rcases le_or_gt t' (3 / 2) with h1 | h1
  · have h2 : |t'| ≤ 3 / 2 := abs_le.2 ⟨ht'.1, h1⟩
    refine ⟨t', h2, ?_, e'⟩
    have h3 := h.apply_eq t' h2 u hu
    refine h.isFlatPiece.2.1 hq ?_ (by rw [← e, e', h3])
    constructor <;> constructor <;> simp only <;> linarith [hu.1, hu.2, ht'.1]
  · exact absurd ⟨q, hq, by rw [← e, e']⟩ (h.apply_notMem t' ⟨h1, by linarith [ht'.2]⟩ u hu)

/-- The piece may be chosen such that it lies in a plane near its midpoint. -/
theorem exists_planar (h : IsSlideIn K K' a b) (hdet : 0 < (fderiv ℝ (proj ∘ b) 0).det) :
    ∃ b₁, IsSlideIn K K' a b₁ ∧ ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), b₁ q = b 0 + (q.1, 0, q.2) := by
  let F := K.undotted ∪ K'.undotted ∪ a '' (univ ×ˢ Icc 0 1) ∪ ⋃₀ K.disks
  have hF : IsClosed F := (((K.isCompact_undotted.union K'.isCompact_undotted).union
    h.isParallel.isCompact_image).union K.isCompact_sUnion_disks).isClosed
  have h0R : (0 : ℝ × ℝ) ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (5, 3) := by
    constructor <;> constructor <;> norm_num
  have h0S : (0 : ℝ × ℝ) ∈ Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2) := by
    constructor <;> constructor <;> norm_num
  have hSR : Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2) ⊆ Icc (-5, -3) (5, 3) :=
    Icc_subset_Icc (by constructor <;> norm_num) (by constructor <;> norm_num)
  have h0K : b 0 ∉ K.undotted := fun h1 => by
    have h2 := (h.mem_undotted_iff 0 h0S).1 h1
    norm_num at h2
  have h0F : b 0 ∉ F := by
    rintro (((h1 | h1) | ⟨⟨t, u⟩, ⟨-, hu⟩, e⟩) | ⟨Δ, hΔ, h1⟩)
    · exact h0K h1
    · rw [h.undotted_eq] at h1
      obtain h1 | ⟨q, ⟨hq, hq'⟩, e⟩ := h1
      · exact h1.2 ⟨0, h0S, rfl⟩
      · obtain rfl := h.isFlatPiece.2.1 (hSR hq) h0R e
        rcases hq' with h2 | h2
        · norm_num at h2
        · have h3 := half_le_abs_snd_of_mem_turns h2
          norm_num at h3
    · obtain ⟨t', -, h1, -⟩ := h.exists_eq_of_mem hu h0R e
      have h2 : (0 : ℝ) = 2 * u - 3 := congrArg Prod.fst h1
      linarith [hu.2]
    · exact disjoint_left.1 (h.disjoint Δ hΔ) h1 ⟨0, h0R, rfl⟩
  let V : Set (ℝ × ℝ) := Ioo (-5) 5 ×ˢ Ioo (-3) 3 ∩ b ⁻¹' Fᶜ
  have hV : IsOpen V := (isOpen_Ioo.prod isOpen_Ioo).inter
    (hF.isOpen_compl.preimage h.isFlatPiece.1.continuous)
  have hVR : V ⊆ Icc (-5, -3) (5, 3) := fun q hq =>
    ⟨⟨hq.1.1.1.le, hq.1.2.1.le⟩, hq.1.1.2.le, hq.1.2.2.le⟩
  obtain ⟨b₁, hb₁, hout, hin, hg⟩ := h.isFlatPiece.exists_planar isCompact_Icc hV hVR
    ⟨by constructor <;> constructor <;> norm_num, h0F⟩ hF.isOpen_compl (fun q hq => hq.2) hdet
  -- the set `F` meets the old piece and the new one in the same points
  have key : ∀ T : Set (ℝ × ℝ), ∀ p ∈ F, p ∈ b₁ '' T ↔ p ∈ b '' T := by
    intro T p hp
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hout q fun h1 => hin h1 hp).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, hout q fun h1 => h1.2 hp⟩
  have hFK : K.undotted ⊆ F := fun p hp => Or.inl (Or.inl (Or.inl hp))
  have hFK' : K'.undotted ⊆ F := fun p hp => Or.inl (Or.inl (Or.inr hp))
  have hFa : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∈ F := fun t u hu =>
    Or.inl (Or.inr ⟨_, ⟨mem_univ _, hu⟩, rfl⟩)
  refine ⟨b₁, ⟨h.isParallel, hb₁, fun Δ hΔ => ?_, ?_, fun q hq => ?_, fun t ht u hu => ?_,
    fun t ht u hu h1 => h.apply_notMem t ht u hu ((key _ _ (hFa t u hu)).1 h1), h.disks_eq, ?_⟩, hg⟩
  · refine disjoint_left.2 fun p hp hp' => disjoint_left.1 (h.disjoint Δ hΔ) hp ?_
    exact (key _ _ (Or.inr ⟨Δ, hΔ, hp⟩)).1 hp'
  · convert h.isClosed using 1
    ext p
    exact and_congr_right fun hp => not_congr (key _ _ (hFK hp))
  · by_cases h1 : q ∈ V
    · rw [← h.mem_undotted_iff q hq]
      exact iff_of_false (fun h2 => hin h1 (hFK h2)) fun h2 => h1.2 (hFK h2)
    · rw [hout q h1, h.mem_undotted_iff q hq]
  · rw [h.apply_eq t ht u hu, hout]
    exact fun h1 => h1.2 (h.apply_eq t ht u hu ▸ hFa t u hu)
  · ext p
    by_cases hp : p ∈ F
    · rw [h.undotted_eq]
      simp only [mem_union, Set.mem_sdiff, key _ _ hp]
    · refine iff_of_false (fun h1 => hp (hFK' h1)) ?_
      rintro (⟨h1 | ⟨t, rfl⟩, -⟩ | ⟨q, hq, rfl⟩)
      · exact hp (hFK h1)
      · exact hp (hFa t 1 (by simp))
      · have h1 : b q ∈ F := hFK' (h.undotted_eq.superset (Or.inr ⟨q, hq, rfl⟩))
        exact hp (by rwa [hout q fun h2 => h2.2 h1])

/-- The piece may be turned over. -/
theorem reflect (h : IsSlideIn K K' a b) :
    IsSlideIn K K' (fun q => a (-q.1, q.2)) (fun q => b (q.1, -q.2)) := by
  have key : ∀ {T : Set (ℝ × ℝ)}, (∀ q ∈ T, (q.1, -q.2) ∈ T) →
      (fun q : ℝ × ℝ => b (q.1, -q.2)) '' T = b '' T := fun {T} hT => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hT q hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hT q hq, by simp⟩
  have hIcc : ∀ {c d : ℝ} {q : ℝ × ℝ}, q ∈ Icc (-c, -d) (c, d) →
      (q.1, -q.2) ∈ Icc (-c, -d) (c, d) :=
    fun hq => ⟨⟨hq.1.1, neg_le_neg hq.2.2⟩, hq.2.1, neg_le.1 hq.1.2⟩
  have hrange : (range fun t => a (-t, 1)) = range fun t => a (t, 1) :=
    (Equiv.neg ℝ).surjective.range_comp fun t => a (t, 1)
  obtain ⟨hs, hi, hm, hd⟩ := h.isFlatPiece
  let ρ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hρi : Injective ρ := fun p q e => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact Prod.ext h1 (neg_injective h2)
  refine ⟨h.isParallel.reverse, ⟨hs.comp ρ.contDiff, hi.comp hρi.injOn fun q hq => hIcc hq,
    hm.comp fun q hq => hIcc hq, fun q hq => ?_⟩, fun Δ hΔ => ?_, ?_, fun q hq => ?_,
    fun t ht u hu => ?_, fun t ht u hu => ?_, h.disks_eq, ?_⟩
  · have hφ : ContDiff ℝ ∞ (proj ∘ b) := (contDiff_fst.prodMk contDiff_snd.snd).comp hs
    rw [show (proj ∘ fun q : ℝ × ℝ => b (q.1, -q.2)) = (proj ∘ b) ∘ ρ from rfl,
      fderiv_comp _ (hφ.differentiable (by simp) _) ρ.differentiableAt, ρ.fderiv]
    exact (hd _ (hIcc hq)).comp hρi
  · rw [key fun q hq => hIcc hq]
    exact h.disjoint Δ hΔ
  · rw [key (T := Ioo (-5) 5 ×ˢ Ioo (-3) 3) fun q hq =>
      ⟨hq.1, neg_lt_neg hq.2.2, neg_lt.1 hq.2.1⟩]
    exact h.isClosed
  · exact h.mem_undotted_iff _ (hIcc hq)
  · rw [h.apply_eq (-t) (by rwa [abs_neg]) u hu, mul_neg]
  · rw [key fun q hq => hIcc hq]
    have h1 := h.isParallel.2.1 (-t) u
    have h2 := h.apply_notMem (-t + 4) ⟨by linarith [ht.2], by linarith [ht.1]⟩ u hu
    rwa [h1] at h2
  · rw [key fun q hq => hIcc hq, hrange, key (T := {q ∈ Icc (-4, -2) (4, 2) | q.1 = -3 ∨ q ∈ turns})
      fun q hq => ⟨hIcc hq.1, hq.2.imp id neg_snd_mem_turns⟩]
    exact h.undotted_eq

/-- Near the interior of the piece the tangle, the annulus and the disks lie in the piece. -/
theorem isClosed_diff (h : IsSlideIn K K' a b) :
    IsClosed ((K.undotted ∪ a '' (univ ×ˢ Icc 0 1) ∪ ⋃₀ K.disks ∪ b '' Icc (-5, -3) (5, 3)) \
      b '' (Ioo (-5) 5 ×ˢ Ioo (-3) 3)) := by
  have hPR : Ioo (-5 : ℝ) 5 ×ˢ Ioo (-3 : ℝ) 3 ⊆ Icc (-5, -3) (5, 3) :=
    fun q hq => ⟨⟨hq.1.1.le, hq.2.1.le⟩, hq.1.2.le, hq.2.2.le⟩
  have ha : a '' (univ ×ˢ Icc 0 1) \ b '' (Ioo (-5) 5 ×ˢ Ioo (-3) 3) =
      a '' (Icc (3 / 2) (5 / 2) ×ˢ Icc 0 1) := by
    ext p
    constructor
    · rintro ⟨⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩, hp⟩
      obtain ⟨t', ht', e⟩ := Function.Periodic.exists_mem_Ico (f := fun t => a (t, u))
        (fun t => h.isParallel.2.1 t u) four_pos t (-(3 / 2))
      rcases lt_or_ge t' (3 / 2) with h1 | h1
      · rcases ht'.1.eq_or_lt with h2 | h2
        · refine ⟨(5 / 2, u), ⟨by norm_num, hu⟩, ?_⟩
          rw [e, ← h2, ← h.isParallel.2.1 (-(3 / 2))]
          norm_num
        · refine absurd ⟨(2 * u - 3, 2 * t'), ?_, ?_⟩ hp
          · constructor <;> constructor <;> simp only <;> linarith [hu.1, hu.2]
          · rw [e, h.apply_eq t' (abs_lt.2 ⟨h2, h1⟩).le u hu]
      · exact ⟨(t', u), ⟨⟨h1, by linarith [ht'.2]⟩, hu⟩, e.symm⟩
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨⟨_, ⟨mem_univ _, hu⟩, rfl⟩, ?_⟩
      rintro ⟨q, hq, e⟩
      obtain ⟨t', ht', rfl, e'⟩ := h.exists_eq_of_mem hu (hPR hq) e.symm
      obtain ⟨-, n, hn⟩ := h.isParallel.eq_of_apply_eq hu hu e'
      have h1 : (n : ℝ) < 0 := by linarith [hq.2.2, ht.1]
      have h2 : (-1 : ℝ) < n := by linarith [hq.2.1, ht.2]
      norm_cast at h1 h2
      omega
  have hd : ⋃₀ K.disks \ b '' (Ioo (-5) 5 ×ˢ Ioo (-3) 3) = ⋃₀ K.disks :=
    (disjoint_sUnion_left.2 fun Δ hΔ => (h.disjoint Δ hΔ).mono_right (image_mono hPR)).sdiff_eq_left
  rw [union_sdiff_distrib, union_sdiff_distrib, union_sdiff_distrib, ha, hd,
    ← h.isFlatPiece.2.1.image_sdiff_subset hPR]
  refine ((h.isClosed.union ?_).union K.isCompact_sUnion_disks.isClosed).union ?_
  · exact ((isCompact_Icc.prod isCompact_Icc).image h.isParallel.1.1.continuous).isClosed
  · exact ((isCompact_Icc.diff (isOpen_Ioo.prod isOpen_Ioo)).image
      h.isFlatPiece.1.continuous).isClosed

/-- In the piece the parallel is the line `x = -1`. -/
theorem mem_range_iff (h : IsSlideIn K K' a b) {q : ℝ × ℝ}
    (hq : q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (5, 3)) : b q ∈ (range fun t => a (t, 1)) ↔ q.1 = -1 := by
  constructor
  · rintro ⟨t, e⟩
    obtain ⟨t', -, rfl, -⟩ := h.exists_eq_of_mem (by simp) hq e
    norm_num
  · intro h1
    refine ⟨q.2 / 2, (h.apply_eq _ ?_ 1 (by simp)).trans (congrArg b (Prod.ext ?_ ?_))⟩
    · rw [abs_div, abs_two]
      linarith [abs_le.2 ⟨hq.1.2, hq.2.2⟩]
    · rw [h1]
      norm_num
    · exact mul_div_cancel₀ _ two_ne_zero

/-- In `K'` the turns replace two vertical lines. -/
theorem mem_undotted_iff' (h : IsSlideIn K K' a b) {q : ℝ × ℝ}
    (hq : q ∈ Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2)) : b q ∈ K'.undotted ↔ q.1 = -3 ∨ q ∈ turns := by
  have hSR : Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2) ⊆ Icc (-5, -3) (5, 3) :=
    Icc_subset_Icc (by constructor <;> norm_num) (by constructor <;> norm_num)
  rw [h.undotted_eq, mem_union, or_iff_right fun h1 => h1.2 ⟨q, hq, rfl⟩,
    h.isFlatPiece.2.1.mem_image_iff (fun q hq => hSR hq.1) (hSR hq)]
  exact and_iff_right hq

/-- Outside of the turns `K'` consists of `K` and the parallel. -/
theorem mem_undotted_iff_of_notMem (h : IsSlideIn K K' a b) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ b '' (Ioo (-4) 4 ×ˢ Ioo (-2) 2)) :
    p ∈ K'.undotted ↔ p ∈ K.undotted ∨ p ∈ range fun t => a (t, 1) := by
  by_cases hpS : p ∈ b '' Icc (-4, -2) (4, 2)
  · obtain ⟨q, hq, rfl⟩ := hpS
    have hqR : q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (5, 3) :=
      Icc_subset_Icc (by constructor <;> norm_num) (by constructor <;> norm_num) hq
    have hqS : |q.1| < 4 → |q.2| < 2 → False := fun h1 h2 => hp ⟨q, ⟨abs_lt.1 h1, abs_lt.1 h2⟩, rfl⟩
    have ht : q ∈ turns ↔ q.1 = -1 ∨ q.1 = 1 := by
      have h2 : |q.2| ≤ 2 := abs_le.2 ⟨hq.1.2, hq.2.2⟩
      rcases h2.eq_or_lt with h3 | h3
      · rw [← Prod.mk.eta (p := q), mem_turns_iff (by rw [h3]; norm_num), and_iff_right h2]
      · refine iff_of_false (fun h5 => hqS ?_ h3) ?_
        · exact (abs_le.2 (mem_Icc_of_mem_turns h5).1).trans_lt (by norm_num)
        · rintro (h5 | h5) <;> exact hqS (by rw [h5]; norm_num) h3
    rw [h.mem_undotted_iff' hq, h.mem_undotted_iff q hq, h.mem_range_iff hqR, ht, or_assoc,
      or_comm (a := q.1 = -1)]
  · rw [h.undotted_eq, mem_union, or_iff_left fun h1 => hpS (image_mono (fun q hq => hq.1) h1)]
    exact and_iff_left hpS

/-- A piece that lies in a plane near its midpoint becomes the box of a slide. -/
theorem exists_isSlide_of_planar (h : IsSlideIn K K' a b)
    (hg : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), b q = b 0 + (q.1, 0, q.2)) :
    ∃ L L' : CubeTangle X Y, K.IsIsotopic L ∧ K'.IsIsotopic L' ∧ L.IsSlide L' := by
  let R : Set (ℝ × ℝ) := Icc (-5, -3) (5, 3)
  let P : Set (ℝ × ℝ) := Ioo (-5) 5 ×ˢ Ioo (-3) 3
  let S : Set (ℝ × ℝ) := Icc (-4, -2) (4, 2)
  have hPR : P ⊆ R := fun q hq => ⟨⟨hq.1.1.le, hq.2.1.le⟩, hq.1.2.le, hq.2.2.le⟩
  have hSP : S ⊆ P := fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only at h1 h2 h3 h4
    constructor <;> constructor <;> linarith
  have h0S : (0 : ℝ × ℝ) ∈ S := by
    constructor <;> constructor <;> norm_num
  let F := K.undotted ∪ a '' (univ ×ˢ Icc 0 1) ∪ ⋃₀ K.disks ∪ b '' R
  obtain ⟨H, c, d, r, s, hH, hr, hs, hHb, hHf⟩ := h.isFlatPiece.exists_box (F := F) isCompact_Icc
    (isOpen_Ioo.prod isOpen_Ioo) hPR (((convex_Ioo _ _).prod (convex_Ioo _ _)).starConvex (hSP h0S))
    isCompact_Icc hSP h0S hg h.isClosed_diff
  have hHi := (hH.bijective 1).1
  have hKF : K.undotted ⊆ F := fun p hp => Or.inl (Or.inl (Or.inl hp))
  have haF : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∈ F := fun t u hu =>
    Or.inl (Or.inl (Or.inr ⟨_, ⟨mem_univ _, hu⟩, rfl⟩))
  have hKF' : K'.undotted ⊆ F := fun p hp => by
    by_cases h1 : p ∈ b '' R
    · exact Or.inr h1
    · rcases (h.mem_undotted_iff_of_notMem fun h2 => h1 (image_mono (fun q hq => hPR
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
        h2)).1 hp with h2 | ⟨t, rfl⟩
      · exact hKF h2
      · exact haF t 1 (by simp)
  obtain ⟨L, hKL, hLu, hLd⟩ := K.exists_isIsotopic_image_of_fderiv hH fun p hp => hHf p (hKF hp)
  obtain ⟨L', hKL', hLu', hLd'⟩ := K'.exists_isIsotopic_image_of_fderiv hH fun p hp =>
    hHf p (hKF' hp)
  -- the box
  let B : Set (ℝ × ℝ × ℝ) := {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * r}
  have hB : ∀ p ∈ B, ∃ q ∈ S, ∃ y, |y| < s ∧ q ∈ Ioo (-4 : ℝ) 4 ×ˢ Ioo (-2 : ℝ) 2 ∧
      p = (c + r * q.1, y, d + r * q.2) ∧ p = H 1 (b q + (0, y, 0)) := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    have h1 : ∀ {w k : ℝ}, |w| < k * r → w / r ∈ Ioo (-k) k := fun {w k} hw => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hw
      exact ⟨by rw [lt_div_iff₀ hr]; linarith, by rwa [div_lt_iff₀ hr]⟩
    have hq : ((x - c) / r, (z - d) / r) ∈ S :=
      ⟨⟨(h1 hx).1.le, (h1 hz).1.le⟩, (h1 hx).2.le, (h1 hz).2.le⟩
    have e : ((x, y, z) : ℝ × ℝ × ℝ) = (c + r * ((x - c) / r), y, d + r * ((z - d) / r)) := by
      rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne', add_sub_cancel, add_sub_cancel]
    exact ⟨_, hq, y, hy, ⟨h1 hx, h1 hz⟩, e, e.trans (hHb _ hq y hy).2.1.symm⟩
  have hb0 : ∀ q, b q + (0, 0, 0) = b q := fun q => by simp
  have hL : ∀ x, H 1 x ∈ L.undotted ↔ x ∈ K.undotted := fun x => by
    rw [hLu, hHi.mem_set_image]
  refine ⟨L, L', hKL, hKL', H 1 ∘ a, c, d, r, s, r, B, h.isParallel.carried hH
    (fun t u hu => ?_) (by rw [hLu, ← image_inter hHi, h.isParallel.2.2.2.1]) hLd
      (image_mem_closedComponents hH hLu h.isParallel.2.2.1), ⟨hr, hs, hr⟩, rfl, fun p hp => ?_,
    fun Δ hΔ => ?_, ?_, fun t ht u hu => ?_, fun t ht u hu h1 => ?_, ?_, ?_⟩
  · obtain ⟨k, hk, e⟩ := hHf _ (haF t u hu)
    exact ⟨k, hk.ne', e⟩
  · obtain ⟨q, hq, y, hy, -, rfl, -⟩ := hB p hp
    exact (hHb q hq y hy).2.2
  · rw [hLd] at hΔ
    obtain ⟨Δ, hΔ, rfl⟩ := hΔ
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hxB
    obtain ⟨q, hq, y, hy, -, -, e⟩ := hB _ hxB
    obtain rfl := hHi e
    obtain rfl := (hHb q hq y hy).1 (Or.inl (Or.inr ⟨Δ, hΔ, hx⟩))
    rw [hb0] at hx
    exact disjoint_left.1 (h.disjoint Δ hΔ) hx ⟨q, hPR (hSP hq), rfl⟩
  · ext p
    rw [mem_inter_iff, and_comm]
    refine and_congr_right fun hp => ?_
    obtain ⟨q, hq, y, hy, -, e, rfl⟩ := hB p hp
    rw [hL, e]
    constructor
    · intro h1
      obtain rfl := (hHb q hq y hy).1 (hKF h1)
      rw [hb0, h.mem_undotted_iff q hq] at h1
      exact ⟨h1.imp (fun h2 => by rw [h2]; ring) fun h2 => by rw [h2]; ring, rfl⟩
    · rintro ⟨h1, rfl : y = 0⟩
      rw [hb0, h.mem_undotted_iff q hq]
      exact h1.imp (fun h2 => mul_left_cancel₀ hr.ne' (by linarith)) fun h2 =>
        mul_left_cancel₀ hr.ne' (by linarith)
  · have hq : (2 * u - 3, 2 * t) ∈ S := by
      constructor <;> constructor <;> simp only <;> linarith [ht.1, ht.2, hu.1, hu.2]
    have h1 := (hHb _ hq 0 (by simpa using hs)).2.1
    rw [hb0, ← h.apply_eq t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) u hu] at h1
    rw [comp_apply, h1]
    ext <;> simp only <;> ring
  · obtain ⟨q, hq, y, hy, hq', -, e⟩ := hB _ h1
    replace e := hHi e
    obtain rfl := (hHb q hq y hy).1 (e ▸ haF t u hu)
    rw [hb0] at e
    obtain ⟨t', ht', rfl, e'⟩ := h.exists_eq_of_mem hu (hPR (hSP hq)) e
    obtain ⟨-, n, hn⟩ := h.isParallel.eq_of_apply_eq hu hu e'
    have h2 : (n : ℝ) < 0 := by linarith [hq'.2.2, ht.1]
    have h3 : (-1 : ℝ) < n := by linarith [hq'.2.1, ht.2]
    norm_cast at h2 h3
    omega
  · rw [hLd', hLd, h.disks_eq]
  · ext p
    obtain ⟨x, rfl⟩ := (hH.bijective 1).2 p
    rw [hLu', hHi.mem_set_image]
    by_cases hxB : H 1 x ∈ B
    · refine Iff.trans ?_ ((or_iff_right fun h1 => h1.2 hxB).trans (and_iff_right hxB)).symm
      obtain ⟨q, hq, y, hy, -, e, e'⟩ := hB _ hxB
      obtain rfl := hHi e'
      have h2 : ((c + r * q.1 - c) / r, (d + r * q.2 - d) / r) = q := by
        rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne',
          mul_div_cancel_left₀ _ hr.ne']
      have h3 : c + r * q.1 = c - 3 * r ↔ q.1 = -3 :=
        ⟨fun h3 => mul_left_cancel₀ hr.ne' (by linarith), fun h3 => by rw [h3]; ring⟩
      rw [e]
      simp only [h2, h3]
      by_cases hy0 : y = 0
      · rw [hy0, hb0, h.mem_undotted_iff' hq, and_iff_left rfl]
      · exact iff_of_false (fun h4 => hy0 ((hHb q hq y hy).1 (hKF' h4))) fun h4 => hy0 h4.2
    · refine Iff.trans ?_ ((or_iff_left fun h1 => hxB h1.1).trans (and_iff_left hxB)).symm
      rw [mem_union, hL, h.mem_undotted_iff_of_notMem, show (fun t => (H 1 ∘ a) (t, 1)) =
        H 1 ∘ fun t => a (t, 1) from rfl, range_comp, hHi.mem_set_image]
      rintro ⟨q, hq, rfl⟩
      have h1 := (hHb q ⟨⟨hq.1.1.le, hq.2.1.le⟩, hq.1.2.le, hq.2.2.le⟩ 0 (by simpa using hs)).2.1
      rw [hb0] at h1
      rw [h1] at hxB
      refine hxB ⟨?_, by simpa using hs, ?_⟩ <;>
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hr, mul_comm]
      · exact mul_lt_mul_of_pos_right (abs_lt.2 hq.1) hr
      · exact mul_lt_mul_of_pos_right (abs_lt.2 hq.2) hr

/-- **Slides in a flat piece of a surface** become slides in a box by an isotopy. -/
theorem exists_isSlide (h : IsSlideIn K K' a b) :
    ∃ L L' : CubeTangle X Y, K.IsIsotopic L ∧ K'.IsIsotopic L' ∧ L.IsSlide L' := by
  have key : ∀ {a b}, IsSlideIn K K' a b → 0 < (fderiv ℝ (proj ∘ b) 0).det →
      ∃ L L' : CubeTangle X Y, K.IsIsotopic L ∧ K'.IsIsotopic L' ∧ L.IsSlide L' := fun h hdet => by
    obtain ⟨b₁, h₁, hb₁⟩ := h.exists_planar hdet
    refine h₁.exists_isSlide_of_planar ?_
    have h0 := hb₁.self_of_nhds
    filter_upwards [hb₁] with q hq
    rw [hq, h0]
    simp [Prod.mk_zero_zero]
  have h0R : (0 : ℝ × ℝ) ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (5, 3) := by
    constructor <;> constructor <;> norm_num
  obtain ⟨hs, -, -, hd⟩ := h.isFlatPiece
  have hdet : (fderiv ℝ (proj ∘ b) 0).det ≠ 0 := fun h0 =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 (hd 0 h0R))
  rcases hdet.lt_or_gt with h1 | h1
  · refine key h.reflect ?_
    let ρ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hφ : ContDiff ℝ ∞ (proj ∘ b) := (contDiff_fst.prodMk contDiff_snd.snd).comp hs
    have hρ : LinearMap.det (ρ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = -1 := by
      have h2 : (ρ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = LinearMap.prodMap LinearMap.id (-LinearMap.id) := by
        ext <;> simp [ρ]
      rw [h2, LinearMap.det_prodMap]
      simp
    rw [show (proj ∘ fun q : ℝ × ℝ => b (q.1, -q.2)) = (proj ∘ b) ∘ ρ from rfl,
      fderiv_comp _ (hφ.differentiable (by simp) _) ρ.differentiableAt, ρ.fderiv, map_zero]
    have h3 : ((fderiv ℝ (proj ∘ b) 0).comp ρ).det = (fderiv ℝ (proj ∘ b) 0).det * -1 := by
      rw [← hρ]
      exact LinearMap.det_comp _ _
    rw [h3]
    linarith
  · exact key h h1

end IsSlideIn

end Kirby.CubeTangle

end
