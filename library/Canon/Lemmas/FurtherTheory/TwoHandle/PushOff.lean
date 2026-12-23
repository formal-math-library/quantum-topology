/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.Annulus
import Canon.Lemmas.FurtherTheory.TwoHandle.Implant
import Canon.Lemmas.FurtherTheory.TwoHandle.RadialPush
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes
import Canon.Lemmas.FurtherNotions.TransverseEnds.Narrow
import Canon.Lemmas.Skein.Relative.Ambient.Isotopy
import Canon.Lemmas.Skein.Relative.CocorePush.Transport
import Canon.Lemmas.Skein.TwoCores.Generic

/-!
# Pushing relative framed links out of a 2-handle

Let `h` be a 2-handle attached to a closed region `N` of a three-manifold, where `N` is a
topological manifold of dimension three, and let the framed points lie on the boundary of `N` off
the handle.  Every relative framed link of `N ∪ h` is isotopic in `N ∪ h` to one which lies in `N`:
a cocore of the handle which the centre lines of the bands miss is chosen, the bands are made so
narrow that they miss it too, and then they are pushed out of the handle along horizontal rays.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwoHandle

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {N M h γ : Set W} {η : EuclideanSpace ℝ (Fin 3) → W}
  {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- Framed points on the boundary of `N` which do not meet the closed set `h` are framed points on
the boundary of `N ∪ h`. -/
theorem isFramedPoints_union (hh : IsClosed h) (hξ : IsFramedPoints I N ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) : IsFramedPoints I (N ∪ h) ξ := by
  refine ⟨hξ.1, hξ.2.1, hξ.2.2.1, fun i t ht => ?_⟩
  rcases hξ.2.2.2 i t ht with hf | hb
  · refine Or.inl ⟨closure_mono subset_union_left hf.1, fun hint => hf.2 ?_⟩
    rw [mem_interior_iff_mem_nhds] at hint ⊢
    filter_upwards [hint, hh.isOpen_compl.mem_nhds (hξh i t ht)] with y hy hyh
    exact hy.resolve_right hyh
  · exact Or.inr ⟨Or.inl hb.1, hb.2⟩

/-- A point of a relative framed link which lies on no framed point does not lie on the boundary of
the region. -/
theorem notMem_regionBoundary (hp : IsRelLinkParam I M ξ b a) {x : W}
    (hx : x ∈ bandSet b ∪ arcSet a) (hxξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ≠ x) :
    x ∉ regionBoundary I M := by
  rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · rintro (hf | hb)
    · exact hf.2 (hp.2.1 i s t ht)
    · exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb.2 (hp.1.2.2.2.2 i s t ht)
  · intro hmem
    obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
    have ht' := abs_le.1 ht
    rcases ((hp.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, ht'⟩).2.1 hmem : s = 0 ∨ s = 1)
      with rfl | rfl
    · exact hxξ i (-t) ⟨neg_le_neg ht'.2, neg_le.1 ht'.1⟩ (hi t ht').1.symm
    · exact hxξ i' t ht' (hi t ht').2.symm

/-- **A relative framed link stays away from the top and the bottom of the handle.** -/
theorem exists_height_bound (hE : finrank ℝ E = 3) (hP : IsHandleParam I N h γ η)
    (hN : IsClosed N) (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h)
    (hp : IsRelLinkParam I (N ∪ h) ξ b a) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ p ∈ standardHandle, η p ∈ bandSet b ∪ arcSet a → |p 2| ≤ c := by
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := SlabBand.continuous_apply 2
  set S : Set (EuclideanSpace ℝ (Fin 3)) := standardHandle ∩ η ⁻¹' (bandSet b ∪ arcSet a) with hS
  have hSc : IsCompact S := isCompact_standardHandle.of_isClosed_subset
    (hP.1.continuousOn.preimage_isClosed_of_isClosed isCompact_standardHandle.isClosed
      hp.isCompact.isClosed) inter_subset_left
  rcases S.eq_empty_or_nonempty with hSe | hSn
  · exact ⟨1 / 2, by norm_num, by norm_num, fun p hp hpL =>
      absurd (show p ∈ S from ⟨hp, hpL⟩) (hSe ▸ notMem_empty p)⟩
  · obtain ⟨p₀, hp₀, hmax⟩ := hSc.exists_isMaxOn hSn hc2.abs.continuousOn
    have h1 : |p₀ 2| ≠ 1 := fun h1 =>
      notMem_regionBoundary hp hp₀.2 (fun i t ht h2 => hξh i t ht (h2 ▸ apply_mem_handle hP hp₀.1))
        (apply_mem_regionBoundary hE hP hN hp₀.1 h1)
    exact ⟨max |p₀ 2| (1 / 2), lt_max_of_lt_right (by norm_num),
      max_lt (lt_of_le_of_ne hp₀.1.2 h1) (by norm_num), fun p hp hpL =>
        (hmax (show p ∈ S from ⟨hp, hpL⟩)).trans (le_max_left _ _)⟩

/-- **General position.**  Let `f` be a smooth map to the plane, defined on an open set `V` which
contains no end of a rectangle of a relative framed link.  There are arbitrarily small points of the
plane which `f` does not take at the points of the centre lines in `V`. -/
theorem exists_norm_lt_notMem_core (hp : IsRelLinkParam I M ξ b a) {V : Set W} (hV : IsOpen V)
    {f : W → EuclideanSpace ℝ (Fin 2)} (hf : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ f V)
    (hVM : Disjoint V (regionBoundary I M)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < δ ∧ ∀ x ∈ relCoreSet b a ∩ V, f x ≠ w := by
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let g : Fin n ⊕ Fin m → ℝ → W := Sum.elim (fun i s => b i (s, 0)) fun j s => a j (s, 0)
  let D₀ : Fin n ⊕ Fin m → Set ℝ := Sum.elim (fun _ => univ) fun _ => Ioo 0 1
  have hD₀ : ∀ i, IsOpen (D₀ i) := by
    rintro (i | j)
    · exact isOpen_univ
    · exact isOpen_Ioo
  have hs0 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  have hg : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (g i) (D₀ i) := by
    rintro (i | j)
    · exact ((hp.1.1 i).comp hs0).contMDiffOn
    · exact (hp.2.2.1 j).comp hs0.contMDiffOn fun s hs => ⟨Ioo_subset_Icc_self hs, h00⟩
  have hdense := dense_compl_iUnion_image_of_contDiffOn (f := fun i s => f (g i s))
    (D := fun i => D₀ i ∩ g i ⁻¹' V)
    (fun i => (hg i).continuousOn.isOpen_inter_preimage (hD₀ i) hV)
    (fun i => contMDiffOn_iff_contDiffOn.1 ((hf.comp ((hg i).mono inter_subset_left)
      fun s hs => hs.2).of_le (by simp))) (by simp)
  obtain ⟨w, hwδ, hw⟩ := hdense.exists_mem_open Metric.isOpen_ball
    (Metric.nonempty_ball (x := (0 : EuclideanSpace ℝ (Fin 2))).2 hδ)
  refine ⟨w, by simpa using hw, ?_⟩
  rintro x ⟨⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, hxV⟩ hxw
  · exact hwδ (mem_iUnion.2 ⟨Sum.inl i, s, ⟨mem_univ _, hxV⟩, hxw⟩)
  · have hend : ¬(s = 0 ∨ s = 1) := fun hs => disjoint_left.1 hVM hxV
      ((hp.2.2.2.2.2.2.1 j (s, 0) ⟨⟨hs0, hs1⟩, h00⟩).2.2 hs)
    rw [not_or] at hend
    exact hwδ (mem_iUnion.2 ⟨Sum.inr j, s, ⟨⟨lt_of_le_of_ne hs0 (Ne.symm hend.1),
      lt_of_le_of_ne hs1 hend.2⟩, hxV⟩, hxw⟩)

/-- Space as the product of the plane of the first two coordinates with the third axis. -/
def splitEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (DiscHandle.planeProj p, p 2)
      map_add' := fun p q => by simp
      map_smul' := fun r p => by simp
      invFun := fun q => !₂[q.1 0, q.1 1, q.2]
      left_inv := fun p => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun q => by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> rfl }

/-- The standard handle is the product of the closed unit disc with `[-1, 1]`. -/
theorem mem_standardHandle_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ standardHandle ↔ ‖(splitEquiv p).1‖ ≤ 1 ∧ |(splitEquiv p).2| ≤ 1 :=
  and_congr_left' (DiscHandle.norm_planeProj_le_one_iff p).symm

/-- **Coordinates of the handle inside the region.**  For `c < 1` there are an open set `V` of
interior points of `N ∪ h` and of the manifold and coordinates on it which invert the embedding of
the handle at heights of absolute value at most `c` and take all values in a solid cylinder of
radius more than `1`. -/
theorem exists_handle_coord (hE : finrank ℝ E = 3) (hP : IsHandleParam I N h γ η)
    (hN3 : TopManifold.IsTopologicalManifold 3 N) {c : ℝ} (hc : c < 1) :
    ∃ (V : Set W) (κ : W → EuclideanSpace ℝ (Fin 2) × ℝ) (ε : ℝ), IsOpen V ∧ 0 < ε ∧ ε ≤ 1 ∧
      V ⊆ N ∪ h ∧ Disjoint V (regionBoundary I (N ∪ h)) ∧ InjOn κ V ∧
      (∀ x ∈ V, IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ κ x) ∧
      (∀ p ∈ standardHandle, |p 2| ≤ c → η p ∈ V) ∧
      (∀ p ∈ standardHandle, η p ∈ V → κ (η p) = splitEquiv p) ∧
      Metric.closedBall 0 (1 + ε) ×ˢ Icc (-c) c ⊆ κ '' V := by
  have hint : ∀ p ∈ standardHandle, |p 2| < 1 → N ∪ h ∈ 𝓝 (η p) ∧ I.IsInteriorPoint (η p) := by
    intro p hp hp2
    rcases hp.1.lt_or_eq with h1 | h1
    · have h2 := isOpen_image_openHandle hE hP
      refine ⟨mem_of_superset (h2.1.mem_nhds ⟨p, ⟨h1, hp2⟩, rfl⟩) ?_, h2.2 p ⟨h1, hp2⟩⟩
      rintro _ ⟨q, hq, rfl⟩
      exact Or.inr (apply_mem_handle hP (openHandle_subset hq))
    · exact union_mem_nhds_annulus hE hP hN3 h1 hp2
  obtain ⟨V₀, κ₀, hV₀, hV₀η, hκ₀i, hκ₀d, hκ₀η⟩ := exists_coordinates hE hP.1 hP.2.1 hP.2.2.1
    (fun p hp hp2 => (hint p hp hp2).2) hc
  set V : Set W := V₀ ∩ (interior (N ∪ h) ∩ I.interior W) with hV
  have hVo : IsOpen V := hV₀.inter (isOpen_interior.inter (I.isOpen_interior (n := ∞) (by simp)))
  have hVη : ∀ p ∈ standardHandle, |p 2| ≤ c → η p ∈ V := fun p hp hpc =>
    ⟨hV₀η p hp hpc, mem_interior_iff_mem_nhds.2 (hint p hp (hpc.trans_lt hc)).1,
      (hint p hp (hpc.trans_lt hc)).2⟩
  have hκd : ∀ x ∈ V, IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (splitEquiv ∘ κ₀) x := fun x hx =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) _ (hκ₀d x hx.1)
      (splitEquiv.toDiffeomorph.isLocalDiffeomorph _)
  have hκη : ∀ p ∈ standardHandle, η p ∈ V → (splitEquiv ∘ κ₀) (η p) = splitEquiv p :=
    fun p hp hpV => congrArg splitEquiv (hκ₀η p hp hpV.1)
  have hcyl : Metric.closedBall 0 1 ×ˢ Icc (-c) c ⊆ (splitEquiv ∘ κ₀) '' V := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    have h1 : splitEquiv (splitEquiv.symm (y, z)) = (y, z) := splitEquiv.apply_symm_apply _
    have hz' : |splitEquiv.symm (y, z) 2| ≤ c := by
      have h2 : splitEquiv.symm (y, z) 2 = z := congrArg Prod.snd h1
      rw [h2]
      exact abs_le.2 hz
    have hp : splitEquiv.symm (y, z) ∈ standardHandle := by
      rw [mem_standardHandle_iff, h1]
      exact ⟨mem_closedBall_zero_iff.1 hy, (abs_le.2 hz).trans hc.le⟩
    exact ⟨_, hVη _ hp hz', (hκη _ hp (hVη _ hp hz')).trans h1⟩
  obtain ⟨u, v, hu, -, h1u, h2v, huv⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    isCompact_Icc (isOpen_image_coord hVo hκd) hcyl
  obtain ⟨ε, hε, hεu⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ).exists_cthickening_subset_open hu h1u
  rw [cthickening_closedBall hε.le zero_le_one, add_comm] at hεu
  refine ⟨V, splitEquiv ∘ κ₀, min ε 1, hVo, lt_min hε one_pos, min_le_right _ _,
    fun x hx => interior_subset hx.2.1, ?_,
    splitEquiv.injective.comp_injOn (hκ₀i.mono inter_subset_left), hκd, hVη, hκη,
    (Set.prod_mono ((Metric.closedBall_subset_closedBall
      (add_le_add_right (min_le_left ε 1) 1)).trans hεu) h2v).trans huv⟩
  rw [disjoint_left]
  rintro x hx (hf | hb)
  · exact hf.2 hx.2.1
  · exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb.2 hx.2.2

/-- **Narrow bands miss a cocore.**  Let `κ` be coordinates on an open set `V` inside the region
`M`.  Every relative framed link of `M` is isotopic, by narrowing its bands, to one whose points
between the heights `-c` and `c` keep a positive distance from a vertical line over an arbitrarily
small point `w` of the plane. -/
theorem exists_narrow_off_cocore [Nonempty W] (h : IsRelBandSystem I M ξ b a) {V : Set W}
    {κ : W → EuclideanSpace ℝ (Fin 2) × ℝ} {ε c : ℝ} (hV : IsOpen V) (hε : 0 < ε)
    (hVM : Disjoint V (regionBoundary I M)) (hκ : InjOn κ V)
    (hκd : ∀ x ∈ V, IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ κ x)
    (hcyl : Metric.closedBall 0 (1 + ε) ×ˢ Icc (-c) c ⊆ κ '' V) {d : ℝ} (hd : 0 < d) (hdε : d ≤ ε) :
    ∃ (w : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W),
      ‖w‖ < d ∧ 0 < δ ∧ RelBandIsotopic I M ξ (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') ∧
      bandSet b' ∪ arcSet a' ⊆ bandSet b ∪ arcSet a ∧
      ∀ x ∈ (bandSet b' ∪ arcSet a') ∩ V, ‖(κ x).1‖ ≤ 1 → (κ x).2 ∈ Icc (-c) c →
        δ ≤ ‖(κ x).1 - w‖ := by
  obtain ⟨ε', -, hp⟩ := h.1
  have hκs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ κ V := fun x hx =>
    (hκd x hx).contMDiffAt.contMDiffWithinAt
  obtain ⟨w, hwd, hw⟩ := exists_norm_lt_notMem_core hp hV (f := fun x => (κ x).1)
    (contDiff_fst.contMDiff.comp_contMDiffOn hκs) hVM hd
  -- the cocore over `w`
  have hwC : ({w} : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Icc (-c) c ⊆ κ '' V := fun p hp =>
    hcyl ⟨by
      rw [hp.1, mem_closedBall_zero_iff]
      linarith, hp.2⟩
  set K : Set W := V ∩ κ ⁻¹' (({w} : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Icc (-c) c) with hK
  have hKc : IsCompact K :=
    isCompact_inter_preimage_coord hV hκd hκ (isCompact_singleton.prod isCompact_Icc) hwC
  have hend : ∀ j, ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ t ∈ Icc (-1 : ℝ) 1, a j (s, t) ∉ K := by
    intro j s hs t ht hmem
    refine disjoint_left.1 hVM hmem.1 ((hp.2.2.2.2.2.2.1 j (s, t) ⟨?_, ht⟩).2.2 hs)
    rcases hs with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, v, htap, hdisj⟩ := exists_isTaper_forall_disjoint (b := fun _ => b) (a := fun _ => a)
    (fun i => (hp.1.1 i).continuous.comp continuous_snd)
    (fun j => (hp.2.2.1 j).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)
    (isCompact_singleton (x := (0 : ℝ))) (fun _ _ i s t => hp.1.2.1 i s t) hKc.isClosed
    (fun _ _ j t ht => ⟨hend j 0 (Or.inl rfl) t ht, hend j 1 (Or.inr rfl) t ht⟩)
    (fun _ _ => disjoint_left.2 fun x hx hxK => hw x ⟨hx, hxK.1⟩ hxK.2.1)
  have hdisj' : Disjoint (narrowSet e v b a) K := hdisj 0 rfl
  have hp' := hp.narrow_of_isTaper htap
  -- the distance from the cocore
  have hC : IsCompact (V ∩ κ ⁻¹' (Metric.closedBall 0 1 ×ˢ Icc (-c) c)) :=
    isCompact_inter_preimage_coord hV hκd hκ ((isCompact_closedBall _ _).prod isCompact_Icc)
      ((Set.prod_mono (Metric.closedBall_subset_closedBall (by linarith)) Subset.rfl).trans hcyl)
  have hC' := hC.inter_right hp'.isCompact.isClosed
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V ∩ κ ⁻¹' (Metric.closedBall 0 1 ×ˢ Icc (-c) c) ∩
      (bandSet (thinBand e b) ∪ arcSet (KRel.narrowArc (fun _ => v) a)), δ ≤ ‖(κ x).1 - w‖ := by
    rcases eq_empty_or_nonempty (V ∩ κ ⁻¹' (Metric.closedBall 0 1 ×ˢ Icc (-c) c) ∩
      (bandSet (thinBand e b) ∪ arcSet (KRel.narrowArc (fun _ => v) a))) with h0 | h0
    · exact ⟨1, one_pos, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hC'.exists_isMinOn h0 (f := fun x => ‖(κ x).1 - w‖)
        (((continuous_fst.comp_continuousOn hκs.continuousOn).sub continuousOn_const).norm.mono
          fun x hx => hx.1.1)
      refine ⟨‖(κ x₀).1 - w‖, norm_pos_iff.2 fun h => ?_, fun x hx => hmin hx⟩
      exact disjoint_left.1 hdisj' hx₀.2 ⟨hx₀.1.1, sub_eq_zero.1 h, hx₀.1.2.2⟩
  exact ⟨w, δ, _, _, hwd, hδ, h.relBandIsotopic_narrowSet htap, narrowSet_subset htap,
    fun x hx h1 h2 => hδC x ⟨⟨hx.2, mem_closedBall_zero_iff.2 h1, h2⟩, hx.1⟩⟩

/-- A relative framed link of `N ∪ h` which misses the closed set `h` is one of `N`. -/
theorem isRelLink_of_disjoint (hh : IsClosed h) (hξ : IsFramedPoints I N ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) {L : Set W} (hL : IsRelLink I (N ∪ h) ξ L)
    (hd : Disjoint L h) : IsRelLink I N ξ L := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, rfl⟩ := hL
  have hp' := ((isRelLinkParam_diff_iff hh).2 ⟨hp, hd⟩).of_subset
    (fun x hx => hx.1.resolve_right hx.2) (FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ)
  refine ⟨n, m, b, a, ⟨⟨δ, hδ, hp'⟩, ht.of_inter_subset hp hp' hh.isOpen_compl ?_ (fun i t ht => ?_)
    inter_subset_left⟩, rfl⟩
  · rw [union_inter_distrib_right, inter_compl_self, union_empty]
  · exact hξh i _ (abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht))

/-- **Links are pushed out of a 2-handle.**  Let the 2-handle `h` be attached to the closed region
`N` of a three-manifold, where `N` is a topological manifold of dimension three, and let the framed
points `ξ` lie on the boundary of `N` off the handle.  Every relative framed link of `N ∪ h` is
isotopic in `N ∪ h`, by two isotopies of bands, to a relative framed link of `N` off the handle. -/
theorem exists_relBandIsotopic_disjoint_handle (hE : finrank ℝ E = 3)
    (hP : IsHandleParam I N h γ η) (hN : IsClosed N) (hN3 : TopManifold.IsTopologicalManifold 3 N)
    (hξ : IsFramedPoints I N ξ) (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) {L : Set W}
    (hL : IsRelLink I (N ∪ h) ξ L) :
    ∃ L₁ L₂ : Set W, RelBandIsotopic I (N ∪ h) ξ L L₁ ∧ RelBandIsotopic I (N ∪ h) ξ L₁ L₂ ∧
      IsRelLink I N ξ L₂ ∧ Disjoint L₂ h := by
  have : Nonempty W := ⟨η 0⟩
  obtain ⟨n, m, b, a, hsys, rfl⟩ := hL
  obtain ⟨ε', hε', hp⟩ := hsys.1
  have hh : IsClosed h := (isCompact_handle hP).isClosed
  -- heights, coordinates, radii
  obtain ⟨c, hc0, hc1, hcL⟩ := exists_height_bound hE hP hN
    (fun i t ht => hξh i _ (abs_le.1 (by rw [abs_mul, hε', one_mul]; exact abs_le.2 ht))) hp
  obtain ⟨c', hcc', hc'1⟩ := exists_between hc1
  obtain ⟨V, κ, ε, hV, hε, hε1, hVN, hVB, hκ, hκd, hVη, hκη, hcyl⟩ :=
    exists_handle_coord hE hP hN3 hc'1
  obtain ⟨d, rfl⟩ : ∃ d, ε = 3 * d := ⟨ε / 3, by ring⟩
  have hd : 0 < d := by linarith
  obtain ⟨w, δ, b', a', hw, hδ, hiso, hsub, hδL⟩ :=
    exists_narrow_off_cocore hsys hV hε hVB hκ hκd hcyl hd (by linarith)
  have hr : 0 < 1 + d := by linarith
  have hs : 0 < min 1 (δ / 4) := lt_min one_pos (by linarith)
  have hsδ : min 1 (δ / 4) * (1 + d) < δ := by
    have h1 : min 1 (δ / 4) ≤ δ / 4 := min_le_right _ _
    nlinarith
  -- the radial push
  obtain ⟨T, S, hT, hS, hST, hTS, hT0, hTC, hT2, hTa, hTr⟩ := exists_push w hs (min_le_left _ _) hr
    (show 1 + d < 1 + 2 * d by linarith) hc0 hcc'
  have hball : Metric.closedBall w (1 + 2 * d) ⊆ Metric.closedBall 0 (1 + 3 * d) :=
    Metric.closedBall_subset_closedBall' (by
      rw [dist_zero_right]
      linarith)
  obtain ⟨Φ, Ψ, hΦ, hΨ, hΨΦ, hΦΨ, hΦV, hΦκ⟩ := exists_isotopy_of_coord hV hκd hκ
    ((isCompact_closedBall w (1 + 2 * d)).prod isCompact_Icc)
    ((Set.prod_mono hball Subset.rfl).trans hcyl) hT hS hST hTS hTC
  have hslice : ∀ τ : ℝ, ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x : W => ((τ, x) : ℝ × W) := fun τ =>
    contMDiff_const.prodMk contMDiff_id
  have hΦ0 : Φ 0 = id := by
    funext x
    by_cases hx : x ∈ V
    · exact hκ (hΦκ 0 x hx).1 hx ((hΦκ 0 x hx).2.trans (hT0 _))
    · exact hΦV 0 x hx
  have hiso' := hiso.isRelLink_snd.relBandIsotopic_image_of_fixing (Z := Vᶜ)
    (fun τ => ⟨⟨Φ τ, Ψ τ, hΨΦ τ, hΦΨ τ⟩, hΦ.comp (hslice τ), hΨ.comp (hslice τ)⟩) hΦ
    (congrFun hΦ0) hΦV (compl_subset_compl.2 (hV.subset_interior_iff.2 hVN))
    fun x hx hxV => disjoint_left.1 hVB hxV (Or.inr ⟨hVN hxV, hx⟩)
  -- the pushed link misses the handle
  have hdisj : Disjoint (Φ 1 '' (bandSet b' ∪ arcSet a')) h := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxh
    rw [hP.2.2.2.1] at hxh
    obtain ⟨p, hpH, hpx⟩ := hxh
    -- a point of the link in the handle lies between the heights `-c` and `c`
    have hhand : ∀ q ∈ standardHandle, η q = x → |q 2| ≤ c := fun q hq hqx =>
      hcL q hq (hsub (hqx ▸ hx))
    by_cases hxV : x ∈ V
    · obtain ⟨h1, h2⟩ := hΦκ 1 x hxV
      have h3 : splitEquiv p = T (1, κ x) := by rw [← h2, ← hpx, hκη p hpH (hpx ▸ h1)]
      obtain ⟨h4, h5⟩ := (mem_standardHandle_iff p).1 hpH
      have h6 : (splitEquiv p).2 = (κ x).2 := by rw [h3, hT2]
      -- the point itself lies over the unit disc
      have h7 : ‖(κ x).1‖ ≤ 1 := by
        obtain ⟨r, hr1, hra⟩ := hTa 1 (κ x)
        rw [← h3] at hra
        have hr0 : 0 < r⁻¹ := inv_pos.2 (by linarith)
        have hr1' : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
        have h8 : (κ x).1 - w = r⁻¹ • ((splitEquiv p).1 - w) := by
          rw [hra, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        have h9 : (κ x).1 = (1 - r⁻¹) • w + r⁻¹ • (splitEquiv p).1 := by
          rw [eq_add_of_sub_eq h8, smul_sub, sub_smul, one_smul]
          abel
        rw [h9]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr0.le]
        nlinarith
      have h8 : |(κ x).2| ≤ 1 := h6 ▸ h5
      by_cases hz : |(κ x).2| ≤ c'
      · have h9 : splitEquiv (splitEquiv.symm (κ x)) = κ x := splitEquiv.apply_symm_apply _
        have h10 : splitEquiv.symm (κ x) 2 = (κ x).2 := rfl
        have h11 : splitEquiv.symm (κ x) ∈ standardHandle := by
          rw [mem_standardHandle_iff, h9]
          exact ⟨h7, h8⟩
        have h12 := hVη _ h11 (h10.symm ▸ hz)
        have h13 : η (splitEquiv.symm (κ x)) = x := hκ h12 hxV ((hκη _ h11 h12).trans h9)
        have h14 : |(κ x).2| ≤ c := h10 ▸ hhand _ h11 h13
        have h15 := hTr (κ x) h14 (hsδ.trans_le (hδL x ⟨hx, hxV⟩ h7 (abs_le.1 hz)))
        rw [← h3] at h15
        have h16 := norm_sub_le (splitEquiv p).1 w
        linarith
      · rw [hTC 1 (κ x) fun hmem => hz (abs_le.2 hmem.2)] at h3
        have h9 : η p = x := by
          rw [hpx]
          exact hκ h1 hxV (by rw [h2, hTC 1 (κ x) fun hmem => hz (abs_le.2 hmem.2)])
        have h10 : |(splitEquiv p).2| ≤ c := hhand p hpH h9
        rw [h6] at h10
        exact hz (h10.trans hcc'.le)
    · rw [hΦV 1 x hxV] at hpx
      exact hxV (hpx ▸ hVη p hpH ((hhand p hpH hpx).trans hcc'.le))
  exact ⟨_, _, hiso, hiso', isRelLink_of_disjoint hh hξ hξh hiso'.isRelLink_snd hdisj, hdisj⟩

end FurtherTheory.TwoHandle
