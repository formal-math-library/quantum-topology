/-
The regions of a fingered twisted diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.OldArcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Discs
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# The regions

Off the new curves the surface falls into the pieces of the window, the stretched old regions away
from the base point, and one further set: the stretched region of the base point with the parts
beside the finger.  These are the regions of the new diagram.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.baseFace`: the new region of the base point.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsFace`: the regions.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.region_eq`: these are the regions.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.nonempty_homeomorph_region`: away from the
  base point they are discs when the old ones are.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- A continuous open injection of an open set is a homeomorphism onto its image. -/
theorem nonempty_homeomorph_image {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {f : X → M} {A : Set X} {S : Set M} (hA : IsOpen A) (hc : ContinuousOn f A)
    (hi : InjOn f A) (hm : MapsTo f A S)
    (hopen : ∀ V, IsOpen V → V ⊆ A → IsOpen ((↑) ⁻¹' (f '' V) : Set ↥S)) :
    Nonempty (A ≃ₜ f '' A) := by
  let f' : A → ↥S := fun x => ⟨f x, hm x.2⟩
  have hf : IsOpenEmbedding f' := .of_continuous_injective_isOpenMap
    (hc.domRestrict.subtype_mk _) (fun x y e => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val e)))
    fun V hV => by
      convert hopen _ (hA.isOpenMap_subtype_val V hV)
        (image_subset_iff.2 fun x _ => x.2) using 1
      ext z
      simp [f', Subtype.ext_iff]
  refine ⟨(IsEmbedding.subtypeVal.comp hf.isEmbedding).toHomeomorph.trans
    (Homeomorph.setCongr ?_)⟩
  ext z
  simp [f']

/-- The surface of a bordered diagram is locally connected. -/
theorem locallyConnectedSpace_surface {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {bd : Set M}
    {φ : ℝ × ℝ → M} {C U : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
    {l : Fin 2 → Circle → M} (hd : IsBorderedDiagramOf bd φ g C U a b l) :
    LocallyConnectedSpace ↥(C ∩ U) := by
  obtain ⟨f, hf⟩ := hd.exists_homeomorph
  obtain ⟨ψ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (g + 1)
  obtain ⟨χ⟩ := FloerAnalysis.Diag.Hyperelliptic.exists_homeomorph_standard (g + 1)
  have hcl : IsClosed (Manifold3.handlebody (g + 1)) :=
    (Manifold3.isCompact_handlebody _).isClosed
  let e₁ : ↥(C ∩ U) ≃ₜ {x : U // (x : M) ∈ C} :=
    ⟨⟨fun x => ⟨⟨x, x.2.2⟩, x.2.1⟩, fun x => ⟨x.1, x.2, x.1.2⟩, fun _ => rfl, fun _ => rfl⟩,
      by fun_prop, by fun_prop⟩
  let e₂ : {y : Manifold3.handlebody (g + 1) //
      (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 1))} ≃ₜ
      frontier (Manifold3.handlebody (g + 1)) :=
    ⟨⟨fun y => ⟨y.1, y.2⟩, fun y => ⟨⟨y, hcl.frontier_subset y.2⟩, y.2⟩, fun _ => rfl,
      fun _ => rfl⟩, by fun_prop, by fun_prop⟩
  have : LocallyConnectedSpace (FloerAnalysis.Diag.Hyperelliptic.Curve (g + 1)) :=
    ChartedSpace.locallyConnectedSpace ℂ _
  exact (e₁.trans ((f.subtype hf).trans (e₂.trans (ψ.trans χ)))).isOpenEmbedding
    |>.locallyConnectedSpace

variable {M : Type*} [TopologicalSpace M] {g m n R : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}

/-- The new region of the base point. -/
def baseFace (W : AnnulusCollar bd φ C U D G w) (n R : ℕ) (θ : ℕ → ℝ) (X : Set M) (z : M) :
    Set M :=
  stretchMap W n R θ '' connectedComponentIn X z ∪ ⋃ S ∈ baseParts n R θ, strip W '' S

/-- The sets into which the surface falls. -/
def IsFace (W : AnnulusCollar bd φ C U D G w) (n R : ℕ) (θ : ℕ → ℝ) (X : Set M) (z : M)
    (B : Set M) : Prop :=
  B = baseFace W n R θ X z ∨ (∃ S ∈ pieces n R θ, B = strip W '' S) ∨
    ∃ x ∈ X, z ∉ connectedComponentIn X x ∧ B = stretchMap W n R θ '' connectedComponentIn X x

/-- A stretched point is in a face. -/
theorem exists_isFace_stretchMap (W : AnnulusCollar bd φ C U D G w) (θ : ℕ → ℝ) {X : Set M}
    {x : M} (z : M) (hx : x ∈ X) :
    ∃ B, IsFace W n R θ X z B ∧ stretchMap W n R θ x ∈ B ∧
      stretchMap W n R θ '' connectedComponentIn X x ⊆ B := by
  by_cases hz : z ∈ connectedComponentIn X x
  · rw [connectedComponentIn_eq hz]
    exact ⟨_, .inl rfl, .inl ⟨x, connectedComponentIn_eq hz ▸ mem_connectedComponentIn hx, rfl⟩,
      subset_union_left⟩
  · exact ⟨_, .inr (.inr ⟨x, hx, hz, rfl⟩), ⟨x, mem_connectedComponentIn hx, rfl⟩, subset_rfl⟩

variable [T2Space M] {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {θ : ℕ → ℝ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w} {η : ℝ} {r : Fin m → ℝ}
  {L : ℕ → ℂ → ℝ × ℝ} {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R)
include hS

theorem isOpen_offCurves : IsOpen ((↑) ⁻¹' offCurves (C ∩ U) a b l : Set ↥(C ∩ U)) := by
  have hclosed : ∀ f : Circle → M, IsEmbedding f → IsClosed (range f) := fun f hf =>
    (isCompact_range hf.continuous).isClosed
  have hK : IsClosed (((⋃ i, range (a i)) ∪ ⋃ j, range (l j)) ∪ ⋃ j, range (b j)) :=
    ((isClosed_iUnion_of_finite fun i => hclosed _ (hS.diagram.lower_isEmbedding.1 i).1).union
      (isClosed_iUnion_of_finite fun j => hclosed _ (hS.diagram.lower_isEmbedding.2 j).1)).union
      (isClosed_iUnion_of_finite fun j => hclosed _ (hS.diagram.upper_isEmbedding j).1)
  convert (hK.preimage continuous_subtype_val).isOpen_compl using 1
  ext x
  simp [offCurves, x.2.1, x.2.2]

/-- The old regions are open. -/
theorem isOpen_component (x : M) :
    IsOpen ((↑) ⁻¹' connectedComponentIn (offCurves (C ∩ U) a b l) x : Set ↥(C ∩ U)) := by
  have := locallyConnectedSpace_surface hS.diagram
  set X := offCurves (C ∩ U) a b l
  by_cases hx : x ∈ X
  · have e : ((↑) ⁻¹' connectedComponentIn X x : Set ↥(C ∩ U)) =
        connectedComponentIn ((↑) ⁻¹' X) ⟨x, hx.1⟩ := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn hx)
          (preimage_mono (connectedComponentIn_subset _ _))
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [image_preimage_eq_of_subset ((connectedComponentIn_subset X x).trans
          fun y hy => Subtype.range_coe.superset hy.1)]
        exact isPreconnected_connectedComponentIn
      · exact (isPreconnected_connectedComponentIn.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨⟨x, hx.1⟩, mem_connectedComponentIn (by exact hx), rfl⟩
          (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨y, hy, rfl⟩
    rw [e]
    exact hS.isOpen_offCurves.connectedComponentIn
  · simp [connectedComponentIn_eq_empty hx]

theorem base_mem : z₀ ∈ offCurves (C ∩ U) a b l := by
  obtain ⟨z, hz⟩ : (sector (0 : ZMod 4)).Nonempty := by
    refine ⟨⟨1 / 2, 1 / 4⟩, ?_, by simp, by simp⟩
    rw [Complex.norm_def, Real.sqrt_lt' one_pos]
    norm_num [Complex.normSq_mk]
  by_contra hc
  have h : cornerSet (c p₀) 0 ⊆ connectedComponentIn (offCurves (C ∩ U) a b l) z₀ :=
    hS.code.2.2.2.2.2.2.1
  rw [connectedComponentIn_eq_empty hc] at h
  exact h ⟨z, hz, rfl⟩

theorem continuousOn_stretchMap_off :
    ContinuousOn (stretchMap W n R θ) (offCurves (C ∩ U) a b l) :=
  (continuousOn_stretchMap W hS.knots hS.annulus_zero).mono fun _ hx =>
    ⟨hx.1, fun q => hx.2 (.inl (.inr (mem_iUnion.2 ⟨0, q⟩)))⟩

theorem strip_baseParts_subset {S : Set (ℝ × ℝ)} (hS' : S ∈ baseParts n R θ) :
    strip W '' S ⊆ offCurves (C ∩ U) a b (movedLoops W hS.knots l) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨-, hy, hf⟩ := hS.knots.baseParts_spec hS' hp
  exact (strip_mem_offCurves_new W hS.knots hS.straight hS.annulus_zero hS.disc (p := p)
    ⟨by linarith [hy.1], hy.2.le⟩).2 hf

theorem strip_piece_subset {S : Set (ℝ × ℝ)} (hS' : S ∈ pieces n R θ) :
    strip W '' S ⊆ offCurves (C ∩ U) a b (movedLoops W hS.knots l) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hw, hy, hf⟩ := hS.knots.pieces_spec hS' hp
  exact (strip_mem_offCurves_new W hS.knots hS.straight hS.annulus_zero hS.disc (p := p)
    ⟨by linarith [hw.1], hy.le⟩).2 hf

theorem isOpen_strip_piece {S : Set (ℝ × ℝ)} (hS' : S ∈ pieces n R θ) :
    IsOpen ((↑) ⁻¹' (strip W '' S) : Set ↥(C ∩ U)) :=
  isOpen_preimage_strip_image W (hS.knots.pieces_disc hS').1 fun _ hp =>
    ⟨trivial, by linarith [(hS.knots.pieces_spec hS' hp).1.1],
      (hS.knots.pieces_spec hS' hp).2.1⟩

variable (hC : IsCharts W c s hS.knots l η r L c')
include hC

/-- A small quarter about a crossing of the loop is in that old corner. -/
theorem strip_mem_cornerSet_old {k : ℕ} (hk : k ≤ n) :
    ∃ δ > 0, ∀ (p : ℝ × ℝ) (j : ZMod 4), ‖(p.1 - θ k, p.2)‖ < δ →
      (p.1 - θ k, p.2) ∈ quarter j → strip W p ∈ cornerSet (c (s.pt k)) (s.dir k + j) := by
  have hF := hC.frame k hk
  obtain ⟨δ, hδ, hδL⟩ := Metric.mem_nhds_iff.1 hF.image_mem_nhds
  refine ⟨δ, hδ, fun p j hp hj => ?_⟩
  obtain ⟨z, hz, hLz⟩ := hδL (show p ∈ ball (θ k, (0 : ℝ)) δ by
    rw [mem_ball, dist_eq_norm]
    rwa [show p - (θ k, (0 : ℝ)) = (p.1 - θ k, p.2) by ext <;> simp])
  obtain ⟨hz1, hz2, hz3⟩ := (hF.mem_sector_iff j hz).2 (by rw [hLz]; exact hj)
  obtain ⟨r0, r1⟩ := hC.radius (s.pt k)
  refine ⟨(r (s.pt k) : ℂ) * z, ⟨?_, ?_, ?_⟩, by rw [← hLz, hF.strip_eq z hz]⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
    exact (mul_le_of_le_one_left (norm_nonneg z) r1).trans_lt hz1
  · rw [mul_assoc, Complex.re_ofReal_mul]
    exact mul_pos r0 hz2
  · rw [mul_assoc, Complex.im_ofReal_mul]
    exact mul_pos r0 hz3

omit hC in
/-- A connected part of the strip off the old curves with a point in a corner of the base point. -/
theorem subset_component {A : Set M} (hA : IsPreconnected A) (hAX : A ⊆ offCurves (C ∩ U) a b l)
    {d : Fin m × ZMod 4} (hd : d ∈ P) {x : M} (hxA : x ∈ A) (hx : x ∈ cornerSet (c d.1) d.2) :
    A ⊆ connectedComponentIn (offCurves (C ∩ U) a b l) z₀ := by
  have hz : x ∈ connectedComponentIn (offCurves (C ∩ U) a b l) z₀ :=
    ((hS.code.2.2.2.2.2.2.2 d).1 hd) hx
  rw [connectedComponentIn_eq hz]
  exact hA.subset_connectedComponentIn hxA hAX

/-- Below the loop beside the extra point is the old region of the base point. -/
theorem strip_below_subset :
    strip W '' (Ioo (θ n) 1 ×ˢ Ioo (-(1 / 2)) 0) ⊆
      connectedComponentIn (offCurves (C ∩ U) a b l) z₀ := by
  have h := hS.knots
  obtain ⟨δ, hδ, hcorner⟩ := hS.strip_mem_cornerSet_old hC (Nat.zero_le n)
  have hn1 : θ n < 1 := h.apply_last_lt_one
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ e < min (min δ (1 - θ n)) (1 / 2) :=
    exists_between (lt_min (lt_min hδ (by linarith)) (by norm_num))
  simp only [lt_min_iff] at he
  refine hS.subset_component ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (continuous_strip W).continuousOn) ?_ s.zero_mem (x := strip W (-e, -e)) ?_ ?_
  · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    refine (strip_mem_offCurves_old W hS.straight hS.annulus_zero hS.disc (p := (t, y))
      ⟨by linarith [hy.1], by linarith [hy.2]⟩).2 ⟨hy.2.ne, fun i e' => ?_, ?_⟩
    · have a1 : (-1 : ℝ) < i := by simp only at e'; linarith [ht.2]
      have a2 : (i : ℝ) < 0 := by simp only at e'; linarith [ht.1, h.margins.2.2.2.2.2.2.1]
      norm_cast at a1 a2
      omega
    · exact h.notMem_fibres 0 (.inl ⟨n, le_rfl, by simp [h.succ_last, ht.1, ht.2]⟩)
  · refine ⟨(1 - e, -e), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    rw [← strip_add_int W (-e, -e) 1]
    congr 1
    simp
    ring
  · have := hcorner (-e, -e) 2 (by simp [h.zero, abs_of_pos he0, he.1.1])
      (by simp [h.zero, quarter, he0, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide])
    rwa [s.pt_zero, s.dir_zero, show (2 : ZMod 4) + 2 = 0 from rfl] at this

variable (hRP : (s.pt R, s.dir R) ∈ P)
include hRP

/-- The cell at the tip is in the old region of the base point. -/
theorem strip_tip_subset :
    strip W '' (Ioo (θ R) (θ (R + 1)) ×ˢ Ioo 0 1) ⊆
      connectedComponentIn (offCurves (C ∩ U) a b l) z₀ := by
  have h := hS.knots
  obtain ⟨δ, hδ, hcorner⟩ := hS.strip_mem_cornerSet_old hC hS.le
  have hd := h.apply_lt (Nat.lt_succ_self R) (Nat.succ_le_succ hS.le)
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ e < min (min δ (θ (R + 1) - θ R)) 1 :=
    exists_between (lt_min (lt_min hδ (sub_pos.2 hd)) one_pos)
  simp only [lt_min_iff] at he
  refine hS.subset_component ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (continuous_strip W).continuousOn) ?_ hRP (x := strip W (θ R + e, e)) ?_ ?_
  · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    refine (strip_mem_offCurves_old W hS.straight hS.annulus_zero hS.disc (p := (t, y))
      ⟨by linarith [hy.1], hy.2.le⟩).2 ⟨hy.1.ne', fun i e' => ?_, ?_⟩
    · obtain ⟨-, t1⟩ := h.mem_Icc (Nat.succ_le_succ hS.le)
      have a1 : (-1 : ℝ) < i := by simp only at e'; linarith [ht.2]
      have a2 : (i : ℝ) < 0 := by
        simp only at e'
        linarith [ht.1, h.margins.2.2.2.2.2.2.2.1]
      norm_cast at a1 a2
      omega
    · exact h.notMem_fibres 0 (.inl ⟨R, hS.le, by simpa using ht⟩)
  · exact ⟨(θ R + e, e), ⟨⟨by linarith, by linarith⟩, he0, he.2⟩, rfl⟩
  · simpa using hcorner (θ R + e, e) 0 (by simp [abs_of_pos he0, he.1.1]) (by simp [quarter, he0])

/-- The stretch sends only the old region of the base point into the new one. -/
theorem stretchMap_mem_baseFace_iff {x : M} (hx : x ∈ offCurves (C ∩ U) a b l) :
    stretchMap W n R θ x ∈ baseFace W n R θ (offCurves (C ∩ U) a b l) z₀ ↔
      x ∈ connectedComponentIn (offCurves (C ∩ U) a b l) z₀ := by
  refine ⟨fun h => ?_, fun h => .inl ⟨x, h, rfl⟩⟩
  rcases h with ⟨y, hy, e⟩ | h
  · exact injOn_stretchMap W hS.knots hS.straight hS.annulus_zero hS.disc
      (connectedComponentIn_subset _ _ hy) hx e ▸ hy
  · obtain ⟨S, hS', hxS⟩ := mem_iUnion₂.1 h
    rcases stretchMap_mem_basePart W hS.knots hS.straight hS.annulus_zero hS.disc hx hS' hxS
      with q | q
    exacts [hS.strip_below_subset hC q, hS.strip_tip_subset hC hRP q]

/-- The new region of the base point is open, connected and off the new curves. -/
theorem baseFace_spec :
    IsPreconnected (baseFace W n R θ (offCurves (C ∩ U) a b l) z₀) ∧
      baseFace W n R θ (offCurves (C ∩ U) a b l) z₀ ⊆
        offCurves (C ∩ U) a b (movedLoops W hS.knots l) ∧
      IsOpen ((↑) ⁻¹' baseFace W n R θ (offCurves (C ∩ U) a b l) z₀ : Set ↥(C ∩ U)) := by
  have h := hS.knots
  set X := offCurves (C ∩ U) a b l
  set A := stretchMap W n R θ '' connectedComponentIn X z₀
  have hA : IsPreconnected A := isPreconnected_connectedComponentIn.image _
    (hS.continuousOn_stretchMap_off.mono (connectedComponentIn_subset _ _))
  have hpart : ∀ S ∈ baseParts n R θ,
      IsPreconnected (A ∪ strip W '' S) := fun S hS' => by
    have hS0 := (h.baseParts_open hS').2.image _ (continuous_strip W).continuousOn
    rcases h.baseParts_meet hS' with ⟨⟨t, y⟩, hp, hy⟩ | ⟨p, hp, hp'⟩
    · have hx : strip W (t, y) ∈ strip W '' S := ⟨_, hp, rfl⟩
      simp only at hy
      have hy' := (h.baseParts_spec hS' hp).2.1
      have hfix := stretchMap_strip_of_neg W h (t := t) (y := y)
        ⟨by simp only at hy'; linarith [hy'.1], hy⟩
      have hX : strip W (t, y) ∈ X := by
        have hn := hS.strip_baseParts_subset hS' hx
        rw [strip_mem_offCurves_new W h hS.straight hS.annulus_zero hS.disc (p := (t, y))
          ⟨by simp only at hy'; linarith [hy'.1], hy'.2.le⟩] at hn
        obtain ⟨hl, hf⟩ := hn
        refine (strip_mem_offCurves_old W hS.straight hS.annulus_zero hS.disc (p := (t, y))
          ⟨by simp only at hy'; linarith [hy'.1], hy'.2.le⟩).2 ⟨hy.ne, ?_, hf⟩
        rw [h.mem_lowerCurves_of_outside (.inl hy)] at hl
        exact fun i q => hl ⟨i, q⟩
      refine hA.union (strip W (t, y)) ⟨_, ?_, hfix⟩ hx hS0
      exact (hS.stretchMap_mem_baseFace_iff hC hRP hX).1
        (.inr (mem_iUnion₂.2 ⟨S, hS', hfix.symm ▸ hx⟩))
    · obtain ⟨⟨ht, hy⟩, hs⟩ := h.unstretch_mem hS.le hp
      have he := (stretchMap_cell W h hS.le (t := (unstretch n R θ R p).1) ht hy).1
      rw [Prod.mk.eta, hs, ← strip_add_int W p 1, Int.cast_one] at he
      exact hA.union (strip W (p.1 + 1, p.2))
        ⟨_, hS.strip_tip_subset hC hRP ⟨_, ⟨ht, hy⟩, rfl⟩, he⟩ ⟨_, hp', rfl⟩ hS0
  refine ⟨?_, ?_, ?_⟩
  · have e : baseFace W n R θ X z₀ = A ∪ ⋃ S ∈ baseParts n R θ, strip W '' S := rfl
    obtain ⟨x, hx⟩ : A.Nonempty := ⟨_, z₀, mem_connectedComponentIn hS.base_mem, rfl⟩
    rw [e]
    refine isPreconnected_of_forall x fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨A, subset_union_left, hx, hy, hA⟩
    · obtain ⟨S, hS', hyS⟩ := mem_iUnion₂.1 hy
      exact ⟨A ∪ strip W '' S, union_subset_union_right _ (subset_biUnion_of_mem hS'), .inl hx,
        .inr hyS, hpart S hS'⟩
  · refine union_subset (image_subset_iff.2 fun x hx => ?_)
      (iUnion₂_subset fun S hS' => hS.strip_baseParts_subset hS')
    exact mapsTo_stretchMap W h hS.straight hS.annulus_zero hS.disc
      (connectedComponentIn_subset _ _ hx)
  · rw [baseFace, preimage_union, preimage_iUnion₂]
    refine (isOpen_preimage_stretchMap_image W h hS.straight hS.annulus_zero hS.disc
      (hS.isOpen_component z₀) (connectedComponentIn_subset _ _)).union
      (isOpen_biUnion fun S hS' => isOpen_preimage_strip_image W (h.baseParts_open hS').1
        fun p hp => ?_)
    obtain ⟨-, hy, -⟩ := h.baseParts_spec hS' hp
    exact ⟨trivial, by linarith [hy.1], hy.2⟩

/-- The faces are open, connected and off the new curves. -/
theorem isFace_spec {B : Set M} (hB : IsFace W n R θ (offCurves (C ∩ U) a b l) z₀ B) :
    IsPreconnected B ∧ B ⊆ offCurves (C ∩ U) a b (movedLoops W hS.knots l) ∧
      IsOpen ((↑) ⁻¹' B : Set ↥(C ∩ U)) := by
  rcases hB with rfl | ⟨S, hS', rfl⟩ | ⟨x, -, -, rfl⟩
  · exact hS.baseFace_spec hC hRP
  · exact ⟨(hS.knots.pieces_disc hS').2.1.image _ (continuous_strip W).continuousOn,
      hS.strip_piece_subset hS', hS.isOpen_strip_piece hS'⟩
  · exact ⟨isPreconnected_connectedComponentIn.image _
      (hS.continuousOn_stretchMap_off.mono (connectedComponentIn_subset _ _)),
      image_subset_iff.2 fun y hy => mapsTo_stretchMap W hS.knots hS.straight hS.annulus_zero
        hS.disc (connectedComponentIn_subset _ _ hy),
      isOpen_preimage_stretchMap_image W hS.knots hS.straight hS.annulus_zero hS.disc
        (hS.isOpen_component x) (connectedComponentIn_subset _ _)⟩

omit hC hRP in
theorem strip_piece_inj {S S' : Set (ℝ × ℝ)} (hS' : S ∈ pieces n R θ) {p : ℝ × ℝ} (hp : p ∈ S)
    {q : ℝ × ℝ} (hq : 0 < q.2 → q ∈ window) (hq' : q.2 ∈ Icc (-1 : ℝ) 1) (hqS : q ∈ S')
    (e : strip W p = strip W q) : p ∈ S' := by
  obtain ⟨hw, hy, -⟩ := hS.knots.pieces_spec hS' hp
  obtain ⟨ey, i, et⟩ := (strip_eq_strip_iff W ⟨by linarith [hw.1], hy.le⟩ hq').1 e
  have hi : i = 0 := eq_zero_of_mem_window (hq (ey ▸ hw.1)) (t := q.1) (by
    convert hw using 2
    · rw [et]
    · exact ey.symm)
  subst hi
  convert hqS using 1
  exact Prod.ext (by simp [et]) ey

/-- Two faces with a common point are equal. -/
theorem isFace_unique {B B' : Set M} (hB : IsFace W n R θ (offCurves (C ∩ U) a b l) z₀ B)
    (hB' : IsFace W n R θ (offCurves (C ∩ U) a b l) z₀ B') {y : M} (hy : y ∈ B) (hy' : y ∈ B') :
    B = B' := by
  have h := hS.knots
  set X := offCurves (C ∩ U) a b l
  have key1 : ∀ S ∈ pieces n R θ, ∀ x ∈ X, stretchMap W n R θ x ∉ strip W '' S :=
    fun S hS' x hx => stretchMap_notMem_piece W h hS.straight hS.annulus_zero hS.disc hx hS'
  have key2 : ∀ S ∈ pieces n R θ, ∀ p ∈ S, ∀ T ∈ baseParts n R θ, strip W p ∉ strip W '' T := by
    rintro S hS' p hp T hT ⟨q, hq, e⟩
    obtain ⟨hw, hyI, -⟩ := h.baseParts_spec hT hq
    exact disjoint_left.1 (h.disjoint_pieces_baseParts hS' hT) hp
      (hS.strip_piece_inj hS' hp hw ⟨by linarith [hyI.1], hyI.2.le⟩ hq e.symm)
  have key3 : ∀ S ∈ pieces n R θ, ∀ p ∈ S, strip W p ∉ baseFace W n R θ X z₀ := by
    rintro S hS' p hp (⟨x, hx, e⟩ | q)
    · exact key1 S hS' x (connectedComponentIn_subset _ _ hx) ⟨p, hp, e.symm⟩
    · obtain ⟨T, hT, q'⟩ := mem_iUnion₂.1 q
      exact key2 S hS' p hp T hT q'
  have key4 : ∀ x ∈ X, z₀ ∉ connectedComponentIn X x → ∀ x' ∈ connectedComponentIn X x,
      stretchMap W n R θ x' ∉ baseFace W n R θ X z₀ := by
    intro x hx hz x' hx' q
    have := (hS.stretchMap_mem_baseFace_iff hC hRP (connectedComponentIn_subset _ _ hx')).1 q
    refine hz ?_
    rw [connectedComponentIn_eq hx', ← connectedComponentIn_eq this]
    exact mem_connectedComponentIn hS.base_mem
  rcases hB with rfl | ⟨S, hS', rfl⟩ | ⟨x, hx, hz, rfl⟩ <;>
    rcases hB' with rfl | ⟨S', hS'', rfl⟩ | ⟨x', hx', hz', rfl⟩
  · rfl
  · obtain ⟨p, hp, rfl⟩ := hy'
    exact absurd hy (key3 S' hS'' p hp)
  · obtain ⟨u, hu, rfl⟩ := hy'
    exact absurd hy (key4 x' hx' hz' u hu)
  · obtain ⟨p, hp, rfl⟩ := hy
    exact absurd hy' (key3 S hS' p hp)
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq, e⟩ := hy'
    obtain ⟨hw, hyI, -⟩ := h.pieces_spec hS'' hq
    have hm : p ∈ S' := hS.strip_piece_inj hS' hp (fun _ => hw)
      ⟨by linarith [hw.1], hyI.le⟩ hq e.symm
    by_contra hne
    exact disjoint_left.1 (h.pairwise_disjoint_pieces hS' hS'' fun q => hne (q ▸ rfl)) hp hm
  · obtain ⟨u, hu, rfl⟩ := hy'
    exact absurd hy (key1 S hS' u (connectedComponentIn_subset _ _ hu))
  · obtain ⟨u, hu, rfl⟩ := hy
    exact absurd hy' (key4 x hx hz u hu)
  · obtain ⟨u, hu, rfl⟩ := hy
    exact absurd hy' (key1 S' hS'' u (connectedComponentIn_subset _ _ hu))
  · obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, e⟩ := hy'
    obtain rfl := injOn_stretchMap W h hS.straight hS.annulus_zero hS.disc
      (connectedComponentIn_subset _ _ hv) (connectedComponentIn_subset _ _ hu) e
    rw [connectedComponentIn_eq hu, connectedComponentIn_eq hv]

omit hC hRP in
/-- The faces cover. -/
theorem exists_isFace {y : M} (hy : y ∈ offCurves (C ∩ U) a b (movedLoops W hS.knots l)) :
    ∃ B, IsFace W n R θ (offCurves (C ∩ U) a b l) z₀ B ∧ y ∈ B := by
  rcases offCurves_cases W hS.knots hS.straight hS.annulus_zero hS.disc hy with
    ⟨x, hx, rfl⟩ | ⟨S, hS', q⟩ | ⟨S, hS', q⟩
  · obtain ⟨B, hB, hxB, -⟩ := exists_isFace_stretchMap W θ z₀ hx
    exact ⟨B, hB, hxB⟩
  · exact ⟨_, .inr (.inl ⟨S, hS', rfl⟩), q⟩
  · exact ⟨_, .inl rfl, .inr (mem_iUnion₂.2 ⟨S, hS', q⟩)⟩

/-- **The new regions.** -/
theorem region_eq {B : Set M} (hB : IsFace W n R θ (offCurves (C ∩ U) a b l) z₀ B) {y : M}
    (hy : y ∈ B) :
    connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y = B := by
  set X' := offCurves (C ∩ U) a b (movedLoops W hS.knots l)
  obtain ⟨hpre, hsub, hopen⟩ := hS.isFace_spec hC hRP hB
  refine Subset.antisymm ?_ (hpre.subset_connectedComponentIn hy hsub)
  set K := connectedComponentIn X' y
  obtain ⟨O, hO, hOB⟩ := isOpen_induced_iff.1 hopen
  have hrest : IsOpen ((↑) ⁻¹' ⋃ B' ∈ {B' | IsFace W n R θ (offCurves (C ∩ U) a b l) z₀ B' ∧
      B' ≠ B}, B' : Set ↥(C ∩ U)) := by
    rw [preimage_iUnion₂]
    exact isOpen_biUnion fun B' h' => (hS.isFace_spec hC hRP h'.1).2.2
  obtain ⟨O', hO', hOR⟩ := isOpen_induced_iff.1 hrest
  have hmem : ∀ x ∈ C ∩ U, (x ∈ O ↔ x ∈ B) ∧ (x ∈ O' ↔ ∃ B',
      IsFace W n R θ (offCurves (C ∩ U) a b l) z₀ B' ∧ B' ≠ B ∧ x ∈ B') := fun x hx => by
    have h1 := congrArg (fun s : Set ↥(C ∩ U) => (⟨x, hx⟩ : ↥(C ∩ U)) ∈ s) hOB
    have h2 := congrArg (fun s : Set ↥(C ∩ U) => (⟨x, hx⟩ : ↥(C ∩ U)) ∈ s) hOR
    simp only [mem_preimage, mem_iUnion, exists_prop, mem_ofPred_eq, eq_iff_iff, and_assoc] at h1 h2
    exact ⟨h1, h2⟩
  have hKX : K ⊆ X' := connectedComponentIn_subset _ _
  intro x hx
  by_contra hxB
  obtain ⟨B', hB', hxB'⟩ := hS.exists_isFace (hKX hx)
  obtain ⟨z, hzK, hz, hz'⟩ := isPreconnected_connectedComponentIn O O' hO hO'
    (fun v hv => by
      obtain ⟨B'', hB'', hvB''⟩ := hS.exists_isFace (hKX hv)
      by_cases e : B'' = B
      · exact .inl ((hmem v (hKX hv).1).1.2 (e ▸ hvB''))
      · exact .inr ((hmem v (hKX hv).1).2.2 ⟨B'', hB'', e, hvB''⟩))
    ⟨y, mem_connectedComponentIn (hsub hy), (hmem y (hsub hy).1).1.2 hy⟩
    ⟨x, hx, (hmem x (hKX hx).1).2.2 ⟨B', hB', fun e => hxB (e ▸ hxB'), hxB'⟩⟩
  obtain ⟨B'', hB'', hne, hzB''⟩ := (hmem z (hKX hzK).1).2.1 hz'
  exact hne (hS.isFace_unique hC hRP hB'' hB hzB'' ((hmem z (hKX hzK).1).1.1 hz))

/-- The new base point is in the new region of the base point. -/
theorem region_base :
    connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l))
      (stretchMap W n R θ z₀) = baseFace W n R θ (offCurves (C ∩ U) a b l) z₀ :=
  hS.region_eq hC hRP (.inl rfl) (.inl ⟨z₀, mem_connectedComponentIn hS.base_mem, rfl⟩)

/-- **The regions away from the base point are discs.** -/
theorem nonempty_homeomorph_region
    (hreg : ∀ x ∈ offCurves (C ∩ U) a b l,
      z₀ ∉ connectedComponentIn (offCurves (C ∩ U) a b l) x →
        Nonempty (connectedComponentIn (offCurves (C ∩ U) a b l) x ≃ₜ ball (0 : ℂ) 1))
    {y : M} (hy : y ∈ offCurves (C ∩ U) a b (movedLoops W hS.knots l))
    (hz : stretchMap W n R θ z₀ ∉
      connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y) :
    Nonempty (connectedComponentIn (offCurves (C ∩ U) a b (movedLoops W hS.knots l)) y ≃ₜ
      ball (0 : ℂ) 1) := by
  have h := hS.knots
  obtain ⟨B, hB, hyB⟩ := hS.exists_isFace hy
  rw [hS.region_eq hC hRP hB hyB] at hz ⊢
  rcases hB with rfl | ⟨S, hS', rfl⟩ | ⟨x, hx, hzx, rfl⟩
  · exact absurd (.inl ⟨z₀, mem_connectedComponentIn hS.base_mem, rfl⟩) hz
  · obtain ⟨hSo, -, ⟨e⟩⟩ := h.pieces_disc hS'
    obtain ⟨e'⟩ := nonempty_homeomorph_image (f := strip W) (S := C ∩ U) hSo
      (continuous_strip W).continuousOn
      (fun p hp q hq e => by
        obtain ⟨hw, hyq, -⟩ := h.pieces_spec hS' hq
        obtain ⟨ey, i, et⟩ := (strip_eq_strip_iff W ⟨by linarith [(h.pieces_spec hS' hp).1.1],
          (h.pieces_spec hS' hp).2.1.le⟩ ⟨by linarith [hw.1], hyq.le⟩).1 e
        have hi : i = 0 := eq_zero_of_mem_window hw (t := q.1) (by
          convert (h.pieces_spec hS' hp).1 using 2
          · rw [et]
          · exact ey.symm)
        subst hi
        exact Prod.ext (by simp [et]) ey)
      (fun p _ => strip_mem W p) fun V hV hVS => isOpen_preimage_strip_image W hV fun p hp =>
        ⟨trivial, by linarith [(h.pieces_spec hS' (hVS hp)).1.1],
          (h.pieces_spec hS' (hVS hp)).2.1⟩
    exact ⟨e'.symm.trans e⟩
  · obtain ⟨e⟩ := hreg x hx hzx
    set Q := connectedComponentIn (offCurves (C ∩ U) a b l) x
    have hQX : Q ⊆ offCurves (C ∩ U) a b l := connectedComponentIn_subset _ _
    have hmaps : MapsTo ((↑) : ↥(C ∩ U) → M) ((↑) ⁻¹' Q) (offCurves (C ∩ U) a b l) :=
      fun v hv => hQX hv
    obtain ⟨e'⟩ := nonempty_homeomorph_image
      (f := fun v : ↥(C ∩ U) => stretchMap W n R θ (v : M)) (A := (↑) ⁻¹' Q) (S := C ∩ U)
      (hS.isOpen_component x)
      (hS.continuousOn_stretchMap_off.comp continuous_subtype_val.continuousOn hmaps)
      (fun u hu v hv e => Subtype.ext (injOn_stretchMap W h hS.straight hS.annulus_zero hS.disc
        (hQX hu) (hQX hv) e))
      (fun v hv => (mapsTo_stretchMap W h hS.straight hS.annulus_zero hS.disc (hQX hv)).1)
      fun V hV hVQ => by
        rw [show (fun v : ↥(C ∩ U) => stretchMap W n R θ (v : M)) '' V =
          stretchMap W n R θ '' ((↑) '' V) from (image_image _ _ _).symm]
        refine isOpen_preimage_stretchMap_image W h hS.straight hS.annulus_zero hS.disc ?_
          (image_subset_iff.2 fun v hv => hQX (hVQ hv))
        rwa [preimage_image_eq _ Subtype.val_injective]
    have him : (fun v : ↥(C ∩ U) => stretchMap W n R θ (v : M)) '' ((↑) ⁻¹' Q) =
        stretchMap W n R θ '' Q := by
      rw [← image_image (stretchMap W n R θ), image_preimage_eq_of_subset
        fun v hv => Subtype.range_coe.superset (hQX hv).1]
    have eQ : Subtype.val '' (Subtype.val ⁻¹' Q : Set ↥(C ∩ U)) = Q :=
      image_preimage_eq_of_subset fun v hv => Subtype.range_coe.superset (hQX hv).1
    exact ⟨(Homeomorph.setCongr him).symm.trans (e'.symm.trans
      ((IsEmbedding.subtypeVal.homeomorphImage (Subtype.val ⁻¹' Q : Set ↥(C ∩ U))).trans
        ((Homeomorph.setCongr eQ).trans e)))⟩

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end
