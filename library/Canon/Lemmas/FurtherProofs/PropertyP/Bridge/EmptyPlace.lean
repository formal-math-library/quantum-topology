/-
Insertions in a neck whose angle extends over the space behind it.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckConnected

/-!
# Empty places

If the angle of a neck extends over a compact set behind the neck, then a copy of the surface can be
moved there and vanishes.  So insertions at copies of the surface count zero.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.number_eq_zero`: insertions at empty surfaces count zero.
* `FurtherProofs.PropertyP.IsInvariant.number_places_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The place without points. -/
def emptyPlace {G : Type} [Group G] {q : G → ℍ[ℝ]} (X : Piece G q) : Place X where
  region := ∅
  toFun := 0
  isOpen_region := isOpen_empty
  smul_mem _ _ h := h
  apply_smul _ _ _ := rfl
  contMDiffOn := contMDiffOn_const
  isCompact := by simp

/-- The time of a neck and the radius. -/
private theorem time_lt_iff {K : SurfaceNeck} {x : K.piece} {r : ℝ} :
    K.slab.time x < r ↔ ‖K.plane x‖ < Real.exp (2 * r - 1) := by
  rw [← Real.log_lt_iff_lt_exp (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x))]
  show (Real.log ‖K.plane x‖ + 1) / 2 < r ↔ _
  constructor <;> intro h <;> linarith

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)

include hn hX

/-- **Insertions at empty surfaces count zero.** -/
theorem IsInvariant.number_eq_zero {p : Place X.toPiece} (hp : p.zeros = ∅)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) : n X (p :: l) = 0 := by
  have h {r : Place X.toPiece} (hr : r.zeros = ∅) :=
    hn.partition (p₁ := emptyPlace _) (p₂ := emptyPlace _) hX
      (List.pairwise_cons.2 ⟨fun _ _ => hr ▸ disjoint_bot_left, hl⟩)
      ⟨disjoint_bot_left, empty_subset _, empty_subset _, fun _ h => h.elim, fun _ h => h.elim,
        hr ▸ empty_subset _⟩
  have h1 := h (r := emptyPlace _) (by simp [Place.zeros, emptyPlace])
  have h2 := h hp
  lia

omit hn

/-- A space with an end is not compact. -/
private theorem not_isCompact_univ : ¬ IsCompact (univ : Set X) := fun h => by
  let e (t : ℝ) : X := (X.ends ⟨0, hX.1⟩).toFun (t, 0)
  obtain ⟨x, -, hx⟩ := h.exists_isMaxOn ⟨e 0, trivial⟩
    X.isEndSystem.contMDiff.continuous.continuousOn
  have h1 : 0 < |X.time x| + 1 := by positivity
  have h2 := hx (mem_univ (e (|X.time x| + 1)))
  rw [mem_ofPred, X.isEndSystem.height _ _ _ h1] at h2
  linarith [le_abs_self (X.time x)]

variable {K : SurfaceNeck} {k : K.piece → X.toPiece} (hk : Piece.IsPart k) {W Z : Set X.toPiece}
  {Ω : X.toPiece → ℂ} (hW : IsOpen W) (hkW : range k ⊆ W) (hZ : IsCompact Z)
  (hWg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) (hWZ : W = Z ∪ k '' {x | ‖K.plane x‖ < 1})

include hk hW hkW hZ hWg hWZ in
/-- The beginning of the neck does not come near to the compact set behind it. -/
private theorem exists_time : ∃ r > 0, ∃ D : Set X.toPiece, IsOpen D ∧ Z ⊆ D ∧
    ∀ x, k x ∈ D → r ≤ K.slab.time x := by
  have : LocallyCompactSpace X.toPiece :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X.toPiece
  have hg (g : Fin 2 → ℤˣ) := (X.toPiece.isTwist.contMDiff_smul g).continuous
  obtain ⟨B₀, hB₀, hZB₀, hB₀W⟩ := exists_compact_between hZ hW (hWZ ▸ subset_union_left)
  let B : Set X.toPiece := ⋃ g : Fin 2 → ℤˣ, (g • ·) '' B₀
  have hB : IsCompact B := isCompact_iUnion fun g => hB₀.image (hg g)
  have hBW : B ⊆ W := iUnion_subset fun g => by
    rintro _ ⟨x, hx, rfl⟩
    exact hWg g x (hB₀W hx)
  have hBg (g : Fin 2 → ℤˣ) {x : X.toPiece} (hx : x ∈ B) : g • x ∈ B := by
    obtain ⟨g', y, hy, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨g * g', y, hy, mul_smul g g' y⟩
  have hZB : Z ⊆ interior B := hZB₀.trans (interior_mono fun x hx =>
    mem_iUnion.2 ⟨1, x, hx, one_smul _ x⟩)
  have hDg (g : Fin 2 → ℤˣ) : ∀ x ∈ interior B, g • x ∈ interior B := fun x hx =>
    interior_maximal (s := B) (t := (g⁻¹ • ·) ⁻¹' interior B)
      (fun y hy => by simpa using hBg g (interior_subset hy)) (isOpen_interior.preimage (hg g⁻¹))
      (by simpa using hx)
  have hF : IsCompact (k ⁻¹' (B \ interior B)) := by
    refine (hk.isOpenEmbedding.isInducing.isCompact_preimage_iff ?_).2 (hB.diff isOpen_interior)
    intro y hy
    have h1 : y ∈ Z ∪ k '' {x | ‖K.plane x‖ < 1} := hWZ ▸ hBW hy.1
    obtain ⟨x, -, hx⟩ := h1.resolve_left fun h => hy.2 (hZB h)
    exact ⟨x, hx⟩
  obtain ⟨r, hr, hr'⟩ := hF.exists_forall_le' (a := 0)
    (K.slab.contMDiffOn_time.continuousOn.mono (subset_univ _)) fun x _ => by
      have h1 := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x))).2
        (SurfaceNeck.base_mem x).1
      show 0 < (Real.log ‖K.plane x‖ + 1) / 2
      linarith
  refine ⟨r, hr, interior B, isOpen_interior, hZB, fun x hx => not_lt.1 fun hxr => ?_⟩
  have h1 (y : K.piece) (hy : K.slab.time y < r) : k y ∈ interior B :=
    SurfaceNeck.forall_mem ordConnected_Iio isOpen_Iio hk isOpen_interior hB.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hDg
      (fun z hz => or_iff_not_imp_left.2 fun h h' => (hr' z ⟨h', h⟩).not_gt (time_lt_iff.2 hz))
      ⟨x, time_lt_iff.1 hxr, hx⟩ (time_lt_iff.1 hy)
  have h2 := (K.slab.isCompact (b := 1 / 2) hr (by norm_num)).image hk.contMDiff.continuous
  have h3 : W = B ∪ k '' {y | y ∈ K.slab.region ∧ K.slab.time y ∈ Icc r (1 / 2)} := by
    refine (union_subset hBW ((image_subset_range _ _).trans hkW)).antisymm' ?_
    rw [hWZ]
    refine union_subset (hZB.trans (interior_subset.trans subset_union_left)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (lt_or_ge (K.slab.time y) r).imp (fun h => interior_subset (h1 y h)) fun h =>
      ⟨y, ⟨trivial, h, (time_lt_iff.2 (by simpa using hy)).le⟩, rfl⟩
  have h4 : IsCompact W := h3 ▸ hB.union h2
  exact not_isCompact_univ hX (hX.2 W ⟨h4.isClosed, hW⟩ hWg ⟨_, hkW ⟨x, rfl⟩⟩ ▸ h4)

include hn hk hW hkW hZ hWg hWZ in
/-- **Copies of the surface count zero** if the angle of the neck extends to `W`, that is, over the
compact set `Z` behind the neck. -/
theorem IsInvariant.number_places_eq_zero (hΩ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ Ω W)
    (hΩ1 : ∀ x ∈ W, ‖Ω x‖ = 1) (hΩg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, Ω (g • x) = Ω x)
    (hΩk : ∀ x, Ω (k x) = K.plane x / ‖K.plane x‖) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlW : ∀ p ∈ l, Disjoint p.zeros W) (m : ℕ) : n X (K.places hk (m + 1) ++ l) = 0 := by
  let S := K.slab.map hk
  let E : S.angles := ⟨_, K.isAngle_slab.map hk⟩
  let L := S.places 1 (List.replicate m E) ++ l
  let p₀ : Place X.toPiece := S.place (a := slotTime 0) (b := slotTime 1) E.2 (slot_mem one_pos)
  have hSl : S.IsFree l (slotTime 0) 1 := fun p hp x hx hxS =>
    (disjoint_left.1 (hlW p hp) hx (hkW (image_subset_range _ _ hxS))).elim
  have hL : IsSeparated (p₀ :: L) := Slab.isSeparated_places (k := 0) (w := E :: List.replicate m E)
    hl hSl
  show n X (p₀ :: L) = 0
  -- the step of the neck, extended by one
  let s : X.toPiece → ℝ :=
    Function.extend k (fun x => stepBetween (slotTime 0) (slotTime 1) (K.slab.time x)) 1
  have hsk (x : K.piece) : s (k x) = stepBetween (slotTime 0) (slotTime 1) (K.slab.time x) :=
    hk.injective.extend_apply _ _ x
  have hs1 {y : X.toPiece} (hy : y ∉ range k) : s y = 1 := Function.extend_apply' _ _ _ hy
  have hsg (g : Fin 2 → ℤˣ) (y : X.toPiece) : s (g • y) = s y := by
    by_cases hy : y ∈ range k
    · obtain ⟨x, rfl⟩ := hy
      rw [← hk.map_smul, hsk, hsk, K.slab.time_smul g trivial]
    · rw [hs1 hy, hs1 fun ⟨x, hx⟩ => hy ⟨g⁻¹ • x, by rw [hk.map_smul, hx, inv_smul_smul]⟩]
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ s W := fun y hy => by
    by_cases hyk : y ∈ range k
    · obtain ⟨x, rfl⟩ := hyk
      refine ((hk.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
      rw [show s ∘ k = _ from funext hsk]
      exact (contDiff_stepBetween.contMDiff.comp_contMDiffOn K.slab.contMDiffOn_time).contMDiffAt
        univ_mem
    · obtain ⟨r, hr, D, hD, hZD, h⟩ := exists_time hX hk hW hkW hZ hWg hWZ
      have h1 := (K.slab.isCompact hr (slotTime_mem 1).2).image hk.contMDiff.continuous
      have h2 : y ∈ D := hZD ((hWZ ▸ hy : y ∈ Z ∪ k '' {x | ‖K.plane x‖ < 1}).resolve_right
        fun ⟨x, _, hx⟩ => hyk ⟨x, hx⟩)
      refine (contMDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_).contMDiffWithinAt
      have h3 := h1.isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => hyk ⟨x, hx⟩
      filter_upwards [hD.mem_nhds h2, h3] with z hz hz'
      by_cases hzk : z ∈ range k
      · obtain ⟨x, rfl⟩ := hzk
        rw [hsk, stepBetween_of_ge (slotTime_lt one_pos)]
        exact (not_le.1 fun hx => hz' ⟨x, ⟨trivial, h x hz, hx⟩, rfl⟩).le
      · exact hs1 hzk
  -- the place in `W`, before and after the motion
  have hs' : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => (s y : ℂ)) W :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hs
  have hp₀ (x : K.piece) : p₀.toFun (k x) = s (k x) + (1 - s (k x)) * Ω (k x) := by
    rw [hsk, hΩk, show p₀.toFun (k x) = stepBetween _ _ (Function.extend k K.slab.time 0 (k x)) +
      (1 - stepBetween _ _ (Function.extend k K.slab.time 0 (k x))) *
        Function.extend k (fun x => K.plane x / ‖K.plane x‖) 0 (k x) from rfl,
      hk.injective.extend_apply, hk.injective.extend_apply]
  have hz (y : X.toPiece) : y ∈ W ∧ s y + (1 - s y) * Ω y = 0 ↔ y ∈ p₀.zeros := by
    by_cases hy : y ∈ range k
    · obtain ⟨x, rfl⟩ := hy
      rw [← hp₀]
      exact ⟨fun h => ⟨⟨x, trivial, rfl⟩, h.2⟩, fun h => ⟨hkW ⟨x, rfl⟩, h.2⟩⟩
    · exact ⟨fun h => by simp [hs1 hy] at h, fun h => (hy (image_subset_range _ _ h.1)).elim⟩
  have hΩ0 {y : X.toPiece} (hy : y ∈ W) : Ω y ≠ 0 := norm_ne_zero_iff.1 (hΩ1 y hy ▸ one_ne_zero)
  have hΩ0' : {y | y ∈ W ∧ Ω y = 0} = ∅ := eq_empty_of_forall_notMem fun y hy => hΩ0 hy.1 hy.2
  let p₁ : Place X.toPiece :=
    { region := W
      toFun y := s y + (1 - s y) * Ω y
      isOpen_region := hW
      smul_mem g y hy := hWg g y hy
      apply_smul g y hy := by rw [hsg, hΩg g y hy]
      contMDiffOn := hs'.add (contMDiffOn_complex_mul (contMDiffOn_const.sub hs') hΩ)
      isCompact := by
        rw [show {y | y ∈ W ∧ s y + (1 - s y) * Ω y = 0} = p₀.zeros from Set.ext hz]
        exact p₀.isCompact }
  let p₂ : Place X.toPiece :=
    { region := W
      toFun := Ω
      isOpen_region := hW
      smul_mem g y hy := hWg g y hy
      apply_smul g y hy := hΩg g y hy
      contMDiffOn := hΩ
      isCompact := hΩ0' ▸ isCompact_empty }
  have hL₁ : IsSeparated (p₁ :: L) := List.pairwise_cons.2
    ⟨fun p hp => (show p₁.zeros = p₀.zeros from Set.ext hz) ▸ List.rel_of_pairwise_cons hL hp,
      hL.of_cons⟩
  have hL₂ : IsSeparated (p₂ :: L) := List.pairwise_cons.2
    ⟨fun p hp => (show p₂.zeros = ∅ from hΩ0') ▸ disjoint_bot_left, hL.of_cons⟩
  have hm : p₁.IsMove p₂ := by
    let c (z : ℝ × X.toPiece) : ℝ := (1 - z.1) * s z.2
    let h (z : ℝ × X.toPiece) : ℂ := c z + (1 - c z) * Ω z.2
    have hc : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (fun z => (c z : ℂ)) (univ ×ˢ W) := by
      have h1 : ContDiff ℝ ∞ fun w : ℝ × ℝ => (((1 - w.1) * w.2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_fst).mul contDiff_snd)
      exact h1.contMDiff.comp_contMDiffOn
        (contMDiffOn_fst.prodMk_space (hs.comp contMDiffOn_snd fun _ hz => hz.2))
    have hh : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ h (univ ×ˢ W) :=
      hc.add (contMDiffOn_complex_mul (contMDiffOn_const.sub hc)
        (hΩ.comp contMDiffOn_snd fun _ hz => hz.2))
    refine ⟨W, h, 1, hW, hWg, ⟨(inter_self W).ge, union_subset (fun _ hy => hy.1) fun _ hy => hy.1⟩,
      hh, contMDiffOn_const, fun g y hy => ⟨rfl, fun t => ?_⟩,
      fun y hy => ⟨?_, one_ne_zero, ?_⟩, ?_⟩
    · simp only [h, c, hsg, hΩg g y hy]
    · simp [h, c, p₁]
    · simp [h, c, p₂]
    · have hZW : Z ⊆ W := hWZ ▸ subset_union_left
      have h1 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hZ
      have h2 : {z : ℝ × X.toPiece | z.1 ∈ Icc 0 1 ∧ z.2 ∈ W ∧ h z = 0} =
          (Icc (0 : ℝ) 1 ×ˢ Z) ∩ h ⁻¹' {0} := by
        refine Set.ext fun z => ⟨fun hz => ⟨⟨hz.1, ?_⟩, hz.2.2⟩,
          fun hz => ⟨hz.1.1, hZW hz.1.2, hz.2⟩⟩
        refine (hWZ ▸ hz.2.1 : z.2 ∈ Z ∪ k '' {x | ‖K.plane x‖ < 1}).resolve_right
          fun ⟨x, hx, hx'⟩ => ?_
        have h3 : K.slab.time x < slotTime 0 := time_lt_iff.2 (by simpa [slotTime] using hx)
        have h4 : s z.2 = 0 := by
          rw [← hx', hsk, stepBetween_of_le (slotTime_lt one_pos) h3.le]
        exact hΩ0 hz.2.1 (by simpa [h, c, h4] using hz.2.2)
      rw [h2]
      have h3 : ContinuousOn h (Icc 0 1 ×ˢ Z) :=
        hh.continuousOn.mono fun z hz => ⟨trivial, hZW hz.2⟩
      exact h1.of_isClosed_subset
        (h3.preimage_isClosed_of_isClosed h1.isClosed isClosed_singleton) inter_subset_left
  have e₁ := hn.partition (p₁ := p₀) (p₂ := emptyPlace _) hX hL₁
    ⟨disjoint_bot_right, (image_subset_range _ _).trans hkW, empty_subset _, by
      rintro _ ⟨x, -, rfl⟩
      exact hp₀ x, fun _ h => h.elim, fun y hy => .inl ((hz y).1 hy).1⟩
  have e₂ := hn.move hX hL₁ hL₂ hm
  have e₃ := hn.number_eq_zero hX (p := p₂) hΩ0' hL.of_cons
  have e₄ := hn.number_eq_zero hX (p := emptyPlace _) (by simp [Place.zeros, emptyPlace]) hL.of_cons
  lia

end FurtherProofs.PropertyP
