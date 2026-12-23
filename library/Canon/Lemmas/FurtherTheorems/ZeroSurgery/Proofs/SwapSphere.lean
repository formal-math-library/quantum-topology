/-
A sphere made of pieces of two crossing fibres contains a disc on one of them.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossNoSphere
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SwapBoundary
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.ChiBound

/-!
# Spheres in a swapped sheet

Of two crossing fibres of maps to the circle, neither with a sphere, the second is exchanged with
the first along a part of their double sum.  If the new surface has a sphere off the boundary, then
an innermost curve on it near the crossing bounds a disc in one of the two fibres.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsCrossingDisc`

## Main results

* `FurtherTheorems.ZeroSurgery.isClopen_fibre_of_far`
* `FurtherTheorems.ZeroSurgery.exists_isCrossingDisc_of_sphere`
-/

noncomputable section

open Set Filter Function Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)
open Canon Canon.Sutured Manifold3.JunkSwap

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {f g : C(M, Circle)} {r w δ : ℝ} {D : CrossingFlows f g r} {T : Set M}

/-- A disc off the boundary on a fibre of one of two maps, with its rim on that of the other. -/
structure IsCrossingDisc (f g : C(M, Circle)) (d : ℂ → M) : Prop where
  isDiscMap : IsDiscMap d
  rim : MapsTo d (sphere 0 1) (crossingSet f g)
  fibre : MapsTo d (closedBall 0 1) (f ⁻¹' {1}) ∨ MapsTo d (closedBall 0 1) (g ⁻¹' {1})
  interior : ∀ z ∈ closedBall 0 1, ¬ (𝓡∂ 3).IsBoundaryPoint (d z)

/-- A disc on the second fibre, with its rim at a small first phase and no point at a smaller one,
is extended to the crossing. -/
theorem exists_isCrossingDisc_of_far (D : CrossingFlows f g r) {e : planeDisc → M}
    (he : IsEmbedding e) {s : ℝ} (hs : s ≠ 0) (hsr : |s| < r) (hg : ∀ p, g (e p) = 1)
    (hf : ∀ p, |s| ≤ |phase f (e p)|) (hrim : ∀ p : planeDisc, ‖p.1‖ = 1 → phase f (e p) = s)
    (hint : ∀ p, ¬ (𝓡∂ 3).IsBoundaryPoint (e p)) : ∃ d, IsCrossingDisc f g d := by
  let ι := Complex.orthonormalBasisOneI.repr
  let m : ℂ → ℝ := fun z => max 1 ‖2 * z‖
  have hm1 : ∀ z, 1 ≤ m z := fun z => le_max_left _ _
  have hm0 : ∀ z, 0 < m z := fun z => one_pos.trans_le (hm1 z)
  have hmc : Continuous m := by fun_prop
  have hm2 : ∀ z ∈ closedBall (0 : ℂ) 1, m z ≤ 2 := fun z hz => max_le one_le_two (by
    rw [norm_mul, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hz])
  let p : ℂ → planeDisc := fun z => ⟨(m z)⁻¹ • ι (2 * z), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm0 z).le,
      inv_mul_le_iff₀ (hm0 z), mul_one, ι.norm_map]
    exact le_max_right _ _⟩
  have hpc : Continuous p := ((hmc.inv₀ fun z => (hm0 z).ne').smul
    (ι.continuous.comp (continuous_const.mul continuous_id))).subtype_mk _
  have hp1 : ∀ z, 1 < m z → ‖(p z).1‖ = 1 := fun z hz => by
    have h2 : m z = ‖2 * z‖ := max_eq_right ((lt_max_iff.1 hz).resolve_left (lt_irrefl _)).le
    show ‖(m z)⁻¹ • ι (2 * z)‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hm0 z).le, ι.norm_map, ← h2,
      inv_mul_cancel₀ (hm0 z).ne']
  have hpi : ∀ z z', m z = m z' → p z = p z' → z = z' := fun z z' h h' => by
    have h1 : (m z)⁻¹ • ι (2 * z) = (m z')⁻¹ • ι (2 * z') := congrArg Subtype.val h'
    rw [h] at h1
    exact mul_left_cancel₀ two_ne_zero (ι.injective
      ((smul_right_inj (inv_ne_zero (hm0 z').ne')).1 h1))
  let d : ℂ → M := fun z => D.left.flow (-(s * (m z - 1))) (e (p z))
  have hdc : Continuous d := D.left.continuous_flow.comp
    ((continuous_const.mul (hmc.sub continuous_const)).neg.prodMk (he.continuous.comp hpc))
  have hd1 : ∀ z, m z = 1 → d z = e (p z) := fun z hz => by
    simp only [d, hz, sub_self, mul_zero, neg_zero, D.left.flow_zero]
  have hlt : ∀ z ∈ closedBall (0 : ℂ) 1, |-(s * (m z - 1))| < r := fun z hz => by
    rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 (hm1 z))]
    exact (mul_le_of_le_one_right (abs_nonneg s) (by linarith [hm2 z hz])).trans_lt hsr
  have hd2 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 < m z →
      phase f (d z) = s * (2 - m z) := fun z hz h => by
    have h1 := hrim (p z) (hp1 z h)
    rw [D.left.phase_fst _ _ (by rwa [h1]) (hlt z hz), h1]
    ring
  have hdg : ∀ z ∈ closedBall (0 : ℂ) 1, g (d z) = 1 := fun z hz => by
    rcases (hm1 z).eq_or_lt with h | h
    · rw [hd1 z h.symm, hg]
    · have h1 := hrim (p z) (hp1 z h)
      have h2 : phase g (e (p z)) = 0 := Circle.phase_eq_zero_iff.2 (hg _)
      refine Circle.phase_eq_zero_iff.1
        (((D.left.phase_snd _ _ (by rwa [h1]) (hlt z hz)).2 ?_).trans h2)
      rw [h2, abs_zero]
      exact D.pos
  have habs : ∀ z ∈ closedBall (0 : ℂ) 1, 1 < m z → |phase f (d z)| < |s| := fun z hz h => by
    rw [hd2 z hz h, abs_mul, abs_of_nonneg (sub_nonneg.2 (hm2 z hz))]
    exact mul_lt_of_lt_one_right (abs_pos.2 hs) (by linarith)
  refine ⟨d, ⟨hdc.continuousOn, fun z hz z' hz' h => ?_⟩, fun z hz => ⟨?_, ?_⟩, Or.inr hdg,
    fun z _ hb => hint (p z) ?_⟩
  · rcases (hm1 z).eq_or_lt with h1 | h1 <;> rcases (hm1 z').eq_or_lt with h2 | h2
    · rw [hd1 z h1.symm, hd1 z' h2.symm] at h
      exact hpi z z' (h1.symm.trans h2) (he.injective h)
    · have h3 := habs z' hz' h2
      rw [← h, hd1 z h1.symm] at h3
      exact absurd h3 (hf _).not_gt
    · have h3 := habs z hz h1
      rw [h, hd1 z' h2.symm] at h3
      exact absurd h3 (hf _).not_gt
    · have h3 : m z = m z' := by
        have h4 := hd2 z hz h1
        rw [h, hd2 z' hz' h2] at h4
        linarith [mul_left_cancel₀ hs h4]
      refine hpi z z' h3 (he.injective ?_)
      have h4 := congrArg (D.left.flow (s * (m z - 1))) h
      simp only [d, h3, D.left.flow_apply_neg] at h4
      exact h4
  · have hz2 : m z = 2 := by
      simp only [m, norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.1 hz]
      norm_num
    refine Circle.phase_eq_zero_iff.1 ?_
    rw [hd2 z (sphere_subset_closedBall hz) (by rw [hz2]; exact one_lt_two), hz2]
    ring
  · exact hdg z (sphere_subset_closedBall hz)
  · have h := isBoundaryPoint_flow D.left (s * (m z - 1)) hb
    rwa [D.left.flow_apply_neg] at h

/-- The order of the maps does not matter. -/
theorem IsCrossingDisc.symm {d : ℂ → M} (h : IsCrossingDisc f g d) : IsCrossingDisc g f d :=
  ⟨h.isDiscMap, fun _ hz => (h.rim hz).symm, h.fibre.symm, h.interior⟩

/-- Off the half square about the crossing the swapped sheet is on one of the two sheets. -/
private theorem cases_of_far (h : IsPart D T w δ) {x : M} (hx : swapMap D T w δ x = 1)
    (hb : r / 2 ≤ max |phase f x| |phase g x|) :
    (g x = 1 ∧ r / 2 ≤ |phase f x|) ∨ (phase f x = δ ∧ r / 2 ≤ |phase g x|) := by
  have hr := D.pos
  have hhole : x ∈ hole f g δ w := fun ⟨h1, h2⟩ => by
    have h3 := abs_sub_abs_le_abs_sub (phase f x) δ
    rcases le_max_iff.1 hb with h4 | h4 <;> linarith [h.abs_shift, h.lt, h.pos]
  rcases h.swapMap_subset hx hhole with h1 | h1
  · refine Or.inl ⟨h1, (le_max_iff.1 hb).resolve_right fun h2 => ?_⟩
    rw [Circle.phase_eq_zero_iff.2 h1, abs_zero] at h2
    linarith
  · refine Or.inr ⟨h1, (le_max_iff.1 hb).resolve_left fun h2 => ?_⟩
    rw [h1, h.abs_shift] at h2
    linarith [h.lt, h.pos]

/-- A saturated set on the second sheet far from the crossing is open and closed in that sheet. -/
theorem isClopen_fibre_of_far (D : CrossingFlows f g r) {K : Set M}
    (h : IsSideSaturated D δ w K) (hfar : ∀ x ∈ K, g x = 1 ∧ r / 2 < |phase f x|) :
    IsClopen (Subtype.val ⁻¹' K : Set (g ⁻¹' {1})) := by
  have hs := h.isSheetPiece_sidePiece
  have he : sidePiece D K = K := Set.ext fun x => by
    constructor
    · rintro ⟨hx, hx'⟩
      rcases le_or_gt (r / 2) |phase f x| with h1 | h1
      · rwa [D.side_of_level hx.1 h1] at hx'
      · have h2 := (hfar _ hx').2
        have h0 : phase f x ≠ 0 := fun h0 => hx.2 (Circle.phase_eq_zero_iff.1 h0)
        have hu : |phase f x| < r := by linarith [D.pos]
        rw [side_eq_place D hx.1 h1 h0, (D.phase_place (D.foot_mem
          (mem_crossingBox_of_level D hx.1 hu)) (by rw [abs_arcEnd D]; linarith [D.pos])
            (by simpa using D.pos)).1, abs_arcEnd D] at h2
        exact absurd h2 (lt_irrefl _)
    · intro hx
      obtain ⟨h1, h2⟩ := hfar x hx
      refine ⟨⟨h1, fun h0 => ?_⟩, by rwa [D.side_of_level h1 h2.le]⟩
      rw [Circle.phase_eq_zero_iff.2 h0, abs_zero] at h2
      linarith [D.pos]
  rw [he] at hs
  refine hs.isClopen_of_endless (D := D) (fun s => eq_empty_of_forall_notMem fun c hc => ?_)
    fun x hx _ => hx
  have h2 := (hfar _ hc.2).2
  rw [(D.phase_place hc.1 (by rw [abs_arcEnd D]; linarith [D.pos]) (by simpa using D.pos)).1,
    abs_arcEnd D] at h2
  exact lt_irrefl _ h2

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A set without sphere components has no open and closed sphere. -/
private theorem SphereFree.false_of_isClopen {S K : Set M} (hS : SphereFree S) (hKS : K ⊆ S)
    (hK : IsClopen (Subtype.val ⁻¹' K : Set S))
    (E : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : False := by
  have : ConnectedSpace K := E.symm.surjective.connectedSpace E.symm.continuous
  obtain ⟨x, hx⟩ := (isConnected_iff_connectedSpace.2 ‹ConnectedSpace K›).nonempty
  refine (hS x (hKS hx)).false ((Homeomorph.setCongr (Subset.antisymm (fun y hy => ?_)
    ((isConnected_iff_connectedSpace.2 ‹_›).isPreconnected.subset_connectedComponentIn hx
      hKS))).trans E)
  exact (mem_iff_mem_of_isPreconnected hK isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (hKS hx)) hy).1 hx

/-- A connected part of the swapped sheet off the half square lies on one of the two sheets. -/
private theorem subset_of_far (h : IsPart D T w δ) {Z : Set M} (hZ : IsPreconnected Z)
    (hZS : ∀ x ∈ Z, swapMap D T w δ x = 1) (hb : ∀ x ∈ Z, r / 2 ≤ max |phase f x| |phase g x|) :
    (∀ x ∈ Z, g x = 1 ∧ r / 2 ≤ |phase f x|) ∨ ∀ x ∈ Z, phase f x = δ ∧ r / 2 ≤ |phase g x| := by
  have hr := D.pos
  have hδ : |δ| < 1 / 2 := by linarith [h.abs_shift, h.lt, h.pos, D.le]
  have hiff : ∀ x, f x = Circle.exp (2 * π * δ) ↔ phase f x = δ := fun x =>
    ⟨fun hx => Circle.phase_eq_of_exp hδ hx.symm, fun hx => by rw [← hx, Circle.exp_phase]⟩
  have hA : IsClosed {x | g x = 1 ∧ r / 2 ≤ |phase f x|} :=
    (isClosed_eq g.continuous continuous_const).inter
      (isClosed_le continuous_const (Circle.continuous_abs_phase f.continuous))
  have hB : IsClosed {x | f x = Circle.exp (2 * π * δ) ∧ r / 2 ≤ |phase g x|} :=
    (isClosed_eq f.continuous continuous_const).inter
      (isClosed_le continuous_const (Circle.continuous_abs_phase g.continuous))
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hZ _ _ hA hB (fun x hx =>
    (cases_of_far h (hZS x hx) (hb x hx)).imp id fun h' => ⟨(hiff x).2 h'.1, h'.2⟩) ?_).imp
      (fun h' x hx => h' hx) fun h' x hx => ⟨(hiff x).1 (h' hx).1, (h' hx).2⟩
  refine eq_empty_of_forall_notMem fun x ⟨_, h1, h2⟩ => ?_
  have h3 := h2.2
  rw [Circle.phase_eq_zero_iff.2 h1.1, abs_zero] at h3
  linarith

/-- The empty piece has weight zero. -/
private theorem hasPieceWeight_empty (D : CrossingFlows f g r) : HasPieceWeight D ∅ 0 := by
  have he : ∀ s, IsEmpty ↥(endSet D (∅ : Set M) s) := fun s =>
    (isEmpty_subtype _).2 fun c hc => hc.2
  have := he true
  have := he false
  have : IsEmpty ↥(∅ : Set M) := inferInstance
  exact ⟨0, 0, 0, hasEulerChar_of_isEmpty, hasEulerChar_of_isEmpty, hasEulerChar_of_isEmpty,
    by norm_num⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A sphere in the swapped sheet of two sheets without spheres meets the rim of the half square
about the crossing. -/
private theorem exists_max_phase_eq (h : IsPart D T w δ) (hfg : Circle.IsTransversePair f g)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hf : SphereFree (f ⁻¹' {1} : Set M))
    (hg : SphereFree (g ⁻¹' {1} : Set M)) {K : Set M}
    (hKS : K ⊆ {x | swapMap D T w δ x = 1})
    (hK : IsClopen (Subtype.val ⁻¹' K : Set {x | swapMap D T w δ x = 1}))
    (E : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ x ∈ K, max |phase f x| |phase g x| = r / 2 := by
  have hr := D.pos
  by_contra! hne
  have : ConnectedSpace K := E.symm.surjective.connectedSpace E.symm.continuous
  have hconn := isConnected_iff_connectedSpace.2 ‹ConnectedSpace K›
  have hsh := h.isSheeted_swap.of_isClopen h.isSmall hKS hK
  have hdr := h.abs_shift_lt
  have hb : Continuous fun x => max |phase f x| |phase g x| :=
    (Circle.continuous_abs_phase f.continuous).max (Circle.continuous_abs_phase g.continuous)
  by_cases hlow : ∃ x ∈ K, max |phase f x| |phase g x| < r / 2
  · -- inside the square there are no pieces
    obtain ⟨x, hx, hx'⟩ := hlow
    have hin : ∀ y ∈ K, max |phase f y| |phase g y| < r / 2 := fun y hy => by
      by_contra! hle
      obtain ⟨z, hz, hz'⟩ := (hconn.isPreconnected.image _ hb.continuousOn).ordConnected.out
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨hx'.le, hle⟩
      exact hne z hz hz'
    obtain ⟨p, mX, mY, hp, hmX, hmY, hsum⟩ := h.exists_weights_swap hfg o hKS hK
    have hX : sidePiece D K = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨-, h2, -⟩ := side_far D hy.1.1 fun h0 => hy.1.2 (Circle.phase_eq_zero_iff.1 h0)
      exact ((le_max_left _ _).trans_lt (hin _ hy.2)).not_ge h2
    have hY : sidePiece D.symm (shiftMap D δ ⁻¹' K) = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨h1, h2, -⟩ := side_far D.symm hy.1.1 fun h0 =>
        hy.1.2 (Circle.phase_eq_zero_iff.1 h0)
      have h3 := (le_max_right _ _).trans_lt (hin _ hy.2)
      obtain ⟨-, h4, h5⟩ := phase_shiftMap D hdr h1
      rw [h5 (h4.1 (by linarith))] at h3
      exact h3.not_ge h2
    rw [hX] at hmX
    rw [hY] at hmY
    have h1 := hmX.unique (hasPieceWeight_empty D)
    have h2 := hmY.unique (hasPieceWeight_empty D.symm)
    have h3 := hp.unique (hasEulerChar_spaceSphere.of_homeomorph E.symm)
    omega
  · push Not at hlow
    rcases subset_of_far h hconn.isPreconnected hKS hlow with h1 | h1
    · refine SphereFree.false_of_isClopen hg (fun x hx => (h1 x hx).1) (isClopen_fibre_of_far D
        hsh.fst fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.lt_of_ne fun e => ?_⟩) E
      refine hne x hx ?_
      rw [Circle.phase_eq_zero_iff.2 (h1 x hx).1, abs_zero, max_eq_left (abs_nonneg _), e]
    · have h2 : ∀ y ∈ shiftMap D δ ⁻¹' K, f y = 1 ∧ r / 2 < |phase g y| := fun y hy => by
        obtain ⟨h3, h4⟩ := h1 _ hy
        have h5 := eq_one_of_phase_shiftMap D hdr h3
        obtain ⟨-, h6, h7⟩ := phase_shiftMap D hdr h5
        refine ⟨h5, ?_⟩
        rcases lt_or_ge |phase g y| r with h8 | h8
        · rw [h7 h8] at h4
          refine h4.lt_of_ne fun e => hne _ hy ?_
          rw [h3, h7 h8, ← e, h.abs_shift, max_eq_right]
          linarith [h.lt, h.pos]
        · linarith
      refine SphereFree.false_of_isClopen hf (fun x hx => (h2 x hx).1)
        (isClopen_fibre_of_far D.symm hsh.snd h2)
        (((shiftMap D δ).image (shiftMap D δ ⁻¹' K)).trans ((Homeomorph.setCongr
          (image_preimage_eq K (shiftMap D δ).surjective)).trans E))

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Over a component of the crossing a saturated set contains the end of the axis everywhere or
nowhere. -/
private theorem place_mem_iff (D : CrossingFlows f g r) {K : Set M} (h : IsSideSaturated D δ w K)
    (k : Bool) {C : Set M} (hC : IsPreconnected C) (hCS : C ⊆ crossingSet f g) {a b : M}
    (ha : a ∈ C) (hb : b ∈ C) :
    D.place a (arcEnd r k, 0) ∈ K ↔ D.place b (arcEnd r k, 0) ∈ K := by
  have hr := D.pos
  have hp := h.isSheetPiece_sidePiece
  have hmem : ∀ c ∈ C, c ∈ endSet D (sidePiece D K) k ↔ D.place c (arcEnd r k, 0) ∈ K := by
    intro c hc
    have hs := D.side_place (hCS hc) (abs_arcEnd D k)
    refine ⟨fun h' => hs ▸ h'.2.2, fun h' => ⟨hCS hc, ⟨?_, fun h0 => ?_⟩, ?_⟩⟩
    · exact Circle.phase_eq_zero_iff.1 (D.phase_place (hCS hc) (q := (arcEnd r k, 0))
        (by rw [abs_arcEnd D]; linarith) (by simpa using hr)).2
    · have h1 := (D.phase_place (hCS hc) (q := (arcEnd r k, 0))
        (by rw [abs_arcEnd D]; linarith) (by simpa using hr)).1
      rw [Circle.phase_eq_zero_iff.2 h0] at h1
      have h2 := abs_arcEnd D k
      rw [show arcEnd r k = 0 from h1.symm, abs_zero] at h2
      linarith
    · rwa [hs]
  rw [← hmem a ha, ← hmem b hb]
  exact mem_iff_mem_of_isPreconnected (hp.isCrossingPart_endSet D k).isClopen hC hCS ha hb

/-- **A sphere made of pieces of two fibres without spheres gives a disc** on one of them. -/
theorem exists_isCrossingDisc_of_sphere (h : IsPart D T w δ) (hfg : Circle.IsTransversePair f g)
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (hcirc : ∀ c : crossingSet f g, (∀ y ∈ connectedComponent c, ¬ (𝓡∂ 3).IsBoundaryPoint (y : M)) →
      Nonempty (connectedComponent c ≃ₜ Circle))
    (hf : SphereFree (f ⁻¹' {1} : Set M)) (hg : SphereFree (g ⁻¹' {1} : Set M)) {K : Set M}
    (hKS : K ⊆ {x | swapMap D T w δ x = 1})
    (hK : IsClopen (Subtype.val ⁻¹' K : Set {x | swapMap D T w δ x = 1}))
    (E : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hint : ∀ x ∈ K, ¬ (𝓡∂ 3).IsBoundaryPoint x) : ∃ d, IsCrossingDisc f g d := by
  classical
  have hr := D.pos
  have hdr := h.abs_shift_lt
  have hsh := h.isSheeted_swap.of_isClopen h.isSmall hKS hK
  have hδ2 : |δ| < r / 2 := by linarith [h.abs_shift, h.lt, h.pos]
  have hend : ∀ k, |arcEnd r k| < r := fun k => by rw [abs_arcEnd D]; linarith
  set S := crossingSet f g
  let pt : Bool × Bool → ℝ × ℝ := fun i => if i.1 then (arcEnd r i.2, 0) else (δ, arcEnd r i.2)
  have hpt : ∀ i, |(pt i).1| < r ∧ |(pt i).2| < r ∧ max |(pt i).1| |(pt i).2| = r / 2 := by
    rintro ⟨_ | _, k⟩
    · exact ⟨hdr, hend k, (max_eq_right ((abs_arcEnd D k).symm ▸ hδ2.le)).trans (abs_arcEnd D k)⟩
    · exact ⟨hend k, by simpa [pt] using hr, by
        simpa [pt, abs_arcEnd D] using (half_pos hr).le⟩
  let q : Bool × Bool → M → M := fun i c => D.place c (pt i)
  have hphase : ∀ i, ∀ c ∈ S, phase f (q i c) = (pt i).1 ∧ phase g (q i c) = (pt i).2 :=
    fun i c hc => D.phase_place hc (hpt i).1 (hpt i).2.1
  have hfoot : ∀ i, ∀ c ∈ S, D.foot (q i c) = c := fun i c hc =>
    D.foot_place hc (hpt i).1 (hpt i).2.1
  have hqc : ∀ i, Continuous (q i) := fun i =>
    D.continuous_place.comp (continuous_id.prodMk continuous_const)
  have hconst : ∀ i, ∀ c ∈ S, q i c ∈ K → ∀ c' ∈ connectedComponentIn S c, q i c' ∈ K := by
    rintro ⟨_ | _, k⟩ c hc hq c' hc'
    · have e1 : ∀ y, shiftMap D δ (D.symm.place y (arcEnd r k, 0)) = q (false, k) y := fun y => by
        show D.left.flow δ (D.right.flow (arcEnd r k) (D.left.flow 0 y)) = _
        rw [D.left.flow_zero]
        rfl
      have h1 := place_mem_iff D.symm hsh.snd k isPreconnected_connectedComponentIn
        (fun y hy => (connectedComponentIn_subset S c hy).symm) (mem_connectedComponentIn hc) hc'
      rw [mem_preimage, mem_preimage, e1, e1] at h1
      exact h1.1 hq
    · exact (place_mem_iff D hsh.fst k isPreconnected_connectedComponentIn
        (connectedComponentIn_subset S c) (mem_connectedComponentIn hc) hc').1 hq
  have hring : ∀ x ∈ K, max |phase f x| |phase g x| = r / 2 → ∃ i, ∃ c ∈ S, x = q i c := by
    intro x hx hb
    have hbox : x ∈ crossingBox f g r :=
      ⟨(le_max_left _ _).trans_lt (by linarith), (le_max_right _ _).trans_lt (by linarith)⟩
    have hsgn : ∀ t : ℝ, |t| = r / 2 → ∃ k, t = arcEnd r k := fun t ht =>
      (abs_eq (by linarith)).1 ht |>.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    rcases cases_of_far h (hKS hx) hb.ge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k, hk⟩ := hsgn _ (le_antisymm (hb ▸ le_max_left _ _) h2)
      refine ⟨(true, k), D.foot x, D.foot_mem hbox, ?_⟩
      show x = D.place (D.foot x) (arcEnd r k, 0)
      rw [← hk, ← Circle.phase_eq_zero_iff.2 h1, D.place_foot]
    · obtain ⟨k, hk⟩ := hsgn _ (le_antisymm (hb ▸ le_max_right _ _) h2)
      refine ⟨(false, k), D.foot x, D.foot_mem hbox, ?_⟩
      show x = D.place (D.foot x) (δ, arcEnd r k)
      rw [← hk, ← h1, D.place_foot]
  have hbd : ∀ i c, (𝓡∂ 3).IsBoundaryPoint c → (𝓡∂ 3).IsBoundaryPoint (q i c) := fun i c hc =>
    isBoundaryPoint_flow D.left _ (isBoundaryPoint_flow D.right _ hc)
  -- the curves
  obtain ⟨e, he, heK, ⟨i, c₀, hc₀, hq₀, hrim⟩, hein⟩ := exists_disc_avoiding_circles E
    (F := {Z | ∃ i, ∃ c ∈ S, q i c ∈ K ∧ q i '' connectedComponentIn S c = Z}) (by
      have := finite_connectedComponents_crossingSet D
      refine (finite_range fun p : (Bool × Bool) × ConnectedComponents S =>
        q p.1 '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {p.2}))).subset ?_
      rintro _ ⟨i, c, hc, -, rfl⟩
      exact ⟨(i, ConnectedComponents.mk ⟨c, hc⟩), by
        simp only [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hc]⟩) (by
      obtain ⟨x, hx, hx'⟩ := exists_max_phase_eq h hfg o hf hg hKS hK E
      obtain ⟨i, c, hc, rfl⟩ := hring x hx hx'
      exact ⟨_, i, c, hc, hx, rfl⟩) (by
      rintro _ ⟨i, c, hc, hq, rfl⟩
      obtain ⟨ec⟩ := hcirc ⟨c, hc⟩ fun y hy hb => hint _ (hconst i c hc hq y (by
        rw [connectedComponentIn_eq_image hc]
        exact mem_image_of_mem _ hy)) (hbd i _ hb)
      refine ⟨fun u => q i (ec.symm u).1, (hqc i).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp ec.symm.continuous)), fun a b hab => ec.symm.injective
          (Subtype.ext (Subtype.ext ?_)), ?_⟩
      · rw [← hfoot i _ (ec.symm a).1.2, ← hfoot i _ (ec.symm b).1.2]
        exact congrArg D.foot hab
      · rw [connectedComponentIn_eq_image hc]
        ext y
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨_, ⟨_, (ec.symm u).2, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨ec ⟨z, hz⟩, by simp⟩) (by
      rintro _ ⟨i, c, hc, hq, rfl⟩ _ ⟨c', hc', rfl⟩
      exact hconst i c hc hq c' hc') (by
      rintro _ ⟨i, c, hc, -, rfl⟩ _ ⟨j, d, hd, -, rfl⟩ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have haS := connectedComponentIn_subset _ _ ha
      have hbS := connectedComponentIn_subset _ _ hb
      have h1 : b = a := by rw [← hfoot i a haS, ← hfoot j b hbS, hab]
      subst h1
      refine hne ?_
      have h2 : q i = q j := funext fun y => by
        show D.place y (pt i) = D.place y (pt j)
        rw [show pt i = pt j from Prod.ext ((hphase i b haS).1.symm.trans
          (hab ▸ (hphase j b haS).1)) ((hphase i b haS).2.symm.trans (hab ▸ (hphase j b haS).2))]
      rw [h2]
      show q j '' _ = q j '' _
      rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb])
  have hb : Continuous fun x => max |phase f x| |phase g x| :=
    (Circle.continuous_abs_phase f.continuous).max (Circle.continuous_abs_phase g.continuous)
  have hrim' : ∀ p : planeDisc, ‖p.1‖ = 1 → ∃ c ∈ connectedComponentIn S c₀, q i c = e p :=
    fun p hp => hrim.ge (mem_image_of_mem e hp)
  have hbrim : ∀ p : planeDisc, ‖p.1‖ = 1 → max |phase f (e p)| |phase g (e p)| = r / 2 :=
    fun p hp => by
      obtain ⟨c, hc, hce⟩ := hrim' p hp
      obtain ⟨h1, h2⟩ := hphase i c (connectedComponentIn_subset _ _ hc)
      rw [← hce, h1, h2, (hpt i).2.2]
  have hbin : ∀ p : planeDisc, ‖p.1‖ < 1 → max |phase f (e p)| |phase g (e p)| ≠ r / 2 :=
    fun p hp h0 => by
      obtain ⟨j, c, hc, hce⟩ := hring _ (heK (mem_range_self p)) h0
      exact disjoint_left.1 (hein _ ⟨j, c, hc, hce ▸ heK (mem_range_self p), rfl⟩)
        ⟨c, mem_connectedComponentIn hc, hce.symm⟩ (mem_image_of_mem e hp)
  have : ConnectedSpace planeDisc := Subtype.connectedSpace
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, by simp⟩)
  have hW : IsPreconnected {p : planeDisc | ‖p.1‖ < 1} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [show Subtype.val '' {p : planeDisc | ‖p.1‖ < 1} = ball 0 1 from Set.ext fun x =>
      ⟨by rintro ⟨p, hp, rfl⟩; exact mem_ball_zero_iff.2 hp, fun hx =>
        ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩⟩]
    exact (convex_ball _ _).isPreconnected
  have hdich : (∀ p, max |phase f (e p)| |phase g (e p)| ≤ r / 2) ∨
      ∀ p, r / 2 ≤ max |phase f (e p)| |phase g (e p)| := by
    by_contra! hcon
    obtain ⟨⟨p, hp⟩, p', hp'⟩ := hcon
    have hin : ∀ p : planeDisc, max |phase f (e p)| |phase g (e p)| ≠ r / 2 → ‖p.1‖ < 1 :=
      fun p h0 => (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h1 => h0 (hbrim p h1)
    obtain ⟨z, hz, hz'⟩ := (hW.image _ (hb.comp he.continuous).continuousOn).ordConnected.out
      (mem_image_of_mem _ (hin p' hp'.ne)) (mem_image_of_mem _ (hin p hp.ne')) ⟨hp'.le, hp.le⟩
    exact hbin z hz hz'
  rcases hdich with hle | hge
  · -- inside the square the disc would retract to its rim
    exfalso
    have hbox : ∀ p, e p ∈ crossingBox f g r := fun p =>
      ⟨(le_max_left _ _).trans_lt ((hle p).trans_lt (by linarith)),
        (le_max_right _ _).trans_lt ((hle p).trans_lt (by linarith))⟩
    have hfc : Continuous fun p => D.foot (e p) :=
      D.continuousOn_foot.comp_continuous he.continuous hbox
    obtain ⟨p₀, hp₀, hep₀⟩ := hrim.le (mem_image_of_mem (q i) (mem_connectedComponentIn hc₀))
    have hcomp : ∀ p, D.foot (e p) ∈ connectedComponentIn S c₀ := fun p =>
      (isPreconnected_range hfc).subset_connectedComponentIn
        ⟨p₀, (congrArg D.foot hep₀).trans (hfoot i c₀ hc₀)⟩
        (by rintro _ ⟨p, rfl⟩; exact D.foot_mem (hbox p)) (mem_range_self p)
    choose R hR1 hR using fun p => hrim.le (mem_image_of_mem (q i) (hcomp p))
    have hRc : Continuous R := he.isInducing.continuous_iff.2 (by
      rw [show e ∘ R = fun p => q i (D.foot (e p)) from funext hR]
      exact (hqc i).comp hfc)
    refine Brouwer.not_exists_retraction (E := EuclideanSpace ℝ (Fin 2))
      (r := fun x => if hx : x ∈ closedBall 0 1 then (R ⟨x, hx⟩).1 else 0) ?_ (fun x hx => ?_)
      fun x hx => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp hRc).congr fun x => by
        rw [domRestrict_apply, dif_pos x.2]
        rfl
    · rw [dif_pos (mem_closedBall_zero_iff.2 hx)]
      exact hR1 _
    · rw [dif_pos (mem_closedBall_zero_iff.2 hx.le)]
      obtain ⟨c, hc, hce⟩ := hrim' ⟨x, mem_closedBall_zero_iff.2 hx.le⟩ hx
      refine congrArg Subtype.val (he.injective ((hR _).trans ?_) :
        R ⟨x, mem_closedBall_zero_iff.2 hx.le⟩ = ⟨x, mem_closedBall_zero_iff.2 hx.le⟩)
      rw [← hce, hfoot i c (connectedComponentIn_subset _ _ hc)]
  · -- outside it lies on one sheet
    have hoff : ∀ p, ¬ (𝓡∂ 3).IsBoundaryPoint (e p) := fun p => hint _ (heK (mem_range_self p))
    have hpt' : ∀ p : planeDisc, ‖p.1‖ = 1 → phase f (e p) = (pt i).1 ∧ phase g (e p) = (pt i).2 :=
      fun p hp => by
        obtain ⟨c, hc, hce⟩ := hrim' p hp
        exact hce ▸ hphase i c (connectedComponentIn_subset _ _ hc)
    have hend0 : ∀ k, arcEnd r k ≠ 0 := fun k h0 => by
      have := abs_arcEnd D k
      rw [h0, abs_zero] at this
      linarith
    obtain ⟨p₀, hp₀, -⟩ := hrim.le (mem_image_of_mem (q i) (mem_connectedComponentIn hc₀))
    obtain ⟨j, k⟩ := i
    rcases subset_of_far h (isPreconnected_range he.continuous)
      (by rintro _ ⟨p, rfl⟩; exact hKS (heK (mem_range_self p)))
      (by rintro _ ⟨p, rfl⟩; exact hge p) with h1 | h1
    · cases j
      · refine absurd ?_ (hend0 k)
        rw [← Circle.phase_eq_zero_iff.2 (h1 _ (mem_range_self p₀)).1]
        exact (hpt' p₀ hp₀).2.symm
      · exact exists_isCrossingDisc_of_far D he (hend0 k) (hend k)
          (fun p => (h1 _ (mem_range_self p)).1)
          (fun p => (abs_arcEnd D k).le.trans (h1 _ (mem_range_self p)).2)
          (fun p hp => (hpt' p hp).1) hoff
    · cases j
      · have h2 : ∀ p, f ((shiftMap D δ).symm (e p)) = 1 := fun p =>
          eq_one_of_phase_shiftMap D hdr
            (by rw [Homeomorph.apply_symm_apply]; exact (h1 _ (mem_range_self p)).1)
        have h3 : ∀ p, (|phase g (e p)| < r ↔ |phase g ((shiftMap D δ).symm (e p))| < r) ∧
            (|phase g ((shiftMap D δ).symm (e p))| < r →
              phase g (e p) = phase g ((shiftMap D δ).symm (e p))) := fun p => by
          have h4 := (phase_shiftMap D hdr (h2 p)).2
          rwa [Homeomorph.apply_symm_apply] at h4
        refine (exists_isCrossingDisc_of_far D.symm
          ((shiftMap D δ).symm.isEmbedding.comp he) (hend0 k) (hend k) h2 (fun p => ?_)
          (fun p hp => ?_) fun p hb => hoff p ?_).imp fun _ hd => hd.symm
        · rw [abs_arcEnd D]
          rcases lt_or_ge |phase g ((shiftMap D δ).symm (e p))| r with h4 | h4
          · rw [comp_apply, ← (h3 p).2 h4]
            exact (h1 _ (mem_range_self p)).2
          · exact (by linarith : r / 2 ≤ r).trans h4
        · have h4 := (hpt' p hp).2
          rw [comp_apply, ← (h3 p).2 ((h3 p).1.1 (by rw [h4]; exact hend k))]
          exact h4
        · have h4 := isBoundaryPoint_flow D.left δ hb
          rwa [show D.left.flow δ (((shiftMap D δ).symm ∘ e) p) = e p from
            (shiftMap D δ).apply_symm_apply (e p)] at h4
      · refine absurd ?_ h.shift_ne
        have h4 := (h1 _ (mem_range_self p₀)).2
        rw [(hpt' p₀ hp₀).2] at h4
        simp only [pt, if_true, abs_zero] at h4
        exact absurd h4 (by linarith)

end FurtherTheorems.ZeroSurgery

end
