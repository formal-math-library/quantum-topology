/-
The double of a page is a surface for the twist step.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Bands
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Positive
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.SlowStrip

/-!
# The surface of the twist step

On the double of a page the strips with their half turns back are positive bands, and the climbing
arcs with their half turns forward are the lower circles.  When a twist is removed from the book,
the band that crosses the annulus changes off the page.  This is the surface of the twist step.

## Main results

* `FurtherProofs.ContactClass.isTwistSurface`
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis
open FloerAnalysis.Surgery (graphCircle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The band lies over the open page of angle `π` where the sine is positive. -/
theorem turnBand_mem_page_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
    {ρ : M → ℂ} {κ : Type*} {δ : ℝ} {F : κ → ℝ × ℝ → M} {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : κ) (p : ℝ × ℝ) :
    turnBand (F i) K p ∈ {q | ρ q = -1} \ L.carrier ↔ 0 < Real.sin p.1 := by
  rcases turnBand_mem h hK i p with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact iff_of_false (fun hc => hc.2 h2) h1.not_gt
  · exact iff_of_true ⟨h3, h2⟩ h1
  · refine iff_of_false (fun hc => ?_) h1.not_gt
    have h4 := h3.symm.trans hc.1
    norm_num [Complex.ext_iff] at h4

/-- The circles at one height do not cut the page, if its arcs at this height cut it into a disc. -/
theorem isPreconnected_page {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
    {ρ : M → ℂ} {d : ℕ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) {θ : S → M} (hθ : IsEmbedding θ)
    (hθr : {q | ρ q = -1} \ L.carrier ⊆ range θ) {G : Fin d → ℝ × ℝ → S}
    (hG : ∀ i p, θ (G i p) = turnBand (F i) K p) {κ : ℝ}
    (hdisc : Nonempty (↥(({q | ρ q = -1} \ L.carrier) \ ⋃ i, slowArc (F i) κ 0 0) ≃ₜ
      Metric.ball (0 : ℂ) 1)) :
    IsPreconnected ({x | θ x ∈ {q | ρ q = -1} \ L.carrier} \ ⋃ i, range fun t => G i (t, κ)) := by
  obtain ⟨e⟩ := hdisc
  set D : Set M := ({q | ρ q = -1} \ L.carrier) \ ⋃ i, slowArc (F i) κ 0 0 with hD
  have hball : PreconnectedSpace (Metric.ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : ℂ) 1).isPreconnected
  have hDp : IsPreconnected D := by
    rw [← Subtype.range_coe (s := D), ← e.symm.surjective.range_comp]
    exact isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
  have hslow : ∀ x : ℝ, κ + 0 * (0 - x) = κ := fun x => by simp
  refine hθ.isInducing.isPreconnected_image.1 ?_
  convert hDp using 1
  ext q
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    refine ⟨hx, fun hq => hx' ?_⟩
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hq
    refine mem_iUnion.2 ⟨i, π * s, hθ.injective ?_⟩
    rw [← he, hG, (turnBand_pi_mul h hK i hs κ).1]
    simp only [hslow]
  · rintro ⟨hq, hq'⟩
    obtain ⟨x, rfl⟩ := hθr hq
    refine ⟨x, ⟨hq, fun hx => hq' ?_⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    have h1 : 0 < Real.sin t := (turnBand_mem_page_iff h hK i (t, κ)).1 (by rwa [← hG])
    refine mem_iUnion.2 ⟨i, _, (mem_box (t, κ)).1, ?_⟩
    simp only [hslow]
    rw [hG, turnBand, if_pos h1.le]

variable {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N} {δ : ℝ} {d : ℕ} {F : Fin d → ℝ × ℝ → M}
  {S X : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [TopologicalSpace X]
  [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} {C' : X × ℝ → N}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

omit [T2Space M] [CompactSpace X] [RiemannSurface S] in
/-- Only the band that crosses the annulus changes by the twist. -/
theorem IsPageBands.eq_of_ne (h : IsTurnedBook o T ρ H) (h' : IsTurnedBook o' T' ρ' H')
    (hA : IsTwistAnnulus o L ρ A) (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι)
    (hC : IsPageSurface o L ρ oX C) (hC' : ∀ y, Diag.level C' y = ι (Diag.level C y))
    (hF : IsStripSystem ρ T δ F) {i₀ : Fin d} {s₁ s₂ e : ℝ} {r : ℝ → ℝ}
    (hs : IsAnnulusStrip A F i₀ s₁ s₂ e r) {G₂ G₃ : Fin d → ℝ × ℝ → S}
    (hG₂ : IsPageBands C Φ F (H (-π)) G₂)
    (hG₃ : IsPageBands C' Φ (fun i => ι ∘ F i) (H' (-π)) G₃) {i : Fin d} (hi : i ≠ i₀) :
    G₃ i = G₂ i := funext fun p => by
  have h1 : ι (Diag.level C (Φ (G₃ i p))) = ι (Diag.level C (Φ (G₂ i p))) := by
    rw [← hC', hG₃.apply_eq, hG₂.apply_eq, hU.turnBand_upper h h' hA hF]
    split_ifs with h0
    · rfl
    · rw [turnBand, if_neg h0, annulusTwist_eq_self fun z h1 h2 h3 => hi (hs.eq_of_apply_eq i _
        (mem_box p) z h1 h2 h3.symm).1]
  have h2 : Φ (G₃ i p) = Φ (G₂ i p) := congrArg Prod.fst (hC.injective (hU.bijective.1 h1))
  exact Φ.injective h2

section Bands

variable {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {G : Fin d → ℝ × ℝ → S} (hF : IsStripSystem ρ T δ F)
  (hK : IsHalfTurn ρ T K) (hG : IsPageBands C Φ F K G)

include hF hK hG

omit [T2Space M] [CompactSpace X] in
/-- The bands on the double of a page are positive. -/
theorem IsPageBands.isPositiveAt (h : IsTurnedBook o T ρ H) (hC : IsPageSurface o L ρ oX C)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (i : Fin d) : Isotopy.IsPositiveAt (G i) 0 := by
  obtain ⟨j, t, c, k, hck, he⟩ := exists_turnBand_eq_tube hF hK i Real.sin_zero
  refine hC.isPositiveAt h.preservesOrientation h.angle_tube hoS hΦ (hG.isBand i)
    (j := j) (t := t) hck ?_
  have hcont : Continuous fun q : ℝ × ℝ => |q.1 - 0| := by fun_prop
  filter_upwards [hcont.tendsto 0 |>.eventually (Iio_mem_nhds (by
    simpa using mul_pos Real.pi_pos hF.pos))] with q hq
  rw [← sub_zero q.1]
  exact (hG.apply_eq i q).trans (he q hq)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] in
/-- The bands on the double of a page are disjoint. -/
theorem IsPageBands.eq_of_apply_eq {i j : Fin d} {p q : ℝ × ℝ} (he : G i p = G j q) : i = j :=
  (turnBand_injective hF hK (i := i) (j := j) (p := p) (q := q) (by
    rw [← hG.apply_eq, ← hG.apply_eq, he])).1

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] in
/-- The bands miss the points of the page off the middle halves of the strips. -/
theorem IsPageBands.apply_ne {z : S}
    (hz : Diag.level C (Φ z) ∈ ({q | ρ q = -1} \ L.carrier) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) (i : Fin d) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    G i p ≠ z := fun he => by
  refine hz.2 (mem_iUnion.2 ⟨i, _, ⟨(mem_box p).1, ?_⟩, ?_⟩)
  · obtain ⟨h1, h2⟩ := abs_lt.1 (abs_stripHeight_lt_half hp)
    exact ⟨by linarith, h2.le⟩
  · have h1 : 0 < Real.sin p.1 := (turnBand_mem_page_iff hF hK i p).1 (by
      rw [← hG.apply_eq, he]
      exact hz.1)
    rw [← he]
    exact ((hG.apply_eq i p).trans (if_pos h1.le)).symm

end Bands

/-- **The surface of the twist step.** -/
theorem isTwistSurface (h : IsTurnedBook o T ρ H) (h' : IsTurnedBook o' T' ρ' H')
    (hA : IsTwistAnnulus o L ρ A) (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι)
    (hC : IsPageSurface o L ρ oX C) (hC' : ∀ y, Diag.level C' y = ι (Diag.level C y))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hF : IsStripSystem ρ T δ F) {i₀ : Fin d} {s₁ s₂ e : ℝ} {r : ℝ → ℝ}
    (hs : IsAnnulusStrip A F i₀ s₁ s₂ e r) {G₁ G₂ G₃ : Fin d → ℝ × ℝ → S}
    (hG₁ : IsPageBands C Φ F (H π) G₁) (hG₂ : IsPageBands C Φ F (H (-π)) G₂)
    (hG₃ : IsPageBands C' Φ (fun i => ι ∘ F i) (H' (-π)) G₃) {κ : ℝ} (hκ : κ ∈ Ioo (1 / 8) (1 / 4))
    (hdisc : Nonempty (↥(({q | ρ q = -1} \ L.carrier) \ ⋃ i, slowArc (F i) κ 0 0) ≃ₜ
      Metric.ball (0 : ℂ) 1)) {z : S}
    (hz : Diag.level C (Φ z) ∈ ({q | ρ q = -1} \ L.carrier) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    IsTwistSurface (fun i => graphCircle (G₁ i) fun t => -Real.cos t / 2) G₂ (G₃ i₀)
      {x | Diag.level C (Φ x) ∈ {q | ρ q = -1} \ L.carrier} i₀ κ z := by
  have hp := Real.pi_pos
  have hH := h.isPageTurn
  have hK₁ : IsHalfTurn ρ T (H π) :=
    isHalfTurn_of_isPageTurn hH h.turn_tube (by simp [Circle.coe_exp])
  have hK₂ : IsHalfTurn ρ T (H (-π)) :=
    isHalfTurn_of_isPageTurn hH h.turn_tube (by simp [Circle.coe_exp])
  have hK₃ : IsHalfTurn ρ' T' (H' (-π)) :=
    isHalfTurn_of_isPageTurn h'.isPageTurn h'.turn_tube (by simp [Circle.coe_exp])
  have hF' := hU.isStripSystem h hA hF
  set θ : S → M := fun x => Diag.level C (Φ x) with hθd
  have hθ : IsEmbedding θ := hC.isEmbedding_level.comp Φ.toHomeomorph.isEmbedding
  have hθr : range θ = {q | q ∈ L.carrier ∨ ρ q = 1 ∨ ρ q = -1} :=
    (Φ.surjective.range_comp _).trans hC.range_level
  have hG₂θ : ∀ i p, θ (G₂ i p) = turnBand (F i) (H (-π)) p := hG₂.apply_eq
  have hG₁θ : ∀ i p, θ (G₁ i p) = turnBand (F i) (H π) p := hG₁.apply_eq
  have hG₃θ : ∀ i p, ι (θ (G₃ i p)) = turnBand (ι ∘ F i) (H' (-π)) p := fun i p =>
    (hC' _).symm.trans (hG₃.apply_eq i p)
  -- over the angles with positive sine the bands agree
  have h12 : ∀ i (p : ℝ × ℝ), 0 ≤ Real.sin p.1 → G₁ i p = G₂ i p := fun i p hp => by
    refine hθ.injective ?_
    rw [hG₁θ, hG₂θ, turnBand, turnBand, if_pos hp, if_pos hp]
  have h32 : ∀ i (p : ℝ × ℝ), 0 ≤ Real.sin p.1 → G₃ i p = G₂ i p := fun i p hp => by
    refine hθ.injective (hU.bijective.1 ?_)
    rw [hG₃θ, hG₂θ, hU.turnBand_upper h h' hA hF, if_pos hp]
  have h32' : ∀ i ≠ i₀, G₃ i = G₂ i := fun i hi =>
    IsPageBands.eq_of_ne h h' hA hU hC hC' hF hs hG₂ hG₃ hi
  have hmem₂ : ∀ i p, θ (G₂ i p) ∈ {q | ρ q = -1} \ L.carrier ↔ 0 < Real.sin p.1 := fun i p => by
    rw [hG₂θ]
    exact turnBand_mem_page_iff hF hK₂ i p
  have hmem₁ : ∀ i p, θ (G₁ i p) ∈ {q | ρ q = -1} \ L.carrier ↔ 0 < Real.sin p.1 := fun i p => by
    rw [hG₁θ]
    exact turnBand_mem_page_iff hF hK₁ i p
  have hmem₃ : ∀ i p, θ (G₃ i p) ∈ {q | ρ q = -1} \ L.carrier ↔ 0 < Real.sin p.1 := fun i p => by
    rw [← turnBand_mem_page_iff hF' hK₃ i p, ← hG₃θ]
    exact and_congr (Iff.of_eq (congrArg (· = -1) (hU.angle_apply _).symm))
      (not_congr hU.mem_carrier_iff.symm)
  have hlow : ∀ i t, graphCircle (G₁ i) (fun t => -Real.cos t / 2) (Circle.exp t) =
      G₁ i (t, -Real.cos t / 2) := fun i t =>
    Manifold.circleDescent_exp ((hG₁.isBand i).periodic_graph fun t => by simp) t
  refine
    { isOpen_page := ?_
      isBand := hG₂.isBand
      isPositiveAt := hG₂.isPositiveAt hF hK₂ h hC hoS hΦ
      eq_of_apply_eq := fun i j p q _ _ he => hG₂.eq_of_apply_eq hF hK₂ he
      mem_page_iff := fun i p _ => hmem₂ i p
      height_mem := hκ
      isPreconnected_page := ?_
      basepoint_mem := hz.1
      basepoint_ne := fun i p hp => hG₂.apply_ne hF hK₂ hz i hp
      lower_apply := fun i t ht => (hlow i t).trans (h12 i _ ht)
      lower_notMem := fun i t ht hm => ?_
      isBand_twisted := hG₃.isBand i₀
      twisted_apply := h32 i₀
      twisted_notMem := fun p _ h0 hm => ((hmem₃ i₀ p).1 hm).not_ge h0
      twisted_ne := fun i hi p q _ _ he => hi ?_
      exists_forall_ne := ?_ }
  · have hρ : ContinuousOn ρ L.carrierᶜ := fun q hq =>
      (h.contMDiffAt_angle q hq).continuousAt.continuousWithinAt
    have hset : {x | θ x ∈ {q | ρ q = -1} \ L.carrier} = θ ⁻¹' (L.carrierᶜ ∩ ρ ⁻¹' {1}ᶜ) := by
      ext x
      refine ⟨fun hx => ⟨hx.2, fun h1 => ?_⟩, fun hx => ⟨?_, hx.1⟩⟩
      · have h2 := hx.1.symm.trans h1
        norm_num [Complex.ext_iff] at h2
      · exact ((hθr.le (mem_range_self x)).resolve_left hx.1).resolve_left hx.2
    rw [hset]
    exact (hρ.isOpen_inter_preimage L.isClosed_carrier.isOpen_compl
      isOpen_compl_singleton).preimage hθ.continuous
  · refine isPreconnected_page hF hK₂ hθ (fun q hq => ?_) hG₂θ hdisc
    exact hθr.ge (Or.inr (Or.inr hq.1))
  · refine ((hmem₁ i (t, -Real.cos t / 2)).1 ?_).not_ge ht
    rw [← hlow]
    exact hm
  · refine (turnBand_injective hF' hK₃ (i := i) (j := i₀) (p := q) (q := p) ?_).1
    rw [← hG₃θ, ← hG₃θ, he, h32' i hi]
  · obtain ⟨ε₀, hε₀, hne⟩ := hU.exists_turnBand_ne h h' hA hF hK₂ hK₃ hs κ
    exact ⟨ε₀, hε₀, fun ε hε k hk t s ht he => hne ε hε k hk t s ht
      ((hG₃θ i₀ _).symm.trans ((congrArg (fun x => ι (θ x)) he).trans (congrArg ι (hG₂θ i₀ _))))⟩

end FurtherProofs.ContactClass
