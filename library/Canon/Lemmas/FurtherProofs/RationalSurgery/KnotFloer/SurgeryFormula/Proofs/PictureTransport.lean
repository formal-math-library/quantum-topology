/-
Far pictures, gaps and places carried to another complex structure.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SystemTransport
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFrame

/-!
# Far pictures on another complex structure

A diffeomorphism with positive Jacobian over the same map to the three-manifold carries a far
picture of a frame, its gap and the places of the gap.  The picture is then read on the family of
the cores and the longitude itself, as only its union matters.

## Main results

* `KnotFloer.SurgeryFormula.IsFarPicture.transport`.
* `KnotFloer.SurgeryFormula.IsFarGap.transport`, `IsGapPlaces.transport`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Isotopy (CutFamily crossing change)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {t : ℕ}
  {F : WindingFrame S (t + 1)} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
  (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)

/-- The coarse picture: the cores and the longitude. -/
def coarseFamily (F : WindingFrame S (t + 1)) : Fin (t + 1 + 1) → Circle → S :=
  Fin.snoc F.core F.long

omit [RiemannSurface S] in
/-- Its circles. -/
theorem circleSet_coarseFamily :
    circleSet (coarseFamily F) = circleSet F.core ∪ range F.long := by
  ext x
  simp only [circleSet, mem_iUnion, mem_union, Fin.exists_fin_succ' (n := t + 1), coarseFamily,
    Fin.snoc_castSucc, Fin.snoc_last]

/-- It is carried along. -/
theorem coarseFamily_transport :
    coarseFamily (F.transport e hpos) = fun i => e ∘ coarseFamily F i := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [coarseFamily, Fin.snoc_last]; rfl
  | cast j => simp only [coarseFamily, Fin.snoc_castSucc]; rfl

omit [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- A crossing number is carried along a homeomorphism. -/
theorem crossing_map {C : Set S} {c : S → ℝ} (h : Isotopy.IsCutFunction C c) {x y : S}
    (γ : Path x y) (φ : S ≃ₜ S') :
    crossing (h.comp_homeomorph φ.symm) (γ.map φ.continuous) = crossing h γ := by
  have hf : (h.comp_homeomorph φ.symm).circleMap.comp (φ : C(S, S')) = h.circleMap := by
    ext z
    simp
  have hc : change (h.comp_homeomorph φ.symm).circleMap (γ.map φ.continuous) =
      change h.circleMap γ := by
    rw [← hf]
    exact Isotopy.change_map _ (φ : C(S, S')) γ
  simp only [crossing, hc, comp_apply, φ.symm_apply_apply]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube L} {φT : Fin t → E3 → Y} {ι : S → Y} {ι' : S' → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {K : Set S} {R : Set ℝ} {η : ℝ}

/-- **A far gap carried along.** -/
theorem IsFarGap.transport (h : IsFarGap T φT ι F σ K R η) (he : ∀ x, ι' (e x) = ι x) :
    IsFarGap T φT ι' (F.transport e hpos) σ (e '' K) R η where
  toIsFamilyGap := h.toIsFamilyGap.transport e hpos he
  avoid a c hc := forall_mem_image.2 fun x hx => by
    rw [he]
    exact h.avoid a c hc x hx
  radii a c u w hc hu hw r hr x hx := by
    show ι' (e (F.band F.μ (r, x))) ≠ _
    rw [he]
    exact h.radii a c u w hc hu hw r hr x hx

/-- **Places carried along.** -/
theorem IsGapPlaces.transport {P : Type*} {c : P → Fin (t + 1)} {X : P → ℝ → ℝ}
    (h : IsGapPlaces T ι F a₀ δ₀ σ η c X) (he : ∀ x, ι' (e x) = ι x) :
    IsGapPlaces T ι' (F.transport e hpos) a₀ δ₀ σ η c X where
  continuous := h.continuous
  mem := h.mem
  lower p u y hu hy := by
    obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
    rw [he] at hy
    obtain ⟨v, hv⟩ := h.lower p u x hu hy
    exact ⟨v, congrArg e hv⟩
  exhaust x u y i hx hu hy hi := by
    obtain ⟨y, rfl⟩ : ∃ x, e x = y := e.surjective y
    rw [he] at hy
    obtain ⟨v, hv⟩ := hi
    exact h.exhaust x u y i hx hu hy ⟨v, e.injective hv⟩
  injective := h.injective

omit [TopologicalSpace Y] [ChartedSpace E3 Y] in
/-- **A far picture carried along.** -/
theorem IsFarPicture.transport {n : ℕ} {c : Fin n → Circle → S} {Q C : Set S}
    {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {z : Finset S} {p : S}
    (h : IsFarPicture F c Q K C circ lo hi ch q z p R) :
    IsFarPicture (F.transport e hpos) (coarseFamily (F.transport e hpos)) (e '' Q) (e '' K)
      (e '' C) (circ ∘ e.symm) (lo ∘ e.symm) (hi ∘ e.symm)
      (fun x => HS.mapChart e (ch (e.symm x))) (fun x k => e (q (e.symm x) k))
      (z.map ⟨e, e.injective⟩) (e p) R := by
  have hinj : Injective e := e.injective
  have hsurj : Surjective e := e.surjective
  have hc : circleSet c = circleSet (coarseFamily F) := h.picture.trans circleSet_coarseFamily.symm
  have hcont : ∀ j, Continuous (coarseFamily F j) := fun j => by
    induction j using Fin.lastCases with
    | last =>
      simp only [coarseFamily, Fin.snoc_last]
      exact F.isRadius.isSmoothEmbedding.contMDiff.continuous
    | cast j =>
      simp only [coarseFamily, Fin.snoc_castSucc]
      exact (F.isSmoothEmbedding_core j).contMDiff.continuous
  have hfar : HS.IsFarData F.lower (coarseFamily F) Q K circ lo hi ch q := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h.far
    rw [hc] at h2 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hA : circleSet (F.transport e hpos).lower = e '' circleSet F.lower :=
    HS.circleSet_diffeomorph_comp e F.lower
  have hB : circleSet (coarseFamily (F.transport e hpos)) = e '' circleSet c := by
    rw [hc, coarseFamily_transport, HS.circleSet_diffeomorph_comp]
  have hAB : (univ : Set S') \ (circleSet (F.transport e hpos).lower ∪
      circleSet (coarseFamily (F.transport e hpos))) =
      e '' (univ \ (circleSet F.lower ∪ circleSet c)) := by
    rw [hA, hB, image_sdiff hinj, image_univ, image_union, hsurj.range_eq]
  have hper : ∀ φ, IsPeriodicDomain univ (circleSet (F.transport e hpos).lower)
      (circleSet (coarseFamily (F.transport e hpos))) {e p} φ →
      IsPeriodicDomain univ (circleSet F.lower) (circleSet c) {p} (φ ∘ e) := fun φ hφ =>
    IsPeriodicDomain.comp e.toHomeomorph.isEmbedding (by
      show IsPeriodicDomain (e '' univ) (e '' _) (e '' _) (e '' {p}) φ
      rwa [image_univ, hsurj.range_eq, image_singleton, ← hA, ← hB])
  have hcomp : ∀ {s : Set S} {x : S}, x ∈ s →
      e '' connectedComponentIn s x = connectedComponentIn (e '' s) (e x) := fun hx =>
    e.toHomeomorph.image_connectedComponentIn hx
  refine
    { far := ?_, picture := circleSet_coarseFamily, base_mem := mem_image_of_mem e h.base_mem
      subset := by rw [Finset.coe_map]; exact image_mono h.subset
      meets := ?_, eq_zero_of_nonneg := ?_, sum_eq_zero := ?_
      isCompact := h.isCompact.image e.continuous, disjoint := ?_, paths := ?_, strip := ?_
      finite_radii := h.finite_radii, radii_mem := h.radii_mem, radii_far := ?_, radii_off := ?_
      reach := h.reach }
  · rw [coarseFamily_transport]
    exact hfar.map_diffeomorph e F.lower_isSmoothEmbedding F.isCurveFamily_lower hcont hpos
  · rw [hAB]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hux⟩ := h.meets x hx
    exact ⟨e u, Finset.mem_map_of_mem _ hu, hcomp hx ▸ mem_image_of_mem e hux⟩
  · intro φ hφ h0
    rw [hAB] at h0 ⊢
    exact forall_mem_image.2 fun v hv =>
      h.eq_zero_of_nonneg _ (hper φ hφ) (fun w hw => h0 _ (mem_image_of_mem e hw)) v hv
  · intro φ hφ
    rw [Finset.sum_map]
    exact h.sum_eq_zero _ (hper φ hφ)
  · rw [hB]
    exact (disjoint_image_iff hinj).2 h.disjoint
  · obtain ⟨G, hG, hpaths⟩ := h.paths
    refine ⟨⟨fun k => e.toHomeomorph.symm ⁻¹' G.curve k, fun k => G.cut k ∘ e.toHomeomorph.symm,
      fun k => (G.isCut k).comp_homeomorph e.toHomeomorph.symm,
      fun i j hij => (G.disjoint hij).preimage _,
      fun k => e.toHomeomorph.symm.isConnected_preimage.2 (G.isConnected k)⟩, fun k => ?_,
      fun k => ?_⟩
    · show e.toHomeomorph.symm ⁻¹' G.curve k = range (e ∘ F.lower k)
      rw [← e.toHomeomorph.image_eq_preimage_symm, hG k, range_comp]
      rfl
    · obtain ⟨x, y, γ, hγ, h1, h0, hend⟩ := hpaths k
      refine ⟨e x, e y, γ.map e.toHomeomorph.continuous, ?_,
        (crossing_map (G.isCut k) γ e.toHomeomorph).trans h1,
        fun j hj => (crossing_map (G.isCut j) γ e.toHomeomorph).trans (h0 j hj), ?_⟩
      · rintro _ ⟨s, rfl⟩
        exact ⟨γ s, hγ (mem_range_self s), rfl⟩
      · intro v hv
        obtain ⟨v, rfl⟩ : ∃ x, e x = v := e.surjective v
        obtain ⟨hv', hD⟩ := hend v (hv.imp (fun a => hinj a) fun a => hinj a)
        refine ⟨hAB ▸ mem_image_of_mem e hv', fun D hD' => ?_⟩
        obtain ⟨u, hu, huv⟩ := hD (e ⁻¹' D) (disjoint_left.2 fun w hw hC =>
          disjoint_left.1 hD' hw (mem_image_of_mem e hC))
        refine ⟨e u, mem_image_of_mem e hu, ?_⟩
        have hs : ((univ : Set S) \ (circleSet F.lower ∪ circleSet c)) \ e ⁻¹' D =
            e ⁻¹' ((univ \ (circleSet (F.transport e hpos).lower ∪
              circleSet (coarseFamily (F.transport e hpos)))) \ D) := by
          rw [hAB, preimage_sdiff, hinj.preimage_image]
        have hx := connectedComponentIn_nonempty_iff.1 ⟨u, huv⟩
        have := hcomp hx ▸ mem_image_of_mem e huv
        rwa [hs, image_preimage_eq _ hsurj] at this
  · intro j x hx
    show e (F.band j x) ∉ e '' K ∪ e '' C
    rw [← image_union, hinj.mem_set_image]
    exact h.strip j x hx
  · exact fun r hr => ⟨mem_image_of_mem e (h.radii_far r hr).1,
      mem_image_of_mem e (h.radii_far r hr).2⟩
  · rintro r hr x hx ⟨u, hu⟩
    exact h.radii_off r hr x hx ⟨u, hinj hu⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
