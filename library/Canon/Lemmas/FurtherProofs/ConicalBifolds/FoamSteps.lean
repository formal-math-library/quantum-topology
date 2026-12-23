/-
Bifolds along a foam which agree at its tetrahedral points are isomorphic.
-/
import Canon.Lemmas.MarkedSurface.Moves.ChartHomeomorph
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamCorners
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamCylinder
import Canon.Lemmas.FurtherProofs.ConicalBifolds.MovedBifold
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Restrict
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamAtlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Unique

/-!
# Bifolds along a foam

Two bifolds in normal coordinates along a foam and its Hopf links which agree on a closed set that
contains the tetrahedral points and the two ends of the cobordism are isomorphic.  The isomorphism
is made in two steps, first along the seams and then along the facets and links.

## Main definition

* `FoamBifolds.IsFoamMap`: homeomorphisms which keep the foam and the marking.

## Main result

* `FoamBifolds.exists_isFoamMap`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ δ : ℝ} {ρ : ℝ → ℝ}

/-- The homeomorphism `h` moves only points over inner times, it keeps the singular set and the
marking of the cobordism, and it is smooth off the singular set. -/
structure IsFoamMap (F : Foam K₀ K₁) (ρ : ℝ → ℝ) (h : CylinderSpace ≃ₜ CylinderSpace) :
    Prop where
  fixed (p : CylinderSpace) (hp : p.1 ∉ Icc 0 1) : h p = p
  mem_iff (p) : h p ∈ foamSharpSet F ρ ↔ p ∈ foamSharpSet F ρ
  mem_tube_iff (p) : h p ∈ markedTube ρ ↔ p ∈ markedTube ρ
  mem_band_iff (p) : h p ∈ hopfBand ρ ↔ p ∈ hopfBand ρ
  smooth (p) (hp : p ∉ foamSharpSet F ρ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ h p

/-- These maps can be composed. -/
theorem IsFoamMap.trans {h h' : CylinderSpace ≃ₜ CylinderSpace} (hh : IsFoamMap F ρ h)
    (hh' : IsFoamMap F ρ h') : IsFoamMap F ρ (h.trans h') where
  fixed p hp := by rw [Homeomorph.trans_apply, hh.fixed p hp, hh'.fixed p hp]
  mem_iff p := (hh'.mem_iff _).trans (hh.mem_iff p)
  mem_tube_iff p := (hh'.mem_tube_iff _).trans (hh.mem_tube_iff p)
  mem_band_iff p := (hh'.mem_band_iff _).trans (hh.mem_band_iff p)
  smooth p hp := (hh.smooth p hp).comp (g := h') _ _ (hh'.smooth _ fun h => hp ((hh.mem_iff p).1 h))

/-- Maps which move only points off the tube keep the marking. -/
theorem isFoamMap_of_tubeDepth (hρ : IsBallPath F r₀ r₁ ρ)
    {h : CylinderSpace ≃ₜ CylinderSpace}
    (hh : ∀ p : CylinderSpace, h p ≠ p → p.1 ∈ Ioo 0 1 ∧ tubeDepth ρ p < 0)
    (hS : ∀ p, h p ∈ foamSharpSet F ρ ↔ p ∈ foamSharpSet F ρ)
    (hs : ∀ p ∉ foamSharpSet F ρ,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ h p) :
    IsFoamMap F ρ h := by
  have h1 {W : Set CylinderSpace} (hW : ∀ p ∈ W, 0 < tubeDepth ρ p) (p) : h p ∈ W ↔ p ∈ W := by
    by_cases h1 : h p = p
    · rw [h1]
    · have h2 := hh p h1
      have h3 := hh (h p) fun h3 => h1 (h.injective h3)
      exact iff_of_false (fun h4 => h3.2.not_gt (hW _ h4)) fun h4 => h2.2.not_gt (hW _ h4)
  exact ⟨fun p hp => by_contra fun h2 => hp (Ioo_subset_Icc_self (hh p h2).1), hS,
    h1 fun p => (tubeDepth_pos_iff (hρ.2.1 _)).2,
    h1 fun p => tubeDepth_pos_of_mem_hopfBand (hρ.2.1 _), hs⟩

/-- The foam is off the closure of the marked tube. -/
theorem tubeDepth_neg (hρ : IsBallPath F r₀ r₁ ρ) {q : SpaceTime} (hq : q ∈ F.carrier) :
    tubeDepth ρ (cylinderMap true q) < 0 := by
  rw [← not_le, tubeDepth_nonneg_iff (hρ.2.1 _), cylinderMap_true]
  exact hρ.2.2.2.2 _ _ hq

variable {A A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}
  {C : Set CylinderSpace}

/-- First the bifolds are made equal along the seams. -/
private theorem exists_isFoamMap_seams (hρ : IsBallPath F r₀ r₁ ρ)
    (hA : ∀ p ∈ foamSharpSet F ρ \ C, A.IsConicalAt p)
    (hA' : ∀ p ∈ foamSharpSet F ρ \ C, A'.IsConicalAt p) (hC : IsClosed C)
    (hAA' : ∀ p ∈ C, A.IsIsoAt A' id p) (hδ : 0 < δ)
    (hCδ : ∀ p : CylinderSpace, p ∉ C → p.1 ∈ Icc δ (1 - δ))
    (hc : ∀ q ∈ F.tetrahedralPoints, cylinderMap true q ∈ C) :
    ∃ (h : CylinderSpace ≃ₜ CylinderSpace)
      (B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)),
        IsFoamMap F ρ h ∧ (∀ p ∈ C, h p = p) ∧ (∀ p, A.IsIsoAt B h p) ∧
          (∀ p ∈ foamSharpSet F ρ \ C, p ∉ cylinderMap true '' seams F.carrier →
            B.IsConicalAt p) ∧
            (∀ p ∈ C, B.IsIsoAt A' id p) ∧
              ∀ q ∈ seams F.carrier, B.IsIsoAt A' id (cylinderMap true q) := by
  set ι := cylinderMap true
  have hι := isLocalDiffeomorph_cylinderMap true
  have hιi := injective_cylinderMap true
  have hιc : Continuous ι := hι.contMDiff.continuous
  have hZ := isClosed_seams F.isCompact_carrier.isClosed
  have hW : IsOpen {p | A.IsIsoAt A' id p} := isOpen_iff_eventually.2 fun p hp => hp.eventually
  obtain ⟨K, hK, hDK, hKG⟩ := exists_compact_between (F.isCompact_carrier.of_isClosed_subset
    (hZ.sdiff (hW.preimage hιc)) fun q hq => hq.1.1) (U := {q : SpaceTime |
      tubeDepth ρ (ι q) < 0 ∧ ι q ∉ C}) ((isOpen_lt ((continuous_tubeDepth
        hρ.1.continuous).comp hιc) continuous_const).inter (hC.preimage hιc).isOpen_compl)
    fun q hq => ⟨tubeDepth_neg hρ hq.1.1, fun h => hq.2 (hAA' _ h)⟩
  have hK1 {q} (hq : q ∈ K) : q.1 ∈ Ioo 0 1 := by
    have h := hCδ _ (hKG hq).2
    exact ⟨hδ.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have hKS {q} (hq : q ∈ K) : ∀ᶠ x in 𝓝 q, x ∈ ι ⁻¹' foamSharpSet F ρ ↔ x ∈ F.carrier := by
    filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds (hK1 hq)),
      ((continuous_tubeDepth hρ.1.continuous).comp hιc).continuousAt.eventually_lt
        continuousAt_const (hKG hq).1] with x h1 h2 using cylinderMap_true_mem_iff hρ h1 h2
  obtain ⟨B₁, hB₁⟩ := exists_restrict A hι hιi
  obtain ⟨A₁, hA₁⟩ := exists_restrict A' hι hιi
  have hg := Function.leftInverse_invFun hιi
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_homeomorph_isIsoAt_seam (S := ι ⁻¹' foamSharpSet F ρ)
    (A := B₁) (A' := A₁) hZ hK isOpen_univ (subset_univ _) (fun z hz => by
      obtain ⟨κ, d, h0, hd, hd', hκ, he⟩ : IsSeamAt F.carrier (seams F.carrier) z :=
        by_contra fun h => (hKG hz.2).2 (hc z
          (mem_tetrahedralPoints_of_mem_corners ⟨hz.1.1, hz.1.2, h⟩ (hK1 hz.2)))
      refine ⟨κ, d, h0, hd, hd', hκ, ?_⟩
      filter_upwards [he, hKS hz.2] with x h1 h2 using ⟨h2.trans h1.1, h1.2⟩)
    (fun z hz => by
      filter_upwards [(hC.preimage hιc).isOpen_compl.mem_nhds (hKG hz.2).2] with p h1 hp
        using ⟨(hB₁ p).2 (hA _ ⟨hp, h1⟩), (hA₁ p).2 (hA' _ ⟨hp, h1⟩)⟩)
    fun z hz => by
      have h1 : A.IsIsoAt A' id (ι z) := by_contra fun h => hz.2.2 (hDK ⟨hz.1, h⟩)
      exact (((hB₁ z).1.trans h1).trans ((hA₁ z).1.symm (.of_forall hg))).congr
        (.of_forall fun q => (hg q).symm)
  have hιo := hι.isLocalHomeomorph.isOpenEmbedding_of_injective hιi
  obtain ⟨h, h5, h6⟩ := MarkedSurface.exists_homeomorph_implant_of_chart
    (hιo.toOpenPartialHomeomorph ι).symm hK (subset_univ _) H fun q hq => h2 q fun h => hq h.2
  have h5 {p} (hp : p ∉ ι '' K) : h p = p := h5 p hp
  have h6 q : h (ι q) = ι (H q) := by
    set e := hιo.toOpenPartialHomeomorph ι
    have h7 := h6 (ι q) (e.map_source (mem_univ q))
    have h8 : e.symm (ι q) = q := e.left_inv (mem_univ q)
    rw [h8] at h7
    rw [← h7.2]
    exact (e.right_inv h7.1).symm
  have h7 {p} (hp : p ∉ ι '' K) : ∀ᶠ x in 𝓝 p, h x = x := by
    filter_upwards [(hK.image hιc).isClosed.isOpen_compl.mem_nhds hp] with x hx using h5 hx
  have h8 {p} (hp : p ∉ ι '' (seams F.carrier ∩ K)) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ h p := by
    by_cases hpK : p ∈ ι '' K
    · obtain ⟨q, hq, rfl⟩ := hpK
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (hι q) ?_
      rw [show h ∘ ι = ι ∘ H from funext h6]
      exact (h3 q fun h9 => hp ⟨q, ⟨h9, hq⟩, rfl⟩).comp (g := ι) _ _ (hι _)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl _ CylinderSpace ∞).isLocalDiffeomorph p)
        ((h7 hpK).mono fun _ h => h.symm)
  have h9 p : h p ∈ foamSharpSet F ρ ↔ p ∈ foamSharpSet F ρ := by
    by_cases hp : p ∈ ι '' K
    · obtain ⟨q, -, rfl⟩ := hp
      rw [h6]
      exact h1 q
    · rw [h5 hp]
  have h10 p (hp : p ∉ foamSharpSet F ρ) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ h p := h8 (by
    rintro ⟨q, hq, rfl⟩
    exact hp ((hKS hq.2).self_of_nhds.2 hq.1.1))
  obtain ⟨B, hB⟩ := exists_move A h h9 h10
  have h11 {p} (hp : p ∉ ι '' K) (hpA : A.IsIsoAt A' id p) : B.IsIsoAt A' id p := by
    have h11 := isIsoAt_id_of_move (hB p).1 (hpA.congr (h7 hp))
    rwa [h5 hp] at h11
  have h12 {p} (hp : p ∈ C) : p ∉ ι '' K := by
    rintro ⟨q, hq, rfl⟩
    exact (hKG hq).2 hp
  refine ⟨h, B, isFoamMap_of_tubeDepth hρ (fun p hp => ?_) h9 h10, fun p hp => h5 (h12 hp),
    fun p => (hB p).1, fun p hp hpZ => ?_, fun p hp => h11 (h12 hp) (hAA' p hp), fun q hq => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := not_not.1 fun h => hp (h5 h)
    exact ⟨hK1 hq, (hKG hq).1⟩
  · obtain ⟨p, rfl⟩ := h.surjective p
    refine (hB p).2 (h8 ?_) (hA p ⟨(h9 p).1 hp.1, fun h => hp.2 (by rwa [h5 (h12 h)])⟩)
    rintro ⟨q, hq, rfl⟩
    exact hpZ ⟨q, hq.1, by rw [h6, (h4 q hq).1]⟩
  · by_cases hqK : q ∈ K
    · obtain ⟨h12, h13⟩ := h4 q ⟨hq, hqK⟩
      have h14 : A.IsIsoAt A' h (ι q) := by
        refine ((((hB₁ q).1.symm (.of_forall hg)).trans (g := H) (by rwa [hg])).trans (g := ι)
          (hA₁ _).1).congr ?_
        filter_upwards [hιo.isOpen_range.mem_nhds (mem_range_self q)] with x ⟨y, hy⟩
        rw [← hy, h6, Function.comp_apply, Function.comp_apply, hg]
      have h15 := isIsoAt_id_of_move (hB (ι q)).1 h14
      rwa [h6, h12] at h15
    · refine h11 ?_ (by_contra fun h => hqK (interior_subset (hDK ⟨hq, h⟩)))
      rintro ⟨x, hx, h⟩
      exact hqK (hιi h ▸ hx)

/-- Then they are made equal along the facets and the Hopf links. -/
private theorem exists_isFoamMap_facets (hρ : IsBallPath F r₀ r₁ ρ)
    (hA : ∀ p ∈ foamSharpSet F ρ \ C, p ∉ cylinderMap true '' seams F.carrier → A.IsConicalAt p)
    (hA' : ∀ p ∈ foamSharpSet F ρ \ C, A'.IsConicalAt p) (hC : IsClosed C)
    (hAA' : ∀ p ∈ C, A.IsIsoAt A' id p) (hδ : 0 < δ)
    (hCδ : ∀ p : CylinderSpace, p ∉ C → p.1 ∈ Icc δ (1 - δ))
    (hs : ∀ q ∈ seams F.carrier, A.IsIsoAt A' id (cylinderMap true q)) :
    ∃ h : CylinderSpace ≃ₜ CylinderSpace, IsFoamMap F ρ h ∧ (∀ p ∈ C, h p = p) ∧
      ∀ p, A.IsIsoAt A' h p := by
  have hZ : IsClosed (cylinderMap true '' seams F.carrier) :=
    ((F.isCompact_carrier.of_isClosed_subset (isClosed_seams F.isCompact_carrier.isClosed)
      fun q hq => hq.1).image (isLocalDiffeomorph_cylinderMap true).contMDiff.continuous).isClosed
  have hW : IsOpen {p | A.IsIsoAt A' id p} := isOpen_iff_eventually.2 fun p hp => hp.eventually
  obtain ⟨L, hL, hNL, hLG⟩ := exists_compact_between ((isCompact_Icc.prod
    isCompact_univ).of_isClosed_subset hW.isClosed_compl fun p hp =>
      ⟨hCδ p fun h => hp (hAA' p h), mem_univ _⟩) (hC.union hZ).isOpen_compl fun p hp h =>
        hp (h.elim (hAA' p) fun ⟨q, hq, h⟩ => h ▸ hs q hq)
  have hd := continuous_tubeDepth hρ.1.continuous
  have hL0 {p} (hp : p ∈ L) : p.1 ∈ Ioo 0 1 := by
    have h := hCδ p fun h => hLG hp (.inl h)
    exact ⟨hδ.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have hL1 {p} (hp : p ∉ (interior L)ᶜ) : p ∈ L := interior_subset (not_not.1 hp)
  let O : Set CylinderSpace := {p | p.1 ∈ Ioo 0 1 ∧ tubeDepth ρ p ≠ 0}
  have hSO : foamSharpSet F ρ \ (interior L)ᶜ ⊆ O := fun p hp => by
    refine ⟨hL0 (hL1 hp.2), ?_⟩
    obtain h | h := (mem_foamSharpSet_iff hρ (hL0 (hL1 hp.2))).1 hp.1
    exacts [h.1.ne, h.1.ne']
  have hLZ {p} (hp : p ∉ (interior L)ᶜ) : p ∉ cylinderMap true '' seams F.carrier := fun h =>
    hLG (hL1 hp) (.inr h)
  have hLC {p} (hp : p ∈ foamSharpSet F ρ \ (interior L)ᶜ) : p ∈ foamSharpSet F ρ \ C :=
    ⟨hp.1, fun h => hLG (hL1 hp.2) (.inl h)⟩
  obtain ⟨ψ, ⟨h1, h2, -⟩, h3, h4⟩ := BifoldAtlas.exists_isotopy_isIsoAt (A := A) (A' := A')
    (w := hopfBand ρ) (fun p hp => exists_equation_foamSharpSet hρ hp.1 (hL0 (hL1 hp.2)) (hLZ hp.2))
    (fun p hp => hA p (hLC hp) (hLZ hp.2)) (fun p hp => hA' p (hLC hp))
    isOpen_interior.isClosed_compl
    ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_ne_fun hd continuous_const)) hSO
    (by rw [compl_compl]; exact hL.closure_of_subset interior_subset)
    fun p hp => by_contra fun h => hp (hNL h)
  have h5 {W : Set CylinderSpace} (hW : ∀ p ∈ W, ψ 1 p = p) (p) : ψ 1 p ∈ W ↔ p ∈ W :=
    ⟨fun h => (ψ 1).injective (hW _ h) ▸ h, fun h => (hW p h).symm ▸ h⟩
  refine ⟨(ψ 1).toHomeomorph,
    ⟨fun p hp => h3 1 p (.inl (.inr fun h => hp (Ioo_subset_Icc_self h.1))),
      h5 fun p hp => h3 1 p (.inl (.inl (.inr hp))), fun p => ?_, h5 fun p hp => h3 1 p (.inr hp),
      fun p _ => (ψ 1).isLocalDiffeomorph p⟩,
    fun p hp => h3 1 p (.inl (.inl (.inl fun h => hLG (interior_subset h) (.inl hp)))), h4⟩
  rw [← tubeDepth_pos_iff (hρ.2.1 _), ← tubeDepth_pos_iff (hρ.2.1 _)]
  by_cases hp : p ∈ O
  · have h6 t : ψ t p ∈ O := by
      by_contra h
      have h6 : ψ t p = p := (ψ t).injective (h3 t _ (.inl (.inr h)))
      exact h (by rwa [h6])
    have h7 : Continuous fun t => tubeDepth ρ (ψ t p) :=
      hd.comp (h1.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, p)))
    have h8 : ψ 0 p = p := by rw [h2]; rfl
    constructor <;> intro h9 <;> by_contra! h10
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h7 ⟨0, h8.symm ▸ h10⟩ ⟨1, h9.le⟩
      exact (h6 t).2 ht
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h7 ⟨1, h10⟩ ⟨0, h8.symm ▸ h9.le⟩
      exact (h6 t).2 ht
  · rw [show (ψ 1).toHomeomorph p = p from h3 1 p (.inl (.inr hp))]

/-- **Bifolds in normal coordinates along a foam are isomorphic** if they agree on a closed set that
contains the tetrahedral points and the ends.  The isomorphism is at rest there. -/
theorem exists_isFoamMap (hρ : IsBallPath F r₀ r₁ ρ)
    (hA : ∀ p ∈ foamSharpSet F ρ \ C, A.IsConicalAt p)
    (hA' : ∀ p ∈ foamSharpSet F ρ \ C, A'.IsConicalAt p) (hC : IsClosed C)
    (hAA' : ∀ p ∈ C, A.IsIsoAt A' id p) (hδ : 0 < δ)
    (hCδ : ∀ p : CylinderSpace, p ∉ C → p.1 ∈ Icc δ (1 - δ))
    (hc : ∀ q ∈ F.tetrahedralPoints, cylinderMap true q ∈ C) :
    ∃ h : CylinderSpace ≃ₜ CylinderSpace, IsFoamMap F ρ h ∧ (∀ p ∈ C, h p = p) ∧
      ∀ p, A.IsIsoAt A' h p := by
  obtain ⟨h, B, h1, h2, h3, h4, h5, h6⟩ := exists_isFoamMap_seams hρ hA hA' hC hAA' hδ hCδ hc
  obtain ⟨h', h1', h2', h3'⟩ := exists_isFoamMap_facets hρ h4 hA' hC h5 hδ hCδ h6
  exact ⟨h.trans h', h1.trans h1', fun p hp => (congrArg h' (h2 p hp)).trans (h2' p hp),
    fun p => (h3 p).trans (h3' _)⟩

end FoamBifolds
