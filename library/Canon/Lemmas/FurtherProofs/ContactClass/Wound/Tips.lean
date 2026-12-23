/-
Tips of fingers beside the longitude of a frame for winding diagrams.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.AdmissiblePosition

/-!
# Tips beside the longitude

The tips of fingers at one point are tips at every point joined to it off the circles.  In a frame
for winding diagrams the lower circles have tips beside the longitude when such paths lead up the
band of the meridian, next to the longitude, and then stay off all bands and the longitude.  Then
the diagram of the lower circles and the cores is admissible for the points of the longitude above
the meridian.

## Main definitions and results

* `FurtherProofs.ContactClass.HasTips.of_joinedIn`: change of the point.
* `FurtherProofs.ContactClass.HasTips.exists_isCompact`: the paths lie in a compact set.
* `FurtherProofs.ContactClass.HasTips.comp`: another surface.
* `FurtherProofs.ContactClass.HasTipsBeside`: tips beside the longitude.
* `FurtherProofs.ContactClass.HasTipsBeside.isAdmissibleDiagram`: admissibility.
-/

open Set Function Filter Topology FloerAnalysis MOV HeegaardFloer.CurveFamily
open FloerAnalysis.Surgery (WindingFrame)
open Manifold3 (IsAdmissibleDiagram circleSet)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] {n : ℕ} {α : Fin n → Circle → S} {i₀ : Fin n}
  {U V : Set S} {w w' : S} {N : ℕ}

/-- The tips seen from another point. -/
theorem HasTips.of_joinedIn (h : HasTips α i₀ U w N) (hUV : U ⊆ V)
    (hj : JoinedIn (V \ ⋃ i, range (α i)) w' w) : HasTips α i₀ V w' N := by
  obtain ⟨F, hF, h⟩ := h
  have h0 : ∀ j, Isotopy.crossing (F.isCut j) hj.somePath = 0 := fun j =>
    Isotopy.crossing_eq_zero _ _ fun t ht =>
      (hj.somePath_mem t).2 (mem_iUnion.2 ⟨j, hF j ▸ ht⟩)
  refine ⟨F, hF, fun i hi e he => ?_⟩
  obtain ⟨y, hy, γ, hγ, h1, h2⟩ := h i hi e he
  refine ⟨y, hy, hj.somePath.trans γ, fun t => ?_, ?_, fun j hj' => ?_⟩
  · have ht : hj.somePath.trans γ t ∈ range hj.somePath ∪ range γ :=
      Path.trans_range hj.somePath γ ▸ mem_range_self t
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hs ▸ (hj.somePath_mem s).1
    · exact hs ▸ hUV (hγ s)
  · rw [Isotopy.crossing_trans, h0, zero_add, h1]
  · rw [Isotopy.crossing_trans, h0, zero_add, h2 j hj']

/-- The paths to the tips lie in a compact set. -/
theorem HasTips.exists_isCompact (h : HasTips α i₀ U w N) :
    ∃ Γ ⊆ U, IsCompact Γ ∧ HasTips α i₀ Γ w N := by
  obtain ⟨F, hF, h⟩ := h
  have h' : ∀ (i : {i // i ≠ i₀}) (e : ({1, -1} : Set ℝ)), ∃ Γ ⊆ U, IsCompact Γ ∧
      ∃ y ∉ F.union, ∃ γ : Path w y, (∀ t, γ t ∈ Γ) ∧
        Isotopy.crossing (F.isCut i) γ = e * N ∧
          ∀ j : Fin n, j ≠ i → Isotopy.crossing (F.isCut j) γ = 0 := fun i e => by
    obtain ⟨y, hy, γ, hγ, h1, h2⟩ := h i i.2 e e.2
    exact ⟨range γ, range_subset_iff.2 hγ, isCompact_range γ.continuous, y, hy, γ,
      fun t => mem_range_self t, h1, h2⟩
  choose Γ hΓU hΓ hΓt using h'
  refine ⟨⋃ i, ⋃ e, Γ i e, iUnion₂_subset hΓU, isCompact_iUnion fun i => isCompact_iUnion (hΓ i),
    F, hF, fun i hi e he => ?_⟩
  obtain ⟨y, hy, γ, hγ, h⟩ := hΓt ⟨i, hi⟩ ⟨e, he⟩
  exact ⟨y, hy, γ, fun t => mem_iUnion₂.2 ⟨_, _, hγ t⟩, h⟩

/-- Crossings of a carried path with carried cuts. -/
private theorem crossing_comap_map {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {ι : Type*} (F : Isotopy.CutFamily S ι) (e : S ≃ₜ S') {x y : S} (γ : Path x y) (i : ι) :
    Isotopy.crossing ((F.comap e.symm).isCut i) (γ.map e.continuous) =
      Isotopy.crossing (F.isCut i) γ := by
  have h : (((F.comap e.symm).isCut i).circleMap).comp ⟨e, e.continuous⟩ =
      (F.isCut i).circleMap := by
    ext x
    exact congrArg (F.isCut i).circleMap (e.symm_apply_apply x)
  have h' : ∀ x, (F.comap e.symm).cut i (e x) = F.cut i x := fun x =>
    congrArg (F.cut i) (e.symm_apply_apply x)
  rw [Isotopy.crossing, Isotopy.crossing, h', h', ← h]
  rfl

/-- Tips of fingers carried along. -/
theorem HasTips.comp {S' : Type} [TopologicalSpace S'] (e : S ≃ₜ S') {U' : Set S'}
    (h : HasTips α i₀ U w N) (hU : ∀ x ∈ U, e x ∈ U') :
    HasTips (fun i => e ∘ α i) i₀ U' (e w) N := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨F.comap e.symm, fun i => ?_, fun i hi ε hε => ?_⟩
  · rw [range_comp, ← hF, e.image_eq_preimage_symm]
    rfl
  · obtain ⟨y, hy, γ, hγ, h1, h2⟩ := h i hi ε hε
    refine ⟨e y, ?_, γ.map e.continuous, fun t => hU _ (hγ t), ?_, fun j hj => ?_⟩
    · rw [Isotopy.CutFamily.union_comap, mem_preimage, e.symm_apply_apply]
      exact hy
    · rw [crossing_comap_map, h1]
    · rw [crossing_comap_map, h2 j hj]

/-- The lower circles of the frame `F` but `i₀` have *tips beside the longitude*: on an angle just
before that of the longitude, from every point above the meridian, a way up leads to tips of
`N`-fold fingers and does not meet the longitude nor the bands below its start. -/
def HasTipsBeside [ChartedSpace ℂ S] (F : WindingFrame S n) (i₀ : Fin n) (N : ℕ) : Prop :=
  ∃ s ∈ Ioo (F.s₀ - 2 * π) F.s₀, (∀ i, ∀ r ∈ Icc s F.s₀, r ∉ F.level F.μ i) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, HasTips F.lower i₀
      {p | p ∉ range F.long ∧ ∀ j (q : ℝ × ℝ), |q.2| < t → F.band j q ≠ p} (F.band F.μ (s, t)) N

/-- **Admissible diagrams from tips beside the longitude.** -/
theorem HasTipsBeside.isAdmissibleDiagram [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [ConnectedSpace S] {F : WindingFrame S n} (h : HasTipsBeside F i₀ N) (hN : 0 < N) {p : S}
    (hp : range (F.lower i₀) ∩ range (F.core F.μ) = {p}) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, t)} := by
  obtain ⟨s, hs, hlev, htip⟩ := h
  have ht1 : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
  have hlow : ∀ r ∈ Icc s F.s₀, ∀ i, F.band F.μ (r, t) ∉ range (F.lower i) := fun r hr i h =>
    hlev i r hr (((F.isRadial F.μ).mem_iff i (r, t) ht1).1 h)
  have hcore : ∀ r j, F.band F.μ (r, t) ∉ range (F.core j) := fun r j ⟨u, hu⟩ => by
    obtain ⟨r', -, hr'⟩ := F.exists_core_eq j u
    rw [hr'] at hu
    obtain rfl := F.band_disjoint j F.μ (r', 0) (r, t) (by simp) ht1 hu
    exact ht.1.ne ((F.isBand F.μ).injective (r', 0) (r, t) (by simp) ht1 hu).1
  have hsub : {p | p ∉ range F.long ∧ ∀ j (q : ℝ × ℝ), |q.2| < t → F.band j q ≠ p} ⊆
      (⋃ j, range (F.core j))ᶜ := fun p hp h => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    obtain ⟨r, -, hr⟩ := F.exists_core_eq j u
    exact hp.2 j (r, 0) (by simpa using ht.1) (hr.symm.trans hu)
  have hj : JoinedIn ((⋃ j, range (F.core j))ᶜ \ ⋃ i, range (F.lower i)) (F.band F.μ (F.s₀, t))
      (F.band F.μ (s, t)) := by
    have h := (((convex_Icc s F.s₀).isPathConnected (nonempty_Icc.2 hs.2.le)).joinedIn F.s₀
      (right_mem_Icc.2 hs.2.le) s (left_mem_Icc.2 hs.2.le)).map
      ((F.isBand F.μ).contMDiff.continuous.comp (Continuous.prodMk_left t))
    refine h.mono ?_
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [hcore r i hi, hlow r hr i hi]
  have hs₀ : F.s₀ ∈ Icc s F.s₀ := right_mem_Icc.2 hs.2.le
  exact ((htip t ht).of_joinedIn hsub hj).isAdmissibleDiagram hN
    ⟨F.lower_isSmoothEmbedding, F.lower_disjoint,
      fun i => disjoint_singleton_right.2 (hlow _ hs₀ i), F.lower_isPreconnected⟩
    ⟨F.isSmoothEmbedding_core, F.isCurveFamily_core.disjoint,
      fun j => disjoint_singleton_right.2 (hcore _ j), F.core_isPreconnected⟩
    F.crosses_lower_core hp

end FurtherProofs.ContactClass

end
