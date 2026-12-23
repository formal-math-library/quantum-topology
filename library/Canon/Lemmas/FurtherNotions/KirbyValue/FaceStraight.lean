/-
Isotopies of the front face carry straight families of bands to straight ones.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FaceMotion
import Canon.Lemmas.FurtherNotions.KirbyValue.Positions

/-!
# Straight families of bands and isotopies of the front face

An isotopy of the front face carries a family of bands which is straight at a cut to one which is
straight at the image of the cut, with the same legs at corresponding feet.  So the colours of the
coupons may be chosen equal at corresponding feet.

## Main results

* `FurtherNotions.RelativeHandlebody.IsCarriedBy.isStraight`: the carried family is straight.
* `FurtherNotions.RelativeHandlebody.IsCarriedBy.legCount_eq`: it has as many legs at the feet.
* `FurtherNotions.RelativeHandlebody.IsCarriedBy.isDeformableTo`: the ribbon graphs that are the
  pictures of both families can be deformed into each other.
-/

open Set Function Metric Topology RibbonGraphB CategoryTheory
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody.IsCarriedBy

open KirbyIsotopy

variable {s t n : ℕ} {V V' : OneHandlebody s t} {F : ℝ → Space → Space}
  {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
  {φ φ' : AttachingMap} {ρ ρ' : AttachingMap → Bool → ℝ}

/-- The frames of the carried bands at a foot are those of the given bands. -/
theorem isFrame_iff (h : IsCarriedBy F V V' g g') (hφ : CarriesFeet (F 1) φ φ') {e : Bool}
    {v τ ν : Space} (hv : ‖v‖ < 2) :
    V'.region.IsFrame (φ' e) g' v τ ν ↔ V.region.IsFrame (φ e) g v τ ν := by
  have he : φ' e =ᶠ[𝓝 v] F 1 ∘ φ e := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv)] with w hw
    exact hφ e (ball_subset_closedBall hw)
  have hE := h.isCarriedTo.isEmbedding h.isFaceIsotopy
  rw [show g' = fun i q => hE.map (g i q) from funext fun i => funext fun q => h.eq_map i q,
    ← hE.isFrame_comp_iff (h.isFaceIsotopy.bijective 1).1]
  exact ⟨fun h' => h'.congr he, fun h' => h'.congr he.symm⟩

/-- Corresponding handles are equal to corresponding handles. -/
theorem eq_iff_eq (h : IsCarriedBy F V V' g g') {ψ ψ' : AttachingMap} (hφ : φ ∈ V.region.feet)
    (hφ' : φ' ∈ V'.region.feet) (hφφ' : CarriesFeet (F 1) φ φ') (hψ : ψ ∈ V.region.feet)
    (hψ' : ψ' ∈ V'.region.feet) (hψψ' : CarriesFeet (F 1) ψ ψ') : φ' = ψ' ↔ φ = ψ :=
  CarriesFeet.eq_iff_eq (h.isFaceIsotopy.bijective 1).1 V.isFeet V'.isFeet hφ hφ' hφφ' hψ hψ' hψψ'

/-- The carried bands have as many legs at the feet as the given bands. -/
theorem legCount_eq (h : IsCarriedBy F V V' g g') (hφ : φ ∈ V.region.feet)
    (hφ' : φ' ∈ V'.region.feet) (hφφ' : CarriesFeet (F 1) φ φ') {e : Bool} (hρ : ρ φ e < 2)
    (hρρ' : ρ' φ' e = ρ φ e) (top : Bool) :
    V'.legCount ρ' g' φ' e top = V.legCount ρ g φ e top := by
  have h1 : V'.legs ρ' g' φ' e top = V.legs ρ g φ e top := by
    ext v
    simp only [OneHandlebody.legs, hρρ']
    exact and_congr_right fun hv => and_congr_right fun _ => exists₂_congr fun τ ν =>
      h.isFrame_iff hφφ' (hv.trans_lt hρ)
  have h2 : φ' ∈ (if top then standardFeet t V'.height else standardFeet s 0) ↔
      φ ∈ (if top then standardFeet t V.height else standardFeet s 0) := by
    cases top
    · exact exists_congr fun i => and_congr_right fun hi => h.eq_iff_eq hφ hφ' hφφ'
        (Or.inl (Or.inl ⟨i, hi, rfl⟩)) (Or.inl (Or.inl ⟨i, hi, rfl⟩))
        (h.isFaceIsotopy.carriesFeet_floor hi)
    · exact exists_congr fun i => and_congr_right fun hi => h.eq_iff_eq hφ hφ' hφφ'
        (Or.inr ⟨i, hi, rfl⟩) (Or.inr ⟨i, hi, rfl⟩) (h.isFaceIsotopy.carriesFeet_ceiling hi)
  classical exact congrArg₂ _ (congrArg _ h1) (if_congr h2 rfl rfl)

/-- **Straight bands are carried to straight bands** by isotopies of the front face. -/
theorem isStraight (h : IsCarriedBy F V V' g g') (hg : V.IsStraight ρ g)
    (hρ : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' → ρ' φ' = ρ φ) :
    V'.IsStraight ρ' g' := by
  have hE := h.isCarriedTo.isEmbedding h.isFaceIsotopy
  obtain ⟨δ, hδ, hr⟩ := hg.exists_radial
  refine ⟨?_, ⟨fun φ' hφ' e => ?_, fun φ' hφ' => ?_⟩, ?_⟩
  · rw [show g' = fun i q => hE.map (g i q) from funext fun i => funext fun q => h.eq_map i q]
    exact isBandGerm_image hg.isBandGerm hE.contMDiff_map hE.injective_map hE.injective_mfderiv_map
  · obtain ⟨φ, hφ, hφφ'⟩ := h.isCarriedTo.exists_feet' h.isFaceIsotopy hφ'
    rw [hρ φ hφ φ' hφ' hφφ']
    exact hg.isCut.mem φ hφ e
  · obtain ⟨φ, hφ, hφφ'⟩ := h.isCarriedTo.exists_feet' h.isFaceIsotopy hφ'
    rw [hρ φ hφ φ' hφ' hφφ']
    exact hg.isCut.one_le_mul φ hφ
  · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ φ ∈ V.region.feet, ∀ e, ρ φ e + η < 2 := by
      refine (Filter.eventually_all_finite V.isFeet.finite).2 fun φ hφ =>
        Filter.eventually_all.2 fun e => ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hg.isCut.mem φ hφ e).2)] with η hη
      linarith [hη.2]
    obtain ⟨η, hη, hη0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨min δ η, lt_min hδ hη0, fun φ' hφ' e v τ ν hv hf => ?_⟩
    obtain ⟨φ, hφ, hφφ'⟩ := h.isCarriedTo.exists_feet' h.isFaceIsotopy hφ'
    rw [hρ φ hφ φ' hφ' hφφ', lt_min_iff] at hv
    exact hr φ hφ e v τ ν hv.1 ((h.isFrame_iff hφφ'
      (by linarith [(abs_lt.1 hv.2).2, hη φ hφ e])).1 hf)

/-- Ribbon graphs that are pictures of a family of bands and of the carried family can be deformed
into each other, if the colours of the coupons agree at corresponding feet. -/
theorem isDeformableTo {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {X : C}
    {u u' : AttachingMap → Bool → Arrow C} {D D' : Diagram (footBoundary X s) (footBoundary X t)}
    (h : IsCarriedBy F V V' g g') (hρ : V.IsCut ρ)
    (hu : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' →
      ρ' φ' = ρ φ ∧ u' φ' = u φ) (hD : V.IsDrawn ρ g X u D) (hD' : V'.IsDrawn ρ' g' X u' D') :
    D.IsDeformableTo D' := by
  have hE := h.isCarriedTo.isEmbedding h.isFaceIsotopy
  rw [show g' = fun i q => hE.map (g i q) from funext fun i => funext fun q => h.eq_map i q] at hD'
  exact h.isCarriedTo.isDeformableTo h.isFaceIsotopy hρ hu hD hD'

end FurtherNotions.RelativeHandlebody.IsCarriedBy

end
