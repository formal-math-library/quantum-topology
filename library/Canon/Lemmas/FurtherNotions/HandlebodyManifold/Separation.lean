/-
The total spaces of relative 2-handlebodies are Hausdorff and second countable.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Corners
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace

/-!
# The topology of the total space

Attaching 2-handles keeps a 4-manifold Hausdorff and second countable, so every total space of a
relative 2-handlebody has these properties.

## Main results

* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.t2Space`,
  `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.secondCountableTopology`: 2-handles.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.t2Space`,
  `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.secondCountableTopology`: total spaces.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- A point of the old manifold and a point of a cocore have disjoint neighbourhoods. -/
theorem IsTwoHandleAttachment.exists_disjoint [T2Space B] (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) {b : B} (hb : b ∉ attachingCircles T) (i : Fin n)
    (v : Kirby.UnknotZeroTrace.Disc) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ f b ∈ U ∧ h i (0, v) ∈ V ∧ Disjoint U V := by
  obtain ⟨ε, hε, hbε⟩ : ∃ ε > 0, b ∉ innerTubes T ε := by
    by_cases hx : ∃ i p, T i p = b
    · obtain ⟨j, ⟨u, y⟩, rfl⟩ := hx
      rw [hT.apply_mem_attachingCircles_iff, ← norm_eq_zero] at hb
      have h0 : 0 < ‖y.1‖ ^ 2 := by positivity
      refine ⟨‖y.1‖ ^ 2 / 2, by positivity, ?_⟩
      rintro ⟨k, u', y', h1, h2⟩
      obtain ⟨-, h3⟩ := hT.injective _ _ _ _ h2
      rw [show y' = y from congrArg Prod.snd h3] at h1
      linarith
    · exact ⟨1, one_pos, fun ⟨j, u, y, _, e⟩ => hx ⟨j, (u, y), e⟩⟩
  have hc := (isCompact_innerTubes hT ε).isClosed.isOpen_compl
  have hsub : (innerTubes T ε)ᶜ ⊆ (attachingCircles T)ᶜ := by
    refine compl_subset_compl.2 ?_
    rintro _ ⟨j, u, rfl⟩
    exact ⟨j, u, _, by simpa using hε.le, rfl⟩
  have hO : IsOpen {a : ℂ | ‖a‖ ^ 2 < ε} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨f '' (innerTubes T ε)ᶜ, h i '' ({a | ‖a‖ ^ 2 < ε} ×ˢ univ),
    isOpen_image_of_disjoint hX hc hsub,
    (hX.handle_isLocalDiffeomorph i).isOpenMap _ (hO.prod isOpen_univ), ⟨b, hbε, rfl⟩,
    ⟨(0, v), ⟨by simpa using hε, mem_univ _⟩, rfl⟩, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨c, hc, rfl⟩ ⟨⟨a, w⟩, ⟨ha, -⟩, e⟩
  by_cases h0 : a = 0
  · rw [h0] at e
    exact hX.handle_zero_ne (hsub hc) i w e
  · rw [hX.handle_eq_of_ne_zero h0] at e
    have h1 := hX.injOn (fun h => bowl_ne_zero (norm_ne_zero_iff.2 h0) w.val
      (hT.apply_mem_attachingCircles_iff.1 h)) (hsub hc) e
    exact hc ⟨i, _, _, by rw [norm_bowl, abs_norm]; exact le_of_lt ha, h1⟩

/-- Attaching 2-handles keeps a 4-manifold Hausdorff. -/
theorem IsTwoHandleAttachment.t2Space [T2Space B] (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) : T2Space X := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x <;>
    obtain ⟨c, hc, rfl⟩ | ⟨j, w, rfl⟩ := hX.exists_eq y
  · obtain ⟨U, V, hU, hV, hbU, hcV, hd⟩ := t2_separation fun h : b = c => hxy (by rw [h])
    have ho := hT.isClosed_attachingCircles.isOpen_compl
    refine ⟨f '' (U ∩ (attachingCircles T)ᶜ), f '' (V ∩ (attachingCircles T)ᶜ),
      isOpen_image_of_disjoint hX (hU.inter ho) inter_subset_right,
      isOpen_image_of_disjoint hX (hV.inter ho) inter_subset_right, ⟨b, ⟨hbU, hb⟩, rfl⟩,
      ⟨c, ⟨hcV, hc⟩, rfl⟩, ?_⟩
    rw [disjoint_left]
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩ ⟨q, ⟨hq, hq'⟩, e⟩
    rw [hX.injOn hq' hp' e] at hq
    exact disjoint_left.1 hd hp hq
  · exact hX.exists_disjoint hT hb j w
  · obtain ⟨U, V, hU, hV, h1, h2, hd⟩ := hX.exists_disjoint hT hc i v
    exact ⟨V, U, hV, hU, h2, h1, hd.symm⟩
  · have ho := fun i => (hX.handle_isLocalDiffeomorph i).isOpenMap
    by_cases hij : i = j
    · subst hij
      obtain ⟨U, V, hU, hV, hvU, hwV, hd⟩ := t2_separation fun h : v = w => hxy (by rw [h])
      refine ⟨h i '' (univ ×ˢ U), h i '' (univ ×ˢ V), ho i _ (isOpen_univ.prod hU),
        ho i _ (isOpen_univ.prod hV), ⟨_, ⟨mem_univ _, hvU⟩, rfl⟩, ⟨_, ⟨mem_univ _, hwV⟩, rfl⟩, ?_⟩
      rw [disjoint_left]
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ ⟨q, ⟨-, hq⟩, e⟩
      rw [(hX.eq_of_handle_eq hT e).2] at hq
      exact disjoint_left.1 hd hp hq
    · refine ⟨range (h i), range (h j), (ho i).isOpen_range, (ho j).isOpen_range, ⟨_, rfl⟩,
        ⟨_, rfl⟩, ?_⟩
      rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, e⟩
      exact hij (hX.eq_of_handle_eq hT e).1.symm

/-- Attaching 2-handles keeps a 4-manifold second countable. -/
theorem IsTwoHandleAttachment.secondCountableTopology [SecondCountableTopology B] [T2Space B]
    (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h) : SecondCountableTopology X := by
  have : SecondCountableTopology Kirby.UnknotZeroTrace.Disc :=
    Kirby.UnknotZeroTrace.Disc.isEmbedding_val.secondCountableTopology
  let Φ : ((attachingCircles T)ᶜ : Set B) ⊕ (Σ _ : Fin n, ℂ × Kirby.UnknotZeroTrace.Disc) → X :=
    Sum.elim (fun b => f b) fun p => h p.1 p.2
  have ho := hT.isClosed_attachingCircles.isOpen_compl
  have h1 : IsOpenMap Φ := by
    refine IsOpenMap.sumElim (fun U hU => ?_) (isOpenMap_sigma.2 fun i =>
      (hX.handle_isLocalDiffeomorph i).isOpenMap)
    rw [← image_image f Subtype.val]
    exact isOpen_image_of_disjoint hX (ho.isOpenMap_subtype_val _ hU) (by simp)
  have h2 : Continuous Φ := by
    refine Continuous.sumElim (continuous_iff_continuousAt.2 fun b => ?_) (continuous_sigma fun i =>
      (hX.handle_isLocalDiffeomorph i).contMDiff.continuous)
    exact (hX.isLocalDiffeomorphAt b b.2).contMDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt
  have h3 : Surjective Φ := fun x => by
    obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
    · exact ⟨Sum.inl ⟨b, hb⟩, rfl⟩
    · exact ⟨Sum.inr ⟨i, 0, v⟩, rfl⟩
  exact (h1.isQuotientMap h2 h3).secondCountableTopology h1

/-- The 4-manifold of the 1-handles is second countable. -/
theorem Region.secondCountableTopology_body (R : Region) : SecondCountableTopology R.Body := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  exact R.isOpenQuotientMap_toBody.isQuotientMap.secondCountableTopology
    R.isOpenQuotientMap_toBody.isOpenMap

namespace Handlebody.IsTotalSpace

variable {s t : ℕ} {W : Handlebody s t} [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) X}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}

/-- Every total space is Hausdorff. -/
theorem t2Space (hW : W.IsTotalSpace o T f h) : T2Space X :=
  hW.isTwoHandleAttachment.t2Space hW.isHalfTubeFamily

/-- Every total space is second countable. -/
theorem secondCountableTopology (hW : W.IsTotalSpace o T f h) : SecondCountableTopology X :=
  have := W.region.secondCountableTopology_body
  hW.isTwoHandleAttachment.secondCountableTopology hW.isHalfTubeFamily

end Handlebody.IsTotalSpace

end FurtherNotions.RelativeHandlebody

end
