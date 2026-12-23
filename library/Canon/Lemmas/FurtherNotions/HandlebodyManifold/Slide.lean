/-
Slides of 2-handles do not change the 4-manifold.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RingMove
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RingTubes
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Stages
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Transport
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoHandles
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Uniqueness
import Canon.Lemmas.FurtherNotions.KirbySlide.FrontOrientation

/-!
# Slides of 2-handles

A slide of framed links replaces one component by its sum, along a flat band, with a parallel copy
of another one.  The 2-handle along the other component is attached first; in the new 4-manifold the
first component moves over this handle to its sum with the parallel copy.  So the 4-manifolds of the
two links are diffeomorphic.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_of_isLinkSlide`: a slide of 2-handles.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsSlide.exists_diffeomorph`: a slide of a relative
  2-handlebody.
-/

open Set Function Metric Skein Skein.PlanarAnnuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open FurtherNotions.KirbySlide (wideDisc ring_eq exists_isPiece)
open Kirby.UnknotZeroTrace (Disc)

section Orientation

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  [IsManifold (𝓡∂ 4) 1 B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) 1 Y]
  {n m : ℕ} {T : Fin n → Circle × EuclideanHalfSpace 3 → B}
  {S : Fin m → Circle × EuclideanHalfSpace 3 → B} {f : B → X} {h : Fin n → ℂ × Disc → X}
  {g : X → Y} {k : Fin m → ℂ × Disc → Y} {o : Manifold.Orientation (𝓡∂ 4) B}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oY : Manifold.Orientation (𝓡∂ 4) Y}

/-- Two stages preserve orientation when each of them does. -/
theorem IsTwoHandleAttachment.preservesAt_append (hX : IsTwoHandleAttachment T f h)
    (hTS : IsHalfTubeFamily (Fin.append T S))
    (hY : IsTwoHandleAttachment (fun j => f ∘ S j) g k)
    (ho : ∀ x ∉ attachingCircles T, o.PreservesAt oX f x)
    (ho' : ∀ x ∉ attachingCircles fun j => f ∘ S j, oX.PreservesAt oY g x) :
    ∀ x ∉ attachingCircles (Fin.append T S), o.PreservesAt oY (g ∘ f) x := fun x hx => by
  rw [attachingCircles_fin_append, mem_union, not_or] at hx
  have h1 : f x ∉ attachingCircles fun j => f ∘ S j := by
    rintro ⟨j, u, e⟩
    exact hx.2 ⟨j, u, hX.injOn (hTS.notMem_attachingCircles j _) hx.1 e⟩
  exact (ho' _ h1).comp (ho x hx.1) ((hY.isLocalDiffeomorphAt _ h1).mdifferentiableAt (by simp))
    ((hX.isLocalDiffeomorphAt _ hx.1).mdifferentiableAt (by simp))

/-- The map of a diffeomorphic 4-manifold preserves orientation when the diffeomorphism does. -/
theorem IsTwoHandleAttachment.preservesAt_map {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanHalfSpace 4) C] [IsManifold (𝓡∂ 4) 1 C]
    {oC : Manifold.Orientation (𝓡∂ 4) C} (hX : IsTwoHandleAttachment T f h)
    {ι : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ C} (hι : o.Preserves oC ι)
    (ho : ∀ x ∉ attachingCircles T, o.PreservesAt oX f x) :
    ∀ y ∉ attachingCircles (fun i => ι ∘ T i), oC.PreservesAt oX (f ∘ ι.symm) y := fun y hy => by
  have h1 : ι.symm y ∉ attachingCircles T := fun h => hy (by
    rwa [← ι.apply_symm_apply y, apply_mem_attachingCircles_iff])
  exact (ho _ h1).comp (hι.diffeomorph_symm y)
    ((hX.isLocalDiffeomorphAt _ h1).mdifferentiableAt (by simp))
    (ι.symm.mdifferentiable (by simp) y)

end Orientation

section Slide

variable {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] [T2Space B]
  [IsManifold (𝓡∂ 4) ∞ B] [IsManifold (𝓡∂ 4) 1 B]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] {j : M → B}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) 1 X'] {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {f : B → X} {h : Fin n → ℂ × Disc → X}
  {T' : Fin n' → Circle × EuclideanHalfSpace 3 → B} {f' : B → X'} {h' : Fin n' → ℂ × Disc → X'}

/-- **The slide of a 2-handle over another one** does not change the 4-manifold.  The 3-manifold `M`
is embedded in the boundary of the 4-manifold `B`, and 2-handles are attached to `B` along half
tubes over two framed links in `M`, one of which is a slide of the other. -/
theorem exists_diffeomorph_of_isLinkSlide (oM : Manifold.Orientation (𝓡 3) M)
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hi : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)) (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (j x))
    {L L' : FramedLink (𝓡 3) M} (hL : IsLinkSlide L L') (hT : IsHalfTubeFamily T)
    (hTL : tubeBands T = j '' L) (hT' : IsHalfTubeFamily T') (hTL' : tubeBands T' = j '' L')
    (hX : IsTwoHandleAttachment T f h) (hX' : IsTwoHandleAttachment T' f' h')
    {o : Manifold.Orientation (𝓡∂ 4) B} {oX : Manifold.Orientation (𝓡∂ 4) X}
    {oX' : Manifold.Orientation (𝓡∂ 4) X'} (ho : ∀ x ∉ attachingCircles T, o.PreservesAt oX f x)
    (ho' : ∀ x ∉ attachingCircles T', o.PreservesAt oX' f' x) :
    ∃ F : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X', oX.Preserves oX' F := by
  -- the slide happens in a piece of the plane
  obtain ⟨p, C, ε, h0, h1, hp, hLC, hLC'⟩ := exists_isPiece hL
  have hpz : ∀ z ∈ wideDisc ε, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ p z := fun z hz =>
    hp.contMDiffOn.contMDiffAt ((wideDisc ε).isOpen.mem_nhds hz)
  have hp' : IsBoundaryPiece (j ∘ p) (wideDisc ε) :=
    ⟨fun z hz => (hj _).comp z (hpz z hz), fun z hz => by
      rw [mfderiv_comp z (hj.mdifferentiable (by simp) _) ((hpz z hz).mdifferentiableAt (by simp))]
      exact (hd _).comp (hp.injective_mfderiv z hz), hi.comp_injOn hp.injOn, fun z _ => hb _⟩
  have hring : ring (-3) 1 ⊆ wideDisc ε ∧ Disjoint (ring 3 1) (ring (-3) 1) := by
    simp only [ring_eq, sub_neg_eq_add]
    refine ⟨fun z hz => ?_, disjoint_left.2 fun z hz hz' => ?_⟩ <;>
      obtain ⟨h2, h3, h4⟩ := norm_add_three_add z
    · exact ⟨by linarith [hz.2], by linarith [hz.1], by linarith [hz.2]⟩
    · linarith [hz.2, hz'.2]
  have hring' : ring 0 6 ⊆ wideDisc ε ∧ Disjoint (ring 3 1) (ring 0 6) := by
    simp only [ring_eq, sub_zero]
    refine ⟨fun z hz => ?_, disjoint_left.2 fun z hz hz' => ?_⟩ <;>
      obtain ⟨h2, h3, h4⟩ := norm_add_three_add z
    · exact ⟨by linarith [hz.2], by linarith [hz.1], by linarith [hz.1]⟩
    · linarith [hz.2, hz'.1]
  -- the handle over the first ring is attached before the others
  obtain ⟨m, S₂, S, hS, hS₂, hS₂b, hSb⟩ := exists_halfTubes_ring oM hj hi hd hb hp h0 one_pos
    hring.1 hring.2
  obtain ⟨m', S₂', S', hS', hS₂', hS₂b', hSb'⟩ := exists_halfTubes_ring oM hj hi hd hb hp h0
    (by norm_num) hring'.1 hring'.2
  obtain ⟨Z, _, _, _, _, _, oZ, g, k, hZ, hZo⟩ := exists_isTwoHandleAttachment o hS.left
  obtain ⟨Z', _, _, _, _, _, oZ', g', k', hZ', hZo'⟩ := exists_isTwoHandleAttachment o hS'.left
  have hgS := hZ.isHalfTubeFamily_comp hS
  have hgS' := hZ'.isHalfTubeFamily_comp hS'
  obtain ⟨Y, _, _, _, _, _, oY, e, l, hY, hYo⟩ := exists_isTwoHandleAttachment oZ hgS
  obtain ⟨Y', _, _, _, _, _, oY', e', l', hY', hYo'⟩ := exists_isTwoHandleAttachment oZ' hgS'
  have hunion : ∀ A : Set ℂ, j '' (p '' ring 3 1) ∪ j '' (C ∪ p '' A) =
      j '' (C ∪ p '' (A ∪ ring 3 1)) := fun A => by
    rw [← image_union j, image_union p, union_left_comm, union_comm (p '' ring 3 1)]
  obtain ⟨F₁, -, hF₁⟩ := hX.exists_diffeomorph_of_bands hT hS (hZ.append hS hY) (by
    change tubeBands T = tubeBands (Fin.append S₂ S)
    rw [hTL, tubeBands_append, hS₂b, hSb, hLC, hunion]) isOpen_univ (subset_univ _)
  obtain ⟨F₁', -, hF₁'⟩ := (hZ'.append hS' hY').exists_diffeomorph_of_bands hS' hT' hX' (by
    change tubeBands (Fin.append S₂' S') = tubeBands T'
    rw [hTL', tubeBands_append, hS₂b', hSb', hLC', hunion]) isOpen_univ (subset_univ _)
  -- the two manifolds with the first handle are diffeomorphic
  have hring3 := ring_three_subset h0
  obtain ⟨U, hU, hU3, hUK⟩ : ∃ U : Set B, IsOpen U ∧ j '' (p '' ring 3 1) ⊆ U ∧
      Disjoint U (j '' (C ∪ p '' ring (-3) 1)) := by
    have hpc : ∀ A ⊆ (wideDisc ε : Set ℂ), IsCompact A → IsCompact (p '' A) := fun A hA hAc =>
      hAc.image_of_continuousOn fun z hz => (hpz z (hA hz)).continuousAt.continuousWithinAt
    obtain ⟨U, V, hU, hV, hU3, hVK, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      ((hpc _ hring3 (isCompact_ring 3 1)).image hj.continuous)
      ((C.isCompact_coe.union (hpc _ hring.1 (isCompact_ring _ _))).image hj.continuous)
      (disjoint_image_of_injective hi (disjoint_union_right.2
        ⟨(hp.disjoint.mono_right (image_mono hring3)).symm, disjoint_image_image fun x hx y hy e =>
          disjoint_left.1 hring.2 hx (hp.injOn (hring3 hx) (hring.1 hy) e ▸ hy)⟩))
    exact ⟨U, hU, hU3, hUV.mono_right hVK⟩
  obtain ⟨Θ, hΘ, hΘo⟩ := hZ.exists_diffeomorph_of_bands hS.left hS'.left hZ'
    (hS₂b.trans hS₂b'.symm) hU (hS₂b.trans_subset hU3)
  -- the second ring moves over the first handle
  obtain ⟨Ψ, hΨo, hΨC, hΨ⟩ := exists_diffeomorph_ring hZ' hp' h0 h1 hS₂' (K := j '' C)
    (C.isCompact_coe.image hj.continuous) (by
      rw [image_comp]
      exact disjoint_image_of_injective hi hp.disjoint)
  obtain ⟨F₂, -, hF₂⟩ := (hY.map (Θ.trans Ψ)).exists_diffeomorph_of_bands (hgS.map (Θ.trans Ψ))
    hgS' hY' (by
      change tubeBands (fun i => (Θ.trans Ψ) ∘ g ∘ S i) = tubeBands fun i => g' ∘ S' i
      rw [tubeBands_comp, tubeBands_comp, tubeBands_comp, hSb, hSb']
      have h2 : Θ '' (g '' (j '' (C ∪ p '' ring (-3) 1))) =
          g' '' (j '' (C ∪ p '' ring (-3) 1)) := by
        rw [image_image]
        exact image_congr fun x hx => hΘ x fun hxU => disjoint_left.1 hUK hxU hx
      have h3 : Ψ '' (g' '' (j '' C)) = g' '' (j '' C) := by
        rw [image_image]
        exact image_congr fun x hx => hΨC x hx
      rw [Diffeomorph.coe_trans, image_comp, h2, image_union, image_union, image_union, h3,
        ← image_comp j, hΨ, image_comp j, ← image_union, ← image_union]) isOpen_univ (subset_univ _)
  have h2 := hF₁ o oX oY ho (hZ.preservesAt_append hS hY hZo hYo)
  have h3 := hF₁' o oY' oX' (hZ'.preservesAt_append hS' hY' hZo' hYo') ho'
  have h4 := hF₂ oZ' oY oY'
    (hY.preservesAt_map ((hΘo o oZ oZ' hZo hZo').diffeomorph_trans (hΨo oZ')) hYo) hYo'
  exact ⟨(F₁.trans F₂).trans F₁', (h2.diffeomorph_trans h4).diffeomorph_trans h3⟩

end Slide

/-- **Slides of 2-handles** do not change the total space. -/
theorem Handlebody.IsSlide.exists_diffeomorph {s t : ℕ} {W W' : Handlebody s t} (hW : W.IsSlide W')
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
    [IsManifold (𝓡∂ 4) 1 X'] {o : Manifold.Orientation (𝓡∂ 4) X}
    {o' : Manifold.Orientation (𝓡∂ 4) X'} {n n' : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
    {h : Fin n → ℂ × Disc → X} {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body}
    {f' : W'.region.Body → X'} {h' : Fin n' → ℂ × Disc → X'} (hX : W.IsTotalSpace o T f h)
    (hX' : W'.IsTotalSpace o' T' f' h') : ∃ F : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X', o.Preserves o' F := by
  obtain ⟨L, hL, rfl⟩ := hW
  obtain ⟨oM, -⟩ := W.region.exists_orientation (Module.finBasis ℝ Space).orientation
  exact exists_diffeomorph_of_isLinkSlide oM W.region.contMDiff_frontFace
    W.region.injective_frontFace W.region.injective_mfderiv_frontFace (fun x => by
      have h1 : W.region.frontFace x ∈ (𝓡∂ 4).boundary W.region.Body :=
        W.region.boundary_body ▸ mem_range_self x
      exact h1) hL hX.isHalfTubeFamily hX.link_eq.symm hX'.isHalfTubeFamily hX'.link_eq.symm
    hX.isTwoHandleAttachment hX'.isTwoHandleAttachment hX.preservesAt hX'.preservesAt

end FurtherNotions.RelativeHandlebody

end
