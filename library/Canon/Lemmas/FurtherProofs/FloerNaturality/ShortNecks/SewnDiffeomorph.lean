/-
Diffeomorphisms of the surfaces of models that extend those of the old surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.MarkedSurface
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation

/-!
# Sewn diffeomorphisms

A diffeomorphism of two surfaces that carries one coordinate disc to another one extends, by the
identity of the torus, to a diffeomorphism of the surfaces sewn to the torus at these discs.

## Main definitions

* `FurtherProofs.FloerNaturality.IsMatched`: one coordinate is carried to the other.
* `FurtherProofs.FloerNaturality.sewnDiffeomorph`: the extension.
* `FurtherProofs.FloerNaturality.sewnMarking`: the sewn surface of a marked surface.

## Main results

* `FurtherProofs.FloerNaturality.sewnDiffeomorph_oldMap`,
  `FurtherProofs.FloerNaturality.sewnDiffeomorph_newMap`: its values on the two pieces.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {c : BoundaryCoordinates X 1}
  {c' : BoundaryCoordinates Y 1}

omit [RiemannSurface X] [RiemannSurface Y] in
/-- The map `Z` carries the coordinate `c`, with values in the disc of radius four, to `c'`. -/
structure IsMatched (c : BoundaryCoordinates X 1) (c' : BoundaryCoordinates Y 1)
    (Z : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) : Prop where
  target : (c.coord 0).target = ball 0 4
  target' : (c'.coord 0).target = ball 0 4
  mem_source : ∀ x ∈ (c.coord 0).source, Z x ∈ (c'.coord 0).source
  coord_eq : ∀ x ∈ (c.coord 0).source, c'.coord 0 (Z x) = c.coord 0 x

namespace IsMatched

variable {Z : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y} (h : IsMatched c c' Z)

include h

omit [RiemannSurface X] [RiemannSurface Y] in
/-- The inverse carries the coordinates back. -/
theorem symm : IsMatched c' c Z.symm := by
  have key : ∀ y ∈ (c'.coord 0).source, Z.symm y = (c.coord 0).symm (c'.coord 0 y) := by
    intro y hy
    have hv : c'.coord 0 y ∈ (c.coord 0).target := by
      rw [h.target, ← h.target']
      exact (c'.coord 0).map_source hy
    have hx := (c.coord 0).map_target hv
    refine Z.toEquiv.symm_apply_eq.2 ((c'.coord 0).injOn hy (h.mem_source _ hx) ?_)
    exact ((h.coord_eq _ hx).trans ((c.coord 0).right_inv hv)).symm
  refine ⟨h.target', h.target, fun y hy => ?_, fun y hy => ?_⟩ <;> rw [key y hy]
  · exact (c.coord 0).map_target (by rw [h.target, ← h.target']; exact (c'.coord 0).map_source hy)
  · exact (c.coord 0).right_inv (by rw [h.target, ← h.target']; exact (c'.coord 0).map_source hy)

/-- The old piece is carried to the old piece. -/
theorem mem_oldMap_source {x : X} (hx : x ∈ (oldMap c).source) : Z x ∈ (oldMap c').source := by
  rw [oldMap_source] at hx ⊢
  rintro ⟨v, hv, hvx⟩
  have hv' : v ∈ (c'.coord 0).target := h.target' ▸ closedBall_subset_ball (by norm_num) hv
  have hy := (c'.coord 0).map_target hv'
  have h1 := h.symm.coord_eq _ hy
  have h2 := h.symm.mem_source _ hy
  rw [(c'.coord 0).right_inv hv', hvx, Z.symm_apply_apply] at h1
  rw [hvx, Z.symm_apply_apply] at h2
  exact hx ⟨v, hv, by rw [← h1, (c.coord 0).left_inv h2]⟩

end IsMatched

omit [RiemannSurface X] [RiemannSurface Y] in
/-- The shrunk coordinates match too. -/
theorem IsMatched.shrunk {c₀ : BoundaryCoordinates X 1} {c₀' : BoundaryCoordinates Y 1} {l : ℝ}
    {Z : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y} (h : IsMatched c₀ c₀' Z) (hc : IsShrunkCoordinate c c₀ l)
    (hc' : IsShrunkCoordinate c' c₀' l) : IsMatched c c' Z where
  target := hc.target
  target' := hc'.target
  mem_source x hx := by
    obtain ⟨h1, h2⟩ := (hc.mem_source x).1 hx
    exact (hc'.mem_source _).2 ⟨h.mem_source x h1, by rwa [h.coord_eq x h1]⟩
  coord_eq x hx := by
    obtain ⟨h1, h2⟩ := (hc.mem_source x).1 hx
    have hx' : Z x ∈ (c'.coord 0).source :=
      (hc'.mem_source _).2 ⟨h.mem_source x h1, by rwa [h.coord_eq x h1]⟩
    have h3 := hc'.coord_eq _ hx'
    rw [h.coord_eq x h1, hc.coord_eq x hx] at h3
    exact (mul_left_cancel₀ (by exact_mod_cast hc.pos.ne') h3).symm

open Classical in
/-- The map of the sewn surfaces that is `Z` on the old piece and the identity on the torus. -/
def sewnMap (c : BoundaryCoordinates X 1) (c' : BoundaryCoordinates Y 1) (Z : X → Y)
    (q : ModelSurface c) : ModelSurface c' :=
  if q ∈ (newMap c).target then newMap c' ((newMap c).symm q)
  else oldMap c' (Z ((oldMap c).symm q))

/-- On the torus it is the identity. -/
theorem sewnMap_newMap (c' : BoundaryCoordinates Y 1) (Z : X → Y) {y : AngleTorus}
    (hy : y ∈ (newMap c).source) : sewnMap c c' Z (newMap c y) = newMap c' y := by
  rw [sewnMap, if_pos ((newMap c).map_source hy), (newMap c).left_inv hy]

variable {Z : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y}

/-- On the old piece it is `Z`. -/
theorem IsMatched.sewnMap_oldMap (h : IsMatched c c' Z) {x : X} (hx : x ∈ (oldMap c).source) :
    sewnMap c c' Z (oldMap c x) = oldMap c' (Z x) := by
  by_cases hn : oldMap c x ∈ (newMap c).target
  · have hxc := mem_coord_source_of_mem_newMap_target c hx hn
    have hT : (torusCoordinates.coord 0).symm (c.coord 0 x)⁻¹ ∈ (newMap c).source := by
      obtain ⟨-, -, hy, hy'⟩ := coord_of_oldMap_eq_newMap c hx ((newMap c).map_target hn)
        ((newMap c).right_inv hn).symm
      rw [← hy', (torusCoordinates.coord 0).left_inv hy]
      exact (newMap c).map_target hn
    rw [oldMap_eq_newMap c hx hxc, sewnMap_newMap c' _ hT,
      oldMap_eq_newMap c' (h.mem_oldMap_source hx) (h.mem_source x hxc), h.coord_eq x hxc]
  · rw [sewnMap, if_neg hn, (oldMap c).left_inv hx]

/-- It is smooth. -/
theorem IsMatched.contMDiff_sewnMap (h : IsMatched c c' Z) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sewnMap c c' Z) := fun q => by
  rcases mem_oldMap_target_or c q with hq | hq
  · have h1 := (contMDiffOn_real (contMDiffOn_oldMap c).2).contMDiffAt
      ((oldMap c).open_target.mem_nhds hq)
    have h2 := (contMDiffOn_real (contMDiffOn_oldMap c').1).contMDiffAt
      ((oldMap c').open_source.mem_nhds (h.mem_oldMap_source ((oldMap c).map_target hq)))
    refine (h2.comp q ((Z.contMDiff _).comp q h1)).congr_of_eventuallyEq
      (eventually_of_mem ((oldMap c).open_target.mem_nhds hq) fun p hp => ?_)
    conv_lhs => rw [← (oldMap c).right_inv hp]
    exact h.sewnMap_oldMap ((oldMap c).map_target hp)
  · have hs : (newMap c).source = (newMap c').source := by
      rw [newMap_source c h.target, newMap_source c' h.target']
    have h1 := (contMDiffOn_real (contMDiffOn_newMap c).2).contMDiffAt
      ((newMap c).open_target.mem_nhds hq)
    have h2 := (contMDiffOn_real (contMDiffOn_newMap c').1).contMDiffAt
      ((newMap c').open_source.mem_nhds (hs ▸ (newMap c).map_target hq))
    refine (h2.comp q h1).congr_of_eventuallyEq
      (eventually_of_mem ((newMap c).open_target.mem_nhds hq) fun p hp => ?_)
    exact if_pos hp

/-- The map back is inverse to it. -/
theorem IsMatched.leftInverse_sewnMap (h : IsMatched c c' Z) :
    LeftInverse (sewnMap c' c Z.symm) (sewnMap c c' Z) := fun q => by
  rcases mem_oldMap_target_or c q with hq | hq
  · rw [← (oldMap c).right_inv hq, h.sewnMap_oldMap ((oldMap c).map_target hq),
      h.symm.sewnMap_oldMap (h.mem_oldMap_source ((oldMap c).map_target hq)), Z.symm_apply_apply]
  · have hy := (newMap c).map_target hq
    have hy' : (newMap c).symm q ∈ (newMap c').source := by
      rwa [newMap_source c' h.target', ← newMap_source c h.target]
    rw [← (newMap c).right_inv hq, sewnMap_newMap c' _ hy, sewnMap_newMap c _ hy']

/-- **The sewn diffeomorphism**: `Z` on the old piece and the identity on the torus. -/
def sewnDiffeomorph (h : IsMatched c c' Z) :
    ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c' where
  toFun := sewnMap c c' Z
  invFun := sewnMap c' c Z.symm
  left_inv := h.leftInverse_sewnMap
  right_inv := h.symm.leftInverse_sewnMap
  contMDiff_toFun := h.contMDiff_sewnMap
  contMDiff_invFun := h.symm.contMDiff_sewnMap

/-- On the old piece it is `Z`. -/
theorem sewnDiffeomorph_oldMap (h : IsMatched c c' Z) {x : X} (hx : x ∈ (oldMap c).source) :
    sewnDiffeomorph h (oldMap c x) = oldMap c' (Z x) :=
  h.sewnMap_oldMap hx

/-- On the torus it is the identity. -/
theorem sewnDiffeomorph_newMap (h : IsMatched c c' Z) {y : AngleTorus}
    (hy : y ∈ (newMap c).source) : sewnDiffeomorph h (newMap c y) = newMap c' y :=
  sewnMap_newMap c' Z hy

/-- A biholomorphism is differentiable over the reals and preserves orientation. -/
theorem mdifferentiableAt_and_det_pos {V W : Type*} [TopologicalSpace V] [ChartedSpace ℂ V]
    [TopologicalSpace W] [ChartedSpace ℂ W] (e : OpenPartialHomeomorph V W)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {x : V}
    (hx : x ∈ e.source) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det :=
  ⟨((contMDiffOn_real he.1).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp),
    det_mfderiv_pos e he.1 he.2 hx⟩

/-- It preserves orientation when `Z` does. -/
theorem isOrientationPreservingOn_sewnDiffeomorph (h : IsMatched c c' Z)
    (hZ : IsOrientationPreservingOn Z univ) :
    IsOrientationPreservingOn (sewnDiffeomorph h) univ := fun q _ => by
  rcases mem_oldMap_target_or c q with hq | hq
  · have hx := (oldMap c).map_target hq
    have h1 := mdifferentiableAt_and_det_pos (oldMap c).symm (contMDiffOn_oldMap c).symm hq
    have h2 := mdifferentiableAt_and_det_pos (oldMap c') (contMDiffOn_oldMap c')
      (h.mem_oldMap_source hx)
    have h3 := BP.det_mfderiv_comp_pos (h1.1) ((Z.mdifferentiable (by simp)) _) h1.2
      (hZ _ (mem_univ _))
    have h4 := BP.det_mfderiv_comp_pos (((Z.mdifferentiable (by simp)) _).comp _ h1.1) h2.1 h3 h2.2
    have he : sewnDiffeomorph h =ᶠ[𝓝 q] oldMap c' ∘ Z ∘ (oldMap c).symm :=
      eventually_of_mem ((oldMap c).open_target.mem_nhds hq) fun p hp => by
        conv_lhs => rw [← (oldMap c).right_inv hp]
        exact sewnDiffeomorph_oldMap h ((oldMap c).map_target hp)
    rw [he.mfderiv_eq]
    exact h4
  · have hs : (newMap c).source = (newMap c').source := by
      rw [newMap_source c h.target, newMap_source c' h.target']
    have hx := (newMap c).map_target hq
    have h1 := mdifferentiableAt_and_det_pos (newMap c).symm (contMDiffOn_newMap c).symm hq
    have h2 := mdifferentiableAt_and_det_pos (newMap c') (contMDiffOn_newMap c') (hs ▸ hx)
    have h4 := BP.det_mfderiv_comp_pos h1.1 h2.1 h1.2 h2.2
    have he : sewnDiffeomorph h =ᶠ[𝓝 q] newMap c' ∘ (newMap c).symm :=
      eventually_of_mem ((newMap c).open_target.mem_nhds hq) fun p hp => by
        conv_lhs => rw [← (newMap c).right_inv hp]
        exact sewnDiffeomorph_newMap h ((newMap c).map_target hp)
    rw [he.mfderiv_eq]
    exact h4

/-- The sewn surface of a marked surface, marked by the sewn surface. -/
def sewnMarking {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {c : BoundaryCoordinates X 1} (Z : MarkedSurface X) {c' : BoundaryCoordinates Z.Carrier 1}
    (h : IsMatched c c' Z.map) : MarkedSurface (ModelSurface c) where
  Carrier := ModelSurface c'
  map := sewnDiffeomorph h
  isOrientationPreservingOn :=
    isOrientationPreservingOn_sewnDiffeomorph h Z.isOrientationPreservingOn

end FurtherProofs.FloerNaturality

end
