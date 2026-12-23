/-
Frames of a diagram that agree near its surface and balls.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Frame

/-!
# Frames that agree near the content

Two frames agree near the content of a diagram, its surface and inner balls, if their views agree
near the points seen there and the coordinates of each ball agree near the segments from the centre
to the points over the link.  Then the places, the linear maps there and the twists that fit are
the same.

## Main definitions and results

* `Lasagna.GlTwo.content D`, `Lasagna.GlTwo.segments C`: the points in question.
* `BallFrame.SameAt`: frames that are the same near the closed balls.
* `BallFrame.AgreesAt F F' p p'`: the relation, with `BallFrame.AgreesAt.symm`.
* `BallFrame.AgreesAt.place_eq`, `BallFrame.AgreesAt.coneLinear_eq`,
  `BallFrame.AgreesAt.coneDir_preimage`: what they share.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- The points of the surface and of the inner balls of a diagram. -/
def content (D : Lasagna.Diagram L T) : Set E4 := D.surface.carrier ∪ ⋃ i, (D.ball i).image

/-- The centre and the segments from there to a set of points of the sphere. -/
def segments (C : Set S3) : Set E4 :=
  insert 0 ((fun x : ℝ × S3 => x.1 • (x.2 : E4)) '' (Icc 0 1 ×ˢ C))

theorem norm_le_one_of_mem_segments {C : Set S3} {u : E4} (h : u ∈ segments C) : ‖u‖ ≤ 1 := by
  rcases h with rfl | ⟨⟨r, x⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
  · simp
  · rwa [norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_of_nonneg h0]

theorem coe_mem_segments {C : Set S3} {x : S3} (h : x ∈ C) : (x : E4) ∈ segments C :=
  Or.inr ⟨(1, x), ⟨right_mem_Icc.2 zero_le_one, h⟩, one_smul ℝ _⟩

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {D : Lasagna.Diagram L T}

namespace BallFrame

/-- Two frames are the same near the closed balls, the first at `p` and the second at `p'`. -/
structure SameAt (F : BallFrame P D) (F' : BallFrame P' D) (p : P) (p' : P') : Prop where
  /-- The views are equal. -/
  view : ∀ z, F'.view.toFun (p', z) = F.view.toFun (p, z)
  /-- The coordinates are equal near the closed unit ball. -/
  coord : ∀ i u, ‖u‖ ≤ 1 → ∀ᶠ v in 𝓝 u, F'.coord i (p', v) = F.coord i (p, v)

/-- Two frames agree near the content, the first at `p` and the second at `p'`. -/
structure AgreesAt (F : BallFrame P D) (F' : BallFrame P' D) (p : P) (p' : P') : Prop where
  /-- The views agree near the points seen in the content. -/
  view : ∀ z, F.view.toFun (p, z) ∈ content D →
    ∀ᶠ z' in 𝓝 z, F'.view.toFun (p', z') = F.view.toFun (p, z')
  /-- The same points are seen in the content. -/
  content_iff : ∀ z, F'.view.toFun (p', z) ∈ content D ↔ F.view.toFun (p, z) ∈ content D
  /-- The same points of the spheres are over the links. -/
  preimage : ∀ i, F'.sphereCoord i p' ⁻¹' (L i).carrier = F.sphereCoord i p ⁻¹' (L i).carrier
  /-- The coordinates agree near the segments to these points. -/
  coord : ∀ i, ∀ u ∈ segments (F.sphereCoord i p ⁻¹' (L i).carrier),
    ∀ᶠ u' in 𝓝 u, F'.coord i (p', u') = F.coord i (p, u')

namespace AgreesAt

variable {F : BallFrame P D} {F' : BallFrame P' D} {p : P} {p' : P'} (h : F.AgreesAt F' p p')
include h

theorem symm : F'.AgreesAt F p' p where
  view z hz := (h.view z ((h.content_iff z).1 hz)).mono fun _ e => e.symm
  content_iff z := (h.content_iff z).symm
  preimage i := (h.preimage i).symm
  coord i u hu := (h.coord i u (h.preimage i ▸ hu)).mono fun _ e => e.symm

theorem middle_eq (i : ι) : F'.middle i p' = F.middle i p :=
  (h.coord i 0 (mem_insert 0 _)).self_of_nhds

/-- **The places are the same.** -/
theorem place_eq (i : ι) : F'.place i p' = F.place i p := by
  obtain ⟨ht, hv⟩ := F.place_spec i p
  have e := (h.view (F.place i p) (Or.inr (mem_iUnion.2 ⟨i, hv ▸ F.middle_mem i p⟩))).self_of_nhds
  rw [BallFrame.place, h.middle_eq i, ← hv, ← e]
  exact F'.view.place_apply' p' _ ht

/-- The inverse coordinates agree near the images of the segments. -/
theorem coordInv_eventuallyEq (i : ι) {u : E4}
    (hu : u ∈ segments (F.sphereCoord i p ⁻¹' (L i).carrier)) :
    ∀ᶠ y in 𝓝 (F.coord i (p, u)), F'.coordInv i (p', y) = F.coordInv i (p, y) := by
  have hs := F.mem_source' i p u (norm_le_one_of_mem_segments hu)
  have ht := F.mem_target i hs
  have hc : ContinuousAt (fun y => F.coordInv i (p, y)) (F.coord i (p, u)) :=
    (F.contDiffAt_coordInv i ht).continuousAt.comp (f := fun y => (p, y))
      (continuous_const.prodMk continuous_id).continuousAt
  have h1 : ∀ᶠ y in 𝓝 (F.coord i (p, u)), (p, y) ∈ (F.chart i).target :=
    ((F.chart i).open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht
  have h2 : ∀ᶠ x in 𝓝 u, (p', x) ∈ (F'.chart i).source :=
    ((F'.chart i).open_source.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (F'.mem_source' i p' u (norm_le_one_of_mem_segments hu))
  have h3 := hc.tendsto.eventually (p := fun x => (p', x) ∈ (F'.chart i).source ∧
      F'.coord i (p', x) = F.coord i (p, x))
    (by rw [F.coordInv_coord i hs]; exact h2.and (h.coord i u hu))
  filter_upwards [h1, h3] with y hy ⟨hsrc, e⟩
  rw [F.coord_coordInv i hy] at e
  conv_lhs => rw [← e]
  exact F'.coordInv_coord i hsrc

/-- **The linear maps at the places are the same.** -/
theorem coneLinear_eq (i : ι) : F'.coneLinear i p' = F.coneLinear i p := by
  have hv : (fun z => F'.view.toFun (p', z)) =ᶠ[𝓝 (F.place i p)]
      fun z => F.view.toFun (p, z) :=
    h.view _ (Or.inr (mem_iUnion.2 ⟨i, (F.place_spec i p).2 ▸ F.middle_mem i p⟩))
  have e1 := hv.fderiv_eq (𝕜 := ℝ)
  have e2 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (h.coordInv_eventuallyEq i (mem_insert 0 _))
  have e : (F'.coneLinear i p' : E4 →L[ℝ] E4) = F.coneLinear i p := by
    simp only [F.coneLinear_coe, F'.coneLinear_coe, BallFrame.coneMapLinear, h.place_eq i,
      h.middle_eq i, e1]
    rw [show fderiv ℝ (fun x => F'.coordInv i (p', x)) (F.middle i p) =
      fderiv ℝ (fun x => F.coordInv i (p, x)) (F.middle i p) from e2]
  exact ContinuousLinearEquiv.ext (funext fun v => congrArg (fun A : E4 →L[ℝ] E4 => A v) e)

/-- Near the points over the links the sphere diffeomorphisms agree. -/
theorem sphereCoord_eventuallyEq (i : ι) {x : S3} (hx : F.sphereCoord i p x ∈ (L i).carrier) :
    ∀ᶠ x' in 𝓝 x, F'.sphereCoord i p' x' = F.sphereCoord i p x' := by
  have h1 := (continuous_subtype_val.tendsto x).eventually (h.coord i x (coe_mem_segments hx))
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := (D.ball i).exists_open'
  filter_upwards [h1] with x' e
  have e' : (D.ball i).sphereMap (F'.sphereCoord i p' x') =
      (D.ball i).sphereMap (F.sphereCoord i p x') :=
    ((F'.chart_sphere' i p' x').symm.trans e).trans (F.chart_sphere' i p x')
  exact Subtype.ext (hinj (hUc (sphere_subset_closedBall (F'.sphereCoord i p' x').2))
    (hUc (sphere_subset_closedBall (F.sphereCoord i p x').2)) e')

/-- **The same directions at a place are over the link**, so the same twists fit. -/
theorem coneDir_preimage (i : ι) :
    F'.coneDir i p' ⁻¹' (L i).carrier = F.coneDir i p ⁻¹' (L i).carrier := by
  simp only [BallFrame.coneDir, h.coneLinear_eq i, Diffeomorph.coe_trans, preimage_comp]
  rw [h.preimage i]

end AgreesAt

/-- The same frames agree near the content. -/
theorem SameAt.agreesAt {F : BallFrame P D} {F' : BallFrame P' D} {p : P} {p' : P'}
    (h : F.SameAt F' p p') : F.AgreesAt F' p p' where
  view _ _ := Eventually.of_forall h.view
  content_iff z := by rw [h.view z]
  preimage i := by
    obtain ⟨U, -, hUc, -, hinj, -, -⟩ := (D.ball i).exists_open'
    refine congrArg (fun f : S3 → S3 => f ⁻¹' (L i).carrier) (funext fun x => Subtype.ext ?_)
    exact hinj (hUc (sphere_subset_closedBall (F'.sphereCoord i p' x).2))
      (hUc (sphere_subset_closedBall (F.sphereCoord i p x).2))
      (((F'.chart_sphere' i p' x).symm.trans
        (h.coord i x (mem_sphere_zero_iff_norm.1 x.2).le).self_of_nhds).trans
          (F.chart_sphere' i p x))
  coord i u hu := h.coord i u (norm_le_one_of_mem_segments hu)

end BallFrame

end Lasagna.GlTwo

end
