/-
Surgery of a smooth sphere along a curve of a regular level with free outside.
-/
import Canon.Lemmas.Knot.SpanningStepOutside
import Canon.Lemmas.Knot.SphereSurgery.Inside
import Canon.Lemmas.Knot.SumPrinciple.SphereLevel

/-!
# Surgery of a smooth sphere along a curve of a regular level with free outside

Let `S` be a smooth sphere of `ℝ³`, let the plane `x = a` be transverse to `S`, and let a smooth
Jordan curve of the plane be a component of the cut of `S` by the plane whose *outside* contains
no point of `S`.  The inversion in a unit sphere centred at a point of the plane inside the curve
and off `S` exchanges the two sides of the curve; the inverted sphere is cut along the inverted
curve (`Knot.IsSmoothSphere.exists_surgery_of_inside`) and the result is carried back.  This
gives two disjoint smooth spheres with fewer curves in their cuts, which agree with `S` off a
closed set `N`; for a given compact set `Z` (a knot) that misses the centre and has no point on
the plane outside or on the curve, `N` can be taken disjoint from `Z`.

## Main statements

* `Knot.isClosed_image_inversion`: the image of a compact set under the inversion in a unit
  sphere is closed.
* `Knot.IsSmoothSphere.image_inversion`: the inversion carries a smooth sphere that misses its
  centre to a smooth sphere.
* `Knot.IsSmoothSphere.exists_surgery_of_outside`: the surgery.
-/

open scoped Manifold ContDiff
open Set Module Bruschlinsky

namespace Knot

/-- The inversion in a unit sphere is continuous off its centre. -/
theorem continuousOn_inversion_one (q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (EuclideanGeometry.inversion q 1) ({q}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
  (unitInversionChart q).continuousOn

/-- The image of the image of a set under the inversion in a unit sphere is the set. -/
theorem image_inversion_image (q : EuclideanSpace ℝ (Fin 3))
    (T : Set (EuclideanSpace ℝ (Fin 3))) :
    EuclideanGeometry.inversion q 1 '' (EuclideanGeometry.inversion q 1 '' T) = T := by
  rw [image_image]
  have h : (fun x => EuclideanGeometry.inversion q 1 (EuclideanGeometry.inversion q 1 x)) =
      id := funext fun x => EuclideanGeometry.inversion_inversion q one_ne_zero x
  rw [h, image_id]

/-- A point lies in the image of a set under the inversion in a unit sphere exactly when its
own image lies in the set. -/
theorem mem_image_inversion_iff {q p : EuclideanSpace ℝ (Fin 3)}
    {T : Set (EuclideanSpace ℝ (Fin 3))} :
    p ∈ EuclideanGeometry.inversion q 1 '' T ↔ EuclideanGeometry.inversion q 1 p ∈ T := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [EuclideanGeometry.inversion_inversion q one_ne_zero]
  · intro h
    exact ⟨_, h, EuclideanGeometry.inversion_inversion q one_ne_zero p⟩

/-- The image of a compact set under the inversion in a unit sphere is closed: off the centre
the inversion is a homeomorphism, and the images of the points other than the centre stay away
from the centre. -/
theorem isClosed_image_inversion (q : EuclideanSpace ℝ (Fin 3))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    IsClosed (EuclideanGeometry.inversion q 1 '' K) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  by_cases hpq : p = q
  · subst hpq
    by_contra hpK
    have hqK : p ∉ K := fun h => hpK ⟨p, h, EuclideanGeometry.inversion_self p 1⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall p
    have hR : 0 < max r 1 := lt_max_of_lt_right one_pos
    have hsub : EuclideanGeometry.inversion p 1 '' K ⊆
        {x : EuclideanSpace ℝ (Fin 3) | 1 / max r 1 ≤ dist x p} := by
      rintro _ ⟨k, hk, rfl⟩
      have hkp : k ≠ p := fun h => hqK (h ▸ hk)
      have hd : 0 < dist k p := dist_pos.2 hkp
      show 1 / max r 1 ≤ dist (EuclideanGeometry.inversion p 1 k) p
      rw [EuclideanGeometry.dist_inversion_center, one_pow]
      exact one_div_le_one_div_of_le hd ((Metric.mem_closedBall.1 (hr hk)).trans
        (le_max_left r 1))
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 3) | 1 / max r 1 ≤ dist x p} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have h1 : 1 / max r 1 ≤ dist p p := closure_minimal hsub hcl hp
    rw [dist_self] at h1
    exact absurd h1 (not_le.2 (one_div_pos.2 hR))
  · have hc : ContinuousAt (EuclideanGeometry.inversion q 1) p :=
      (continuousOn_inversion_one q).continuousAt (isOpen_compl_singleton.mem_nhds hpq)
    have h1 := hc.continuousWithinAt.mem_closure_image hp
    rw [image_inversion_image, hK.isClosed.closure_eq] at h1
    exact mem_image_inversion_iff.2 h1

/-- The inversion in a unit sphere carries a smooth sphere that misses its centre to a smooth
sphere. -/
theorem IsSmoothSphere.image_inversion {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∉ S) :
    IsSmoothSphere (EuclideanGeometry.inversion q 1 '' S) := by
  have hsrc : S ⊆ (unitInversionChart q).source := fun _ hp hpq => hq (hpq ▸ hp)
  have h1 := hS.isSpanning.image_chart (unitInversionChart_mem_maximalAtlas q) hsrc
  rw [image_empty] at h1
  have := hS.finite
  obtain ⟨hfin, hrank⟩ := finite_and_finrank_image_openPartialHomeomorph (unitInversionChart q)
    hsrc
  exact ⟨h1, hfin, hrank.trans hS.finrank_eq_zero⟩

/-- The inversion in a unit sphere centred on the plane `x = a` carries a surface without edge
to which the plane is transverse, and which misses the centre, to such a surface. -/
theorem IsRegularLevel.image_inversion {S : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    (h : IsRegularLevel ∅ S a) {z₀ : ℂ} (hz₀ : levelPoint a z₀ ∉ S) :
    IsRegularLevel ∅ (EuclideanGeometry.inversion (levelPoint a z₀) 1 '' S) a :=
  ⟨exists_isVelocityIn_image_inversion (fun _ hp hpq => hz₀ (hpq ▸ hp)) h.1,
    fun p hp => absurd hp (notMem_empty p)⟩

/-- **Surgery of a smooth sphere along a curve with free outside.**  Let `S` be a smooth sphere,
let the plane `x = a` be transverse to `S`, and let `γ` be a smooth Jordan curve of the plane
whose points lie on `S`, which is separated from the rest of the cut of `S` by the plane, and
whose outside contains no point of `S`.  Let `z₀` be a point inside the curve with
`levelPoint a z₀` off `S`, and let `Z` be a compact set that misses `levelPoint a z₀` and whose
points on the plane lie over the inside of `γ`.  Then there are disjoint smooth spheres `S₁`,
`S₂`, to which the plane is still transverse, and a closed set `N` disjoint from `Z` such that
off `N` the union `S₁ ∪ S₂` is `S`, the sets `S₁ \ N`, `S₂ \ N` are connected, the union meets
the plane in the cut of `S` without the curve, each of the two spheres contains the whole
component in the cut of `S` of each of its points on the plane, and its cut has fewer components
than the cut of `S`. -/
theorem IsSmoothSphere.exists_surgery_of_outside {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) {a : ℝ} (hreg : IsRegularLevel ∅ S a) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hout : ∀ z ∈ Jordan.outside (range γ), levelPoint a z ∉ S)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Jordan.inside (range γ)) (hz₀S : levelPoint a z₀ ∉ S)
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsCompact Z) (hz₀Z : levelPoint a z₀ ∉ Z)
    (hZin : ∀ p ∈ Z, p 0 = a → planeCoord p ∈ Jordan.inside (range γ)) :
    ∃ S₁ S₂ N : Set (EuclideanSpace ℝ (Fin 3)),
      IsSmoothSphere S₁ ∧ IsSmoothSphere S₂ ∧ Disjoint S₁ S₂ ∧
      IsRegularLevel ∅ S₁ a ∧ IsRegularLevel ∅ S₂ a ∧
      IsClosed N ∧ Disjoint N Z ∧ (∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) ∧
      IsConnected (S₁ \ N) ∧ IsConnected (S₂ \ N) ∧
      (∀ p, p 0 = a → (p ∈ S₁ ∪ S₂ ↔ p ∈ S ∧ planeCoord p ∉ range γ)) ∧
      (∀ p ∈ S₁, p 0 = a →
        connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ S₁) ∧
      (∀ p ∈ S₂, p 0 = a →
        connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ S₂) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) := by
  set o : EuclideanSpace ℝ (Fin 3) := levelPoint a z₀ with ho
  set ι : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    EuclideanGeometry.inversion o 1 with hι
  have hιι : ∀ p, ι (ι p) = p := fun p => EuclideanGeometry.inversion_inversion o one_ne_zero p
  have hιinj : Function.Injective ι := EuclideanGeometry.inversion_injective o one_ne_zero
  have hmem : ∀ (T : Set (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)),
      (p ∈ ι '' T ↔ ι p ∈ T) := fun T p => mem_image_inversion_iff
  have hιo : ι o = o := EuclideanGeometry.inversion_self o 1
  -- the inversion on the plane
  have hιlev : ∀ z : ℂ, ι (levelPoint a z) = levelPoint a (PlaneCurve.inversion z₀ z) :=
    fun z => inversion_levelPoint a z₀ z
  have hιlev' : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a →
      ι p = levelPoint a (PlaneCurve.inversion z₀ (planeCoord p)) := fun p hp => by
    rw [← hιlev, levelPoint_planeCoord_of_eq hp]
  have hinvol : ∀ z, PlaneCurve.inversion z₀ (PlaneCurve.inversion z₀ z) = z :=
    PlaneCurve.inversion_involutive z₀
  have hinvinj : Function.Injective (PlaneCurve.inversion z₀) :=
    (PlaneCurve.inversion_involutive z₀).injective
  have hz₀γ : z₀ ∉ range γ := fun h => (Jordan.disjoint_inside (range γ)).le_bot ⟨hz₀, h⟩
  have hne : ∀ w ∈ range γ, w ≠ z₀ := fun w hw h => hz₀γ (h ▸ hw)
  have hinvcont : ∀ z, z ≠ z₀ → ContinuousAt (PlaneCurve.inversion z₀) z := fun z h =>
    (PlaneCurve.continuousOn_inversion z₀).continuousAt (isOpen_compl_singleton.mem_nhds h)
  -- the inverted sphere
  have hS' : IsSmoothSphere (ι '' S) := hS.image_inversion hz₀S
  have hreg' : IsRegularLevel ∅ (ι '' S) a := hreg.image_inversion hz₀S
  have hmemS' : ∀ z : ℂ, (levelPoint a z ∈ ι '' S ↔ levelPoint a (PlaneCurve.inversion z₀ z) ∈ S) :=
    fun z => by rw [hmem, hιlev]
  -- the inverted curve
  have hγ₁ : Continuous (PlaneCurve.inversion z₀ ∘ γ) :=
    continuous_iff_continuousAt.2 fun x =>
      (hinvcont _ (hne _ (mem_range_self x))).comp hγ.continuousAt
  have hinj₁ : Function.Injective (PlaneCurve.inversion z₀ ∘ γ) := hinvinj.comp hinj
  have hrange₁ : range (PlaneCurve.inversion z₀ ∘ γ) = PlaneCurve.inversion z₀ '' range γ :=
    range_comp _ _
  have hsm₁ : ∀ z ∈ range (PlaneCurve.inversion z₀ ∘ γ),
      PlaneCurve.IsCurveAt (range (PlaneCurve.inversion z₀ ∘ γ)) z := by
    rw [hrange₁]
    rintro _ ⟨w, hw, rfl⟩
    exact (hsm w hw).inversion (hne w hw)
  have hγS₁ : ∀ z ∈ range (PlaneCurve.inversion z₀ ∘ γ), levelPoint a z ∈ ι '' S := by
    rw [hrange₁]
    rintro _ ⟨w, hw, rfl⟩
    rw [hmemS', hinvol]
    exact hγS w hw
  have hX₁ : levelPoint a ⁻¹' (ι '' S) = PlaneCurve.inversion z₀ '' (levelPoint a ⁻¹' S) := by
    ext z
    rw [mem_preimage, hmemS']
    constructor
    · intro h
      exact ⟨PlaneCurve.inversion z₀ z, h, hinvol z⟩
    · rintro ⟨w, hw, rfl⟩
      rw [hinvol]
      exact hw
  have hcl₁ : IsClosed (levelPoint a ⁻¹' (ι '' S) \ range (PlaneCurve.inversion z₀ ∘ γ)) := by
    rw [hX₁, hrange₁, ← image_sdiff hinvinj]
    have hK : IsCompact (levelPoint a ⁻¹' S \ range γ) :=
      (hS.isCompact_level a).of_isClosed_subset hcl sdiff_subset
    refine (hK.image_of_continuousOn fun z hz => ?_).isClosed
    refine (hinvcont z ?_).continuousWithinAt
    rintro rfl
    exact hz₀S hz.1
  have hin₁ : ∀ z ∈ Jordan.inside (range (PlaneCurve.inversion z₀ ∘ γ)),
      levelPoint a z ∉ ι '' S := by
    rw [hrange₁, PlaneCurve.inside_inversion hγ hinj hz₀]
    rintro z (rfl | ⟨w, hw, rfl⟩)
    · rw [hmemS', PlaneCurve.inversion_self]
      exact hz₀S
    · rw [hmemS', hinvol]
      exact hout w hw
  -- the inverted compact set, off the closed disc of the inverted curve
  have hZsrc : Z ⊆ ({o}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun p hp hpo => hz₀Z (hpo ▸ hp)
  have hZ' : IsCompact (ι '' Z) :=
    hZ.image_of_continuousOn ((continuousOn_inversion_one o).mono hZsrc)
  have hcell₁ : levelPoint a '' Jordan.cell (range (PlaneCurve.inversion z₀ ∘ γ)) ⊆
      (ι '' Z)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hzZ
    rw [hmem, hιlev] at hzZ
    have hzin := hZin _ hzZ (levelPoint_apply_zero a _)
    rw [planeCoord_levelPoint] at hzin
    rcases hz with hz | hz
    · rw [hrange₁, PlaneCurve.inside_inversion hγ hinj hz₀] at hz
      rcases hz with rfl | ⟨w, hw, rfl⟩
      · rw [PlaneCurve.inversion_self] at hzZ
        exact hz₀Z hzZ
      · rw [hinvol] at hzin
        exact (Jordan.disjoint_inside_outside (range γ)).le_bot ⟨hzin, hw⟩
    · rw [hrange₁] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hinvol] at hzin
      exact (Jordan.disjoint_inside (range γ)).le_bot ⟨hzin, hw⟩
  -- the surgery of the inverted sphere
  obtain ⟨S₁, S₂, N, -, -, -, -, -, hsph₁, hsph₂, hdisj, hreg₁, hreg₂, hNc, hNO, -, hoff, -, -,
      hconn₁, hconn₂, -, -, -, -, -, hcut, -, -, -, -⟩ :=
    hS'.exists_surgery_of_inside hreg' hγ₁ hinj₁ hsm₁ hγS₁ hcl₁ hin₁ hZ'.isClosed.isOpen_compl
      hcell₁ (A := ∅) isCompact_empty (fun p hp => absurd hp (notMem_empty p))
  -- the new spheres miss the centre
  have hoS : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), T ⊆ S₁ ∪ S₂ → o ∉ T := by
    intro T hT hoT
    have h1 := ((hcut o (levelPoint_apply_zero a z₀)).1 (hT hoT)).1
    rw [hmem, hιo] at h1
    exact hz₀S h1
  have hsph₁' : IsSmoothSphere (ι '' S₁) := hsph₁.image_inversion (hoS S₁ subset_union_left)
  have hsph₂' : IsSmoothSphere (ι '' S₂) := hsph₂.image_inversion (hoS S₂ subset_union_right)
  have hdisj' : Disjoint (ι '' S₁) (ι '' S₂) := (Set.disjoint_image_iff hιinj).2 hdisj
  -- the cut of the two new spheres
  have hcut' : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a →
      (p ∈ ι '' S₁ ∪ ι '' S₂ ↔ p ∈ S ∧ planeCoord p ∉ range γ) := by
    intro p hpa
    have hp' : ι p 0 = a := by rw [hιlev' p hpa, levelPoint_apply_zero]
    rw [mem_union, hmem, hmem, ← mem_union, hcut _ hp', hmem, hιι, hιlev' p hpa,
      planeCoord_levelPoint, hrange₁]
    refine and_congr_right fun _ => not_congr ⟨?_, fun h => mem_image_of_mem _ h⟩
    rintro ⟨w, hw, hwe⟩
    exact hinvinj hwe ▸ hw
  have hJc : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hsat₁ : ∀ p ∈ ι '' S₁, p 0 = a →
      connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ ι '' S₁ :=
    fun p hp hpa => connectedComponentIn_level_subset hJc hcl hsph₁'.isClosed hsph₂'.isClosed
      hdisj' hcut' hp hpa
  have hsat₂ : ∀ p ∈ ι '' S₂, p 0 = a →
      connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ ι '' S₂ :=
    fun p hp hpa => connectedComponentIn_level_subset hJc hcl hsph₂'.isClosed hsph₁'.isClosed
      hdisj'.symm (fun p hpa => by rw [union_comm]; exact hcut' p hpa) hp hpa
  have hfin : Finite (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) :=
    hS.isSpanning.finite_connectedComponents_level hreg
  have hconn : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), T ⊆ S₁ ∪ S₂ → IsConnected (T \ N) →
      IsConnected (ι '' T \ ι '' N) := by
    intro T hT hc
    rw [← image_sdiff hιinj]
    refine hc.image _ ((continuousOn_inversion_one o).mono fun p hp hpo => ?_)
    exact hoS T hT (hpo ▸ hp.1)
  refine ⟨ι '' S₁, ι '' S₂, ι '' N, hsph₁', hsph₂', hdisj',
    hreg₁.image_inversion (hoS S₁ subset_union_left),
    hreg₂.image_inversion (hoS S₂ subset_union_right), isClosed_image_inversion o hNc, ?_, ?_,
    hconn S₁ subset_union_left hconn₁, hconn S₂ subset_union_right hconn₂, hcut', hsat₁, hsat₂,
    card_connectedComponents_level_lt (mem_range_self 1) (hγS _ (mem_range_self 1))
      (fun p hp hpa => (hcut' p hpa).1 (Or.inl hp)) hsat₁,
    card_connectedComponents_level_lt (mem_range_self 1) (hγS _ (mem_range_self 1))
      (fun p hp hpa => (hcut' p hpa).1 (Or.inr hp)) hsat₂⟩
  · rw [Set.disjoint_left]
    intro p hpN hpZ
    rw [hmem] at hpN
    exact hNO hpN ((hmem Z (ι p)).2 (by rw [hιι]; exact hpZ))
  · intro p hpN
    rw [hmem] at hpN
    rw [mem_union, hmem, hmem, ← mem_union, hoff _ hpN, hmem, hιι]

end Knot
