/-
The normal coordinates over a strip and over a square swept by the segment of two fields.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.LevelStrips
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.LowerLifts

/-!
# Normal coordinates over strips and segment squares

In a frame of the lower side a vector field along a square that is parallel nowhere to a field
with a spinor has a normal coordinate without zeros.  This applies to the strip of a height flow,
with a vector of a low level carried up, and to a square swept by the segment of two fields, with
a vector killed by the height where the segment increases it.

## Main definitions

* `FarFloer.Sutured.coordsOf`: the coordinates of a vector in a frame.
* `FarFloer.Sutured.segmentSpinor`: the projection of a spinor along the segment of two fields.
* `FarFloer.Sutured.stripVector`: a vector carried along the strip.

## Main results

* `FarFloer.Sutured.normal_strip`: over a strip.
* `FarFloer.Sutured.normal_segment`: over a segment square.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Topology PoleDegree EulerVect
open FloerAnalysis.SpinClass (snap isSpinor_snap continuousOn_snap snap_eq_self normal
  normal_ne_zero continuous_normal)

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The coordinates of a vector in a frame. -/
def coordsOf (e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q) (w : TangentBundle (𝓡∂ 3) M) : ℝ × ℂ :=
  frameCoordinates (e w.1) w.2

/-- The projection of a spinor to the segment of two fields at the time `ρ`. -/
def segmentSpinor (e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q)
    (u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q) (s : M → ℂ × ℂ) (ρ : ℝ) (q : M) : ℂ × ℂ :=
  snap (frameCoordinates (e q) ((1 - ρ) • u q + ρ • u' q)) (s q)

variable {L : Type*} [TopologicalSpace L] [ChartedSpace ℂ L]

/-- A vector at a point of a level, carried along the strip up to the time `θ`. -/
def stripVector (g : M → ℝ) (Θ : ℝ → M → M) (k : L → M) (θ : ℝ) (w : TangentBundle 𝓘(ℝ, ℂ) L) :
    TangentBundle (𝓡∂ 3) M :=
  tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun l => stripMap g Θ θ (k l)) w

variable {D : BalancedDiagram γ} {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
  (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
  (hpos : ∀ q, D.height q ≤ 0 → IsPositiveFrame o q (e q))
  {u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {s : M → ℂ × ℂ}
  (hs : ContinuousOn s {q | D.height q ≤ 0})
  (hsp : ∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u q)) (s q) ∧ s q ≠ 0)

include he hpos in
/-- The coordinates are continuous over the lower side. -/
theorem continuousOn_coordsOf :
    ContinuousOn (coordsOf e) {w : TangentBundle (𝓡∂ 3) M | D.height w.1 ≤ 0} :=
  continuousOn_frameCoordinates (o := o) (K := {q : M | D.height q ≤ 0}) he hpos

include hpos in
/-- A vector that is not parallel to a field with a spinor has a normal coordinate. -/
theorem normal_coords_ne_zero {q : M} (hq : D.height q ≤ 0) {U V : TangentSpace (𝓡∂ 3) q}
    (hU : U ≠ 0) {S : ℂ × ℂ} (hS : IsSpinor (frameCoordinates (e q) U) S) (hS0 : S ≠ 0)
    (hV : ∀ r : ℝ, V ≠ r • U) : normal S (frameCoordinates (e q) V) ≠ 0 :=
  normal_ne_zero (D.lowerCoordinates_ne_zero hpos hq hU) hS hS0 fun r hr => hV r
    (injective_frameCoordinates (hpos q hq) (hr.trans (map_smul _ r U).symm))

include hpos hsp in
/-- At a time with equal fields, or at time zero, the projection is the spinor itself. -/
theorem segmentSpinor_self {q : M} (hq : D.height q ≤ 0) (h0 : u q ≠ 0) {ρ : ℝ}
    (h : u' q = u q ∨ ρ = 0) : segmentSpinor e u u' s ρ q = s q := by
  rw [segmentSpinor, show (1 - ρ) • u q + ρ • u' q = u q by
    rcases h with h | rfl
    · rw [h, ← add_smul, sub_add_cancel, one_smul]
    · simp]
  exact snap_eq_self (D.lowerCoordinates_ne_zero hpos hq h0) (hsp q hq).1

include hpos hsp in
/-- Along a segment without zeros the projections are spinors and not zero. -/
theorem isSpinor_segmentSpinor {q : M} (hq : D.height q ≤ 0)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u q + τ • u' q ≠ 0) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    IsSpinor (frameCoordinates (e q) ((1 - ρ) • u q + ρ • u' q)) (segmentSpinor e u u' s ρ q) ∧
      segmentSpinor e u u' s ρ q ≠ 0 := by
  refine ⟨isSpinor_snap _ _, snap_ne_zero_of_segment (fun τ hτ => ?_) (hsp q hq).1 (hsp q hq).2⟩
  rw [← map_smul, ← map_smul, ← map_add,
    show (1 - τ) • u q + τ • ((1 - ρ) • u q + ρ • u' q) = (1 - τ * ρ) • u q + (τ * ρ) • u' q by
      module]
  exact D.lowerCoordinates_ne_zero hpos hq
    (hseg _ ⟨mul_nonneg hτ.1 hρ.1, mul_le_one₀ hτ.2 hρ.1 hρ.2⟩)

include he hpos hs in
/-- The projections along the segment are continuous. -/
theorem continuous_segmentSpinor (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (hu' : Continuous fun q => (⟨q, u' q⟩ : TangentBundle (𝓡∂ 3) M)) {X : Type*}
    [TopologicalSpace X] {φ : X → M} (hφ : Continuous φ) (hφ0 : ∀ x, D.height (φ x) ≤ 0)
    {ρ : X → ℝ} (hρ : Continuous ρ) (hρI : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (hseg : ∀ x, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u (φ x) + τ • u' (φ x) ≠ 0) :
    Continuous fun x => segmentSpinor e u u' s (ρ x) (φ x) := by
  have h1 := (D.continuousOn_lowerCoordinates he hpos hu).comp_continuous hφ hφ0
  have h2 := (D.continuousOn_lowerCoordinates he hpos hu').comp_continuous hφ hφ0
  refine continuousOn_univ.1 (continuousOn_snap ?_ ((hs.comp_continuous hφ hφ0).continuousOn)
    fun x _ => D.lowerCoordinates_ne_zero hpos (hφ0 x) (hseg x _ (hρI x)))
  refine ((((continuous_const (y := (1 : ℝ))).sub hρ).smul h1).add (hρ.smul h2)).continuousOn.congr
    fun x _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply', Pi.sub_apply, comp_apply, map_add, map_smul]

include he hpos hs hsp in
/-- **The normal coordinate over a strip.**  Where the field with the spinor is the field of the
flow, a vector carried along the strips of a curve on a level has a continuous normal coordinate
without zeros. -/
theorem normal_strip [IsManifold 𝓘(ℝ, ℂ) 1 L] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
    {Θ : ℝ → M → M} (h : IsHeightFlow v g Θ) {k : L → M} {U : Set L} (hU : IsOpen U)
    (hk : ∀ l ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ k l) {c : ℝ}
    (hlev : ∀ l, v (k l) ≠ 0 ∧ g (k l) = c ∧ k l ∈ (𝓡∂ 3).interior M)
    (hex : ∀ l ∈ U, ∃ t, g (Θ t (k l)) = 0) {W : I → TangentBundle 𝓘(ℝ, ℂ) L} (hW : Continuous W)
    (hWU : ∀ a, (W a).1 ∈ U) (hW0 : ∀ a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) k (W a).1 (W a).2 ≠ 0)
    (hlow : ∀ p : I × I, D.height (stripMap g Θ p.2 (k (W p.1).1)) ≤ 0)
    (hfield : ∀ p : I × I, u (stripMap g Θ p.2 (k (W p.1).1)) =
      v (stripMap g Θ p.2 (k (W p.1).1))) :
    Continuous (fun p : I × I => stripVector g Θ k p.2 (W p.1)) ∧
      Continuous (fun p : I × I => normal (s (stripVector g Θ k p.2 (W p.1)).1)
        (coordsOf e (stripVector g Θ k p.2 (W p.1)))) ∧
      ∀ p : I × I, normal (s (stripVector g Θ k p.2 (W p.1)).1)
        (coordsOf e (stripVector g Θ k p.2 (W p.1))) ≠ 0 := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) 1
      (fun p : ℝ × L => stripMap g Θ p.1 (k p.2)) (univ ×ˢ U) := fun p hp =>
    ((contMDiffAt_stripMap h (hk _ hp.2) (hlev p.2).2.2 (hlev p.2).1 (hex _ hp.2) p.1).of_le
      (by simp)).contMDiffWithinAt
  have hT : Continuous fun p : I × I => stripVector g Θ k p.2 (W p.1) :=
    continuous_tangentMap_slice (isOpen_univ.prod hU) hG
      (continuous_subtype_val.comp continuous_snd) (hW.comp continuous_fst)
      fun p => ⟨trivial, hWU p.1⟩
  have hπ : Continuous fun w : TangentBundle (𝓡∂ 3) M => w.1 :=
    FiberBundle.continuous_proj _ (TangentSpace (𝓡∂ 3))
  have hlow' : ∀ p : I × I, D.height (stripVector g Θ k p.2 (W p.1)).1 ≤ 0 := fun p => hlow p
  have h1 : Continuous fun p : I × I => s (stripVector g Θ k p.2 (W p.1)).1 :=
    hs.comp_continuous (hπ.comp hT) hlow'
  have h2 : Continuous fun p : I × I => coordsOf e (stripVector g Θ k p.2 (W p.1)) :=
    (continuousOn_coordsOf he hpos).comp_continuous hT hlow'
  refine ⟨hT, continuous_normal.comp₂ h1 h2, fun p => ?_⟩
  refine normal_coords_ne_zero hpos (U := u (stripMap g Θ p.2 (k (W p.1).1))) (hlow p) ?_
    (hsp _ (hlow p)).1 (hsp _ (hlow p)).2 fun r => ?_
  · rw [hfield p]
    exact h.field_flow_ne_zero (hlev _).1 _
  · rw [hfield p]
    exact mfderiv_stripMap_ne_smul h (hk _ (hWU _))
      (Eventually.of_forall fun l => ⟨(hlev l).1, (hlev l).2.1⟩) (hlev _).2.2 (hex _ (hWU _))
      (hW0 _) _ r

include he hpos hs hsp in
/-- **The normal coordinate over a segment square.**  Where the segment increases the height, a
vector which does not change the height has a continuous normal coordinate without zeros. -/
theorem normal_segment (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (hu' : Continuous fun q => (⟨q, u' q⟩ : TangentBundle (𝓡∂ 3) M))
    {V : I × I → TangentBundle (𝓡∂ 3) M} {φ : I × I → M} (hVφ : ∀ p, (V p).1 = φ p)
    {Y : I × I → ℝ × ℂ} (hY : ∀ p, Y p = coordsOf e (V p)) (hYc : Continuous Y)
    (hφ : Continuous φ) (hlow : ∀ p, D.height (φ p) ≤ 0)
    (hup : ∀ p, ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (φ p) ((1 - τ) • u (φ p) + τ • u' (φ p))))
    (hflat : ∀ p, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (V p).1 (V p).2) = 0)
    (hV0 : ∀ p, (V p).2 ≠ 0) :
    Continuous (fun p : I × I => normal (segmentSpinor e u u' s p.2 (φ p)) (Y p)) ∧
      ∀ p : I × I, normal (segmentSpinor e u u' s p.2 (φ p)) (Y p) ≠ 0 := by
  have hseg : ∀ p, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u (φ p) + τ • u' (φ p) ≠ 0 := fun p τ hτ h0 => by
    have := hup p τ hτ
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  have h1 : Continuous fun p : I × I => segmentSpinor e u u' s p.2 (φ p) :=
    continuous_segmentSpinor he hpos hs hu hu' hφ hlow
      (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2) hseg
  refine ⟨continuous_normal.comp₂ h1 hYc, fun p => ?_⟩
  rw [hY p]
  generalize hp : V p = w
  obtain ⟨q, Vq⟩ := w
  obtain rfl : q = φ p := by rw [← hVφ p, hp]
  obtain ⟨h1, h2⟩ := isSpinor_segmentSpinor hpos hsp (hlow p) (hseg p) p.2.2
  refine normal_coords_ne_zero hpos (hlow p) (hseg p _ p.2.2) h1 h2 fun r hr => ?_
  have h3 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (φ p) Vq) = 0 := by
    have := hflat p
    rwa [hp] at this
  have hV : Vq ≠ 0 := by
    have := hV0 p
    rwa [hp] at this
  replace hr : Vq = r • ((1 - (p.2 : ℝ)) • u (φ p) + (p.2 : ℝ) • u' (φ p)) := hr
  rw [hr, map_smul] at h3
  refine hV (hr.trans ?_)
  rw [(mul_eq_zero.1 h3).resolve_right (hup p p.2 p.2.2).ne', zero_smul]

end FarFloer.Sutured

end
