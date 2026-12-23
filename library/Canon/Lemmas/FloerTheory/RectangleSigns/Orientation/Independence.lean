/-
Every gauge along a reading gives the value of the orientation.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Joined
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings

/-!
# The orientation from any gauge

Two gauges along the moved section of a reading have one shift and, at a framing, one sign.  So
the orientation of the rectangles is there the value of any gauged reading.

## Main results

* `FloerTheory.RectangleSigns.IsGaugedReading.shift_eq`: one shift.
* `FloerTheory.RectangleSigns.IsGaugedReading.gaugedBandSign_eq`: one value.
* `FloerTheory.RectangleSigns.IsGaugedReading.rectangleOrientation_eq`: the orientation.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R δ : ℝ}
  {ξ : RectangleW D.d hh}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
  (hξ : IsDecayingSection hh ρ ξ) {k k' : ℤ} {G G' : ℝ × ℝ → RealLinearMaps D.d}
  (hG : IsGaugedReading F x y z v hh Φ δ ξ k G)

include hP hJ hc hξ hG hF in
/-- **Two gauged readings of one reading have one shift.** -/
theorem IsGaugedReading.shift_eq (hG' : IsGaugedReading F x y z v hh Φ δ ξ k' G') : k' = k := by
  obtain ⟨R', hc', -⟩ :=
    exists_gauged_strip Δ hP hJ hc hξ hF hG.abs_lt hG.le_height hG.gauge
  obtain ⟨r, hr, hle⟩ := hξ.norm_le
  exact hG'.gauge.shift_eq hc' hG.gauge
    (fun p _ => mem_ball_zero_iff.2 ((hle _).trans_lt hr)) D.d_pos

variable {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))

include hP hJ hS hc hξ hG hF hsgn hφ in
/-- **Any two gauged readings give one value at a framing.** -/
theorem IsGaugedReading.gaugedBandSign_eq (hG' : IsGaugedReading F x y z v hh Φ δ ξ k' G')
    {b : RectangleBorder D.d hh} (hb : IsRectangleFraming b (sliceLinearization J hh Φ δ ξ)) :
    gaugedBandSign J sgn hG' b = gaugedBandSign J sgn hG b := by
  obtain rfl := hG.shift_eq Δ hP hJ hF hc hξ hG'
  obtain ⟨R', hc', hη, -⟩ :=
    exists_gauged_strip Δ hP hJ hc hξ hF hG.abs_lt hG.le_height hG.gauge
  obtain ⟨R₁, hab⟩ := hS.coeff x y z v (h + δ) hG.le_height _ _ _ _ ρ R' hc'
  obtain ⟨r, hr, hle⟩ := hη.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hη.decay
  have hfr := hG.isFraming_moved Δ hP hJ hS hc hξ hF hb
  have e : Punctured.rep ((moveSections (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm ξ) =
      Punctured.rep ξ ∘ movePoint (bandBack h δ) := by
    rw [rep_moveSections_symm]
    rfl
  have key := IsRectangleGauge.gaugedSign_eq Δ hP hJ hc' hF hr hle hη.smooth
    (fun p _ he m => Punctured.rep_mem_edge _ he m) hκ hd (e ▸ hG.gauge) (e ▸ hG'.gauge)
    ((hsgn k').1 _ hG.le_height) (hφ k') hG.invertible hG'.invertible
    (fun Γ hΓ hK hone => gaugeOperator_sliceLinearization hab
      ⟨mem_univ _, _root_.abs_lt.1 (by
        rw [abs_zero]; exact bandRadius_pos (by linarith [hG.le_height]))⟩
      hη.norm_le hη.contDiffOn_open hΓ hK hone) hfr
  rw [e] at key
  exact key

include hP hJ hS hc hξ hG hF hsgn hφ in
/-- **The orientation at a framing is the value of any gauged reading.** -/
theorem IsGaugedReading.rectangleOrientation_eq {b : RectangleBorder D.d hh}
    (hb : IsRectangleFraming b (sliceLinearization J hh Φ δ ξ)) :
    rectangleOrientation J F sgn x y z v h hh Φ δ ξ b = gaugedBandSign J sgn hG b := by
  obtain ⟨k', G', hG', he⟩ := exists_rectangleOrientation_eq J sgn hG
  rw [he]
  exact hG.gaugedBandSign_eq Δ hP hJ hS hF hc hξ hsgn hφ hG' hb

end FloerTheory.RectangleSigns

end
