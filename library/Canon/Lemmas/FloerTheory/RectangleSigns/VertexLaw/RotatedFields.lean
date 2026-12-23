/-
The fields of a gauge followed by whole turns across the strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.ChangedFrame
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Rotation

/-!
# The fields in a gauge followed by turns

A gauge followed by whole turns across the strip reads the structures and the term of a rectangle
as the rotated ones of those that the gauge reads.

## Main results

* `FloerTheory.RectangleSigns.gaugedStructure_rotated`, `FloerTheory.RectangleSigns.gaugedTerm_rotated`:
  the fields.
-/

open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {H : ℝ} {J : RectangleFields S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {f : ℝ × ℝ → Fin d → ℂ}
  {G G' : ℝ × ℝ → RealLinearMaps d} {n : ℤ}
  (hu : ∀ p ∈ rectangleStrip H, IsUnit (G p))
  (hG' : ∀ p ∈ rectangleStrip H, G' p = G p * rotationField d n p)
include hu hG'

/-- **The structures in a gauge followed by turns** are rotated. -/
theorem gaugedStructure_rotated (τ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Punctured.puncturedStrip ({0, H} : Finset ℝ)) :
    gaugedStructure J H Φ f G' (τ, p) =
      rotatedStructure n (fun y => gaugedStructure J H Φ f G (τ, y)) p := by
  rw [← rectangleStrip_eq] at hp
  rw [gaugedStructure, stripStructure_mul_change hu (fun q _ => isUnit_zeroRotation n q.1) hG' τ hp,
    inverse_zeroRotation]
  rfl

/-- **The term in a gauge followed by turns** is rotated. -/
theorem gaugedTerm_rotated (hGs : ContDiffOn ℝ ∞ G (rectangleStrip H))
    (hone : ∀ p ∈ rectangleStrip H,
      stripStructure (rectangleStrip H) Φ (fun q => G q.1) (fun q => J (H, trianglePoint q)) f
          (1, p) =
        Ring.inverse (G p) * GLUB.chartA Φ (fun _ => J (H, trianglePoint p)) (p, f p) * G p)
    {p : ℝ × ℝ} (hp : p ∈ interior strip) :
    gaugedTerm J H Φ f G' p = rotatedTerm n (gaugedTerm J H Φ f G) p := by
  have hpi : p ∈ rectangleStrip H :=
    (rectangleStrip_eq H).symm ▸ Punctured.interior_strip_subset hp
  obtain ⟨d₁, d₂⟩ := fderiv_rotationField (d := d) (n := n) (x := p) (interior_subset hp).1
  have hd : fderivWithin ℝ (rotationField d n) strip p = fderiv ℝ (rotationField d n) p :=
    fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hp) interior_subset)
  rw [gaugedTerm, stripTerm_mul_change hu (contDiff_rotationField d n).contDiffOn
    (fun q _ => isUnit_zeroRotation n q.1) hG' hGs hone hpi, hd, d₁, d₂, mul_zero, add_zero,
    mul_add, rotatedTerm,
    show rotationField d n p = zeroRotation d n p.1 from rfl, inverse_zeroRotation, ← mul_assoc,
    (zeroRotation_neg_mul n p.1).1, one_mul, ← mul_assoc, add_comm]
  rfl

end FloerTheory.RectangleSigns

end
