/-
The structures and the term of a rectangle in a frame followed by a change.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Change
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFredholm

/-!
# Frames followed by changes

In a frame followed by a change the scaled structures of a rectangle along a section are the old
ones conjugated by the change, and the term of order zero is the old one changed.  So where the
old ones are a framed strip, the new ones are one with the same ends.

## Main results

* `FloerTheory.RectangleSigns.stripStructure_mul_change`,
  `FloerTheory.RectangleSigns.stripTerm_mul_change`: the structures and the term.
* `FloerTheory.RectangleSigns.IsStripChange.isFramedStrip_frame`: the framed strip.
-/

open Set Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {h : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {f : ℝ × ℝ → Fin d → ℂ}
  {j : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {G G' M : ℝ × ℝ → RealLinearMaps d}

/-- The inverse of a frame followed by a change. -/
theorem inverse_mul_change {a b : RealLinearMaps d} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul]

variable (hu : ∀ p ∈ rectangleStrip h, IsUnit (G p))
  (hMs : ContDiffOn ℝ ∞ M (Punctured.puncturedStrip ({0, h} : Finset ℝ)))
  (hMu : ∀ p ∈ rectangleStrip h, IsUnit (M p))
  (hG' : ∀ p ∈ rectangleStrip h, G' p = G p * M p)
include hu hMu hG'

/-- The structures are conjugated. -/
theorem stripStructure_mul_change (τ : ℝ) {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    stripStructure (rectangleStrip h) Φ (fun q => G' q.1) j f (τ, p) = Ring.inverse (M p) *
      stripStructure (rectangleStrip h) Φ (fun q => G q.1) j f (τ, p) * M p := by
  rw [stripStructure_of_mem hp, stripStructure_of_mem hp, scaledFrame, scaledFrame, hG' p hp,
    inverse_mul_change (hu p hp) (hMu p hp)]
  simp only [mul_assoc]

variable (hGs : ContDiffOn ℝ ∞ G (rectangleStrip h))
  (hone : ∀ p ∈ rectangleStrip h,
    stripStructure (rectangleStrip h) Φ (fun q => G q.1) j f (1, p) =
      Ring.inverse (G p) * chartA Φ (fun _ => j p) (p, f p) * G p)
include hMs hGs hone

/-- The term is changed. -/
theorem stripTerm_mul_change {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    stripTerm Φ (fun q => G' q.1) j f p = Ring.inverse (M p) *
      (fderivWithin ℝ M strip p (1, 0) +
        stripStructure (rectangleStrip h) Φ (fun q => G q.1) j f (1, p) *
          fderivWithin ℝ M strip p (0, 1) +
        stripTerm Φ (fun q => G q.1) j f p * M p) := by
  have hp' : p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) := rectangleStrip_eq h ▸ hp
  have hud : UniqueDiffWithinAt ℝ triangleStrip p :=
    ((rectangleStrip_eq h ▸ Punctured.uniqueDiffOn_puncturedStrip _ :
      UniqueDiffOn ℝ (rectangleStrip h)) p hp).mono fun q hq =>
        (mem_triangleStrip_of_rectangleStrip hq).1
  have hd₀ := (((hGs p hp).differentiableWithinAt
    (by simp)).mono_of_mem_nhdsWithin (rectangleStrip_mem_nhdsWithin hp)).hasFDerivWithinAt
  have hdM : HasFDerivWithinAt M (fderivWithin ℝ M strip p) triangleStrip p :=
    (((hMs p hp').differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (Punctured.puncturedStrip_mem_nhdsWithin hp')).hasFDerivWithinAt.mono fun q hq => hq.1
  have hGd := ((hd₀.mul' hdM).congr_of_eventuallyEq
    (f₁ := G') (eventually_of_mem (rectangleStrip_mem_nhdsWithin hp) hG')
    (hG' p hp)).fderivWithin hud
  rw [stripTerm, stripTerm, frameTerm, frameTerm, hone p hp]
  simp only [hGd]
  rw [hG' p hp, inverse_mul_change (hu p hp) (hMu p hp)]
  simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  set A := chartA Φ (fun _ => j p) (p, f p)
  set S := sectionTerm (fun q w => chartA Φ (fun _ => j q) (q, w))
    (fun q w => chartB Φ (fun _ => j q) (q, w)) f p
  have hcan : ∀ B : RealLinearMaps d, Ring.inverse (G p) * (G p * B) = B := fun B =>
    Ring.inverse_mul_cancel_left _ _ (hu p hp)
  simp only [mul_add, add_mul, mul_assoc, hcan]
  abel

omit hMs hMu in
/-- **The framed strip of the frame followed by a change.** -/
theorem IsStripChange.isFramedStrip_frame (hM : IsStripChange ({0, h} : Finset ℝ) M)
    {φp φm : Fin d → ℝ}
    {ψ : ({0, h} : Finset ℝ) → Fin d → ℝ} (hC : IsSpaced ({0, h} : Finset ℝ))
    (hS : Punctured.IsFramedStrip ({0, h} : Finset ℝ)
      (stripStructure (rectangleStrip h) Φ (fun q => G q.1) j f)
      (stripTerm Φ (fun q => G q.1) j f) φp φm ψ) :
    Punctured.IsFramedStrip ({0, h} : Finset ℝ)
      (stripStructure (rectangleStrip h) Φ (fun q => G' q.1) j f)
      (stripTerm Φ (fun q => G' q.1) j f) φp φm ψ := by
  have hmem : ∀ {p}, p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) → p ∈ rectangleStrip h :=
    fun hp => (rectangleStrip_eq h).symm ▸ hp
  have hMu' : ∀ p ∈ rectangleStrip h, IsUnit (M p) := fun p hp =>
    (hM.commute p (rectangleStrip_eq h ▸ hp)).1
  refine hM.isFramedStrip hC hS (fun p => ?_)
    (fun τ p hp => stripStructure_mul_change hu hMu' hG' τ (hmem hp))
    fun p hp => stripTerm_mul_change hu hM.contDiffOn hMu' hG' hGs hone (hmem hp)
  by_cases hp : p ∈ rectangleStrip h
  · have hc := hM.commute p (rectangleStrip_eq h ▸ hp)
    rw [stripStructure_mul_change hu hMu' hG' 0 hp, hS.start, mul_assoc, ← hc.2.eq,
      Ring.inverse_mul_cancel_left _ _ hc.1]
  · exact if_neg hp

end FloerTheory.RectangleSigns

end
