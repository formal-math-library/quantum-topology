/-
A settled family over the triangle in a gauge as a framed strip with one puncture.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Change
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledTerm
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation

/-!
# Pieces in a gauge

In a gauge along the representative moved to the complex family, a settled family on the triangle
is a framed strip with one puncture, with the angles of the crossings at the three ends.  Its fields
have limits at these ends.  The scalings of the family in the
same gauge are the scalings of the gauged structure.

## Main definitions

* `FloerTheory.RectangleSigns.pieceFamily`, `FloerTheory.RectangleSigns.pieceTerm`: the gauged fields.

## Main results

* `FloerTheory.RectangleSigns.isFramedStrip_piece`: the framed strip.
* `FloerTheory.RectangleSigns.pieceFamily_eq_scaled`: the scalings in the gauge.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint frameStructure IsOverTriangle)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The structures of a family in the frame and the gauge, scaled to `i`. -/
abbrev pieceFamily (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  triangleGaugedFamily (frameStructure r K) G

/-- The term of order zero of a representative in the gauge. -/
abbrev pieceTerm (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  triangleGaugedTerm (frameStructure r K) r.potential G

/-- A point of the strip at height at least one in absolute value is in the triangle. -/
theorem mem_triangleStrip_of_far {σ : ℤˣ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hT : 1 ≤ ((σ : ℤ) : ℝ) * p.2) : p ∈ triangleStrip :=
  endRegion_subset_triangleStrip σ ⟨hp, show (0 : ℝ) < _ by linarith⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {x y v : X} {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A gauge depends on the map and the frame of the representative only. -/
theorem isTriangleGauge_congr {r' r'' : StripRep d X} (hG : IsTriangleGauge F r' x y v k G)
    (hm : r''.map = r'.map) (hf : r''.frame = r'.frame) :
    IsTriangleGauge F r'' x y v k G := by
  obtain ⟨a, b, c, e⟩ := r'
  obtain ⟨a', b', c', e'⟩ := r''
  simp only [StripRep.map, StripRep.frame] at hm hf
  subst hm hf
  exact
    { contDiffOn := hG.contDiffOn
      bijective := hG.bijective
      map_smul_I := hG.map_smul_I
      edge_one := hG.edge_one
      edge_lower := hG.edge_lower
      edge_upper := hG.edge_upper
      left := hG.left
      corner := hG.corner
      right := hG.right }

/-- A gauge along the representative moved to the complex family is one along every scaled
representative moved there. -/
theorem isTriangleGauge_scaled (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
    (τ : ℝ) :
    IsTriangleGauge F (scaledTriangleRep (scaledTriangleRep r K τ)
      (FarFloer.Signs.scaledFamily τ K) 0) x y v k G :=
  isTriangleGauge_congr hG (by unfold scaledTriangleRep StripRep.map; rfl)
    (by unfold scaledTriangleRep StripRep.frame; rfl)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
  (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
include hK hr hG

/-- At the parameter one the gauged family is the structure in the gauge. -/
theorem pieceFamily_one {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    pieceFamily r K G (1, p) = triangleGaugedLead (frameStructure r K) G p := by
  obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG hp
  rw [pieceFamily, triangleGaugedFamily, if_pos (show ((1 : ℝ), p).2 ∈ triangleStrip from hp)]
  exact Scaling.scaleToI_one hβ.sq (hβ.isUnit (right_mem_Icc.2 zero_le_one)).1

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The scalings in the gauge** are the scalings of the gauged structure. -/
theorem pieceFamily_eq_scaled {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) :
    pieceFamily r K G (τ, p) = triangleGaugedLead
      (frameStructure (scaledTriangleRep r K τ) (FarFloer.Signs.scaledFamily τ K)) G p := by
  obtain ⟨β, hβ, -⟩ := hK.exists_form (r.map p)
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := GLUB.flatPath (fun _ => K (stripPoint p)) 0 (r.map p)
  set M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := r.frame p * G p with hM
  have hfu : IsUnit (r.frame p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    ⟨⟨r.frame p, r.coframe p, (hr.2.1 p hp).1, (hr.2.1 p hp).2⟩, rfl⟩
  have hMu : IsUnit M := hfu.mul (hG.isUnit hp)
  have hinv : Ring.inverse M = Ring.inverse (G p) * r.coframe p := by
    have h : M * (Ring.inverse (G p) * r.coframe p) = 1 := by
      rw [hM, mul_assoc, ← mul_assoc (G p), Ring.mul_inverse_cancel _ (hG.isUnit hp), one_mul]
      exact (hr.2.1 p hp).1
    rw [← mul_one (Ring.inverse M), ← h, ← mul_assoc, Ring.inverse_mul_cancel _ hMu, one_mul]
  have key : ∀ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), Ring.inverse M * A * M =
      Ring.inverse (G p) * (r.coframe p * (A * r.frame p)) * G p := fun A => by
    rw [hinv, hM]
    simp only [mul_assoc]
  rw [pieceFamily, triangleGaugedFamily, if_pos (show (τ, p).2 ∈ triangleStrip from hp)]
  show Scaling.scaleToI τ (Ring.inverse (G p) * (r.coframe p * (J * r.frame p)) * G p) =
    Ring.inverse (G p) * (r.coframe p * (Scaling.scaleToI τ J * r.frame p)) * G p
  rw [← key, ← key]
  exact (hβ p hp).scaleToI_conj hMu (fun w => hG.map_smul_I p hp w) hτ

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The term in the gauge is smooth. -/
theorem contDiffOn_pieceTerm : ContDiffOn ℝ ∞ (pieceTerm r K G) triangleStrip := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ G strip) triangleStrip :=
    (hG.contDiffOn.fderivWithin FarFloer.Signs.uniqueDiffOn_triangleStrip le_rfl).congr fun p hp =>
      (fderivWithin_triangleStrip G hp).symm
  exact (contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).mul
    (((hd.clm_apply contDiffOn_const).add ((hK.contDiffOn_frameStructure hr).mul
      (hd.clm_apply contDiffOn_const))).add (hr.2.2.2.1.mul hG.contDiffOn))

/-- **The framed strip of a piece.** -/
theorem isFramedStrip_piece :
    Punctured.IsFramedStrip ({0} : Finset ℝ) (pieceFamily r K G) (pieceTerm r K G)
      (shiftEnd k (F.ac.angle v)) (F.ab.angle x) fun _ => F.bc.angle y := by
  obtain ⟨htop, hbot⟩ := hK.exists_isTurnedEnd_strip hr hG
  refine ⟨fun τ hτ p hp w => ?_, fun p => ?_, fun τ hτ p hp => ?_, ?_, ?_, htop, hbot,
    fun c => ?_⟩
  · rw [puncturedStrip_zero] at hp
    obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG (p := p) hp
    simp only [pieceFamily, triangleGaugedFamily, if_pos (show p ∈ triangleStrip from hp)]
    exact DFunLike.congr_fun (hβ.scale hτ).sq w
  · simp only [pieceFamily, triangleGaugedFamily, Scaling.scaleToI_zero]
    split <;> rfl
  · rw [puncturedStrip_zero] at hp
    obtain ⟨β, hβ, hiso⟩ := hK.exists_form_gauged hr hG (p := p) hp
    refine ⟨β, fun w hw => ⟨hβ.form.pos w hw, ?_⟩, hiso⟩
    simp only [pieceFamily, triangleGaugedFamily, if_pos (show p ∈ triangleStrip from hp)]
    exact (hβ.scale hτ).pos w hw
  · rw [puncturedStrip_zero]
    exact hK.contDiffOn_triangleGaugedFamily hr hG
  · rw [puncturedStrip_zero]
    exact (contDiffOn_pieceTerm hK hr hG).continuousOn
  · obtain ⟨c, hc⟩ := c
    obtain rfl := Finset.mem_singleton.1 hc
    exact hK.exists_isTurnedEnd_corner hr hG

/-- The structure in the gauge has limits at the three ends. -/
theorem exists_endLimit_pieceLead :
    (∀ σ : ℤˣ, ∃ a, EndLimit (triangleGaugedLead (frameStructure r K) G) a σ) ∧
      ∃ a, EndLimit (triangleGaugedLead (frameStructure r K) G ∘ cornerPoint) a (-1) := by
  obtain ⟨la, lb, lc, ⟨ha, -⟩, ⟨hb, -⟩, ⟨hc, -⟩⟩ := hK.exists_endLimit_gaugedLead hr hG
  refine ⟨fun σ => ?_, lb, hb⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [⟨lc, hc⟩, ⟨la, ha⟩]

/-- The term in the gauge has limits at the two ends of the strip. -/
theorem exists_endLimit_pieceTerm (σ : ℤˣ) : ∃ b, EndLimit (pieceTerm r K G) b σ := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  have hS := hG.isTrianglePotential hr₀ (isComplexFamily_scaledFamily_zero K)
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨_, hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
      (hS.contDiffOn.mono (endRegion_subset_triangleStrip 1)) contDiffOn_const hS.right)⟩
  · exact ⟨_, hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
      (hS.contDiffOn.mono (endRegion_subset_triangleStrip (-1))) contDiffOn_const hS.left)⟩

end FloerTheory.RectangleSigns

end
