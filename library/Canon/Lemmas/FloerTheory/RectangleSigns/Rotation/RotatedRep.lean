/-
Representatives and framed tori of the rotated triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Potential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFrame

/-!
# The rotated triangle

The rotation of the triangle carries the end `t → -∞` to the end `t → +∞`, that to the middle
corner and this to the end `t → -∞`, so a triangle of the tori `Tα`, `Tβ`, `Tγ` read at the
rotated points is one of `Tγ`, `Tα`, `Tβ`.  A representative read there has as term of order zero
the conjugate of the derivative in the structure times the term at the rotated point.

## Main definitions

* `FloerTheory.RectangleSigns.rotatedTriple`: the framed tori of the rotated triangle.
* `FloerTheory.RectangleSigns.rotatedRep`: the representative read at the rotated points.
* `FloerTheory.RectangleSigns.IsRotatedFamily`: one family read at the rotated points is the other.

## Main results

* `FloerTheory.RectangleSigns.rotatedTriple_turned_acd`: the second triple of a turned quadruple
  rotates to the triple without the third torus.
-/

open Set HeegaardFloer
open FloerAnalysis (cornerCoord cornerDeriv EndomorphismFamily)
open scoped Manifold ContDiff ComplexConjugate
open Complex (equivRealProdCLM)
open FarFloer.Signs (FramedTriple)
open FarFloer.ContactIndependence (triangleStrip scaleBy frameStructure)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative `r` for the family `K` read at the rotated points. -/
def rotatedRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : StripRep d X :=
  (r.map ∘ cornerCoord, r.frame ∘ cornerCoord, r.coframe ∘ cornerCoord, fun p =>
    (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p)))
      (frameStructure r K (cornerCoord p))).comp (r.potential (cornerCoord p)))

section Fields

variable (m : ℝ × ℝ → X) (f c B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The map of a representative given by its fields. -/
theorem stripRep_map_mk : StripRep.map ((m, f, c, B) : StripRep d X) = m :=
  rfl

/-- The frame of a representative given by its fields. -/
theorem stripRep_frame_mk : StripRep.frame ((m, f, c, B) : StripRep d X) = f :=
  rfl

/-- The inverse frame of a representative given by its fields. -/
theorem stripRep_coframe_mk : StripRep.coframe ((m, f, c, B) : StripRep d X) = c :=
  rfl

end Fields

/-- The map of a rotated representative. -/
theorem map_rotatedRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    (rotatedRep r K).map = r.map ∘ cornerCoord :=
  stripRep_map_mk _ _ _ _

/-- The frame of a rotated representative. -/
theorem frame_rotatedRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    (rotatedRep r K).frame = r.frame ∘ cornerCoord :=
  stripRep_frame_mk _ _ _ _

/-- The inverse frame of a rotated representative. -/
theorem coframe_rotatedRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    (rotatedRep r K).coframe = r.coframe ∘ cornerCoord :=
  stripRep_coframe_mk _ _ _ _

/-- Representatives with one map and frame read a family alike. -/
theorem frameStructure_eq_of_frames {r r' : StripRep d X} (hm : r.map = r'.map)
    (hf : r.frame = r'.frame) (hc : r.coframe = r'.coframe)
    (L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : frameStructure r L = frameStructure r' L := by
  obtain ⟨m, f, c, B⟩ := r
  obtain ⟨m', f', c', B'⟩ := r'
  change m = m' at hm
  change f = f' at hf
  change c = c' at hc
  subst hm hf hc
  rfl

/-- The structures in a rotated frame do not depend on the family that rotates it. -/
theorem frameStructure_rotatedRep_eq (r : StripRep d X)
    (K K₂ L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    frameStructure (rotatedRep r K) L = frameStructure (rotatedRep r K₂) L :=
  frameStructure_eq_of_frames ((map_rotatedRep r K).trans (map_rotatedRep r K₂).symm)
    ((frame_rotatedRep r K).trans (frame_rotatedRep r K₂).symm)
    ((coframe_rotatedRep r K).trans (coframe_rotatedRep r K₂).symm) L

/-- The family `K'` at a point of the triangle is `K` at the rotated point. -/
def IsRotatedFamily (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ p ∈ triangleStrip, K' (stripPoint p) = K (stripPoint (cornerCoord p))

variable {r : StripRep d X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- The rotated family in the rotated frame is the structure at the rotated point. -/
theorem IsRotatedFamily.frameStructure_eq (h : IsRotatedFamily K K') (r : StripRep d X)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    frameStructure (rotatedRep r K) K' p = frameStructure r K (cornerCoord p) := by
  show (r.coframe (cornerCoord p)).comp
    ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K' (stripPoint p) (r.map (cornerCoord p))).comp
      (r.frame (cornerCoord p))) = _
  rw [h p hp]
  rfl

/-- The scaled families are rotated as well. -/
theorem IsRotatedFamily.scaled (h : IsRotatedFamily K K') (τ : ℝ) :
    IsRotatedFamily (FarFloer.Signs.scaledFamily τ K) (FarFloer.Signs.scaledFamily τ K') :=
  fun p hp => funext fun q => by
    simp only [FarFloer.Signs.scaledFamily, h p hp]
    rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

/-- The framed tori of the rotated triangle. -/
def rotatedTriple (F : FramedTriple (d := d) Tα Tβ Tγ) : FramedTriple (d := d) Tγ Tα Tβ where
  ab := reversedTori F.ac
  bc := F.ab
  ac := reversedTori F.bc
  frame_α q hq := F.frame_γ q hq
  frame_β q hq := (F.frame_α q hq).symm
  frame_γ q hq := (F.frame_β q hq).symm

/-- Framed tori read twice in the other order are the given ones. -/
theorem reversedTori_reversedTori {Ta Tb : Set X}
    (G : FloerAnalysis.Orientation.FramedTori (d := d) Ta Tb) :
    reversedTori (reversedTori G) = G := by
  cases G
  simp [reversedTori]

/-- **The second triple of a turned quadruple rotates to the one without the third torus.** -/
theorem rotatedTriple_turned_acd {Ta Tb Tc Td : Set X}
    (F : FramedQuadruple (d := d) Ta Tb Tc Td) : rotatedTriple F.turned.acd = F.abd := by
  simp only [rotatedTriple, FramedQuadruple.turned, FramedQuadruple.abd,
    reversedTori_reversedTori]

end FloerTheory.RectangleSigns

end
