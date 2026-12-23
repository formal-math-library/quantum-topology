/-
The sign of a triangle from that of the rotated one.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.Orientation
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedLinearization
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.TriangleSign

/-!
# The sign of a rotated triangle

A triangle oriented by a system of signs has the sign of any representative of its linearised
equation.  The rotated representative of the triangle read at the rotated points is one, so the
sign is that of the system at the triangle so read, times the factor by which two rotations change
the orientations of the normal forms at the ends of the triangle, whatever whole turns are taken.

## Main results

* `FloerTheory.RectangleSigns.IsRotatedTriangleSign.rotateSign_shift`: one rotation at any turns.
* `FloerTheory.RectangleSigns.triangleSign_eq_rotated`: the sign of the triangle.
-/

open Set HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (cornerCoord EndomorphismFamily TriangleClass IsWhitneyTriangle puncturedTriangle
  triangleModuli vertexShiftFun)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator frameStructure
  triangleSections triangleTargets triangleForms TriangleOrientation IsTriangleLinearization)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **One rotation at any whole turns** of the end that becomes the first has the sign of two. -/
theorem IsRotatedTriangleSign.rotateSign_shift {a b c : Fin d → ℝ} {ρ : ℤ}
    (h : IsRotatedTriangleSign sgn (-c) a (-b) ρ) (hs : IsSignSystem s) (hins : IsNormalised s)
    (ht : IsTriangleSignSystem s sgn) (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (k : ℤ) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
    (hS : IsTrianglePotential a b (shiftEnd k c) S) (hf : IsTriangleFraming f S) :
    sgn (-(shiftEnd k c)) a (-b) (rotatePotential S)
        (f.transport (rotateChange d).out (rotateChange d).back) =
      ρ * sgn a b (shiftEnd k c) S f := by
  have hn := isGeneric_neg hc
  have hk := hc.shiftEnd k
  obtain ⟨ρ', -, h'⟩ := exists_isRotatedTriangleSign ht.isModelSign (isGeneric_neg hk) ha
    (isGeneric_neg hb)
  have e : ρ' = ρ := h.shift (-k) 0 0 (by rwa [shiftEnd_zero, shiftEnd_zero, ← neg_shiftEnd])
    hs hins ht hn ha (isGeneric_neg hb)
  rw [← e]
  exact h'.rotateSign_eq ht.isModelSign ha hb hk hS hf

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tγ ∩ Tα)} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {ψ' : TriangleClass Tγ Tα Tβ (v : X) x y}
  {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
  {Pab Pbc Pac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation Pab Tγ Tα} {obc : CoherentOrientation Pbc Tα Tβ}
  {oac : CoherentOrientation Pac Tγ Tβ}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tγ ∩ Tα)}

/-- **The sign of a triangle** oriented by the system in the rotated frames is that of the system
at the linearised equation of the triangle read at the rotated points, times the sign of two
rotations at its ends. -/
theorem triangleSign_eq_rotated (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (hk : K' ∈ 𝒦) (ho : ∀ q g, o.sign (x := v) (y := x) (v := ⟨y, y.2.2, y.2.1⟩) ψ' K' q g =
      triangleOrientationSign sgn (rotatedTriple F) v x y K' q g)
    (hs : IsSignSystem s) (hins : IsNormalised s) (ht : IsTriangleSignSystem s sgn)
    (hF : F.ExtendsLocally) (hK' : IsTamedTriangleFamily Tγ Tα Tβ K')
    (hKK' : IsRotatedFamily K K')
    (hSc : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1)) {ρ : ℤ}
    (hρ : IsRotatedTriangleSign sgn ((rotatedTriple F).ab.angle v) ((rotatedTriple F).bc.angle x)
      ((rotatedTriple F).ac.angle y) ρ)
    {u u' : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hu' : u' ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K' ψ') (hrot : u' = FloerAnalysis.rotateTriangle u)
    (hr : IsOverTriangle r K ψ) (hA : HasStructureEnds (frameStructure r K))
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p))
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)
    (hlin : IsTriangleLinearization r K)
    (hb : (noBorder d).IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    o.triangleSign (x := v) (y := x) (v := ⟨y, y.2.2, y.2.1⟩) K' ψ' u' =
      ρ * triangleOrientationSign sgn F x y v K r (noBorder d) := by
  obtain ⟨hW', hψ', -⟩ := id hu'
  have hmap' : ∀ p ∈ triangleStrip, diskExtension u' (stripPoint p) = r.map (cornerCoord p) :=
    fun p hp => by
      rw [hmap _ (mapsTo_cornerCoord hp), stripPoint_cornerCoord hp, hrot]
      refine FloerAnalysis.diskExtension_rotateTriangle u ?_
      rw [stripPoint_eq_stripMap]
      exact (FloerAnalysis.trianglePoint_mem hp).1
  have hr' : IsOverTriangle (rotatedRep r K) K' ψ' := hψ' ▸
    isOverTriangle_rotatedRep hr hKK' hA.contDiffOn hA.sq hA.endLimit hA.corner u' hW' hmap'
  have hb' : ((noBorder d).transport (structureTarget (frameStructure r K))
      (rotateChange d).back).IsFraming (triangleOperator (rotatedRep r K) K') (triangleSections d)
        (triangleTargets d) (triangleForms d) := by
    obtain ⟨f, hf⟩ := hSc.exists_framing (left_mem_Icc.2 zero_le_one)
    obtain ⟨σ, hσ⟩ := hSc.exists_transportSign f (noBorder d)
    obtain ⟨-, h₁, -⟩ := transportSign_rotationHomotopy_left hK' hKK' hr hr' hF hSc hf hb hσ
    rwa [triangleOperator_rotationHomotopy_one hK' hKK' hr' 0] at h₁
  obtain ⟨gx, gy, gv⟩ := isGeneric_corners (F := F) hr 0
  rw [shiftEnd_zero] at gv
  refine FarFloer.ContactIndependence.TriangleOrientation.triangleSign_eq o
    ⟨hk, hu', _, (noBorder d).transport (structureTarget (frameStructure r K))
      (rotateChange d).back, hr', fun p hp => (hmap' p hp).symm,
      isTriangleLinearization_rotatedRep hKK' hr hu hmap hsq hlin, rfl, rfl, hb', ?_⟩
  rw [ho]
  exact triangleOrientationSign_rotatedRep ht hF hK' hKK' hSc hr hr'
    (fun k S f hS hf => hρ.rotateSign_shift hs hins ht gx gy gv k hS hf) hb

end FloerTheory.RectangleSigns

end
