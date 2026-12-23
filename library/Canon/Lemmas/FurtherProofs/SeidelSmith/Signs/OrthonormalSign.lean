/-
The signs of rigid discs in a crossed section with an orthonormal normal frame.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.LiftedRep
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.NormalTerms

/-!
# Signs in a crossed section with an orthonormal normal frame

A rigid disc of a crossed section has the sign that it has in the manifold, when the normal frame is
orthonormal for a quadratic function of a holomorphic map.

## Main results

* `SeidelSmith.IsCrossedSection.exists_isLift_of_isOrthonormalFor`: linearised equations.
* `SeidelSmith.IsCrossedSection.IsRestriction.diskSign_eq_of_isOrthonormalFor`: signs.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open EmbeddedKahler
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] {B : V →L[ℂ] V →L[ℂ] ℂ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}

/-- **Linearised equations at the discs of a crossed section with an orthonormal normal frame** have
lifts with the signs of the normal form. -/
theorem IsCrossedSection.exists_isLift_of_isOrthonormalFor [T2Space X]
    (h : IsCrossedSection e (fun _ => -(Real.pi / 2)) j N J' J Aα Aβ Tα Tβ)
    (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥) (hT : IsStraightPair (d := m) Tα Tβ)
    (hJt : IsTamedPath Tα Tβ J)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) (complexStructurePath (d := m) X))
    (hN : ∀ z, ∃ (f : X → V) (O : Set X), j z ∈ O ∧ IsOrthonormalFor J j N B f O)
    {x y : ↥(Aα ∩ Aβ)} {φ : WhitneyClass Aα Aβ x.1 y} {u : C(closedBall (0 : ℂ) 1, Z)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ) {r : StripRep d Z} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) (hl : r.IsLinearization J') :
    ∃ r' : StripRep m X, IsLift e (fun _ => -(Real.pi / 2)) j N J' J r r' ∧
      r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) ∧ r'.IsLinearization J ∧
      ∀ f : StripBorder d,
        f.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d) →
        (liftBorder e f).IsFraming (r'.operator J) (stripSections m) (stripTargets m)
            (stripForms m) ∧
          o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J
              r' (liftBorder e f) =
            o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ)
              J (crossedRep e (fun _ => -(Real.pi / 2)) j N r) (liftBorder e f) := by
  obtain ⟨r', hL, hr', hl', hg, h1⟩ := h.exists_isLift hT hJt hu hr hmap hl
  refine ⟨r', hL, hr', hl', fun f hf => ?_⟩
  rw [operator_eq_fieldOperator] at hf
  exact hT.sign_liftBorder_eq hI hJt hJ o (x := h.point x) (y := h.point y) (h.isOver_crossedRep hr)
    hr' hL.map_eq hL.frame_eq hg (fun p hp => h.lead_crossedRep r hp) (fun _ _ => rfl) h1
    (fun p hp w => by
      rw [h.sum_mul_potential_inr hJt.1 hu hr hr' hL.map_eq hL.frame_eq hmap hl' rfl hN hp w]
      push_cast
      ring) hf

/-- **Rigid discs of a crossed section with an orthonormal normal frame** have the signs that they
have in the manifold. -/
theorem IsCrossedSection.IsRestriction.diskSign_eq_of_isOrthonormalFor [T2Space X]
    {h : IsCrossedSection e (fun _ => -(Real.pi / 2)) j N J' J Aα Aβ Tα Tβ}
    {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}
    (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥) (hT : IsStraightPair (d := m) Tα Tβ)
    (hJt : IsTamedPath Tα Tβ J)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) (complexStructurePath (d := m) X))
    (hN : ∀ z, ∃ (f : X → V) (O : Set X), j z ∈ O ∧ IsOrthonormalFor J j N B f O)
    {x y : ↥(Aα ∩ Aβ)} {φ : WhitneyClass Aα Aβ x.1 y} {u : C(closedBall (0 : ℂ) 1, Z)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ) (hcut : IsCutOutWithIndex J' φ u 1) :
    o'.diskSign J' φ {v | IsTranslate u v} = o.diskSign (x := h.point x) (y := h.point y) J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp u) v} :=
  ho.diskSign_eq_of_isLift hJ hJt.1 hu hcut fun _ hr hmap hl =>
    h.exists_isLift_of_isOrthonormalFor o hJ hT hJt hI hN hu hr hmap hl

end SeidelSmith
