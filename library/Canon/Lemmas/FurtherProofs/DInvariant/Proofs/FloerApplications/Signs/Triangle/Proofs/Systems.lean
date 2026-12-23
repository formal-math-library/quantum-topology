import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension

/-!
# Systems for the triples of moves

In the triples of translates and slides the curves of the third family are combinations of the
middle ones and the generators of these two families are joined.  So a system for triangles whose
systems of disks orient all tamed paths gives, for any systems of the first two pairs on some of
the paths, one with the same signs of disks in all classes with equal multiplicities at points that
meet every block of the middle family.

## Main definitions and results

* `FurtherProofs.DInvariant.FarFloer.Signs.restrictTriangle`: a system for triangles read on fewer
  paths.
* `FurtherProofs.DInvariant.FarFloer.Signs.signedCount_congr`: equal signs of disks give equal
  counts. -/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation Manifold3
  FarFloer.ContactIndependence

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

section Restrict

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Ta Tb Tc : Set X}
  {oab : CoherentOrientation 𝒥ab' Ta Tb} {obc : CoherentOrientation 𝒥bc' Tb Tc}
  {oac : CoherentOrientation 𝒥ac' Ta Tc}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Ta ∩ Tb)}

/-- A system for triangles, with the systems of disks read on fewer paths. -/
def restrictTriangle (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (hab : 𝒥ab ⊆ 𝒥ab')
    (hbc : 𝒥bc ⊆ 𝒥bc') (hac : 𝒥ac ⊆ 𝒥ac') :
    TriangleOrientation (restrictPaths oab hab) (restrictPaths obc hbc) (restrictPaths oac hac)
      Jab Jbc Jac 𝒦 G where
  sign := o.sign
  isCoherent :=
    { o.isCoherent with
      glue_incoming := fun _ _ _ _ φ ψ K r' r b' b R hs hJ =>
        o.isCoherent.glue_incoming φ ψ K r' r b' b R hs (hab hJ)
      glue_outgoing := fun _ _ _ _ ψ φ K r r' b b' R hs hJ =>
        o.isCoherent.glue_outgoing ψ φ K r r' b b' R hs (hac hJ)
      exists_degree :=
        let ⟨g, hg, h⟩ := o.isCoherent.exists_degree
        ⟨g, hg, fun _ _ _ _ ψ φ K r r' b b' R hs hJ => h ψ φ K r r' b b' R hs (hbc hJ)⟩ }
  glue_corner _ _ _ _ ψ φ K r r' b b' R hx hs hJ :=
    o.glue_corner ψ φ K r r' b b' R hx hs (hbc hJ)

/-- Systems with equal signs of disks in the selected classes have equal signed counts. -/
theorem signedCount_congr {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o o' : CoherentOrientation 𝒥 Ta Tb} (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Ta ∩ Tb)} {P : WhitneyClass Ta Tb (x : X) y → Prop}
    (h : ∀ φ, P φ → HasSignRatio o o' φ 1) : o'.signedCount J x y P = o.signedCount J x y P := by
  classical
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · refine finsum_congr fun O => ?_
    simp [diskSign_eq_mul_of_hasSignRatio (h φ hφ) J O]
  · rfl

end Restrict

end FurtherProofs.DInvariant.FarFloer.Signs
