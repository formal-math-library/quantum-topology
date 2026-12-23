/-
Systems of balanced diagrams and of their cappings on chosen generators.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.RegularPaths
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.SystemTransfer
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedCounts

/-!
# Transfer of systems on chosen generators

When a system of a balanced diagram gives every counted disc the sign of its image in a capping,
its complex on any set of generators and the hat complex of the capped system on their images have
one homology, at paths with finitely many counted orbits.

## Main results

* `FarFloer.Sutured.nonempty_homology_addEquiv_capped`: one homology on corresponding sets.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

open Based in
/-- **One homology on corresponding sets.**  A system with the signs of a capped one has, on
every set of generators, the hat homology of that one on their images. -/
theorem nonempty_homology_addEquiv_capped (C : D.Capping K) {h : 0 < D.size} (hK : IsCompact K)
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions)
    {A : AnalyticData (cappedDiagram C h)} {or : T.Orientations} {oC : Systems A}
    (hw : Signs.HasWeightedSigns C h or oC fun _ _ _ => 1) {J : T.Path}
    (hJ : A.IsPath (C.pushPath J.1))
    {J₁ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (he : EqOn J₁ (C.pushPath J.1) (Icc 0 1)) (hJ₁ : A.IsPath J₁)
    (hfin : ∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y))
    (S : Set D.Generator) :
    Nonempty (T.homology J or S ≃+
      oC.signedHomology J₁ (IsHatClass (cappedDiagram C h)) (C.generatorEquiv '' S)) := by
  have : Finite (cappedDiagram C h).Generator := (cappedDiagram C h).finite_generator
  have : Finite D.Generator := Finite.of_equiv _ C.generatorEquiv.symm
  have hfin' : ∀ x y,
      Finite (Signs.HatOrbit (D := cappedDiagram C h) (C.pushPath J.1) x y) := fun x y =>
    have := hfin x y
    Finite.of_equiv _ (Equiv.sigmaCongrRight fun t : {φ // Signs.Avoids (D := cappedDiagram C h)
      (x := x) (y := y) 1 φ} => Equiv.setCongr (unparametrizedModuli_congr he _ _ _ _ t.1))
  refine nonempty_signedHomology_addEquiv_of_counts or oC (C.generatorEquiv.image S) fun x y => ?_
  have hpath : oC.signedCount J₁ (C.generatorEquiv x.1) (C.generatorEquiv y.1)
        (IsHatClass (cappedDiagram C h) _ _) =
      oC.signedCount (C.pushPath J.1) (C.generatorEquiv x.1) (C.generatorEquiv y.1)
        (IsHatClass (cappedDiagram C h) _ _) := by
    refine finsum_congr fun φ => ?_
    rw [unparametrizedModuli_congr he _ _ _ _ φ]
    simp only [Signs.diskSign_congr_path oC he hJ₁ hJ]
  exact hpath.trans ((signedCount_isHatClass_eq_orbitCount oC oC (fun _ _ _ _ => rfl) hfin'
    _ _).trans (Signs.signedCount_eq_orbitCount C h or oC _ hK hV hout hw J hfin' x.1 y.1).symm)

end FarFloer.Sutured

end
