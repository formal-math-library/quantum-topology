import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.Links2.InducedArea.Form

/-!
# Values of nearly symmetric almost complex structures

The transversality proofs restrict the values of a path of almost complex structures on a symmetric
product at every point, but not by the taming condition, which is open.  The official nearly
symmetric structures are the smooth ones with these values that tame the induced area form off the
given set.

## Main results

* `Published2.Links.NearlySymmetric.isNearlySymmetricPathFor_iff`: nearly symmetric paths.
* `Published2.Links.NearlySymmetric.isNearlySymmetric_iff`: nearly symmetric structures.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff

namespace Published2.Links.NearlySymmetric

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A path is nearly symmetric exactly when it is a smooth path with the values of the proofs and
tames the induced area form off `V`, if `V` contains the diagonal. -/
theorem isNearlySymmetricPathFor_iff
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)} :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ↔
      J ∈ PathSpace.smoothPaths (Fin d → ℂ) (structureValues V) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ V, ∀ v : Fin d → ℂ, v ≠ 0 →
          0 < InducedArea.form g x v (J s x v) :=
  (InducedArea.isNearlySymmetricPathFor_iff g hV J).trans
    (and_assoc.symm.trans (and_congr_left' mem_smoothPaths_iff.symm))

/-- For data of nearly symmetric structures, a field of endomorphisms of the tangent spaces is
nearly symmetric exactly when it is smooth, has the values of the proofs and tames the induced area
form off `V`. -/
theorem isNearlySymmetric_iff {a b : Fin d → Set S} {B : Set S}
    (h : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    {J : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    IsNearlySymmetric a b B V g J ↔
      (fun _ => J) ∈ PathSpace.smoothPaths (Fin d → ℂ) (structureValues V) ∧
        ∀ x ∉ V, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < InducedArea.form g x v (J x v) := by
  refine (and_iff_right h).trans ((isNearlySymmetricPathFor_iff h.2.2.2.1).trans ?_)
  exact and_congr_right fun _ => ⟨fun h' => h' 0 ⟨le_rfl, zero_le_one⟩, fun h' _ _ => h'⟩

end Published2.Links.NearlySymmetric
