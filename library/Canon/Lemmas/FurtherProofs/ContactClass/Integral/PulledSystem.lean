/-
Systems of orientations pulled back by a biholomorphism of surfaces, with the signed counts.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio

/-!
# Systems of orientations pulled back by a biholomorphism

A biholomorphism of surfaces that carries curves to curves pulls the systems of orientations for the
tori of the second curves back to the tori of the first ones.  The ratios of two systems over
corresponding classes agree, and paths that it intertwines have the same signed counts.

## Main definitions

* `FurtherProofs.ContactClass.pulledSystem`: the system that is pulled back.

## Main results

* `FurtherProofs.ContactClass.hasSignRatio_pulledSystem`: the ratios.
* `FurtherProofs.ContactClass.count_pulledSystem`: the signed counts.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Orientation (HasSignRatio)
open FloerAnalysis.Transport (symMap generatorMap classMap)

noncomputable section

namespace FurtherProofs.ContactClass

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {π ρ : Equiv.Perm (Fin d)} (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
  (hac : ∀ J ∈ 𝒥, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  (hP : MapsTo (pullbackPath (realDiffeomorph (symMap (d := d) σ)).symm) 𝒥 𝒥')

/-- The system for the tori of the first curves that the biholomorphism pulls back. -/
def pulledSystem (o : CoherentOrientation 𝒥' (torus a') (torus b')) :
    CoherentOrientation 𝒥 (torus a) (torus b) :=
  FarFloer.Sutured.pullbackOrientation (FarFloer.Sutured.image_torus_symMap ha)
    (FarFloer.Sutured.image_torus_symMap hb) hP
    (fun J hJ => (tendsto_pullbackPath _ (hac J hJ)).mono_left (nhdsWithin_mono _ hac))
    (fun J _ => (intertwines_pullbackPath (realDiffeomorph (symMap σ)).symm J).symm) o

/-- **The ratios** of two systems over corresponding classes agree. -/
theorem hasSignRatio_pulledSystem {o o' : CoherentOrientation 𝒥' (torus a') (torus b')}
    {x y : ↥(torus a ∩ torus b)}
    {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y} {ε : ℤˣ}
    (h : HasSignRatio (x := generatorMap ha hb x) (y := generatorMap ha hb y) o o'
      (classMap ha hb x.1 y.1 φ) ε) :
    HasSignRatio (pulledSystem ha hb hac hP o) (pulledSystem ha hb hac hP o') φ ε :=
  fun J r hJ hr b hb' => h _ _ (hP hJ) (FarFloer.Sutured.isOver_pushRep
    (FarFloer.Sutured.image_torus_symMap ha) (FarFloer.Sutured.image_torus_symMap hb) rfl rfl hr) b
    ((FarFloer.Sutured.operator_pushRep
      (intertwines_pullbackPath (realDiffeomorph (symMap σ)).symm J).symm r).symm ▸ hb')

/-- **The signed counts** of two paths agree when the biholomorphism intertwines them at the times
of the unit interval. -/
theorem count_pulledSystem (o : CoherentOrientation 𝒥' (torus a') (torus b'))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)} (hJ' : J' ∈ 𝒥')
    (hJJ : EqOn (pullbackPath (realDiffeomorph (symMap (d := d) σ)).symm J) J' (Icc 0 1))
    (z : S) (x y : ↥(torus a ∩ torus b)) (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk a b z J x.1 y.1
        (fun φ O => (pulledSystem ha hb hac hP o).diskSign (x := x) (y := y) J φ O) n =
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk a' b' (σ z) J'
        (generatorMap ha hb x).1 (generatorMap ha hb y).1
        (fun φ O => o.diskSign (x := generatorMap ha hb x) (y := generatorMap ha hb y) J' φ O)
        n := by
  classical
  unfold AnalyticDiagram.integralHomology.count
  split_ifs with hn
  · rfl
  refine (finsum_congr fun φ => ?_).trans (finsum_comp_equiv (classMap ha hb x.1 y.1))
  have hα := FarFloer.Sutured.image_torus_symMap ha
  have hβ := FarFloer.Sutured.image_torus_symMap hb
  refine if_congr ⟨fun h => ⟨fun μ => ?_, fun k => ?_⟩, fun h => ⟨fun μ => ?_, fun k => ?_⟩⟩ ?_ rfl
  · exact (Transport.isMaslovIndex_classMap_iff ha hb φ μ).trans (h.1 μ)
  · exact (Transport.isClassMultiplicity_classMap_iff ha hb z φ k).trans (h.2 k)
  · exact (Transport.isMaslovIndex_classMap_iff ha hb φ μ).symm.trans (h.1 μ)
  · exact (Transport.isClassMultiplicity_classMap_iff ha hb z φ k).symm.trans (h.2 k)
  have hPi := (intertwines_pullbackPath (realDiffeomorph (symMap (d := d) σ)).symm J).symm
  refine Eq.symm ((finsum_mem_congr ((FurtherTheory.unparametrizedModuli_congr hJJ _ _ _ _
    _).symm.trans (FarFloer.Sutured.unparametrizedModuli_classImage hα hβ hPi φ))
      fun _ _ => rfl).trans ?_)
  rw [finsum_mem_image (Set.image_injective.2 (compEquiv _).injective).injOn]
  refine finsum_mem_congr rfl fun O _ => ?_
  refine (FarFloer.Signs.diskSign_congr_path o hJJ (hP hJ) hJ' _).trans ?_
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;>
    exact (FarFloer.Sutured.hasDiskSign_pullback_iff hα hβ hP _ _ o hJ).symm

end FurtherProofs.ContactClass

end
