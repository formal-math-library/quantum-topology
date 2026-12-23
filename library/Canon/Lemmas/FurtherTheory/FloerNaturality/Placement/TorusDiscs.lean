/-
Holomorphic discs of a torus with two circles that cross once.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.Naturality.TorusConstantDiscs
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps

/-!
# Discs of a torus

On a Riemann surface which is the torus of two angles, with the two new circles of a stabilisation,
the holomorphic discs are constant, and no class has index one.

## Main results

* `FurtherTheory.FloerNaturality.Placement.eq_start_of_torus`: the discs are constant.
* `FurtherTheory.FloerNaturality.Placement.not_isMaslovIndex_one_of_torus`: the indices.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample
  FloerAnalysis.Transport
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus} {d : ℕ} {a b : Fin d → Set S}

/-- **The discs of a torus with two circles that cross once** are constant. -/
theorem eq_start_of_torus (hd : d = 1) (ha : ∀ i, range newLower = σ '' a i)
    (hb : ∀ i, range newUpper = σ '' b i)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ), J r x v = Complex.I • v)
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) (w : closedBall (0 : ℂ) 1) :
    u w = x := by
  subst hd
  obtain ⟨-, hW, -, h5, h6⟩ := hu
  have ha' : ∀ k, TorusModel.meridian (Circle.exp π) k = σ '' a ((Equiv.refl _) k) := fun k =>
    (congrFun TorusSphereMaps.range_lowerCircle k).symm.trans (ha k)
  have hb' : ∀ k, TorusModel.longitude (Circle.exp π) k = σ '' b ((Equiv.refl _) k) := fun k =>
    (congrFun TorusSphereMaps.range_upperCircle k).symm.trans (hb k)
  have hu' : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace S 1)) u :=
    ⟨h5, fun z hz => (h6 z hz).trans
      (hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ _)⟩
  let v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ((symMap (d := 1) σ).toHomeomorph : C(_, _)).comp u
  have hv : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) (symMap σ x) (symMap σ y) v :=
    MaslovTransport.isWhitneyDisk_comp _ (mapsTo_symMap ha') (mapsTo_symMap hb') rfl rfl hW
  have h := TorusDiscs.eq_const π π hv
    (ModuliTransport.isHolomorphicDisk_comp (ModuliTransport.intertwines_smul_I (symMap σ)) hu')
  have hc : ∀ z w, u z = u w := fun z w => (symMap (d := 1) σ).injective
    ((DFunLike.congr_fun h z).trans (DFunLike.congr_fun h w).symm)
  exact (hc w _).trans (hW.1 ⟨-Complex.I, by simp⟩ rfl)

/-- **No class of a torus with two circles that cross once** has index one. -/
theorem not_isMaslovIndex_one_of_torus (hd : d = 1) (ha : ∀ i, range newLower = σ '' a i)
    (hb : ∀ i, range newUpper = σ '' b i) {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (φ : WhitneyClass (torus a) (torus b) x y) : ¬ IsMaslovIndex a b φ 1 := by
  subst hd
  have ha' : ∀ k, TorusModel.meridian (Circle.exp π) k = σ '' a ((Equiv.refl _) k) := fun k =>
    (congrFun TorusSphereMaps.range_lowerCircle k).symm.trans (ha k)
  have hb' : ∀ k, TorusModel.longitude (Circle.exp π) k = σ '' b ((Equiv.refl _) k) := fun k =>
    (congrFun TorusSphereMaps.range_upperCircle k).symm.trans (hb k)
  exact fun h => one_ne_zero ((TorusModel.isMaslovIndex_iff
    ⟨mapsTo_symMap ha' hx.1, mapsTo_symMap hb' hx.2⟩
    ⟨mapsTo_symMap ha' hy.1, mapsTo_symMap hb' hy.2⟩ _ 1).1
      ((isMaslovIndex_classMap_iff ha' hb' φ 1).2 h))

end FurtherTheory.FloerNaturality.Placement

end
