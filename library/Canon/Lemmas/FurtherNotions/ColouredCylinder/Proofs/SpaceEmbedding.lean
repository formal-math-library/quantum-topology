/-
Every thickened closed connected oriented surface embeds into space.
-/
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.FurtherNotions.QuantumAction.Squeeze
import Canon.Lemmas.QuantumRep.Plane

/-!
# Thickened surfaces in space

A closed connected oriented surface is the Heegaard surface of a splitting of the 3-sphere.  A thin
thickening of it misses a point of the sphere, so it lies in `ℝ³`.

## Main results

* `FurtherNotions.ColouredCylinder.exists_thickened_embedding`
-/

open scoped Manifold ContDiff
open Function Set

noncomputable section

namespace FurtherNotions.ColouredCylinder

/-- **Thickened surfaces in space.**  The thickening of a closed connected oriented surface has a
smooth injective orientation-preserving map into `ℝ³`. -/
theorem exists_thickened_embedding {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] (o : Manifold.Orientation (𝓡 2) F) :
    ∃ f : F × ℝ → EuclideanSpace ℝ (Fin 3), ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f ∧
      Injective f ∧
      (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) f := by
  obtain ⟨g, ⟨s⟩⟩ := WRT.HeegaardSplitting.exists_genus_nonempty o
  obtain ⟨p₀⟩ := (inferInstance : Nonempty F)
  set z := s.bicollar (p₀, 2) with hz
  let c : F × ℝ → F × ℝ := Prod.map id Real.sigmoid
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c :=
    contMDiff_id.prodMap (contDiff_sigmoid.of_le le_top).contMDiff
  have hsrc : ∀ q, s.bicollar (c q) ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (-z)).source :=
    fun q => by
      have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
      rw [show (chartAt (EuclideanSpace ℝ (Fin 3)) (-z)).source = {- -z}ᶜ from
        stereographic'_source _, neg_neg]
      intro h
      have h2 : Real.sigmoid q.2 = 2 := congrArg Prod.snd (s.injective h)
      linarith [Real.sigmoid_lt_one q.2]
  refine QuantumRep.exists_preserves_euclidean _
    (J := fun q => extChartAt (𝓡 3) (-z) (s.bicollar (c q))) (fun q => ?_) (fun q q' e => ?_)
    fun q => ?_
  · exact (contMDiffAt_extChartAt' (hsrc q)).comp q
      ((s.isLocalDiffeomorph.contMDiff _).comp q (hc q))
  · have h := s.injective ((extChartAt (𝓡 3) (-z)).injOn
      ((extChartAt_source (𝓡 3) (-z)).ge (hsrc q)) ((extChartAt_source (𝓡 3) (-z)).ge (hsrc q')) e)
    exact (injective_id.prodMap Real.sigmoid_injective) h
  · have h1 := (isInvertible_mfderiv_extChartAt (I := 𝓡 3) (x := -z)
      ((extChartAt_source (𝓡 3) (-z)).ge (hsrc q))).bijective
    have h2 := ((s.isLocalDiffeomorph (c q)).mfderivToContinuousLinearEquiv (by simp)).bijective
    have h3 := Manifold.Orientation.PreservesAt.bijective_mfderiv
      (Skein.thickenedOrientation_preserves_prodMap_id o differentiable_sigmoid
        QuantumAction.deriv_sigmoid_pos q)
    have hd := (s.isLocalDiffeomorph.contMDiff.comp hc).mdifferentiableAt (x := q) (by simp)
    have e : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (fun q => extChartAt (𝓡 3) (-z) (s.bicollar (c q))) q =
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (-z)) (s.bicollar (c q))).comp
          ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) s.bicollar (c q)).comp
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) c q)) := by
      rw [← mfderiv_comp q (s.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))]
      exact mfderiv_comp q ((contMDiffAt_extChartAt' (n := ∞) (hsrc q)).mdifferentiableAt (by simp))
        hd
    rw [e]
    exact h1.comp (h2.comp h3)

end FurtherNotions.ColouredCylinder
