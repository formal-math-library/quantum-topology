/-
Signs on the loops of a closed surface.
-/
import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.StableMappingClass.GroupHomology.SurfaceGroup

/-!
# Signs on the loops of a closed surface

A homomorphism from the fundamental group of a closed oriented surface to the signs is the parity of
the degree of a smooth map to the circle, since the surface has no torsion in its first homology.

## Main results

* `FurtherProofs.PropertyP.exists_windingSign_eq`
-/

open FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {n : ℕ}

/-- **Signs on the loops of a closed surface are parities of degrees.** -/
theorem exists_windingSign_eq (hS : Surface.IsOfType S n 0 0) (x : S)
    (φ : FundamentalGroup S x →* ℤˣ) :
    ∃ d : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (d x : ℂ)) ∧ windingSign d x = φ := by
  have := hS.pathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS x
  have hsign (u : ℤˣ) : ∃ m : ℤ, (-1 : ℤˣ) ^ m = u :=
    (Int.units_eq_one_or u).elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩
  choose m hm using fun p => hsign (φ (E.symm (PresentedGroup.of p)))
  let ψ : PresentedGroup {Surface.surfaceRelator n} →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun p => .ofAdd (m p)) (by
      rintro _ rfl
      exact Abelianization.commutator_subset_ker _
        (StableMappingClass.surfaceRelator_mem_commutator n))
  obtain ⟨d, hd, hdψ⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡 2)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S) (ψ.comp E.toMonoidHom)
  have h1 : (zpowersHom ℤˣ (-1)).comp ψ = φ.comp E.symm.toMonoidHom :=
    PresentedGroup.ext fun p => by
      refine Eq.trans ?_ (hm p)
      rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
      rfl
  refine ⟨d, hd, MonoidHom.ext fun a => ?_⟩
  rw [windingSign_apply, hdψ]
  refine (DFunLike.congr_fun h1 (E a)).trans ?_
  exact congrArg φ (E.symm_apply_apply a)

end FurtherProofs.PropertyP
