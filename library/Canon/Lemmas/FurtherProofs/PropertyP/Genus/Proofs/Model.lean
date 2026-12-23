/-
A band of a closed surface and a map to the circle which winds once along its core.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Crossing

/-!
# A band and a dual map

## Main result

* `FurtherProofs.PropertyP.exists_band_hasDegree_one`: a closed oriented surface of genus at least
  two has a band whose core does not separate it, and a map to the circle which winds once along
  the core.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- **A band whose core does not separate the surface, and a map to the circle which winds once
along the core.** -/
theorem exists_band_hasDegree_one {g : ℕ} (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    ∃ (e : ℝ × ℝ → S) (b : C(S, Circle)), IsAnnularBand (𝓡 2) e ∧
      IsConnected {s | dualMap e s = 1} ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun s => (b s : ℂ)) ∧
      HasDegree (fun s => (b s : ℂ)) (fun t => e (t, 0)) 1 := by
  obtain ⟨c, hcn, hc⟩ := Canon.ClosedOrientedManifold.exists_humphriesCurves
    { carrier := S, orientation := o.toOther } (by omega) hS.isSurfaceOfType_other
  have hm : ∀ i, i ≤ 2 → i ∈ Surface.humphriesIndices g := fun i hi => by
    rw [Surface.humphriesIndices, if_pos hg, Finset.mem_range]
    omega
  have hcross := (hc 1 (hm 1 (by omega)) 2 (hm 2 le_rfl)).1 (.inl ⟨le_rfl, rfl⟩)
  obtain ⟨e, he, he0, -⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 2) isOpen_univ
    (subset_univ _)
  obtain ⟨e', he', he0', -⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 1) isOpen_univ
    (subset_univ _)
  obtain ⟨d, hd, hd1⟩ := exists_dualMap_hasDegree_one he' (c 2) (he0' ▸ hcross.1) (he0' ▸ hcross.2)
  have hcore : Continuous fun t => e (t, 0) := he.contMDiff.continuous.comp (by fun_prop)
  let u : C(S, Circle) := ⟨dualMap e', continuous_induced_rng.2 he'.contMDiff_dualMap.continuous⟩
  obtain ⟨k, hk⟩ := exists_hasDegree (f := fun s => (u s : ℂ)) (c := fun t => e (t, 0))
    (he'.contMDiff_dualMap.continuous.comp hcore) (fun t => Circle.norm_coe _)
    fun t => he.periodic t 0
  have hdc : ∀ t, d t ∈ (he.parallel 0).range := fun t => he0 ▸ hd.mem t
  obtain ⟨v, m, hv, hvm, hvd⟩ := exists_parameter hcore (fun t => he.periodic t 0)
    (by simpa using (isClosedCurve_core he (one_mul 1)).2.1) hd.continuous hd.periodic
    (range_subset_iff.2 hdc)
  have h1 := hk.comp hv hvm
  simp only [hvd] at h1
  have hsm := he'.contMDiff_dualMap
  have hcon := isConnected_dualMap_eq_one he (he0 ▸ hcn 2 (hm 2 le_rfl))
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (h1.unique hd1) with rfl | rfl
  · exact ⟨e, u, he, hcon, hsm, hk⟩
  · obtain ⟨θ, hθ, hθ1, hk⟩ := hk
    refine ⟨e, u⁻¹, he, hcon, (Complex.conjCLE.contDiff.contMDiff.comp hsm).congr fun s =>
      Circle.coe_inv_eq_conj _, fun t => -θ t, hθ.neg, fun t => ?_, fun t => ?_⟩
    · simp only [hθ1]
      push_cast
      ring
    · refine (Circle.coe_inv _).trans ((congrArg Inv.inv (hk t)).trans ?_)
      rw [← Complex.exp_neg]
      push_cast
      ring_nf

end FurtherProofs.PropertyP
