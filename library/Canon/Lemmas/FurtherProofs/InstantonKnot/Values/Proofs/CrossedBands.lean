/-
Two bands in a closed surface whose cores cross once.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.DegreeHomotopy

/-!
# Crossed bands

A closed surface of genus at least two has two bands whose cores cross once.  The core of one does
not separate the surface, and the map across the other has an odd degree on it.

## Main results

* `InstantonKnot.exists_bands_crossing_once`: the two bands.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open PropertyP

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [CompactSpace S] in
/-- The map across a band has an odd degree along a simple closed curve that crosses the core
once. -/
theorem exists_odd_hasDegree_dualMap {e : ℝ × ℝ → S} (he : IsAnnularBand (𝓡 2) e)
    (d : Canon.SimpleClosedCurve (𝓡 2) S) (htr : (he.parallel 0).IsTransverse d)
    (h1 : ((he.parallel 0).range ∩ d.range).ncard = 1) :
    ∃ k, Odd k ∧ HasDegree (fun x => (dualMap e x : ℂ)) d k := by
  obtain ⟨c, hc, hc1⟩ := exists_dualMap_hasDegree_one he d htr h1
  have hd := d.contMDiff_toFun.continuous
  obtain ⟨k, hk⟩ := exists_hasDegree (f := fun x => (dualMap e x : ℂ)) (c := d)
    (he.contMDiff_dualMap.continuous.comp hd) (fun _ => Circle.norm_coe _) d.periodic
  obtain ⟨u, l, hu, hl, hcu⟩ := exists_parameter hd d.periodic (by simpa using d.injOn_Ico 0)
    hc.continuous hc.periodic (range_subset_iff.2 hc.mem)
  have h2 := hk.comp hu hl
  simp only [hcu] at h2
  exact ⟨k, (Int.odd_mul.1 (h2.unique hc1 ▸ odd_one)).1, hk⟩

/-- **Two bands that cross once.**  No parallel of the core of the first separates the surface. -/
theorem exists_bands_crossing_once {g : ℕ} (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    ∃ (e e' : ℝ × ℝ → S) (k : ℤ), IsAnnularBand (𝓡 2) e ∧ IsAnnularBand (𝓡 2) e' ∧ Odd k ∧
      ∀ x : ℝ, IsConnected (range fun t : ℝ => e (t, x))ᶜ ∧
        HasDegree (fun x => (dualMap e' x : ℂ)) (fun t => e (t, x)) k := by
  obtain ⟨c, hcn, hc⟩ := Canon.ClosedOrientedManifold.exists_humphriesCurves
    { carrier := S, orientation := o.toOther } (by omega) hS.isSurfaceOfType_other
  have hm : ∀ i, i ≤ 4 → i ∈ Surface.humphriesIndices g := fun i hi => by
    rw [Surface.humphriesIndices, if_pos hg, Finset.mem_range]
    omega
  have hcross := (hc 2 (hm 2 (by omega)) 1 (hm 1 (by omega))).1 (by
    unfold Surface.humphriesMeets; omega)
  obtain ⟨e, he, he0, -⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 1) isOpen_univ
    (subset_univ _)
  obtain ⟨e', he', he0', -⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 2) isOpen_univ
    (subset_univ _)
  obtain ⟨k, hk, hd⟩ := exists_odd_hasDegree_dualMap he' (he.parallel 0)
    (he0' ▸ he0 ▸ hcross.1) (he0' ▸ he0 ▸ hcross.2)
  have hcon := hcn 1 (hm 1 (by omega))
  rw [← he0] at hcon
  refine ⟨e, e', k, he, he', hk, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨h, hh, hp⟩ := Canon.exists_isIsotopicToIdIn_parallel o.toOther isOpen_univ he
      (subset_univ _) 0 x
    obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
    have h1 : (range fun t : ℝ => e (t, x)) = φ '' (he.parallel 0).range := by
      rw [Canon.SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext fun t => (hp t).symm)
    rw [h1, ← image_compl_eq (f := φ) φ.bijective]
    exact hcon.image _ φ.continuous.continuousOn
  · exact HasDegree.of_homotopy (C := fun u t => e (t, u))
      (he'.contMDiff_dualMap.continuous.comp (he.contMDiff.continuous.comp (by fun_prop)))
      (fun _ _ => Circle.norm_coe _) (fun u t => he.periodic t u) (u := 0) hd x

end FurtherProofs.InstantonKnot
