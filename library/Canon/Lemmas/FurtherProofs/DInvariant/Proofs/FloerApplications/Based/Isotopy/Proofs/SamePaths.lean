import Canon.Lemmas.FloerApplications.Based.CONT.DataChange
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedContinuation
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.OneOfConst
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Balanced.Proofs.CappedBridge

/-!
# One diagram, any data

A coherent system for the paths of some data of a based diagram is the restriction of one for all
tamed paths, which restricts to the paths of any other data.  On an admissible diagram the signed
hat complexes of a system for all paths of two data have one homology at all regular paths of
either, as some regular path belongs to both.  So every admissible based diagram has the same hat
groups as itself (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 6.1).

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.exists_tamed_extension`: the system for all tamed
  paths.
* `FurtherProofs.DInvariant.FarFloer.Based.nonempty_hatGroup_equiv_weighted`: the hat group as a
  weighted complex.
* `FurtherProofs.DInvariant.FarFloer.Based.hasSameHatGroups_self`: independence of paths and data.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

open FarFloer.Signs (HatOrbit Avoids restrictPaths)

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer _root_.FarFloer.Based

variable {D : BasedDiagram} {A : Based.AnalyticData D}

/-- The paths of data are among all tamed paths. -/
theorem paths_subset_tamed (A : Based.AnalyticData D) :
    {J | A.IsPath J} ⊆
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
  fun _ hJ => isTamedPath_of_isPath hJ

/-- **Extension.**  A system for the paths of data comes from one for all tamed paths with the
same signs of discs at the paths of the data. -/
theorem exists_tamed_extension (o : Systems A) :
    ∃ õ : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      ∀ J, A.IsPath J → ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y)
        (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        õ.diskSign J φ O = o.diskSign J φ O := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F, hF⟩ :=
    exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu
  have hJi := A.toNearlySymmetricData.isPath_complexStructurePath
  obtain ⟨õ, hõ⟩ := Signs.exists_extension
    (hasFlatCharts_tori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu) hF
    (paths_subset_tamed A) (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁) hJi
    (fun _ _ _ => rfl)
    (fun _ _ _ w hw hwx hε =>
      Signs.hasSignRatio_one_of_boundary_const F hJi (fun _ _ _ => rfl) ⟨w, hw, rfl, hwx⟩ hε) o
  exact ⟨õ, fun J hJ x y φ O => Signs.diskSign_eq_of_sign_eq hJ (paths_subset_tamed A hJ)
    (fun r b hr hb => hõ φ J r b hJ hr hb) O⟩

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : Systems A) (õ : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The hat group as a weighted complex.**  When a second system gives the discs of the path
the signs of the first, the hat group is the homology of its complex with weights one. -/
theorem nonempty_hatGroup_equiv_weighted
    (h : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      õ.diskSign J φ O = o.diskSign J φ O)
    (hfin : ∀ x y, Finite (HatOrbit J x y)) :
    Nonempty (hatGroup o J ≃+
      FarFloer.CyclesModBoundaries (Signs.weightedDifferential õ (fun _ _ _ => 1) J)) := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite ↥(univ : Set D.Generator)
  have := Fintype.ofFinite D.Generator
  have hcount : ∀ x y : D.Generator,
      o.signedCount J x y (IsHatClass D x y) = Signs.orbitCount õ (fun _ _ _ => 1) J x y := by
    intro x y
    have hP : ∀ φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1,
        IsHatClass D x y φ ↔ Avoids 1 φ := fun φ => by
      refine ⟨fun h => ⟨h.2, (h.1 1).2 rfl⟩, fun h => ⟨fun μ => ?_, h.1⟩⟩
      obtain ⟨ν, hν, huniq⟩ := Based.TR.existsUnique_isMaslovIndex φ
      exact ⟨fun hμ => (huniq μ hμ).trans (huniq 1 h.2).symm, fun hμ => hμ ▸ h.2⟩
    let E : (Σ φ : {φ // IsHatClass D x y φ},
        ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
          x.1 y.1 φ.1)) ≃ HatOrbit J x y :=
      { toFun := fun t => ⟨⟨t.1.1, (hP _).1 t.1.2⟩, t.2⟩
        invFun := fun t => ⟨⟨t.1.1, (hP _).2 t.1.2⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := hfin x y
    rw [Signs.signedCount_eq_finsum o (Finite.of_equiv _ E.symm)]
    refine finsum_eq_of_bijective E E.bijective fun t => ?_
    rw [Units.val_one, one_mul]
    exact (h x y t.1.1 t.2.1).symm
  let L := Finsupp.domLCongr (R := ℤ) (M := ℤ) (Equiv.Set.univ D.Generator)
  have hcomm : L.toLinearMap ∘ₗ hatSigned o J =
      Signs.weightedDifferential õ (fun _ _ _ => 1) J ∘ₗ L.toLinearMap := by
    refine Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single, FarFloer.finsum_single_apply]
    rw [hcount]
    rfl
  obtain ⟨e⟩ := Signs.nonempty_linearEquiv_of_bijective_homology hcomm
    (fun a _ ⟨b, hb⟩ => ⟨L.symm b, L.injective (by
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, L.apply_symm_apply, hb, LinearEquiv.coe_coe])⟩)
    fun b hb => ⟨L.symm b, L.injective (by
        rw [map_zero, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
          LinearEquiv.coe_coe, L.apply_symm_apply, hb]),
      by rw [LinearEquiv.coe_coe, L.apply_symm_apply, sub_self]; exact zero_mem _⟩
  exact ⟨e.toAddEquiv⟩

/-- An admissible based diagram has partners for all its systems. -/
theorem hasHatPartners_self (hD : D.IsAdmissible) : HasHatPartners D D := by
  intro A A' o'
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨õ, hõ⟩ := exists_tamed_extension o'
  set o : Systems A := restrictPaths õ (paths_subset_tamed A)
  refine ⟨o, ?_⟩
  have key : ∀ B : Based.AnalyticData D, ∀ J J', B.IsPath J → B.IsPath J' →
      D.IsHatRegular 3 J → D.IsHatRegular 3 J' →
      Nonempty (FarFloer.CyclesModBoundaries (Signs.weightedDifferential õ (fun _ _ _ => 1) J)
        ≃ₗ[ℤ] FarFloer.CyclesModBoundaries
          (Signs.weightedDifferential õ (fun _ _ _ => 1) J')) :=
    fun B J J' hJ hJ' hr hr' =>
      Signs.nonempty_cyclesModBoundaries_equiv_of_isHatRegular (A := B)
        (P := fun _ _ _ => True) hD hp hp' (fun _ h => isTamedPath_of_isPath h) õ _
        (fun _ _ _ _ _ _ _ => (one_mul 1).symm) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ => trivial) hJ hJ' hr hr'
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular (p := 3) hp hp')) fun J' ⟨hr', hJ'⟩ => ?_
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular (p := 3) hp hp')) fun J ⟨hr, hJ⟩ => ?_
  obtain ⟨e'⟩ := nonempty_hatGroup_equiv_weighted o' õ (hõ J' hJ')
    (Signs.finite_hatOrbit A' hp hp' hD hJ' hr')
  obtain ⟨e⟩ := nonempty_hatGroup_equiv_weighted o õ
    (fun x y φ O => Signs.diskSign_eq_of_sign_eq (o := o) hJ (paths_subset_tamed A hJ)
      (fun _ _ _ _ => rfl) O)
    (Signs.finite_hatOrbit A hp hp' hD hJ hr)
  obtain ⟨L, hL', hL, hLr⟩ := A'.exists_common_path A _
    fun A'' _ => A''.holdsForGenericPath_isHatRegular (p := 3) hp hp'
  exact ⟨((e'.trans (key A' J' L hJ' hL' hr' hLr).some.toAddEquiv).trans
    (key A L J hL hJ hLr hr).some.toAddEquiv).trans e.symm⟩

/-- **Independence of paths and data**: an admissible based diagram has the same hat groups as
itself. -/
theorem hasSameHatGroups_self (hD : D.IsAdmissible) : HasSameHatGroups D D :=
  ⟨hasHatPartners_self hD, hasHatPartners_self hD⟩

end FurtherProofs.DInvariant.FarFloer.Based
