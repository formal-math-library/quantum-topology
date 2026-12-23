/-
The local groups of open parts of orbifolds.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Order
import Canon.Lemmas.FurtherProofs.Orbifold.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# The local groups of open parts

An open part of an orbifold has its local groups, strata and charts.  So an orbifold may lose its
bad points: the rest of a connected orbifold without countably many points is connected.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsSharp.openPart`: the regular points.
* `FurtherProofs.Orbifold.HasOrderAt.openPart`: the orders of the local groups.
* `FurtherProofs.Orbifold.IsClopenOnStrata.of_openPart`: points which are strata.
* `FurtherProofs.Orbifold.HasSignChart.openPart`: charts.
* `FurtherProofs.Orbifold.connectedSpace_of_countable`: orbifolds without some of their points.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {O : Opens X}

/-- **The regular points** of an open part. -/
theorem OrbifoldSpace.IsSharp.openPart (h : IsSharp I X) (O : Opens X) : IsSharp I O :=
  fun (y : coverOver I O) ⟨V, hV, hi⟩ => h y.1 ⟨Subtype.val '' V,
    (coverOver I O).2.isOpenMap_subtype_val.image_mem_nhds hV, by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
      exact congrArg Subtype.val (hi hu hv (Subtype.ext e))⟩

/-- **The orders of the local groups** of an open part. -/
theorem HasOrderAt.openPart {q : ℕ} {y : coverOver I O} (h : HasOrderAt I q y.1) :
    HasOrderAt (X := O) I q y := by
  let e := ((coverOver I O).openPartialHomeomorphSubtypeCoe ⟨y⟩).symm
  have hs : e.source = coverOver I O := (coverOver I O).openPartialHomeomorphSubtypeCoe_target ⟨y⟩
  have hv (u) (hu : u ∈ e.source) : (e u).1 = u :=
    ((coverOver I O).openPartialHomeomorphSubtypeCoe ⟨y⟩).right_inv hu
  have h1 : e y.1 = y := Subtype.ext (hv _ (hs.ge y.2))
  refine h1 ▸ h.apply (J := I) (Y := O) (e := e) (hs.ge y.2) (fun u hu v hv' => ?_)
    fun u hu hr => ?_
  · refine Subtype.ext_iff.trans ?_
    show proj (e u).1 = proj (e v).1 ↔ _
    rw [hv u hu, hv v hv']
  · have h2 : (e u).1 ∈ regular := hr
    rwa [hv u hu] at h2

/-- The inclusion of an open part lifts to the inclusion of the manifold over it. -/
private theorem isLift_openPart (x : O) : IsLift (I' := I) (I := I)
    (O.openPartialHomeomorphSubtypeCoe ⟨x⟩) x
      ((coverOver I O).openPartialHomeomorphSubtypeCoe ⟨(lift x : Cover I O)⟩) where
  contMDiffOn := contMDiff_subtype_val.contMDiffOn
  contMDiffOn_symm _ hz := (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 <|
    contMDiffWithinAt_id.congr (fun _ => OpenPartialHomeomorph.right_inv _)
      (OpenPartialHomeomorph.right_inv _ hz)
  lift_mem_source := mem_univ _
  apply_lift := rfl
  proj_mem_source _ := mem_univ _
  proj_apply _ := rfl
  mem_regular_iff _ := .rfl

/-- **Points which are strata** of an open part are strata of the orbifold. -/
theorem IsClopenOnStrata.of_openPart [T1Space X] {x : O} (h : IsClopenOnStrata I ({x} : Set O)) :
    IsClopenOnStrata I ({x.1} : Set X) := by
  intro y
  by_cases hy : y = x.1
  · subst hy
    let j := O.openPartialHomeomorphSubtypeCoe ⟨x⟩
    have h1 : j.symm (j x) = x := j.left_inv (mem_univ x)
    have h2 : IsClopenOnStratumAt I {x} (j.symm (j x)) := h1.symm ▸ h x
    refine (h2.preimage (isLift_openPart (I := I) x).symm).congr
      ((O.2.eventually_mem x.2).mono fun z hz => ?_)
    have hz' : (j.symm z).1 = z := j.right_inv ((O.openPartialHomeomorphSubtypeCoe_target _).ge hz)
    rw [mem_preimage, mem_singleton_iff, Subtype.ext_iff, hz', mem_singleton_iff]
  · exact isClopenOnStratumAt ((isOpen_compl_singleton.eventually_mem hy).mono fun z hz =>
      iff_of_false hz hy)

/-- **Charts** of an open part. -/
theorem HasSignChart.openPart {n : ℕ} {x : O} (h : HasSignChart n I x.1) : HasSignChart n I x := by
  obtain ⟨φ, T, ⟨v, hv, hvx⟩, h⟩ := h
  have hvO : φ v ∈ coverOver I O := (congrArg (· ∈ O) hvx).mpr x.2
  obtain ⟨Φ, hz, e⟩ := Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (coverOver I O)
    ⟨φ v, hvO⟩
  have hΦ {z : Cover I X} (hz : z ∈ Φ.target) : (Φ.symm z).1 = z :=
    (e (Φ.symm.map_source hz)).trans (Φ.right_inv hz)
  have hvΦ : φ v ∈ Φ.target := (congrArg (· ∈ Φ.target) (e hz)).mpr (Φ.map_source hz)
  refine ⟨φ.trans Φ.symm, T, ⟨v, ⟨hv, hvΦ⟩, Subtype.ext ?_⟩, fun v hv w hw => ?_⟩
  · exact (congrArg proj (hΦ hvΦ)).trans hvx
  · refine Subtype.ext_iff.trans (Iff.trans ?_ (h v hv.1 w hw.1))
    exact (congrArg₂ (fun y z : Cover I X => proj y = (proj z : X)) (hΦ hv.2) (hΦ hw.2)).to_iff

/-- **Connected orbifolds** stay connected without countably many points. -/
theorem connectedSpace_of_countable [I.Boundaryless] [LocallyConnectedSpace H] [ConnectedSpace X]
    (hE : 2 ≤ Module.finrank ℝ E) (hO : ((O : Set X)ᶜ).Countable) : ConnectedSpace O := by
  have h1 : IsSlight I (proj ⁻¹' (O : Set X) : Set (Cover I X))ᶜ := by
    refine ⟨(O.2.preimage continuous_proj).isClosed_compl, fun x => ?_⟩
    rw [← preimage_compl, (((countable_preimage_proj I hO).mono inter_subset_right).image
      _).dimH_zero, zero_add]
    exact_mod_cast hE
  have h2 := isPreconnected_of_isSlight h1 isOpen_univ isPreconnected_univ
  rw [univ_inter] at h2
  have := Subtype.preconnectedSpace h2
  exact { toNonempty := (dense_of_isSlight h1).nonempty.to_subtype }

end FurtherProofs.Orbifold
