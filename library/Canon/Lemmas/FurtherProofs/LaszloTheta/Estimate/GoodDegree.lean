/-
Orders of the pole that are good for all bundles of bounded rank.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Intertwiner

/-!
# Good orders of the pole exist

On a compact surface all sufficiently large orders of the pole at the marked point are good for the
flat unitary bundles of bounded rank, in the sense of `LaszloTheta.IsGoodDegree`.

## Main results

* `LaszloTheta.exists_forall_isGoodDegree`: the curve of a uniformised marking.
* `LaszloTheta.exists_forall_isGoodDegree_mirrorMarking`: the curve of a point of Teichmüller space.
-/

noncomputable section

open Module
open Matrix (unitaryGroup)
open scoped MatrixGroups
open FlatConnection LaszloLoops QuantumRep.SUn

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **All large orders of the pole are good**, on the curve of a uniformised marking. -/
theorem exists_forall_isGoodDegree {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {P : ℂ → X} (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsGoodDegree h N n := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_frame hP hc (N + N)
  refine ⟨n₀, fun n hn => ⟨fun _ _ hR => finiteDimensional_polarSections hP hc hR,
    fun hM R hR hirr S hS hS0 =>
      exists_rank hP hc hR ((hn₀ n hn).2 (hM.trans (Nat.le_add_left N N)) hR) hirr hS hS0,
    fun hM hM' R R' hR hR' _ _ hdim _ F hF q x hx hq hxF =>
      exists_intertwiner hP hc hR hR' ((hn₀ n hn).2 (Nat.add_le_add hM hM') (sumSystem_mem hR hR'))
        hdim hF hx hq hxF, fun m hm => ?_⟩⟩
  by_contra! hle
  have := finiteDimensional_polarSections (n := m) (R := fun _ : Fin g × Fin 2 =>
    (1 : Matrix (Fin 1) (Fin 1) ℂ)) hP hc fun _ => one_mem _
  have h1 : functionCount h (m + 1) ≤ functionCount h m := Submodule.finrank_mono hle
  have h2 := (hn₀ m (hn.le.trans hm)).1
  exact h1.not_gt (Nat.lt_of_succ_le h2.ge)

/-- **All large orders of the pole are good**, on the curve of a point of Teichmüller space. -/
theorem exists_forall_isGoodDegree_mirrorMarking (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsGoodDegree (mirrorMarking h) N n := by
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  exact exists_forall_isGoodDegree hP (mirrorMarking_centre hh) N

end LaszloTheta
