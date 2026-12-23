/-
Contractions of forms on the lattices over a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Main

/-!
# Contractions over a Kostant slice

The forms on tensor products of lattices over a Kostant slice of a connected semisimple group are
sums of contractions along representations, as the lattices are full.

## Main results

* `FurtherTheory.GinzburgKazhdan.hasContractions_kostantSlice`: the contractions.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {e h f : G.LieAlg}

/-- **Contractions over a Kostant slice.** -/
theorem hasContractions_kostantSlice (hehf : IsPrincipalSl2Triple e h f) :
    HasContractions (hasAbelianCentralisers_kostantSlice hehf) := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y, rfl, hF⟩ := exists_isPrincipalFrame hehf.1 hehf.2
  have := finite_torusWeylGroup F.surjective
  have := Fintype.ofFinite (torusWeylGroup φ)
  obtain ⟨T, -⟩ := F.exists_triangularFrame b (fun i ↦ F.rootVec i) (fun i l ↦ F.lie_torus l i)
    fun i ↦ F.rootVec_ne_zero i
  choose S hS using exists_weightSystem_kostantSlice hehf F b
  have hchar (c i) := (hS c i).1
  exact hasContractions_of_forall_isFull hehf F T hchar fun c i V _ v hv hv0 ↦
    ⟨isFull_lattice hF hehf _ (hchar c) (fun i ↦ (hS c i).2) T V,
      fun z ↦ mem_weightForms_of_isSingular hF hehf _ (hchar c) hv hv0 _,
      exists_isTopForm hF hehf _ (hchar c) hv hv0⟩

end FurtherTheory.GinzburgKazhdan
