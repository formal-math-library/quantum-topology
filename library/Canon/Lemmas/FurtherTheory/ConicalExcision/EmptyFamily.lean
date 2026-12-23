/-
The empty family of manifolds with a structure on their basics.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor

/-!
# The empty family

The monoidal unit of `Mfld(B)` and of `Disk(B)` under disjoint union, the family without members.

## Main definitions

* `FurtherTheory.BManifold.emptyFamily B`: the empty family of `B`-manifolds.
* `FurtherTheory.BManifold.emptyDiskFamily B`: the same as a family of disks.

## Main results

* `proj_emptyFamily`, `proj_emptyDiskFamily`: they lie over the pointed set
  with no element besides the base point.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat

namespace FurtherTheory.BManifold

open _root_.BManifold

variable (B : CategoryOfBasics) {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- No member is marked over a family without members. -/
theorem not_forget_eq_ofNerve_empty {k : SimplexCategoryᵒᵖ} (θ : op ⦋0⦌ ⟶ k)
    (m : snglrMarkedNerve.obj k) :
    snglrMarkedNerve.forget.app k m ≠ snglrTensorNerve.map θ
      ((CoherentNerve.ofNerve SnglrFam).app _ (ComposableArrows.mk₀ ⟨0, Fin.elim0⟩)) := fun h =>
  (Fin.cast (show _ = 0 from congrArg (fun S => (EnrichedFunctor.obj S ⟨⟨0⟩⟩).card) h)
    (m.obj ⟨⟨0⟩⟩).idx).elim0

/-- The empty family of `B`-manifolds. -/
def emptyFamily : (mfldTensor B P) _⦋0⦌ :=
  ⟨(CoherentNerve.ofNerve SnglrFam).app _ (ComposableArrows.mk₀ ⟨0, Fin.elim0⟩),
    fun _ θ m h => (not_forget_eq_ofNerve_empty θ m h).elim,
    fun _ _ θ _ m h => (not_forget_eq_ofNerve_empty θ m h).elim,
    fun _ θ m h => (not_forget_eq_ofNerve_empty θ m h).elim⟩

/-- The empty family is one of disks. -/
theorem emptyFamily_mem_diskFamilies : emptyFamily B ∈ diskFamilies B P := fun m h =>
  (not_forget_eq_ofNerve_empty (𝟙 _) m h).elim

/-- The empty family of disks. -/
def emptyDiskFamily : (Disk B P : SSet.{1}) _⦋0⦌ :=
  ⟨emptyFamily B, (vertex_mem_fullSubcomplex_iff _).2 (emptyFamily_mem_diskFamilies B)⟩

/-- The empty family lies over the empty pointed set. -/
theorem proj_emptyFamily : (mfldTensor.proj B P).app _ (emptyFamily B) = NFin.pt.{1} 0 :=
  (CoherentNerve.toNerveApp_ofOrderFunctor SnglrFam.isConstantOnEdges_indexFunctor 0
    (ComposableArrows.mk₀ (⟨0, Fin.elim0⟩ : SnglrFam))).trans (ComposableArrows.ext₀ rfl)

/-- The empty family of disks lies over the empty pointed set. -/
theorem proj_emptyDiskFamily : (Disk.proj B P).app _ (emptyDiskFamily B) = NFin.pt.{1} 0 :=
  proj_emptyFamily B

end FurtherTheory.BManifold

end
