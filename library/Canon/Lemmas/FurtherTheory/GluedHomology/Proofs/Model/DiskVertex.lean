import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Bridge.Proofs.InfinityCat.SliceCoCartesian
import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion

/-!
# CoCartesian lifts at the families of disks

Every map of pointed finite sets lifts at a family of disks to a coCartesian edge that ends at a
family of disks, so in the disks over a family of manifolds those over the identity of its index set
are right anodyne.

## Main results

* `FurtherTheory.GluedHomology.fullSubcomplex_isDiskVertex`
* `FurtherTheory.GluedHomology.exists_disk_lift`
* `FurtherTheory.GluedHomology.rightAnodyne_fibre_diskSlice`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} (P : ManifoldClass.{u} n)

/-- The part of `MfldOp P` on the vertices of disks is `DiskOp P`. -/
theorem fullSubcomplex_isDiskVertex :
    (MfldOp P).fullSubcomplex_o (IsDiskVertex P) = DiskOp P := by
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => ⟨fun h v => ?_, fun h i => h _⟩)
  have e : v = SimplexCategory.const ⦋0⦌ m.unop (v.toOrderHom 0) := by
    ext k : 3
    exact congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact e ▸ h _

/-- A map of pointed finite sets has, at a family of disks, a coCartesian lift that ends at a
family of disks. -/
theorem exists_disk_lift (v : (MfldOp P) _⦋0⦌) (f : NFin.{u + 1} _⦋1⦌)
    (hf : NFin.δ 1 f = (MfldOp.proj P).app _ v) (hv : IsDiskVertex P v) :
    ∃ e : (MfldOp P) _⦋1⦌, (MfldOp P).δ 1 e = v ∧ (MfldOp.proj P).app _ e = f ∧
      IsCoCartesianEdge (MfldOp.proj P) e ∧ IsDiskVertex P ((MfldOp P).δ 0 e) := by
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f (hf.trans (proj_app_eq v))
  obtain ⟨Y, e, hY, he, hcc⟩ := exists_isCoCartesianEdge_edge (Mfld.forget P)
    Mfld.continuous_comp Mfld.IsDiskUnion (Mfld.exists_empty P)
    Mfld.exists_sum_of_isDiskUnion (family v) hv α
  refine ⟨edge e, (δ_one_edge e).trans (vertex_family v), (proj_app_edge e).trans (by rw [he]),
    hcc, ?_⟩
  have h0 : (MfldOp P).δ 0 (edge e) = vertex (Fam.ofFn _ _ Y) := δ_zero_edge e
  rw [h0]
  exact fun i => hY i

/-- In the disks over a family of manifolds those over the identity of its index set are right
anodyne. -/
theorem rightAnodyne_fibre_diskSlice (x : (MfldOp P) _⦋0⦌) :
    SSet.rightAnodyne (fibre (slicePart (MfldOp.proj P) x (IsDiskVertex P))
      (SSet.overVertex.idVertex ((MfldOp.proj P).app _ x))).ι :=
  have h := (isSymmetricMonoidal_proj P).isCoCartesianFibration
  rightAnodyne_fibre_slicePart h (fun v => isCoCartesianEdge_σ_zero h.1 v) (exists_disk_lift P)

end FurtherTheory.GluedHomology
