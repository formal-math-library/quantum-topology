import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Model.DiskVertex
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge

/-!
# Invertibility at the members of a family

Let `h` be a transformation over finite pointed sets between two symmetric monoidal functors on
the manifolds of a class.  The morphism from a family to each of its members is coCartesian, so
both functors send it to coCartesian edges, and `h` is invertible at the family as soon as it is
invertible at the members.

* `FurtherTheory.GluedHomology.exists_isCoCartesianEdge_member`: the coCartesian edge to a member.
* `FurtherTheory.GluedHomology.isEquivalenceEdge_track_vertex`: invertibility at the members gives
  invertibility at the family.
* `FurtherTheory.GluedHomology.isEquivalenceEdge_track_of_edge`: invertibility passes along
  coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.OperadicNerve

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- A family has, for every index `i`, a coCartesian edge to its member of index `i` over the map
of pointed sets that keeps only `i`. -/
theorem exists_isCoCartesianEdge_member (v : (MfldOp P) _⦋0⦌) (i : Fin (family v).1) :
    ∃ r : (MfldOp P) _⦋1⦌, (MfldOp P).δ 1 r = v ∧
      (MfldOp.proj P).app _ r = (NFin.rho (family v).1 i).edge ∧
      IsCoCartesianEdge (MfldOp.proj P) r ∧ (MfldOp P).δ 0 r = MfldOp.pt ((family v).2 i) :=
  ⟨edge (Fam.memberHom (family v) i), (δ_one_edge _).trans (vertex_family v),
    proj_app_memberHom (family v) rfl i,
    CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor _ _)
      (Fam.isConstantOnEdges_indexFunctor _ _) (MfldOp.proj P) (fun _ _ => rfl) _
      (Fam.isStrictlyCoCartesian_memberHom _ _),
    (δ_zero_edge _).trans (pt_eq_vertex _).symm⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F G : MfldOp P ⟶ V} {h : MfldOp P ⊗ Δ[1] ⟶ V}
  (hF : IsSymMonFunctor (MfldOp.proj P) q F) (hG : IsSymMonFunctor (MfldOp.proj P) q G)
  (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ MfldOp.proj P)

include hF hG h₀ h₁ hb

/-- A transformation between symmetric monoidal functors on the manifolds of a class that is
invertible at the members of a family is invertible at the family. -/
theorem isEquivalenceEdge_track_vertex (v : (MfldOp P) _⦋0⦌)
    (H : ∀ i, IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt ((family v).2 i))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h v)) := by
  refine isEquivalenceEdge_track_of_forall_rho hb v (proj_app_eq v) fun i => ?_
  obtain ⟨r, hr₁, hrp, hrc, hr₀⟩ := exists_isCoCartesianEdge_member v i
  exact ⟨r, hr₁, hrp, h₀.symm ▸ hF.2 _ hrc, h₁.symm ▸ hG.2 _ hrc,
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) hr₀.symm) (H i)⟩

/-- A transformation between symmetric monoidal functors on the manifolds of a class that is
invertible at the start of a coCartesian edge is invertible at its end. -/
theorem isEquivalenceEdge_track_of_edge {a : (MfldOp P) _⦋1⦌}
    (ha : IsCoCartesianEdge (MfldOp.proj P) a)
    (H : IsEquivalenceEdge_o (Edge.mk' (track h ((MfldOp P).δ 1 a)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h ((MfldOp P).δ 0 a))) :=
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  isEquivalenceEdge_track_of_isCoCartesianEdge hq.isCoCartesianFibration.1 hb a
    (h₀.symm ▸ hF.2 _ ha) (h₁.symm ▸ hG.2 _ ha) H

end FurtherTheory.GluedHomology
