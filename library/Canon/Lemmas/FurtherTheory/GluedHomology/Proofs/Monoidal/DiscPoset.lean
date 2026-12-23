import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.OpensDiagram

/-!
# The open disks in a manifold

The open subsets of a manifold that are homeomorphic to disjoint unions of finitely many Euclidean
spaces form an ordered set.  With the manifold added as greatest element, they make a strict diagram
of manifolds and inclusions: the restriction to them of the diagram of all open subsets in the
class.

## Main definitions and results

* `FurtherTheory.GluedHomology.DiscOpens`
* `FurtherTheory.GluedHomology.discsFunctor`, `FurtherTheory.GluedHomology.discsFunctor_map_top`
* `FurtherTheory.GluedHomology.discArrow`,
  `FurtherTheory.GluedHomology.discsFunctor_map_comp_discArrow`
-/

universe u

open CategoryTheory TopologicalSpace Topology

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The open subsets of a manifold that are disjoint unions of finitely many Euclidean spaces. -/
abbrev DiscOpens (M : Mfld P) : Type (u + 1) :=
  ULift.{u + 1} {V : Opens M // IsDiskOpen V}

variable (M : Mfld P)

/-- An open disk among the open subsets. -/
def discsToMembers : DiscOpens M →o ULift.{u + 1} (MemberOpens M) where
  toFun V := ⟨⟨V.down.1, V.down.2.elim fun _ hm =>
    hm.elim fun e => P.of_homeomorph_fin_prod e⟩⟩
  monotone' _ _ h := h

/-- The open disks followed by the manifold, among the open subsets followed by it. -/
abbrev discsToOver : WithTop (DiscOpens M) ⥤ OpensOver M :=
  (discsToMembers M).monotone.withTop_map.functor

/-- The open disks followed by the manifold as a diagram of manifolds and inclusions. -/
def discsFunctor : WithTop (DiscOpens M) ⥤ Mfld P :=
  discsToOver M ⋙ opensFunctor M

variable {M}

/-- An open disk of a manifold, as a manifold: the open subspace. -/
abbrev discMfld (V : DiscOpens M) : Mfld P :=
  (discsFunctor M).obj V

/-- An open disk is homeomorphic to a disjoint union of finitely many Euclidean spaces. -/
theorem exists_homeomorph_discMfld (V : DiscOpens M) :
    ∃ m : ℕ, Nonempty (discMfld V ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :=
  V.down.2

variable (M) in
/-- The embedding in the manifold of the manifold at an open disk or at the greatest element. -/
def discArrow (a : WithTop (DiscOpens M)) : (discsFunctor M).obj a ⟶ M :=
  opensHom (le_top : (discsToOver M).obj a ≤ ⊤)

/-- The inclusion of an open disk. -/
abbrev discHom (V : DiscOpens M) : discMfld V ⟶ M :=
  discArrow M V

/-- The image of the inclusion of an open disk is the open disk. -/
theorem range_discHom (V : DiscOpens M) : Set.range (discHom V).1 = (V.down.1 : Set M) :=
  Subtype.range_val

variable (M)

/-- The maps of the diagram commute with the embeddings in the manifold. -/
theorem discsFunctor_map_comp_discArrow {a b : WithTop (DiscOpens M)} (f : a ⟶ b) :
    (discsFunctor M).map f ≫ discArrow M b = discArrow M a :=
  opensHom_comp _ _

/-- The maps of the diagram to the manifold are the inclusions. -/
theorem discsFunctor_map_top (a : WithTop (DiscOpens M)) :
    (discsFunctor M).map (homOfLE le_top : a ⟶ ⊤) = discArrow M a :=
  rfl

end FurtherTheory.GluedHomology

end
