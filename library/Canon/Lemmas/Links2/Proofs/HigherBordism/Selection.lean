import Canon.Lemmas.Links2.Proofs.HigherBordism.Families
import Canon.TangleGeneral.Continuous.Proofs.Selection

/-!
# Selecting intervals

In the proofs a choice of intervals in each direction acts on grids of intervals and on the members
of families of bordisms, over any space of parameters.  Officially it acts on the multisimplicial
spaces of intervals and of embedded bordisms.  Over each parameter the two actions agree.

## Main results

* `Published2.Links.HigherBordism.intervalsAt_selectGrid`: grids of intervals.
* `Published2.Links.HigherBordism.exists_entry_selectMember`: members of families.
-/

open Canon.Bordism CategoryTheory HigherBord Opposite Set Simplicial TangleGeneral.Continuous
open Canon (TopologicalSimplex)

noncomputable section

namespace Published2.Links.HigherBordism

variable {n d l m r : ℕ} {k k' : Fin d → ℕ} {P : Type} [TopologicalSpace P]

/-- A choice of intervals in each direction, as a map between the levels of a multisimplicial
space. -/
def levelMap (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (op fun i => ⦋k i⦌ : (Fin d → SimplexCategory)ᵒᵖ) ⟶ op fun i => ⦋k' i⦌ :=
  Quiver.Hom.op fun i => SimplexCategory.Hom.mk (g i)

/-- The intervals of a grid over a parameter are an official simplex. -/
def intervalsAt (I : ParamGrid k P) (s : P) :
    ((IntN d).obj (op fun i => ⦋k i⦌)).obj (op ⦋0⦌) :=
  intervalsOfPoint (I.pull (.const (TopologicalSimplex 0) s)).toIntervalGrid

/-- **Grids of intervals.**  Over each parameter the selected intervals of a grid are the image of
its intervals under the official structure map. -/
theorem intervalsAt_selectGrid (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (I : ParamGrid k P)
    (s : P) : intervalsAt (selectGrid g I) s =
      ((IntN d).map (levelMap g)).app (op ⦋0⦌) (intervalsAt I s) :=
  rfl

/-- The official structure map selects the intervals of a smooth grid over an extended simplex. -/
theorem ofIntSimplex_map_levelMap (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (I : ((IntN d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) :
    ParamGrid.ofIntSimplex (((IntN d).map (levelMap g)).app (op ⦋l⦌) I) =
      selectGrid g (ParamGrid.ofIntSimplex I) :=
  rfl

/-- An official family of bordisms is a family of the proofs with one entry. -/
def toParamFamily (σ : PBordSimplex r n d k l) : ParamFamily n d 1 k (ExtSimplex l) where
  grid := .ofIntSimplex σ.I
  part _ := paramBundle (Total.toInf '' σ.M)
  isFamily _ := ⟨r, isParamFamilyIn_paramBundle σ⟩
  disjoint _ _ h := (h (Subsingleton.elim _ _)).elim

/-- The official structure map selects the intervals of the members of an official family. -/
theorem member_map_levelMap (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : ((PBordV r n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) (s : ExtSimplex l) :
    (toParamFamily (((PBordV r n d).map (levelMap g)).app (op ⦋l⦌) σ)).member s =
      selectMember g ((toParamFamily σ).member s) := by
  refine FamilyMember.ext rfl rfl (funext fun _ => Set.ext fun e => ?_)
  exact Set.ext_iff.1 (Total.toInf_image_inter (PBordSimplex.M σ) _) (e.1, e.2, s)

/-- The entry `β` of a member of a family of tuples. -/
def entry (μ : FamilyMember d m k) (β : Fin m) : FamilyMember d 1 k :=
  ⟨μ.lo, μ.hi, fun _ => μ.part β⟩

/-- **Members of families.**  Each entry of a member of a family of the proofs is an official
bordism in some `ℝ^r × ℝ^d`, and the selections of intervals of the member are the images of the
bordism under the official structure maps. -/
theorem exists_entry_selectMember (F : ParamFamily n d m k P) (s : P) (β : Fin m) :
    ∃ (r : ℕ) (σ : ((PBordV r n d).obj (op fun i => ⦋k i⦌)).obj (op ⦋0⦌)),
      entry (F.member s) β = (toParamFamily σ).member (ExtSimplex.vertex 0) ∧
        ∀ (k' : Fin d → ℕ) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)),
          entry (selectMember g (F.member s)) β =
            (toParamFamily (((PBordV r n d).map (levelMap g)).app (op ⦋0⦌) σ)).member
              (ExtSimplex.vertex 0) := by
  obtain ⟨r, h⟩ := F.isFamily β
  have hs := h.pull (.const (TopologicalSimplex 0) s)
  obtain ⟨σ, hI, hM⟩ := exists_pbordSimplex
    (I := (F.grid.pull (.const (TopologicalSimplex 0) s)).toIntervalGrid)
    ⟨hs.mem_box, hs.eq_zero, hs.isFibrewiseSubmanifold, hs.isClosed,
      fun _ hK hKB => isCompact_of_isClosed_of_bounded hs.isClosed hs.bounded hK hKB, hs.bounded,
      hs.submersive⟩
  let t : TopologicalSimplex 0 := stdSimplex.vertex (S := ℝ) (0 : Fin 1)
  have hσ : entry (F.member s) β = (toParamFamily σ).member (ExtSimplex.vertex 0) := by
    rw [← ExtSimplex.eq_vertex_zero (stdToExt t)]
    refine FamilyMember.ext (funext fun i => funext fun j => ?_)
      (funext fun i => funext fun j => ?_)
      (funext fun _ => Set.ext fun e => (Set.ext_iff.1 hM (e, t)).symm)
    · exact congrFun (congrFun (congrArg IntervalFamily.lo (congrFun hI i)) j).symm t
    · exact congrFun (congrFun (congrArg IntervalFamily.hi (congrFun hI i)) j).symm t
  exact ⟨r, σ, hσ, fun k' g => (congrArg (selectMember g) hσ).trans
    (member_map_levelMap g σ _).symm⟩

end Published2.Links.HigherBordism
