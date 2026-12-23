/-
Vertical composition of sectors is unital and associative up to natural isomorphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExamples

/-!
# The laws of vertical composition

The families of unitors and associators of Connes fusion are natural isomorphisms of functors: the
fusion of a sector with the vacuum sector of its upper or lower defect is that sector, and the two
fusions of three sectors are isomorphic. All of them lie over the identities of the defects.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_topUnit`,
  `FieldTheoryResults.ConformalNets.Operations.exists_bottomUnit`: the unit laws.
* `FieldTheoryResults.ConformalNets.Operations.exists_associator`: the associative law.
-/

open CategoryTheory

noncomputable section

namespace FieldTheoryResults.ConformalNets.Operations

open SectorObj (upperFunctor lowerFunctor)
open StrictPullback (lift π₁ π₂)

variable (O : Operations)

/-- **The vacuum sector on top is a unit.** -/
theorem exists_topUnit :
    ∃ (w : (upperFunctor ⋙ O.vacuumFunctor) ⋙ lowerFunctor = 𝟭 SectorObj ⋙ upperFunctor)
      (e : lift (upperFunctor ⋙ O.vacuumFunctor) (𝟭 SectorObj) w ⋙ O.vertFunctor ≅ 𝟭 SectorObj),
      ∀ h, IsEqToHom (upperFunctor.map (e.hom.app h)) ∧
        IsEqToHom (lowerFunctor.map (e.hom.app h)) := by
  have w : (upperFunctor ⋙ O.vacuumFunctor) ⋙ lowerFunctor = 𝟭 SectorObj ⋙ upperFunctor :=
    congrArg (upperFunctor ⋙ ·) O.vacuumFunctor_lower
  exact ⟨w, NatIso.ofComponents (fun h => O.topIdIso h) fun m =>
    O.topIdIso_natural m ((lift (upperFunctor ⋙ O.vacuumFunctor) (𝟭 SectorObj) w).map m).w,
    fun h => O.topIdIso_boundary h⟩

/-- **The vacuum sector below is a unit.** -/
theorem exists_bottomUnit :
    ∃ (w : 𝟭 SectorObj ⋙ lowerFunctor = (lowerFunctor ⋙ O.vacuumFunctor) ⋙ upperFunctor)
      (e : lift (𝟭 SectorObj) (lowerFunctor ⋙ O.vacuumFunctor) w ⋙ O.vertFunctor ≅ 𝟭 SectorObj),
      ∀ h, IsEqToHom (upperFunctor.map (e.hom.app h)) ∧
        IsEqToHom (lowerFunctor.map (e.hom.app h)) := by
  have w : 𝟭 SectorObj ⋙ lowerFunctor = (lowerFunctor ⋙ O.vacuumFunctor) ⋙ upperFunctor :=
    congrArg (lowerFunctor ⋙ ·) O.vacuumFunctor_upper.symm
  exact ⟨w, NatIso.ofComponents (fun h => O.bottomIdIso h) fun m =>
    O.bottomIdIso_natural m ((lift (𝟭 SectorObj) (lowerFunctor ⋙ O.vacuumFunctor) w).map m).w,
    fun h => O.bottomIdIso_boundary h⟩

/-- The upper two of three composable sectors. -/
abbrev upperTwo : StrictPullback (π₂ lowerFunctor upperFunctor ⋙ lowerFunctor) upperFunctor ⥤
    SectorPairs :=
  π₁ _ _

/-- The lowest of three composable sectors. -/
abbrev lowest : StrictPullback (π₂ lowerFunctor upperFunctor ⋙ lowerFunctor) upperFunctor ⥤
    SectorObj :=
  π₂ _ _

/-- **Vertical composition is associative.** -/
theorem exists_associator :
    ∃ (a : (upperTwo ⋙ O.vertFunctor) ⋙ lowerFunctor = lowest ⋙ upperFunctor)
      (b : (upperTwo ⋙ π₂ lowerFunctor upperFunctor) ⋙ lowerFunctor = lowest ⋙ upperFunctor)
      (c : (upperTwo ⋙ π₁ lowerFunctor upperFunctor) ⋙ lowerFunctor =
        (lift _ lowest b ⋙ O.vertFunctor) ⋙ upperFunctor)
      (e : lift _ lowest a ⋙ O.vertFunctor ≅ lift _ (lift _ lowest b ⋙ O.vertFunctor) c ⋙
        O.vertFunctor),
      ∀ h, IsEqToHom (upperFunctor.map (e.hom.app h)) ∧
        IsEqToHom (lowerFunctor.map (e.hom.app h)) := by
  have b : (upperTwo ⋙ π₂ lowerFunctor upperFunctor) ⋙ lowerFunctor = lowest ⋙ upperFunctor :=
    StrictPullback.π₁_comp_eq
  have a : (upperTwo ⋙ O.vertFunctor) ⋙ lowerFunctor = lowest ⋙ upperFunctor :=
    (congrArg (upperTwo ⋙ ·) (OperationsExamples.vertical_lower O)).trans b
  have c : (upperTwo ⋙ π₁ lowerFunctor upperFunctor) ⋙ lowerFunctor =
      (lift _ lowest b ⋙ O.vertFunctor) ⋙ upperFunctor :=
    (congrArg (upperTwo ⋙ ·) StrictPullback.π₁_comp_eq).trans
      (congrArg (lift _ lowest b ⋙ ·) (OperationsExamples.vertical_upper O)).symm
  let L := lift (upperTwo ⋙ O.vertFunctor) lowest a
  let N := lift (upperTwo ⋙ π₂ lowerFunctor upperFunctor) lowest b
  let M := lift (upperTwo ⋙ π₁ lowerFunctor upperFunctor) (N ⋙ O.vertFunctor) c
  let e : L ⋙ O.vertFunctor ≅ M ⋙ O.vertFunctor :=
    NatIso.ofComponents (fun x => O.vassocIso x.fst.fst x.fst.snd x.snd x.fst.eq x.eq)
      fun {x y} m => by
        dsimp only [L, M, N, Functor.comp_map, Functor.comp_obj, lift, π₁, π₂, vertFunctor,
          Functor.comp]
        exact O.vassocIso_natural x.fst.eq x.eq y.fst.eq y.eq m.fst.fst m.fst.snd m.snd m.fst.w
          m.w _ _
  exact ⟨a, b, c, e, fun x => O.vassocIso_boundary x.fst.fst x.fst.snd x.snd x.fst.eq x.eq⟩

end FieldTheoryResults.ConformalNets.Operations

end
