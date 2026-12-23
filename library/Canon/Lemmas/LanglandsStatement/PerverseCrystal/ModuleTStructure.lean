import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.InfinityCat.Stable.TStructureTransfer
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.TStructure

/-!
# The t-structure on modules

Over a derived affine scheme the modules without homology in negative degrees and those without
homology in positive degrees form a t-structure.  The truncation of a module is a semifree model of
its connective cover, and the quotient of a cylinder by the cells of this model is the cofibre.

## Main results

* `DerivedGeometry.isTStructure_homologyVanishes`: the t-structure over one algebra;
* `DerivedGeometry.isTStructure_singleModules`: the t-structures on the fibres of the family of
  modules over all algebras.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial SSet InfinityCat MonoidalCategory

noncomputable section

namespace DerivedGeometry

open DGModule SemifreeModule

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- **The standard t-structure on modules.** -/
theorem isTStructure_homologyVanishes :
    IsTStructure (moduleCategory R)
      {x | ∀ i, ∀ m : ℤ, m < 0 → ((tupleOf x.1.1).obj i).toDGModule.HomologyVanishes m}
      {x | ∀ i, ∀ m : ℤ, 0 < m → ((tupleOf x.1.1).obj i).toDGModule.HomologyVanishes m} := by
  have hst := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R
  have := hst.quasicategory
  have hiso {x y : (moduleCategory R) _⦋0⦌} (e : hoObj x ≅ hoObj y) (m : ℤ)
      (hx : ∀ i, ((tupleOf x.1.1).obj i).toDGModule.HomologyVanishes m) :
      ∀ i, ((tupleOf y.1.1).obj i).toDGModule.HomologyVanishes m :=
    forall_tupleOf_of_retract e.symm.retract (fun P => P.HomologyVanishes m)
      (fun g h hgh hN => hN.of_maps g h hgh) hx
  have hsus {x y : (moduleCategory R) _⦋0⦌} (h : InfinityCat.IsSuspension (moduleCategory R) x y)
      (m : ℤ) := SheafSuspensions.homologyVanishes_iff_of_isSuspension h m
  have hobj (M : SemifreeModule R.1.obj) (m : ℤ) :
      (∀ i, ((tupleOf (moduleObject R M).1.1).obj i).toDGModule.HomologyVanishes m) ↔
        M.toDGModule.HomologyVanishes m := ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
  refine ⟨hst, fun ⟨e⟩ hx i m hm => hiso e m (fun i => hx i m hm) i,
    fun ⟨e⟩ hx i m hm => hiso e m (fun i => hx i m hm) i, fun h hx i m hm => ?_,
    fun h hy i m hm => (hsus h m).1 (fun i => hy i (m + 1) (by omega)) i, fun hx hy h =>
      subsingleton_hoHom_of_homologyVanishes hx fun i m hm =>
        (hsus h m).1 (fun i => hy i (m + 1) (by omega)) i, fun x => ?_⟩
  · have := (hsus h (m - 1)).2 (fun i => hx i (m - 1) (by omega)) i
    rwa [sub_add_cancel] at this
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨L, f, hlow, hf, -, -⟩ :=
    DGModule.exists_semifree_connectiveCover M.toDGModule 0 (IsSemifree.deg_eq_bot R.2)
  obtain ⟨K, h, hinj, hdeg, hδ, r, hr, hr'⟩ := exists_cylinder f
  obtain ⟨T, q, e, hq⟩ := exists_cellQuotient h hinj hdeg hδ
  obtain ⟨j⟩ := FurtherNotions.PerfectModules.nonempty_iso_of_quasiIsomorphisms hr'
  obtain ⟨z, h₀, hpo, hx, ⟨i₀⟩, ⟨i₁⟩⟩ := exists_square_of_isCellQuotient hq j.symm
  obtain ⟨y, hy⟩ := exists_isSuspension hst (z.app _ (unitSquareVertex 1 1))
  refine ⟨diagramVertex z, ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  refine ⟨⟨h₀, hpo⟩, hx, fun i m hm => hiso i₀ m ((hobj L m).2 (hlow m hm)) i, y,
    fun i m hm => ?_, hy⟩
  have := (hsus hy (m - 1)).2 (hiso i₁ (m - 1) ((hobj T (m - 1)).2
    (hq.homologyVanishes_of_comp hr' hr (hf (m - 1) (by omega)).1 fun x hx hb => ?_))) i
  · rwa [sub_add_cancel] at this
  · rcases (show 0 ≤ m - 1 by omega).lt_or_eq with hm' | hm'
    · exact (hf (m - 1 - 1) (by omega)).2 x hx hb
    · exact hlow _ (by omega) hx

/-- The standard t-structure on the fibres of the family of modules. -/
theorem isTStructure_singleModules (s : (DGAlgebra k) _⦋0⦌) :
    IsTStructure (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1})
      (fibreMembers (moduleOneProj k) (connectiveSingleModules k) s)
      (fibreMembers (moduleOneProj k) (coconnectiveSingleModules k) s) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  have := quasicategory_moduleCategory R
  have := quasicategory_of_iso (moduleFibreIso (algebraVertex R)).symm
  exact (isTStructure_homologyVanishes R).preimage
    (isEquivalence_of_isIso (moduleFibreIso (algebraVertex R)).hom)

end DerivedGeometry
