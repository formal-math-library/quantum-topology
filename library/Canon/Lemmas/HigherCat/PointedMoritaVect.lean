import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.DG.ZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleZeroVertex
import Canon.Lemmas.HigherCat.EquivalentAlgebras
import Canon.Lemmas.HigherCat.RowsAmbient
import Canon.Lemmas.InfinityCat.PointedObjects
import Canon.Lemmas.InfinityCat.PointedObjectsUnit
import Canon.Lemmas.InfinityCat.SectionsThroughUnit

/-!
# The pointed Morita category of complexes

Over a nontrivial ground ring that contains `ℚ`, the ground ring and the zero algebra are not
equivalent in a pointed Morita category of complexes.

## Main results

* `HigherCat.exists_not_isEquivalentObj_of_isPointedMoritaRows_vect`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry
  FurtherTheory.FusionLoops.HigherCat

namespace HigherCat

/-- **A pointed Morita category of complexes has objects that are not equivalent.** -/
theorem exists_not_isEquivalentObj_of_isPointedMoritaRows_vect (k : Type u) [CommRing k]
    [Algebra ℚ k] [Nontrivial k] {𝒱' : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{u + 1}}
    {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u + 1}} {U : 𝒱' ⟶ (Functor.const _).obj _}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + 1)}
    (h : IsPointedMoritaRows (constRows 0 (vectProj k)) π' U 1 B) :
    ∃ x y : (B.obj (1 : ℕ)).Obj, ¬ IsEquivalentObj (B.obj (1 : ℕ)) x y := by
  obtain ⟨hU, hg, Y, i, ⟨ι, hι⟩, hi⟩ := h
  have hP : IsPointedObjects (vectProj k) (π'.app (op (zeroIndex 0))) (U.app _) := hU _
  have hq := hP.1
  obtain ⟨e, i₀, he, -, hei, hedge⟩ := hP.exists_edge
  let V := 𝒱'.obj (op (zeroIndex 0))
  let q : V ⟶ NFin.{u + 1} := π'.app (op (zeroIndex 0))
  have : Quasicategory V := Operators.quasicategory_total ⟨V, q, hq⟩
  have ho : q.app _ (V.δ 1 e) = NFin.pt 0 :=
    (δ_naturality_apply q 1 e).trans ((congrArg (NFin.{u + 1}.δ 1) he).trans (NFin.fold 0).src_eq)
  have hw (w : V _⦋0⦌) (hw : q.app _ w = NFin.pt 1) : Nonempty (Edge (V.δ 1 e) w) := by
    obtain ⟨r⟩ := hedge ⟨w, (vertex_mem_fibre_iff _ _ _).2 hw⟩
    obtain ⟨t, -⟩ := TwoCells.exists_homMk_eq
      (Truncated.HomotopyCategory.homMk (Edge.mk e rfl hei).toTruncated ≫
        Truncated.HomotopyCategory.homMk (r.map (underlying q).ι).toTruncated)
    exact ⟨t⟩
  -- the unit and the zero algebra
  obtain ⟨s, hs, -, hs'⟩ := hq.isCoCartesianFibration.exists_section ho
  obtain ⟨x, hx⟩ := rowsAmbient.exists_objValue_eq hι hq hg hs fun e _ => hs' e
  obtain ⟨s₀, hs₀, hs₀', hz⟩ := exists_zeroAlgebra (groundSemifree k)
  have h₀ : (U.app (op (zeroIndex 0))).app _ (V.δ 1 e) = s₀.app _ (NFin.pt 0) :=
    congrArg Subtype.val ((subsingleton_fibre_zero (groundSemifree k) (op ⦋0⦌)).elim
      ⟨_, (vertex_mem_fibre_iff _ _ _).2
        ((congrArg (fun φ => φ.app (op ⦋0⦌) (V.δ 1 e)) hP.2.1.1).trans ho)⟩
      ⟨_, (vertex_mem_fibre_iff _ _ _).2 (congrArg (fun φ => φ.app (op ⦋0⦌) (NFin.pt 0)) hs₀)⟩)
  obtain ⟨t, ht, htq, ht'⟩ := hP.exists_lift_section hs₀ h₀
  obtain ⟨y, hy⟩ := rowsAmbient.exists_objValue_eq hι hq hg htq fun e he => ht' e (hs₀' e he)
  obtain ⟨x', rfl⟩ := objMap_underlyingSegalCounit_surjective (1 + 1) (Y.obj (1 : ℕ)) x
  obtain ⟨y', rfl⟩ := objMap_underlyingSegalCounit_surjective (1 + 1) (Y.obj (1 : ℕ)) y
  refine ⟨NUpleSimplicialSpace.objMap (i.app (1 : ℕ)) x',
    NUpleSimplicialSpace.objMap (i.app (1 : ℕ)) y', fun hxy => ?_⟩
  obtain ⟨hX, hB, hDK⟩ := hi (1 : ℕ)
  have hr := IsDwyerKanEquivalence.isEquivalentObj_of_map_of_isNFoldSegal hDK hX hB.1 hxy
  obtain ⟨g⟩ := rowsAmbient.nonempty_hom_of_isEquivalentObj hι hq ho hw hX
    ((underlyingSegalCounit (1 + 1)).app (Y.obj (1 : ℕ))) hr
  -- the zero algebra does not map to the unit
  let R := groundSemifree k
  have : IsEmpty (zeroSemifree R).basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have := quasicategory_moduleCategory R
  refine Prestack.ZeroOnPoint.not_subsingleton_end_ground (k := k)
    (hP.subsingleton_end (isSymmetricMonoidal_modProj R) ?_
      (w := moduleObject R (zeroSemifree R)) ?_
      (isZero_hoObj (isZeroVertex_moduleObject_of_isEmpty (zeroSemifree R))) g
      (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex (isUnitVertex_unitObject R)))
  · rw [hx]
    exact ⟨s.app _ (NFin.pt 0), fun j => j.elim0, (NFin.fold 0).map s, hs' _,
      congrArg (fun φ => φ.app (op ⦋1⦌) (NFin.fold 0).edge) hs⟩
  · rw [hy]
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (NFin.pt 1)) ht).trans hz

end HigherCat
