import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Pointed spaces as local presheaves

A pointed space is an arrow of spaces with final source, hence a presheaf on the arrow that is local
for one edge.  So the pointed spaces form a presentable quasicategory.

## Main results

* `InfinityFoundations.exists_iso_localSubcategory_pointed`: the edge and the functors inverting
  it.
* `InfinityFoundations.exists_isPresentable_pointed`: presentability.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat

/-- Pointed spaces are the presheaves on the arrow that are local for one edge.  A functor that
preserves small colimits inverts this edge exactly when its value at the second representable
presheaf is initial. -/
theorem exists_iso_localSubcategory_pointed
    {j : (Δ[1] : SSet.{w + 1}) ⟶ presheaves.{w} (Δ[1] : SSet.{w + 1})} (hj : IsYonedaEmbedding j) :
    ∃ s : (presheaves.{w} (Δ[1] : SSet.{w + 1})) _⦋1⦌,
      (∃ i : (localSubcategory {s} : SSet.{w + 1}) ≅
          (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}),
        i.hom ≫ (pointedObjectCategory kanComplexNerve.{w}).ι =
          (localSubcategory {s}).ι ≫ (pre (stdSimplex.opIso ⦋1⦌).inv).app kanComplexNerve.{w}) ∧
      ∀ (D : SSet.{w + 1}) [Quasicategory D] (G : presheaves.{w} (Δ[1] : SSet.{w + 1}) ⟶ D),
        PreservesSmallColimits.{w} G → (D.IsInvertibleEdge (G.app _ s) ↔
          IsStronglyInitial (G.app _ (j.app _ (stdSimplex.obj₀Equiv.symm 1)))) := by
  let J : SSet.{w + 1} := Δ[1]
  let S := kanComplexNerve.{w}
  let P := presheaves.{w} J
  have : Quasicategory S := quasicategory_kanComplexNerve
  have : Quasicategory J := ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  have : Quasicategory S.op := JoyalHorn.quasicategory_op
  have : Quasicategory P := inferInstance
  obtain ⟨χ, hχ⟩ := id hj.2
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation hj hχ
  let O : SSet.{w + 1} := ((⊥ : (Δ[0] : SSet.{w + 1}).Subcomplex) : SSet.{w + 1})
  have hO : ∀ n, IsEmpty (O.obj n) := fun n => ⟨fun s => s.2⟩
  have : IsEmpty (O _⦋0⦌) := hO _
  have : IsEmpty ((O ⊗ Δ[1]) _⦋0⦌) := ⟨fun s => (hO _).false s.1⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty (X := O ⊗ Δ[1]) J
  let b : J _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  obtain ⟨s, hs, hsD, -⟩ := exists_edges_testing_cocones j hφ (fun _ : PUnit.{1} => O)
    (fun _ n => have := hO n; inferInstance) (fun _ => e) (fun _ => b)
    (fun _ => hom_ext_of_isEmpty_vertex _ _)
  have hrange : Set.range s = {s ⟨⟩} := Set.range_unique
  rw [hrange] at hs
  let r : J.op ≅ (Δ[1] : SSet.{w + 1}) := stdSimplex.opIso ⦋1⦌
  have : IsIso ((pre r.inv).app S) :=
    ⟨(pre r.hom).app S, by rw [← pre_app_comp, r.hom_inv_id, pre_id, NatTrans.id_app],
      by rw [← pre_app_comp, r.inv_hom_id, pre_id, NatTrans.id_app]⟩
  refine ⟨s ⟨⟩, exists_iso_fullSubcomplex (asIso ((pre r.inv).app S))
    (P := {X | IsLocalObject {s ⟨⟩} X})
    (Q := {f | IsHomTerminal S ((homOfVertex f).app _ (stdSimplex.obj₀Equiv.symm 0))})
    fun X => ?_, fun D _ G hG => ?_⟩
  · change IsLocalObject {s ⟨⟩} X ↔
      IsHomTerminal S ((homOfVertex (((pre r.inv).app S).app _ X)).app _
        (stdSimplex.obj₀Equiv.symm 0))
    have hop : (LeftExactCone.opMap (homOfVertex X)).app _ b =
        opObjEquiv.symm ((homOfVertex X).app _ (opObjEquiv.symm b)) := by
      rw [LeftExactCone.opMap, NatTrans.comp_app_apply, eqToHom_op_op_app]
      rfl
    rw [hs, homOfVertex_pre_app_vertex, forall_const, hop,
      isColimitCocone_iff_isHomTerminal_of_isEmpty]
    rfl
  · rw [hsD D G hG ⟨⟩, isColimitCocone_iff_isStronglyInitial_of_isEmpty]
    rfl

/-- The pointed spaces form a presentable quasicategory. -/
theorem exists_isPresentable_pointed :
    ∃ _ : Quasicategory (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}) := by
  have : Quasicategory (Δ[1] : SSet.{w + 1}) := ChainColimit.quasicategory_stdSimplex 1
  have : ∀ n, Small.{w} ((Δ[1] : SSet.{w + 1}).obj n) := fun n => small_obj_stdSimplex 1 n
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding (Δ[1] : SSet.{w + 1})
  obtain ⟨s, ⟨i, -⟩, -⟩ := exists_iso_localSubcategory_pointed hj
  have hP : InfinityCat.IsPresentable.{w} (presheaves.{w} (Δ[1] : SSet.{w + 1})) :=
    isPresentable_presheaves_filtered
  obtain ⟨hq, h⟩ := hP.exists_isPresentable_localSubcategory {s}
  have hq' := quasicategory_of_iso i
  exact ⟨hq', (isEquivalence_of_isIso i.hom).isPresentable_iff.1 h⟩

end InfinityFoundations
