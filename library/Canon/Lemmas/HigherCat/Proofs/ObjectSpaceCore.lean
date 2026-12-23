import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.Model

/-!
# The space of objects of a symmetric monoidal object is a core

Let `C` be a model of (∞,n)-categories and `D` a symmetric monoidal object of `C`.  The
(∞,n)-category `D⟨1⟩` is presented by a complete n-fold Segal space `X`, and for each such
presentation the space of objects of `D`, which is the space of maps in `C` from the image of the
point to `D⟨1⟩`, is weakly homotopy equivalent to the core of `X`, the level `X_{0,…,0}`.

## Main results

* `HigherCat.SymmMonoidalObject.exists_isInvertibleEdge_underlying`: presentations exist.
* `HigherCat.SymmMonoidalObject.exists_isWeakEquivalence_core_objectSpace`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open HigherCat.InftyNCat CobordismGeneral.Localisation CobordismGeneral.Models
  CobordismGeneral.Models.FibrantObj

noncomputable section

namespace HigherCat.SymmMonoidalObject

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}

/-- In a model the (∞,n)-category that underlies a symmetric monoidal object is equivalent to the
image of a complete n-fold Segal space. -/
theorem exists_isInvertibleEdge_underlying (hL : IsModel L) (D : SymmMonoidalObject C) :
    ∃ (X : InftyNCat.{u} n) (η : SSet.Edge (L.app _ (nerveEquiv.symm X)) D.underlying),
      InfinityCat.IsInvertibleEdge η := by
  have := quasicategory_of_isModel hL
  obtain ⟨a, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt (isLocalizationAt_of_isModel hL)
    D.underlying
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨η, hη⟩ := exists_isInvertibleEdge_of_iso i
  exact ⟨X, η, hη⟩

/-- **The space of objects is the core.** Let `X` be a complete n-fold Segal space that presents the
(∞,n)-category `D⟨1⟩` underlying a symmetric monoidal object `D` of a model: there is an equivalence
`η` in the model from the image of `X` to `D⟨1⟩`.  Then the core of `X`, its level `X_{0,…,0}`, is
weakly homotopy equivalent to the space of objects of `D`, by a map that sends an object `x` to a
composite of the arrow that picks `x` with `η`.  Such an `X` exists, by
`exists_isInvertibleEdge_underlying`. -/
theorem exists_isWeakEquivalence_core_objectSpace (hL : IsModel L) (D : SymmMonoidalObject C)
    {X : InftyNCat.{u} n} {η : SSet.Edge (L.app _ (nerveEquiv.symm X)) D.underlying}
    (hη : InfinityCat.IsInvertibleEdge η) :
    ∃ c : SSet.uliftFunctor.{u + 1, u}.obj X.obj.core ⟶ objectSpace L D, IsWeakEquivalence c ∧
      ∀ x : X.obj.Obj, Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk (pick x)).map L) η
        (SSet.mapSpace.edge (SSet.yonedaEquiv.symm (c.app (op ⦋0⦌) (ULift.up x))))) := by
  have := quasicategory_of_isModel hL
  let U := segalValue.{u} n
  have hU : IsKanSaturated U := isKanSaturated_inftyNCat n
  have hL₀ : SSet.IsLocalizationAt (nerveEdges (diagramEquivalences U)) L := by
    rw [diagramEquivalences_inftyNCat]
    exact isLocalizationAt_of_isModel hL
  obtain ⟨T, hT, hTe⟩ := exists_extension hU hL₀
  -- replace `X` by an injectively fibrant `Y`, so that mapping spaces are those of diagrams
  let W : FibrantObj U := ⟨point n, isInjectivelyFibrant_point⟩
  let Y : FibrantObj U := (FibrantObj.replace hU).obj X
  let w : X ⟶ Y.obj := toReplacement hU X
  have hw : diagramEquivalences U w := toReplacement_mem hU X
  let e : SSet.Edge (imageVertex L X) (imageVertex L Y.obj) := (nerve.edgeMk w).map L
  obtain ⟨β, hβ, ⟨s⟩⟩ : ∃ β : SSet.Edge (imageVertex L Y.obj) D.underlying,
      InfinityCat.IsInvertibleEdge β ∧ Nonempty (SSet.Edge.CompStruct e β η) := by
    have he := (isInvertibleEdge_iff_isIso_class e).1 (isInvertibleEdge_map_edgeMk hL₀ hw)
    have hη' := (isInvertibleEdge_iff_isIso_class η).1 hη
    obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq
      (inv (Truncated.HomotopyCategory.homMk e.toTruncated) ≫
        Truncated.HomotopyCategory.homMk η.toTruncated)
    exact ⟨β, (isInvertibleEdge_iff_isIso_class β).2 (hβ ▸ inferInstance),
      (TwoCells.nonempty_compStruct_iff e β η).2 (by rw [hβ, IsIso.hom_inv_id_assoc])⟩
  obtain ⟨k, hkw, hk⟩ := exists_mapSpace_comparison hT hTe W Y
    (isInvertibleEdge_id (imageVertex L (point n))) hβ
  replace hk (K : SSet.{u + 1}) (f : K ⟶ CoherentNerve.liftedHom W Y) :
      MapSpace.cls (f ≫ k) = familyCls hT f ≫ constCls K β :=
    (hk K f).trans ((congrArg (· ≫ _) (constCls_id K _)).trans (Category.id_comp _))
  -- the maps of diagrams out of the point are the core
  let m := w.hom.app (op (zeroIndex n))
  let p := SSet.uliftFunctor.{u + 1, u}.mapIso (asIso (pointMaps Y.obj))
  have : IsIso p.inv := p.isIso_inv
  refine ⟨SSet.uliftFunctor.{u + 1, u}.map m ≫ p.inv ≫ k,
    (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map
      (hw (op (zeroIndex n)))).comp ((isWeakEquivalence_of_isIso p.inv).comp hkw), fun x => ?_⟩
  obtain ⟨t⟩ := nonempty_compStruct_edge hT hk (pick (m.app (op ⦋0⦌) x))
  have r := ((nerve.nonempty_compStruct_iff (pick x) w _).2 (pick_comp_eq x w)).some.map L
  refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
  rw [← (TwoCells.nonempty_compStruct_iff e β η).1 ⟨s⟩, ← Category.assoc,
    (TwoCells.nonempty_compStruct_iff _ e _).1 ⟨r⟩]
  exact ((TwoCells.nonempty_compStruct_iff _ β _).1 ⟨t⟩).trans (congrArg
    (fun z => Truncated.HomotopyCategory.homMk (SSet.mapSpace.edge (SSet.yonedaEquiv.symm
      (k.app (op ⦋0⦌) (ULift.up z)))).toTruncated) (inv_pointMaps_apply _).symm)

end HigherCat.SymmMonoidalObject
