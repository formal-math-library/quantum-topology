import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.Lemmas.Checks.InfinityCat.Proofs.ColimitJoinSlice
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Limits.TerminalEquivalence
import Canon.Lemmas.InfinityCat.OverObjectsTarget
import Canon.Lemmas.InfinityCat.Proofs.StronglyFinalSlice

/-!
# Limits as final objects of the join slice

A limit of a diagram `p : K ⟶ X` in an ∞-category is a final object of the slice `X_{/p}`, whose
`n`-simplices are the maps `Δ[n] ⋆ K ⟶ X` that are `p` on `K` (Lurie, *Higher topos theory*,
Definition 1.2.13.4).  Final means that the projection from the slice over the object is a trivial
fibration (Definition 1.2.12.3).  The library takes the limits among the natural transformations
to `p` from constant diagrams, the objects of `SSet.coneSpace p`.  The slice maps to `coneSpace p`,
the map is an equivalence over `X`, and it identifies the limits.

## Main definitions and results

* `SSet.joinCone p`: the map from the slice `X_{/p}` to `SSet.coneSpace p`.
* `SSet.coneCylinder_joinCone_and_coneApex_joinCone`: its values on objects.
* `SSet.isEquivalence_joinCone`, `SSet.joinCone_comp_snd`: it is an equivalence over `X`.
* `SSet.isLimitOfDiagram_iff_trivialFibrations`: the comparison of limits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open ComparisonTheorems.ColimitSlice FurtherNotions InfinityCat

namespace SSet

variable {K X : SSet.{u}}

/-- The map from the slice `X_{/p}` over a diagram `p : K ⟶ X` to the simplicial set of cones over
`p`.  An object of the slice is a map on the join of a point with `K` that is `p` on `K`.  It
goes to the cone with the same apex whose natural transformation is the composite of this map
with the map `K × Δ[1] ⟶ Δ[0] ⋆ K` that is constant over the vertex `0` of `Δ[1]` and the
inclusion of `K` over the vertex `1`.  The map is the opposite of the one for slices under a
diagram. -/
noncomputable def joinCone (p : K ⟶ X) : sliceOver p ⟶ coneSpace p :=
  opEquivalence.functor.preimage
    ((sliceOverOpIso p).hom ≫ comparison (opFunctor.map p) ≫
      inv (coconeSpaceToAltSlice (opFunctor.map p)) ≫ (coneOpIso K p).inv)

variable (p : K ⟶ X)

/-- The opposite of the map to the cones is the map from the slice under the opposite diagram. -/
theorem opFunctor_map_joinCone :
    opFunctor.map (joinCone p) ≫ (coneOpIso K p).hom ≫ coconeSpaceToAltSlice (opFunctor.map p) =
      (sliceOverOpIso p).hom ≫ comparison (opFunctor.map p) := by
  have h : opFunctor.map (joinCone p) = (sliceOverOpIso p).hom ≫ comparison (opFunctor.map p) ≫
      inv (coconeSpaceToAltSlice (opFunctor.map p)) ≫ (coneOpIso K p).inv :=
    opEquivalence.functor.map_preimage _
  rw [h]
  simp

/-- The cone of an object of the slice over a diagram has the same apex and the natural
transformation that the object gives. -/
theorem coneCylinder_joinCone_and_coneApex_joinCone (v : (sliceOver p) _⦋0⦌) :
    coneCylinder ((joinCone p).app _ v) = JoinCones.sliceOverCylinder v ∧
      coneApex ((joinCone p).app _ v) = JoinCones.overApex v := by
  obtain ⟨c, hc, hx⟩ := InfinityCat.exists_coneCylinder_eq (JoinCones.sliceOverCylinder v)
    (JoinCones.overApex v) (JoinCones.ι₀_sliceOverCylinder v) (JoinCones.ι₁_sliceOverCylinder v)
  suffices h : (joinCone p).app _ v = c by rw [h]; exact ⟨hc, hx⟩
  have h₁ : Function.Injective ((coneOpIso K p).hom.app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have h₂ : Function.Injective ((coconeSpaceToAltSlice (opFunctor.map p)).app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (opFunctor_map_joinCone p) (op ⦋0⦌))
    (opObjEquiv.symm v)
  have h₄ := (comparison_sliceOverOp v c hc hx).trans (coconeSpaceToAltSlice_app_zero _).symm
  exact opObjEquiv.symm.injective (h₁ (h₂ (h₃.trans h₄)))

/-- The map to the cones keeps the apex. -/
theorem joinCone_comp_snd : joinCone p ≫ pullback.snd _ _ = Published3.SliceOver.forget p := by
  refine opEquivalence.functor.map_injective ?_
  change opFunctor.map _ = opFunctor.map _
  rw [Functor.map_comp, ← coneOpIso_hom_snd, ← coconeSpaceToAltSlice_comp_proj,
    ← sliceOverOpIso_comp_apexMap]
  have h := congrArg (· ≫ altSlice.forget (opFunctor.map p)) (opFunctor_map_joinCone p)
  simp only [Category.assoc] at h
  refine h.trans (congrArg (_ ≫ ·) ?_)
  exact comparison_comp_apex (opFunctor.map p)

variable [Quasicategory X]

/-- **The slice over a diagram and the cones over it are equivalent** over the ∞-category. -/
theorem isEquivalence_joinCone : IsEquivalence (joinCone p) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have := quasicategory_coneSpace p
  have := quasicategory_sliceUnder (opFunctor.map p)
  have : Quasicategory (sliceOver p).op := quasicategory_of_iso (sliceOverOpIso p).symm
  have : Quasicategory (sliceOver p).op.op := JoyalHorn.quasicategory_op
  have : Quasicategory (sliceOver p) :=
    @quasicategory_of_iso _ _ (opFunctorCompOpFunctorIso.app (sliceOver p)) this
  refine IsEquivalence.of_op ?_
  have h : opFunctor.map (joinCone p) = (sliceOverOpIso p).hom ≫ comparison (opFunctor.map p) ≫
      inv (coconeSpaceToAltSlice (opFunctor.map p)) ≫ (coneOpIso K p).inv :=
    opEquivalence.functor.map_preimage _
  rw [h]
  have h₁ := isEquivalence_comparison (opFunctor.map p)
  have := h₁.2.1
  exact (isEquivalence_of_isIso _).comp (h₁.comp (isEquivalence_of_isIso _))

variable {p}

/-- Every cone is equivalent to the cone of an object of the slice. -/
theorem exists_edge_joinCone (c : ConeOver p) :
    ∃ (v : (sliceOver p) _⦋0⦌) (e : Edge ((joinCone p).app _ v) c), Nonempty e.InvStruct := by
  have h := isEquivalence_joinCone p
  have := h.2.1
  have := isEquivalence_hoFunctor_map h
  obtain ⟨⟨⟨v⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map (joinCone p)).toFunctor) (Truncated.HomotopyCategory.mk c)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := (joinCone p).app _ v) (y := c) m.hom
  exact ⟨v, e, nonempty_invStruct_of_isIso_homMk e (he ▸ m.isIso_hom)⟩

/-- **Limits are the final objects of the join slice.**  Let `p : K ⟶ X` be a diagram in an
∞-category and `c` a cone over `p`.  There is an object `v` of the slice `X_{/p}` whose cone is
equivalent to `c`, and for each such `v` the cone `c` is a limit of `p` if and only if `v` is final
in `X_{/p}`, which means that the projection `(X_{/p})_{/v} ⟶ X_{/p}` is a trivial fibration. -/
theorem isLimitOfDiagram_iff_trivialFibrations (c : ConeOver p) :
    (∃ (v : (sliceOver p) _⦋0⦌) (e : Edge ((joinCone p).app _ v) c), Nonempty e.InvStruct) ∧
      ∀ (v : (sliceOver p) _⦋0⦌) (e : Edge ((joinCone p).app _ v) c), Nonempty e.InvStruct →
        (IsLimitOfDiagram p c ↔
          trivialFibrations (Published3.SliceOver.forget (const v : Δ[0] ⟶ sliceOver p))) := by
  refine ⟨exists_edge_joinCone c, fun v e ⟨I⟩ ↦ ?_⟩
  have h := isEquivalence_joinCone p
  have := h.1
  have := h.2.1
  have he := isInvertibleEdge_of_invStruct I
  rw [trivialFibrations_forget_iff, isStronglyFinal_iff_isHomTerminal, ← h.isHomTerminal_app_iff,
    IsLimitOfDiagram, ← isStronglyFinal_iff_isHomTerminal, ← isStronglyFinal_iff_isHomTerminal]
  exact ⟨fun hc ↦ hc.of_edge_to he, fun hv ↦ hv.of_edge_from he⟩

end SSet
