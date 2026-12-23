import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Limits and colimits in a full part that are limits and colimits in the whole

If a diagram in a full part of a quasicategory has a limit in the whole whose apex lies in the
part, then every limit of the diagram in the part is a limit in the whole: limits are unique up to
equivalence.  The same holds for colimits (Lurie, *Higher topos theory*, Section 1.2.9 and
Proposition 1.2.12.9).

## Main results

* `InfinityCat.isStronglyFinal_of_isInvertibleEdge`: being strongly final passes along invertible
  edges.
* `InfinityCat.isLimitCone_coneSpaceMap`, `InfinityCat.isColimitCocone_coconeSpaceMap`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {S X Y K : SSet.{u}}

/-- In a quasicategory a vertex with an invertible edge from a strongly final vertex is strongly
final. -/
theorem isStronglyFinal_of_isInvertibleEdge [Quasicategory Y] {x y : Y _⦋0⦌}
    (hx : IsStronglyFinal x) {e : Edge x y} (he : IsInvertibleEdge e) : IsStronglyFinal y := by
  rw [isStronglyFinal_iff_isStronglyInitial_op] at hx ⊢
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨J⟩ := SSet.JoyalHorn.isEquivalenceEdge_op (e := I.inv.edge)
    (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := I.inv) rfl
      ⟨{ inv := e, homInvId := I.invHomId, invHomId := I.homInvId }⟩)
  obtain ⟨J'⟩ := SSet.JoyalHorn.nonempty_invStruct_of_edge_eq
    (e := Edge.mk' (opObjEquiv.symm I.inv.edge)) (e' := opEdge I.inv) rfl ⟨J⟩
  exact IsStronglyInitial.of_invStruct hx J'

/-- The cocones under a diagram in a quasicategory form a quasicategory. -/
theorem quasicategory_coconeSpace [Quasicategory X] (p : K ⟶ X) :
    Quasicategory (coconeSpace p) :=
  have := altSlice.quasicategory p
  quasicategory_of_iso (asIso (coconeSpaceToAltSlice p)).symm

/-- If some limit in `X` of a diagram in a full part `S` has its apex in `S`, then every limit of
the diagram in `S` is a limit in `X`. -/
theorem isLimitCone_coneSpaceMap [Quasicategory S] [Quasicategory X] {i : S ⟶ X}
    (hi : IsFullInclusion i) {p : K ⟶ S} {c' : (coneSpace (p ≫ i)) _⦋0⦌} (hc' : IsLimitCone c')
    {x : S _⦋0⦌} (hx : i.app _ x = coneApex c') {c : (coneSpace p) _⦋0⦌} (hc : IsLimitCone c) :
    IsLimitCone ((SSet.coneSpaceMap i p).app _ c) := by
  have := quasicategory_coneSpace p
  have := quasicategory_coneSpace (p ≫ i)
  obtain ⟨c₀, rfl, -, hc₀⟩ := hi.exists_isLimitCone p hc' hx
  have h₀ := (isStronglyFinal_iff_isHomTerminal c₀).2 hc₀
  have h := (isStronglyFinal_iff_isHomTerminal c).2 hc
  obtain ⟨e⟩ := h.nonempty_edge c₀
  exact (isStronglyFinal_iff_isHomTerminal _).1 (isStronglyFinal_of_isInvertibleEdge
    ((isStronglyFinal_iff_isHomTerminal _).2 hc') ((h₀.isInvertibleEdge h e).map _))

/-- If some colimit in `X` of a diagram in a full part `S` has its apex in `S`, then every colimit
of the diagram in `S` is a colimit in `X`. -/
theorem isColimitCocone_coconeSpaceMap [Quasicategory S] [Quasicategory X] {i : S ⟶ X}
    (hi : IsFullInclusion i) {p : K ⟶ S} {c' : (coconeSpace (p ≫ i)) _⦋0⦌}
    (hc' : SSet.IsColimitCocone c') {x : S _⦋0⦌} (hx : i.app _ x = coconeApex c')
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) :
    SSet.IsColimitCocone ((SSet.coconeSpaceMap i p).app _ c) := by
  have := quasicategory_coconeSpace p
  have := quasicategory_coconeSpace (p ≫ i)
  obtain ⟨c₀, rfl, -, hc₀⟩ := hi.exists_isColimitCocone p hc' hx
  have h₀ := isStronglyInitial_of_isHomInitial hc₀
  have h := isStronglyInitial_of_isHomInitial hc
  obtain ⟨e⟩ := h₀.nonempty_edge c
  obtain ⟨I⟩ := ((h₀.isInvertibleEdge h e).map
    (SSet.coconeSpaceMap i p)).nonempty_invStruct
  exact IsStronglyInitial.isHomInitial
    (IsStronglyInitial.of_invStruct (isStronglyInitial_of_isHomInitial hc') I)

end InfinityCat
