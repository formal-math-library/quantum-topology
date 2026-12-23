/-
The superposition of links of the proofs is the official one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CurveDiagram
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftProduct
import Canon.Skein.ReidemeisterQuotient

/-!
# The superposition of two links

In the proofs a link `L` is the superposition of `X` over `Y`
(`Canon.MarkedSurface.Link.IsSuperposition`) if its points are those of the transverse links `X`
and `Y`, with every strand of `X` over every strand of `Y`.  Officially
(`Skein.MulticurveLink.IsSuperposition`) also its parametrised curves are those of `X` and `Y`.  So
the official notion is that of the proofs together with this condition on the curves; and a link is
a superposition in the sense of the proofs exactly if it has the points and the layering of an
official superposition.

## Main results

* `Published2.Links.MarkedSurface.isSuperposition_toMulticurveLink_iff`: the official notion in
  terms of that of the proofs.
* `Published2.Links.MarkedSurface.isSuperposition_iff`: the notion of the proofs in terms of the
  official one.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram Link unionLink)
open Canon.MarkedSurface.CurveDiagram (IsInGeneralPosition)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {X Y L : Link S}

/-- The official curves of two diagrams in general position together. -/
theorem toMarkedCurve_union {A B : CurveDiagram S} (h : A.IsInGeneralPosition B) :
    toMarkedCurve h.union = Fin.append (toMarkedCurve A) (toMarkedCurve B) := by
  funext i
  refine Fin.addCases (fun i => Subtype.ext ?_) (fun i => Subtype.ext ?_) i <;>
    simp [toMarkedCurve, IsInGeneralPosition.union]

/-- The curves of two links as a numbered family. -/
theorem curves_add : (toMulticurveLink X).curves + (toMulticurveLink Y).curves =
    Finset.univ.val.map
      (Fin.append (toMarkedCurve X.toCurveDiagram) (toMarkedCurve Y.toCurveDiagram)) := by
  show Finset.univ.val.map (toMarkedCurve X.toCurveDiagram) +
    Finset.univ.val.map (toMarkedCurve Y.toCurveDiagram) = _
  simp only [Fin.univ_val_map]
  exact congrArg _ (List.ofFn_fin_append _ _).symm

/-- The curves of the union of two links. -/
theorem curves_unionLink (h : X.toCurveDiagram.IsInGeneralPosition Y.toCurveDiagram) :
    (toMulticurveLink (unionLink h)).curves =
      (toMulticurveLink X).curves + (toMulticurveLink Y).curves :=
  (congrArg (Finset.univ.val.map ·) (toMarkedCurve_union h)).trans curves_add.symm

/-- The directions at a point are the official ones. -/
theorem exists_hasDirection_iff {p : S.carrier} {v : EuclideanSpace ℝ (Fin 2)} :
    (∃ a, (toMulticurveLink L).HasDirection p a v) ↔ v ∈ L.directions p := by
  classical
  constructor
  · rintro ⟨⟨x, t⟩, h⟩
    obtain ⟨i, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective x
    obtain ⟨ht, hp, hv⟩ := hasDirection_toMulticurveLink_iff.1 h
    exact ⟨i, t, params_subset _ ht, hp, hv⟩
  · rintro ⟨i, t, ht, hp, hv⟩
    obtain ⟨s, hs, e, -, h⟩ := exists_params ht
    exact ⟨_, hasDirection_toMulticurveLink_iff.2 ⟨hs, e.trans hp, h v hv⟩⟩

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The directions of a link with the points of two links in general position. -/
theorem directions_eq_union (h : X.toCurveDiagram.IsInGeneralPosition Y.toCurveDiagram)
    (hL : L.image = X.image ∪ Y.image) (p : S.carrier) :
    L.directions p = X.directions p ∪ Y.directions p := by
  have h1 : L.directions p = h.union.directions p :=
    CurveDiagram.directions_eq_of_image_sdiff_eq isClosed_empty
      (by rw [hL, h.image_union]) (notMem_empty p)
  rw [h1]
  ext v
  constructor
  · rintro ⟨i, t, ht, hp, hv⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, t, by simpa [IsInGeneralPosition.union] using ht,
        by simpa [IsInGeneralPosition.union] using hp,
        by simpa [CurveDiagram.IsStrandDirection, IsInGeneralPosition.union] using hv⟩
    | right i => exact .inr ⟨i, t, by simpa [IsInGeneralPosition.union] using ht,
        by simpa [IsInGeneralPosition.union] using hp,
        by simpa [CurveDiagram.IsStrandDirection, IsInGeneralPosition.union] using hv⟩
  · rintro (⟨i, t, ht, hp, hv⟩ | ⟨i, t, ht, hp, hv⟩)
    · exact ⟨Fin.castAdd _ i, t, by simpa [IsInGeneralPosition.union] using ht,
        by simpa [IsInGeneralPosition.union] using hp,
        by simpa [CurveDiagram.IsStrandDirection, IsInGeneralPosition.union] using hv⟩
    · exact ⟨Fin.natAdd _ i, t, by simpa [IsInGeneralPosition.union] using ht,
        by simpa [IsInGeneralPosition.union] using hp,
        by simpa [CurveDiagram.IsStrandDirection, IsInGeneralPosition.union] using hv⟩

/-- For links in general position the superposition of the proofs is described by the official
layering. -/
theorem isSuperposition_iff_above
    (h : X.toCurveDiagram.IsInGeneralPosition Y.toCurveDiagram) :
    Link.IsSuperposition X Y L ↔ L.image = X.image ∪ Y.image ∧
      ∀ p v w, (toMulticurveLink L).Above p v w ↔
        (toMulticurveLink X).Above p v w ∨ (toMulticurveLink Y).Above p v w ∨
          ((∃ a, (toMulticurveLink X).HasDirection p a v) ∧
            ∃ b, (toMulticurveLink Y).HasDirection p b w) := by
  rw [Link.IsSuperposition, CurveDiagram.IsUnion, and_assoc]
  refine and_congr_right fun hL => ?_
  rw [and_iff_right h.disjoint_directions]
  refine forall_congr' fun p => ?_
  have hdis : ∀ {v}, v ∈ X.directions p → v ∉ Y.directions p := fun hv =>
    disjoint_left.1 (h.disjoint_directions p) hv
  simp only [exists_hasDirection_iff]
  constructor <;> intro H v w
  · have hover : ∀ {L : Link S} {v w}, L.IsOver p v w → v ∈ L.directions p ∧ w ∈ L.directions p :=
      fun h' => ⟨(above_toMulticurveLink_iff.1 (isOver_iff.1 h').1).1,
        (above_toMulticurveLink_iff.1 (isOver_iff.1 h').1).2.1⟩
    simp only [above_toMulticurveLink_iff, H w v, directions_eq_union h hL, mem_union]
    constructor
    · rintro ⟨hv | hv, hw | hw, h'⟩
      · exact .inl ⟨hv, hw, fun h1 => h' (.inl h1)⟩
      · exact .inr (.inr ⟨hv, hw⟩)
      · exact (h' (.inr (.inr ⟨hw, hv⟩))).elim
      · exact .inr (.inl ⟨hv, hw, fun h1 => h' (.inr (.inl h1))⟩)
    · rintro (⟨hv, hw, h'⟩ | ⟨hv, hw, h'⟩ | ⟨hv, hw⟩)
      · refine ⟨.inl hv, .inl hw, ?_⟩
        rintro (h1 | h1 | h1)
        exacts [h' h1, hdis hv (hover h1).2, hdis hv h1.2]
      · refine ⟨.inr hv, .inr hw, ?_⟩
        rintro (h1 | h1 | h1)
        exacts [hdis (hover h1).2 hv, h' h1, hdis h1.1 hw]
      · refine ⟨.inl hv, .inr hw, ?_⟩
        rintro (h1 | h1 | h1)
        exacts [hdis (hover h1).1 hw, hdis hv (hover h1).2, hdis hv h1.2]
  · have habove : ∀ {L : Link S} {v w}, (toMulticurveLink L).Above p v w →
        v ∈ L.directions p ∧ w ∈ L.directions p := fun h' =>
      ⟨(above_toMulticurveLink_iff.1 h').1, (above_toMulticurveLink_iff.1 h').2.1⟩
    simp only [isOver_iff, H v w, H w v]
    constructor
    · rintro ⟨h1 | h1 | h1, h'⟩
      · exact .inl ⟨h1, fun h2 => h' (.inl h2)⟩
      · exact .inr (.inl ⟨h1, fun h2 => h' (.inr (.inl h2))⟩)
      · exact .inr (.inr h1)
    · rintro (⟨h1, h'⟩ | ⟨h1, h'⟩ | h1)
      · refine ⟨.inl h1, ?_⟩
        rintro (h2 | h2 | h2)
        exacts [h' h2, hdis (habove h1).1 (habove h2).2, hdis (habove h1).1 h2.2]
      · refine ⟨.inr (.inl h1), ?_⟩
        rintro (h2 | h2 | h2)
        exacts [hdis (habove h2).1 (habove h1).2, h' h2, hdis h2.1 (habove h1).2]
      · refine ⟨.inr (.inr h1), ?_⟩
        rintro (h2 | h2 | h2)
        exacts [hdis (habove h2).1 h1.2, hdis h1.1 (habove h2).2, hdis h1.1 h2.2]

/-- **Superpositions.**  The official link of `L` is the official superposition of those of `X` and
`Y` exactly if `L` is the superposition of `X` over `Y` in the sense of the proofs and consists of
the parametrised curves of `X` and `Y`. -/
theorem isSuperposition_toMulticurveLink_iff :
    (toMulticurveLink X).IsSuperposition (toMulticurveLink Y) (toMulticurveLink L) ↔
      Link.IsSuperposition X Y L ∧ (toMulticurveLink L).curves =
        (toMulticurveLink X).curves + (toMulticurveLink Y).curves := by
  rw [MulticurveLink.IsSuperposition, and_comm]
  refine and_congr_left fun hc => ?_
  have h := isInGeneralPosition_iff.2 (hc ▸ (toMulticurveLink L).transverse)
  refine ((isSuperposition_iff_above h).trans (and_iff_right ?_)).symm
  simp only [← carrier_toMulticurveLink, MulticurveLink.carrier, hc, Multiset.mem_add, iUnion_or,
    iUnion_union_distrib]

/-- **Superpositions.**  A link is the superposition of `X` over `Y` in the sense of the proofs
exactly if it has the same points and the same layering as an official superposition of the official
links. -/
theorem isSuperposition_iff : Link.IsSuperposition X Y L ↔
    ∃ Z, (toMulticurveLink X).IsSuperposition (toMulticurveLink Y) Z ∧
      Z.AgreeOff (toMulticurveLink L) ∅ := by
  constructor
  · intro hL
    have h := hL.1.isInGeneralPosition
    refine ⟨toMulticurveLink (unionLink h), isSuperposition_toMulticurveLink_iff.2
      ⟨⟨h.isUnion, Canon.MarkedSurface.unionLink_isOver h⟩, curves_unionLink h⟩,
      agreeOff_toMulticurveLink_iff.2 ⟨?_, ?_⟩⟩
    · rw [Canon.MarkedSurface.image_unionLink, hL.1.1]
    · funext p v w
      rw [Canon.MarkedSurface.unionLink_isOver, hL.2]
  · rintro ⟨Z, hZ, hL⟩
    obtain ⟨W, rfl⟩ := (exists_toMulticurveLink_eq_iff (X := Z)).2 fun c hc => by
      rw [hZ.1, Multiset.mem_add] at hc
      exact hc.elim (exists_toMulticurveLink_eq_iff.1 ⟨X, rfl⟩ c)
        (exists_toMulticurveLink_eq_iff.1 ⟨Y, rfl⟩ c)
    obtain ⟨h1, h2⟩ := agreeOff_toMulticurveLink_iff.1 hL
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, -⟩ := isSuperposition_toMulticurveLink_iff.1 hZ
    exact ⟨⟨h1 ▸ h3, h4⟩, h2 ▸ h5⟩

end Published2.Links.MarkedSurface
