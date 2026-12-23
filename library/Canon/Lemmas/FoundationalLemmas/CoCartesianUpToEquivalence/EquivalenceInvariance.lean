import Canon.InfinityCat.CoCartesianUpToEquivalence
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# CoCartesian fibrations up to equivalence and equivalences of infinity-categories

The notion of a coCartesian fibration with lifts up to equivalence does not change along
equivalences: every equivalence is one, and so is the composite of an equivalence followed by
one.  Neither map need be an inner fibration.

## Main results

* `FoundationalLemmas.isCoCartesianFibrationUpToEquivalence_of_isEquivalence`
* `FoundationalLemmas.isCoCartesianFibrationUpToEquivalence_comp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

namespace FoundationalLemmas

/-- An equivalence meets every vertex up to an invertible edge. -/
theorem exists_isInvertibleEdge_to_app {X Z : SSet.{u}} {F : X ⟶ Z}
    (hF : IsEquivalence F) (z : Z _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (j : SSet.Edge z (F.app _ x)), IsInvertibleEdge j := by
  obtain ⟨hX, hZ, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨⟨⟨x⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map F).toFunctor) (Truncated.HomotopyCategory.mk z)
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (E := Z) (x := z) (y := F.app _ x) m.inv
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk j (hj ▸ m.isIso_inv)
  exact ⟨x, j, J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

/-- An equivalence is full on edges, up to composition. -/
theorem exists_edge_compStruct_map {X Z : SSet.{u}} {F : X ⟶ Z}
    (hF : IsEquivalence F) {x x' : X _⦋0⦌} {z : Z _⦋0⦌}
    (f : SSet.Edge (F.app _ x) z) (j : SSet.Edge z (F.app _ x')) :
    ∃ e : SSet.Edge x x', Nonempty (SSet.Edge.CompStruct f j (e.map F)) := by
  obtain ⟨hX, hZ, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨m, hm⟩ := (hoFunctor.map F).toFunctor.map_surjective
    (homMk (V := (truncation 2).obj Z) f.toTruncated ≫ homMk j.toTruncated :
      (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x) ⟶
        (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x'))
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := X) m
  exact ⟨e, (TwoCells.nonempty_compStruct_iff _ _ _).2
    (hm.symm.trans (hoFunctor_map_homMk F e))⟩

variable {C D : SSet.{u}}

/-- **Every equivalence is a coCartesian fibration with lifts up to equivalence**: a morphism out
of the image of an object is, up to an invertible morphism at the target, the image of a
morphism, and every morphism is coCartesian for an equivalence. -/
theorem isCoCartesianFibrationUpToEquivalence_of_isEquivalence {π : C ⟶ D} (h : IsEquivalence π) :
    IsCoCartesianFibrationUpToEquivalence π := by
  obtain ⟨hC, hD, -⟩ := id h
  refine ⟨hC, hD, fun x d f => ?_⟩
  have := isEquivalence_hoFunctor_map h
  obtain ⟨⟨⟨y⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map π).toFunctor) (Truncated.HomotopyCategory.mk d)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := D) (x := π.app _ y) (y := d) m.hom
  obtain ⟨g, hg⟩ := (hoFunctor.map π).toFunctor.map_surjective
    (homMk (V := (truncation 2).obj D) f.toTruncated ≫ m.inv :
      (hoFunctor.map π).toFunctor.obj (Truncated.HomotopyCategory.mk x) ⟶
        (hoFunctor.map π).toFunctor.obj (Truncated.HomotopyCategory.mk y))
  obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq (E := C) g
  have hi : IsIso (homMk (V := (truncation 2).obj D) e.toTruncated) := he ▸ m.isIso_hom
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk e hi
  refine ⟨y, f', e, ⟨D, π, 𝟙 D, h, Category.comp_id π, inferInstance, isCoCartesianEdge_id _⟩,
    ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  rw [show homMk (f'.map π).toTruncated = _ from (hoFunctor_map_homMk π f').symm.trans hg, he]
  exact (Category.assoc _ _ _).trans
    ((congrArg _ m.inv_hom_id).trans (Category.comp_id _))

/-- **A coCartesian fibration with lifts up to equivalence stays one after composition with an
equivalence into its source.** -/
theorem isCoCartesianFibrationUpToEquivalence_comp {E : SSet.{u}} {π : C ⟶ D}
    (h : IsCoCartesianFibrationUpToEquivalence π) {i : E ⟶ C} (hi : IsEquivalence i) :
    IsCoCartesianFibrationUpToEquivalence (i ≫ π) := by
  obtain ⟨hE, hC, -⟩ := id hi
  have := h.2.1
  refine ⟨hE, h.2.1, fun x d f => ?_⟩
  obtain ⟨y, g, e, ⟨C', j, p, hj, hjp, hp, hc⟩, he, ⟨tri⟩⟩ := h.2.2 (i.app _ x) d f
  have hC' : Quasicategory C' := hj.2.1
  obtain ⟨y', k, hk⟩ := exists_isInvertibleEdge_to_app hi y
  obtain ⟨f', ⟨t⟩⟩ := exists_edge_compStruct_map hi g k
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hk
  obtain ⟨e', ⟨t'⟩⟩ : ∃ e' : Edge (π.app _ (i.app _ y')) d,
      Nonempty (Edge.CompStruct (k.map π) e' e) := by
    obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := D)
      (homMk (V := (truncation 2).obj D) (I.inv.map π).toTruncated ≫ homMk e.toTruncated)
    refine ⟨e', (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
    rw [he', ← Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId.map π⟩,
      show (Edge.id y).map π = Edge.id _ from Edge.map_id _ _,
      show homMk (Edge.id (π.app _ y)).toTruncated = 𝟙 _ from
        Truncated.HomotopyCategory.homMk_id _, Category.id_comp]
  refine ⟨y', f', e', ⟨C', i ≫ j, p, hi.comp hj, by rw [Category.assoc, hjp], hp, ?_⟩, ?_, ?_⟩
  · change IsCoCartesianEdge p (j.app _ (f'.map i).edge)
    have ht : IsCoCartesianEdge p (C'.δ 1 (j.app _ t.simplex)) :=
      IsCoCartesianEdge.long_of_triangle hp _
        ((congrArg (IsCoCartesianEdge p)
          ((δ_naturality_apply j 2 t.simplex).symm.trans (congrArg (j.app _) t.d₂))).mpr hc)
        ((congrArg (IsCoCartesianEdge p)
          ((δ_naturality_apply j 0 t.simplex).symm.trans (congrArg (j.app _) t.d₀))).mpr
            (isCoCartesianEdge_of_isInvertibleEdge hp (k.map j) ⟨(I.map j).ofEq rfl⟩))
    exact (congrArg (IsCoCartesianEdge p)
      ((δ_naturality_apply j 1 t.simplex).symm.trans (congrArg (j.app _) t.d₁))).mp ht
  · obtain ⟨Je⟩ := IsInvertibleEdge.nonempty_invStruct he
    have hiso := (isInvertibleEdge_iff_isIso_homMk e).1 ⟨Je.ofEq rfl⟩
    have hkp := (isInvertibleEdge_iff_isIso_homMk (k.map π)).1 ⟨(I.map π).ofEq rfl⟩
    have := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩
    have : IsIso (homMk e'.toTruncated) := IsIso.of_isIso_fac_left this
    obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk e' this
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
    show homMk ((f'.map i).map π).toTruncated ≫ homMk e'.toTruncated = _
    rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.map π⟩, Category.assoc,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tri⟩]
    rfl

end FoundationalLemmas
