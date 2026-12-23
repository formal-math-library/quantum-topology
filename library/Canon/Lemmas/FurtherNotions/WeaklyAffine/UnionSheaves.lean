import Canon.DerivedGeometry.CechPrestack
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohCoproduct
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Sheaves on a disjoint union

Quasi-coherent sheaves on a disjoint union of prestacks are families of sheaves on its members, and
so are the homotopy classes of their maps.

## Main definitions and results

* `FurtherNotions.unionInclusion U i`: the inclusion of a member.
* `FurtherNotions.exists_hom_restrict`, `FurtherNotions.hom_ext_of_restrict`: maps and their restrictions.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.SegalFibration (mapHo)

namespace FurtherNotions

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} (U : ι → Prestack k)

/-- The inclusion of a member in a disjoint union of prestacks. -/
noncomputable def unionInclusion (i : ι) : U i ⟶ disjointUnion U :=
  ObjectProperty.homMk (Over.homMk
    { app := fun _ => ↾fun x => ⟨i, x⟩
      naturality := fun _ _ _ => rfl } rfl)

variable {U} [Algebra ℚ k] {Δ : SimplexCategoryᵒᵖ}

/-- Simplices of sheaves lie over the set with one point. -/
theorem qcohProj_app (Y : Prestack k) (y : (QCoh Y : SSet.{u + 1}).obj Δ) :
    (qcohProj Y).app Δ y.1 = (SSet.const (NFin.pt 1) : (QCoh Y : SSet.{u + 1}) ⟶ NFin).app Δ y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (qcohProj Y) (NFin.pt 1)) Δ) y

/-- Simplices of sheaves are equal if their restrictions to all members are. -/
theorem ext_of_restrict {s t : (QCoh (disjointUnion U) : SSet.{u + 1}).obj Δ}
    (h : ∀ i, (underlyingPullback (unionInclusion U i)).app Δ s =
      (underlyingPullback (unionInclusion U i)).app Δ t) : s = t :=
  Subtype.ext (pullback_jointly_injective (unionInclusion U) (fun _ => Function.bijective_id) Δ
    ((qcohProj_app _ s).trans (qcohProj_app _ t).symm) fun i => congrArg Subtype.val (h i))

/-- Simplices of sheaves on the members glue. -/
theorem exists_restrict_eq (s : ∀ i, (QCoh (U i) : SSet.{u + 1}).obj Δ) :
    ∃ t, ∀ i, (underlyingPullback (unionInclusion U i)).app Δ t = s i := by
  obtain ⟨t, ht, h⟩ := exists_pullback_eq (unionInclusion U) (fun _ => Function.bijective_id) Δ
    (NFin.{u + 1}.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (NFin.pt 1)) (fun i => (s i).1)
    fun i => qcohProj_app _ (s i)
  exact ⟨⟨t, ⟨_, ht.symm⟩⟩, fun i => Subtype.ext (h i)⟩

variable {x y : (QCoh (disjointUnion U) : SSet.{u + 1}) _⦋0⦌}

/-- **Maps of sheaves on a disjoint union glue**: every family of maps between the restrictions to
the members comes from a map. -/
theorem exists_hom_restrict
    (g : ∀ i, (mapHo (underlyingPullback (unionInclusion U i))).obj (hoObj x) ⟶
      (mapHo (underlyingPullback (unionInclusion U i))).obj (hoObj y)) :
    ∃ a : hoObj x ⟶ hoObj y, ∀ i,
      (mapHo (underlyingPullback (unionInclusion U i))).map a = g i := by
  let F (i) := underlyingPullback (unionInclusion U i)
  have := fun i => quasicategory_qcoh (U i)
  choose e he using fun i =>
    TwoCells.exists_homMk_eq (x := (F i).app _ x) (y := (F i).app _ y) (g i)
  obtain ⟨t, ht⟩ := exists_restrict_eq fun i => (e i).edge
  have face (j : Fin 2) (i) : (F i).app _ ((QCoh (disjointUnion U) : SSet.{u + 1}).δ j t) =
      (QCoh (U i) : SSet.{u + 1}).δ j (e i).edge :=
    (SSet.δ_naturality_apply _ _ _).trans (congrArg _ (ht i))
  let a : Edge x y := Edge.mk t (ext_of_restrict fun i => (face 1 i).trans (e i).src_eq)
    (ext_of_restrict fun i => (face 0 i).trans (e i).tgt_eq)
  exact ⟨Truncated.HomotopyCategory.homMk a.toTruncated, fun i =>
    (Truncated.mapHomotopyCategory_homMk _ _).trans (Eq.trans
      (congrArg (fun b : Edge _ _ => Truncated.HomotopyCategory.homMk b.toTruncated)
        (Edge.ext (ht i) : a.map (F i) = e i)) (he i))⟩

/-- **Maps of sheaves on a disjoint union are homotopic** if their restrictions to all members
are. -/
theorem hom_ext_of_restrict {a b : hoObj x ⟶ hoObj y}
    (h : ∀ i, (mapHo (underlyingPullback (unionInclusion U i))).map a =
      (mapHo (underlyingPullback (unionInclusion U i))).map b) : a = b := by
  let F (i) := underlyingPullback (unionInclusion U i)
  have := fun i => quasicategory_qcoh (U i)
  have := quasicategory_qcoh (disjointUnion U)
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq b
  have key (i) : Nonempty (Edge.CompStruct (a.map (F i)) (Edge.id _) (b.map (F i))) := by
    refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg _
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans ?_))
    exact (Truncated.mapHomotopyCategory_homMk _ _).symm.trans
      ((h i).trans (Truncated.mapHomotopyCategory_homMk _ _))
  obtain ⟨t, ht⟩ := exists_restrict_eq fun i => (key i).some.simplex
  have face (j : Fin 3) (i) : (F i).app _ ((QCoh (disjointUnion U) : SSet.{u + 1}).δ j t) =
      (QCoh (U i) : SSet.{u + 1}).δ j (key i).some.simplex :=
    (SSet.δ_naturality_apply _ _ _).trans (congrArg _ (ht i))
  have := (TwoCells.nonempty_compStruct_iff a (.id y) b).1 ⟨.mk t
    (ext_of_restrict fun i => (face 2 i).trans (key i).some.d₂)
    (ext_of_restrict fun i => ((face 0 i).trans (key i).some.d₀).trans
      (congrArg Edge.edge (Edge.map_id y (F i))).symm)
    (ext_of_restrict fun i => (face 1 i).trans (key i).some.d₁)⟩
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm.trans this

end FurtherNotions
