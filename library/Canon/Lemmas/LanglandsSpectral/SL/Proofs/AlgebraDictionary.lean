import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineTriples
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraPushforward
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PushforwardConnective
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ZeroLocusPerfect
import Canon.Lemmas.LanglandsSpectral.SL.UniversalElement
import Canon.Lemmas.LanglandsSpectral.SL.UniversalStructureArrows

/-!
# The dictionary between affine maps and connective algebras

Suppose every connective algebra has a universal arrow to an algebra over itself that is a
quasi-isomorphism, and that these detect equivalences of algebras.  Then an affine map of
prestacks has a coCartesian family of algebras, the pushforward of the functions, with a
structure map whose composites at initial points are Cartesian and initial, so lifts are maps
of algebras; and a connective family is the pushforward along its own arrows.

## Main results

* `LanglandsSpectral.hasInitialComposites_of_hasCartesianComposites`: composites.
* `LanglandsSpectral.exists_affineDictionary`: affine maps.
* `LanglandsSpectral.exists_point_connectiveFamily`: connective families.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack InfinityCat
open InfinityCat.MarkedPair (sectionsOver)
open LanglandsSpectral.StructureArrows (HasCartesianComposites HasInitialComposites structureUnder
  IsComposite)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- An arrow of algebras out of the end of a Cartesian one with Cartesian composite is
Cartesian. -/
theorem isCartesianEdge_of_homMk_comp_left [Quasicategory (algebraFamily k : SSet.{u + 1})]
    {x y z : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} {f : Edge x y} {g : Edge y z} {w : Edge x z}
    (h : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk w.toTruncated)
    (hf : SSet.IsCartesianEdge (algebraFamilyProj k) f.edge)
    (hw : SSet.IsCartesianEdge (algebraFamilyProj k) w.edge) :
    SSet.IsCartesianEdge (algebraFamilyProj k) g.edge := by
  have := quasicategory_moduleFamily (k := k)
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Prestack.quasicategory_mod _
  obtain ⟨G, H, hH₀, hH₁, hHq, hH⟩ := exists_moduleCoreflection k
  have hH' := fun x => (hH x).1
  have hpos : ∀ {a b : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b),
      (moduleFamilyToNFin k).app _ ((algebraFamilyForget k).app _ e.edge) =
        NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := fun {a b} e => by
    have hN : algebraFamilyForget k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
      rw [show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
        ← Category.assoc, algebraFamilyForget_comp, Category.assoc, lift_snd, comp_const]
    rw [← NatTrans.comp_app_apply, hN, SSet.const_app_one_eq_σ]
  have hiso : ∀ {a b : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b),
      SSet.IsCartesianEdge (algebraFamilyProj k) e.edge ↔
        IsIso (HomotopyCategory.homMk
          (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
          ((e.map (algebraFamilyForget k)).map G).toTruncated) := fun {a b} e => by
    rw [← isCartesianEdge_iff_isIso_coreflection hH₀ hH₁ hHq hH' (e.map (algebraFamilyForget k))
      (hpos e), isCartesianEdge_algebraFamilyProj_iff]
    exact (isCartesianEdge_single_iff k (hpos e)).symm
  let F := (truncation 2).map (algebraFamilyForget k ≫ G)
  have hc : HomotopyCategory.homMk
        (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
        ((f.map (algebraFamilyForget k)).map G).toTruncated ≫
      HomotopyCategory.homMk
        (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
        ((g.map (algebraFamilyForget k)).map G).toTruncated =
      HomotopyCategory.homMk
        (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
        ((w.map (algebraFamilyForget k)).map G).toTruncated :=
    ((mapHomotopyCategory F).map_comp _ _).symm.trans (congrArg (mapHomotopyCategory F).map h)
  have : IsIso (HomotopyCategory.homMk
      (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
      ((f.map (algebraFamilyForget k)).map G).toTruncated) := (hiso f).1 hf
  refine (hiso g).2 ?_
  have hw' := (hiso w).1 hw
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ this ?_
  rw [hc]
  exact hw'

variable (haff : ∀ B ∈ connectiveAlgebras k, ∃ (A : (DGAlgebra k) _⦋0⦌)
    (η : Edge B ((unitAlgebras k).app _ A)), IsUniversalArrow (unitAlgebras k) η ∧
      IsQuasiIsoEdge ((algebraFamilyForget k).app _ η.edge))
  (hcons : ∀ {A A' : (DGAlgebra k) _⦋0⦌} (g : Edge A A'),
    SSet.IsCartesianEdge (algebraFamilyProj k) ((unitAlgebras k).app _ g.edge) →
      IsInvertibleEdge g)

include haff hcons

/-- **Cartesian composites are initial.** -/
theorem hasInitialComposites_of_hasCartesianComposites {T K : SSet.{u + 1}} {h : T ⟶ K}
    {v : K ⟶ DGAlgebra k} {B : K ⟶ (algebraFamily k : SSet.{u + 1})}
    (hB : B ≫ algebraFamilyProj k = v)
    (mB : T ⟶ sectionArrows (algebraFamilyProj k) B (v ≫ unitAlgebras k))
    (hmB : mB ≫ sectionArrows.proj (algebraFamilyProj k) B (v ≫ unitAlgebras k) = h)
    (y : K _⦋0⦌) {u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects h y}
    (hu : HasCartesianComposites (u ≫ structureUnder mB hmB y)) :
    HasInitialComposites (u ≫ structureUnder mB hmB y) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_algebraFamily k
  obtain ⟨A, η, hηu, hη⟩ := haff _ (connective_of_hasCartesianComposites hB mB hmB
    (fun e => isCartesianEdge_algebraFamilyForget k) y hu)
  refine StructureArrows.hasInitialComposites_of_isUniversalArrow fun π hπ d e he => ?_
  have hec : SSet.IsCartesianEdge (algebraFamilyProj k) e.edge := by
    have h := hu π hπ
    rwa [show lift (stdSimplex.isTerminalObj₀.{u + 1}.from _) (stdSimplex.δ (1 : Fin 3)) ≫ π =
        lift (stdSimplex.isTerminalObj₀.{u + 1}.from _) (𝟙 _) ≫
          (Δ[0] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π by
      rw [lift_whiskerLeft_assoc, Category.id_comp], ← he, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply] at h
  obtain ⟨g, hg⟩ := hηu.exists_compStruct e
  have hg' := (TwoCells.nonempty_compStruct_iff η (g.map (unitAlgebras k)) e).1 hg
  have : IsIso (HomotopyCategory.homMk g.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk g).1 ((isInvertibleEdge_iff_edge _).1 (hcons g
      (isCartesianEdge_of_homMk_comp_left hg'
        ((isCartesianEdge_algebraFamilyProj_iff k _).2 hη) hec)))
  exact hηu.of_homMk_eq g hg'

/-- **An affine map has the algebra of its functions.** -/
theorem exists_affineDictionary {U Y : Prestack k} (g : U ⟶ Y)
    (hg : leftFibrations (Hom.points g)) (ha : IsAffineMorphism (Hom.points g)) :
    ∃ (a : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)) _⦋0⦌)
      (m : (dgPoints U : SSet.{u + 1}) ⟶
        sectionArrows (algebraFamilyProj k) (universalSectionValue a)
          (dgPoints.algebra Y ≫ unitAlgebras k))
      (hm : m ≫ sectionArrows.proj (algebraFamilyProj k) (universalSectionValue a)
        (dgPoints.algebra Y ≫ unitAlgebras k) = dgPointsMap g),
      (∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap g) y,
        IsStronglyInitial (SSet.yonedaEquiv x) ∧
          HasCartesianComposites (x ≫ structureUnder m hm y)) ∧
      (∀ y, ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap g) y,
        IsStronglyInitial (SSet.yonedaEquiv x) ∧
          HasInitialComposites (x ≫ structureUnder m hm y)) := by
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints U
  obtain ⟨C, hC, hCc, m, hm, hy⟩ := exists_algebraPushforward k
    (leftFibrations_dgPointsAlgebra Y) (leftFibrations_dgPointsMap g hg)
    (isAffineMorphism_iff_forall_underObjects.1 (isAffineMorphism_dgPointsMap g hg ha))
  obtain ⟨a, rfl⟩ := exists_universalSectionValue_eq C hC hCc
  refine ⟨a, m, hm, hy, fun y => ?_⟩
  obtain ⟨x, hx, hxc⟩ := hy y
  exact ⟨x, hx, hasInitialComposites_of_hasCartesianComposites haff hcons hC m hm y hxc⟩

omit hcons in
/-- **A connective family is the pushforward along its arrows to the algebras over themselves.** -/
theorem exists_point_connectiveFamily (Y : Prestack k)
    (C : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)) _⦋0⦌)
    (hC : ∀ y, (universalSectionValue C).app _ y ∈ connectiveAlgebras k) (y) :
    ∃ x : (Δ[0] : SSet.{u + 1}) ⟶ underObjects
        (sectionArrows.proj (algebraFamilyProj k) (universalSectionValue C)
          (dgPoints.algebra Y ≫ unitAlgebras k)) y,
      IsStronglyInitial (SSet.yonedaEquiv x) ∧
        HasCartesianComposites (x ≫ structureUnder (𝟙 _) (Category.id_comp _) y) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_algebraFamily k
  obtain ⟨A, η, hηu, hη⟩ := haff _ (hC y)
  obtain ⟨x, hx, hxc, -⟩ := StructureArrows.exists_point_of_isUniversalArrow
    (unitAlgebras_comp_proj k) (universalSectionValue_comp C) (leftFibrations_dgPointsAlgebra Y)
    (sectionsAt.isCoCartesianEdge_value C) y η hηu
      ((isCartesianEdge_algebraFamilyProj_iff k _).2 hη)
  exact ⟨x, hx, hxc⟩

end LanglandsSpectral

end
