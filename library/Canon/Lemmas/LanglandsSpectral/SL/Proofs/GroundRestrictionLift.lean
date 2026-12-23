import Canon.Lemmas.LanglandsSpectral.SL.ConnectiveAlgebraInclusion
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraColimitsTotal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraDictionary
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnitAlgebraConservative

/-!
# Restricting algebras over themselves to the ground ring

The restriction to the ground ring of an algebra over itself is connective, so restriction gives a
map from dg algebras to the algebra objects of connective complexes.  It is conservative, as
algebras over themselves detect equivalences.

## Main results

* `LanglandsSpectral.exists_lift_groundRestriction`: the map to connective algebra objects.
* `LanglandsSpectral.isConservative_unitAlgebras_groundRestriction`: it is conservative.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]
  {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
  {K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
  (hK₀ : ι₀ ≫ K = U ≫ (groundAlgebras k).ι) (hK₁ : ι₁ ≫ K = 𝟙 _)
  (hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)))

include hK₀ hK₁ hK

/-- The restriction of an algebra over itself to the ground ring is connective. -/
theorem connective_groundRestriction_unitAlgebras (A : (DGAlgebra k) _⦋0⦌) (a) {i : ℤ}
    (hi : i < 0) :
    ((tupleOf ((algebraFamilyForget k).app _ (U.app _ ((unitAlgebras k).app _ A)).1)).obj
      a).toDGModule.HomologyVanishes i := by
  let e : Edge ((groundAlgebras k).ι.app _ (U.app _ ((unitAlgebras k).app _ A)))
      ((unitAlgebras k).app _ A) :=
    MapEdge.component K hK₀ hK₁ ((unitAlgebras k).app _ A)
  let e' := e.map (algebraFamilyForget k)
  have hN : algebraFamilyForget k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
      ← Category.assoc, algebraFamilyForget_comp, Category.assoc, lift_snd, comp_const]
  have hproj : (moduleFamilyToNFin k).app _ e'.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
    show (moduleFamilyToNFin k).app _ ((algebraFamilyForget k).app _ e.edge) = _
    rw [← NatTrans.comp_app_apply, hN, SSet.const_app_one_eq_σ]
  have hmem : e'.edge ∈ (singleModules k).obj (op ⦋1⦌) :=
    (mem_ofSimplex_vertex_iff (NFin.pt.{u + 1} 1) _).2 hproj
  have hc : SSet.IsCartesianEdge (moduleFamilyProj k) e'.edge :=
    (isCartesianEdge_single_iff k hproj).2 (hK _)
  have key : ∀ a, ((tupleOf ((moduleFamily k).δ 1 e'.edge)).obj
      a).toDGModule.HomologyVanishes i := by
    refine homologyVanishes_of_isCartesianEdge hc hmem ?_
    rw [e'.tgt_eq, ← NatTrans.comp_app_apply, unitAlgebras_comp_forget]
    exact fun a => homologyVanishes_unitPower _ hi
  rw [e'.src_eq] at key
  exact key a

/-- **Restriction of algebras over themselves to the ground ring gives connective algebra
objects.** -/
theorem exists_lift_groundRestriction :
    ∃ G : DGAlgebra k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}),
      G ≫ connectiveAlgebrasMap k =
        (unitAlgebras k ≫ U) ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).hom :=
  exists_lift_connectiveAlgebras k _ fun A a i hi => by
    let Φ := algebraFamilyFibreIso (algebraVertex (groundSemifree k))
    let x := U.app _ ((unitAlgebras k).app _ A)
    have h : ((commutativeAlgebraForget (vectProj k)).app _ (Φ.hom.app _ x)).1.1 =
        (algebraFamilyForget k).app _ x.1 :=
      congrArg (fun φ => φ.app (op ⦋0⦌) x)
        (algebraFamilyFibreIso_forget (algebraVertex (groundSemifree k)))
    have key := connective_groundRestriction_unitAlgebras hK₀ hK₁ hK A
    revert a
    show ∀ a, ((tupleOf ((commutativeAlgebraForget (vectProj k)).app _
      (Φ.hom.app _ x)).1.1).obj a).toDGModule.HomologyVanishes i
    rw [h]
    exact fun a => key a hi

/-- **Restriction of algebras over themselves to the ground ring is conservative.** -/
theorem isConservative_unitAlgebras_groundRestriction :
    IsConservative (unitAlgebras k ≫ U) := by
  have := quasicategory_algebraFamily k
  have := quasicategory_groundAlgebras k
  have := quasicategory_dgAlgebra k
  have := innerFibration_algebraFamilyProj k
  intro A A' g hg
  let s := g.map (unitAlgebras k)
  let ε (B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌) : Edge ((groundAlgebras k).ι.app _
      (U.app _ B)) B := MapEdge.component K hK₀ hK₁ B
  have hε : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (ε B).edge := fun B =>
    (isCartesianEdge_algebraFamilyProj_iff k _).2 (hK B)
  let u' := (s.map U).map (groundAlgebras k).ι
  have hu : InfinityCat.IsInvertibleEdge u' := IsInvertibleEdge.map hg _
  have hsq : HomotopyCategory.homMk u'.toTruncated ≫
      HomotopyCategory.homMk (ε _).toTruncated =
        HomotopyCategory.homMk (ε _).toTruncated ≫ HomotopyCategory.homMk s.toTruncated :=
    (homMk_component_square K hK₀ hK₁ s).symm
  let r : HomotopyCategory.mk (V := (truncation 2).obj (algebraFamily k : SSet.{u + 1})) _ ⟶
      HomotopyCategory.mk ((unitAlgebras k).app _ A') :=
    HomotopyCategory.homMk u'.toTruncated ≫ HomotopyCategory.homMk (ε _).toTruncated
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq r
  have hwc : SSet.IsCartesianEdge (algebraFamilyProj k) w.edge :=
    isCartesianEdge_of_homMk_comp hw.symm
      (isCartesianEdge_of_isInvertibleEdge inferInstance _ hu) (hε _)
  exact isInvertibleEdge_of_isCartesianEdge_unitAlgebras g
    (isCartesianEdge_of_homMk_comp_left (hsq.symm.trans hw.symm) (hε _) hwc)

end LanglandsSpectral

end
