import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnderlyingPushforward

/-!
# The pushforward of the algebra of functions is connective

At each point the algebra of an affine map is the restriction of scalars of an algebra over itself,
along a Cartesian edge.  Cartesian edges of single modules are quasi-isomorphisms to restrictions
of scalars, so the underlying module has no homology in negative degrees.

See more: Lurie, *Higher algebra*, 7.1.4 and 4.2.3.3.

## Main results

* `LanglandsSpectral.homologyVanishes_of_isCartesianEdge`: sources of Cartesian edges.
* `LanglandsSpectral.connective_of_hasCartesianComposites`: the pushforward.
* `LanglandsSpectral.connectiveHo_pushforward_algebra`: its underlying sheaf.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The source of a Cartesian edge of single modules is connective when the target is.** -/
theorem homologyVanishes_of_isCartesianEdge {g : (moduleFamily k) _⦋1⦌}
    (hg : SSet.IsCartesianEdge (moduleFamilyProj k) g)
    (h₁ : g ∈ (singleModules k).obj (op ⦋1⦌)) {n : ℤ}
    (h : ∀ a, ((tupleOf ((moduleFamily k).δ 0 g)).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((tupleOf ((moduleFamily k).δ 1 g)).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edgeOne_eq ⟨g, h₁⟩
  obtain rfl : SemifreePair.edge f = g := congrArg Subtype.val hf
  rw [SemifreePair.tupleOf_δ_zero_edge] at h
  rw [SemifreePair.tupleOf_δ_one_edge]
  have hq := (SemifreePair.isCartesianEdge_edgeOne_iff f).1
    (InfinityCat.IsCartesianEdge.of_isPullback isPullback_moduleOneProj hg)
  exact fun a x hx => (hq n).2 x hx (h a (DGModule.map_mem_cycles f.map hx))

omit [Algebra ℚ k] in
/-- An algebra over itself has no homology in negative degrees. -/
theorem homologyVanishes_unitPower (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) {n : ℤ}
    (hn : n < 0) : (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  exact (SemifreeModule.homologyVanishes_unit_iff n).2 fun a ha _ => ⟨0, zero_mem _,
    by rw [G.eq_zero_of_neg hn ha, map_zero]⟩

variable {k : Type u} [Field k] [CharZero k] {T K : SSet.{u + 1}} {h : T ⟶ K}
  {v : K ⟶ DGAlgebra k}

/-- **The pushforward of the algebra of functions is connective.** -/
theorem connective_of_hasCartesianComposites {B : K ⟶ (algebraFamily k : SSet.{u + 1})}
    (hB : B ≫ algebraFamilyProj k = v)
    (mB : T ⟶ sectionArrows (algebraFamilyProj k) B (v ≫ unitAlgebras k))
    (hmB : mB ≫ sectionArrows.proj (algebraFamilyProj k) B (v ≫ unitAlgebras k) = h)
    (hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e))
    (y : K _⦋0⦌) {u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects h y}
    (hu : StructureArrows.HasCartesianComposites (u ≫ StructureArrows.structureUnder mB hmB y)) :
    B.app _ y ∈ connectiveAlgebras k := by
  have := innerFibration_algebraFamilyProj k
  obtain ⟨π, hπ, h₀, h₁⟩ := StructureArrows.exists_isComposite hB
    (u ≫ StructureArrows.structureUnder mB hmB y)
  let g : (DGAlgebra k) _⦋0⦌ := SSet.yonedaEquiv (((u ≫ StructureArrows.structureUnder mB hmB y) ≫
    pullback.snd _ _ ≫ underObjects.base (𝟙 K) y) ≫ v)
  obtain ⟨e, he⟩ := StructureArrows.exists_edge_of_homotopy
    ((Δ[0] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π)
    (a := B.app _ y) (b := (unitAlgebras k).app _ g) h₀
    (h₁.trans (by
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]))
  have hr : lift (stdSimplex.isTerminalObj₀.{u + 1}.from _) (stdSimplex.δ (1 : Fin 3)) ≫ π =
      SSet.yonedaEquiv.symm e.edge := by
    have hl : lift (stdSimplex.isTerminalObj₀.{u + 1}.from _) (stdSimplex.δ (1 : Fin 3)) ≫ π =
        lift (stdSimplex.isTerminalObj₀.{u + 1}.from _) (𝟙 _) ≫
          (Δ[0] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π := by
      rw [lift_whiskerLeft_assoc, Category.id_comp]
    rw [hl, ← he, lift_snd_assoc, Category.id_comp]
  have hc := hcart _ (hu π hπ)
  rw [hr, Equiv.apply_symm_apply] at hc
  have hN : algebraFamilyForget k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
      ← Category.assoc, algebraFamilyForget_comp, Category.assoc, lift_snd, comp_const]
  have hproj : (moduleFamilyToNFin k).app _ ((algebraFamilyForget k).app _ e.edge) =
      NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
    rw [← NatTrans.comp_app_apply, hN, SSet.const_app_one_eq_σ]
  let e' := e.map (algebraFamilyForget k)
  have hmem : e'.edge ∈ (singleModules k).obj (op ⦋1⦌) :=
    (mem_ofSimplex_vertex_iff (NFin.pt.{u + 1} 1) _).2 hproj
  have key : ∀ n : ℤ, n < 0 → ∀ a,
      ((tupleOf ((moduleFamily k).δ 1 e'.edge)).obj a).toDGModule.HomologyVanishes n := by
    intro n hn
    refine homologyVanishes_of_isCartesianEdge hc hmem ?_
    rw [← δ_naturality_apply, e.tgt_eq, ← NatTrans.comp_app_apply, unitAlgebras_comp_forget]
    exact fun a => homologyVanishes_unitPower _ hn
  rw [show (moduleFamily k).δ 1 e'.edge = (algebraFamilyForget k).app _ (B.app _ y) from e'.src_eq]
    at key
  exact fun a n hn => key n hn a

open DerivedGeometry.Prestack in
/-- **The underlying sheaf of the pushforward of the algebra of functions is connective.** -/
theorem connectiveHo_pushforward_algebra {P Z : Prestack k} (r : Z ⟶ P)
    {B : (dgPoints P : SSet.{u + 1}) ⟶ (algebraFamily k : SSet.{u + 1})}
    (hB : B ≫ algebraFamilyProj k = dgPoints.algebra P)
    (mB : (dgPoints Z : SSet.{u + 1}) ⟶
      sectionArrows (algebraFamilyProj k) B (dgPoints.algebra P ≫ unitAlgebras k))
    (hmB : mB ≫ sectionArrows.proj (algebraFamilyProj k) B
      (dgPoints.algebra P ≫ unitAlgebras k) = dgPointsMap r)
    (hy : ∀ y, ∃ u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap r) y,
      StructureArrows.HasCartesianComposites (u ≫ StructureArrows.structureUnder mB hmB y))
    (hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e))
    (M : (QCoh P : SSet.{u + 1}) _⦋0⦌)
    (hM : sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1}) (NFin.pt 1) M =
      B ≫ algebraFamilyForget k) :
    connectiveHo P (Truncated.HomotopyCategory.mk M) := by
  intro y a n hn
  obtain ⟨u, hu⟩ := hy y
  have key := connective_of_hasCartesianComposites hB mB hmB hcart y hu
  have e : valueTuple P M y = tupleOf ((algebraFamilyForget k).app _ (B.app _ y)) := by
    rw [← NatTrans.comp_app_apply, ← hM, ← tupleOf_sectionMap, sectionMap_eq]
    rfl
  exact (congrArg (fun V : SemifreeTuple k => ∀ a, (V.obj a).toDGModule.HomologyVanishes n)
    e.symm).mp (fun a => key a n hn) a

end LanglandsSpectral

end
