import Canon.Lemmas.LanglandsTheory.CartanPosition.Position
import Canon.Lemmas.LanglandsTheory.ChainMoves.Loops
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames

/-!
# The position of a step is that of its loop

At a point of one label whose discs are those of power series and Laurent series, the move from
the trivialisation to any section of the modified bundle is a loop, and the positions are the
orbits of its class.

## Main results

* `LanglandsTheory.ChainMoves.hasPosition_iff_mem_arcOrbit`: positions read on the move.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands (discRing pointDiscIdeal toPuncturedAt)
open LanglandsStatement
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.ChainMoves

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Points read by an isomorphism are those read by its map. -/
theorem pointMap_toAlgHom {A : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T]
    (ψ : (A : Type u) ≃ₐ[k] T) (a : testScheme A ⟶ hopfGroup k H) :
    pointMap ψ.toAlgHom a = testPointsEquiv ψ a :=
  Units.ext rfl

variable [IsAlgClosed k] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- **The positions of a point are the orbits of the class of its move.** -/
theorem hasPosition_iff_mem_arcOrbit (A : RootedGrassmannianPoint k H X 0)
    (hA : Nonempty (A.point.chain.algebra ≅ CommAlgCat.of k k))
    {h₀ : (ChainPoint.startNode A.isHecke).around Set.univ ≤ A.offNode}
    (φ : (PuncturedDiscData.functionsFunctor.obj
      (((ChainPoint.endNode A.isHecke).around Set.univ).disc A.point.chain.points) : Type u) ≃ₐ[k]
        k⟦X⟧)
    (ψ : (PuncturedDiscData.functionsFunctor.obj A.offDisc : Type u) ≃ₐ[k] k⸨X⸩)
    (hres : ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map A.offHom).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k k (φ r))
    (hgen : ∃ ϖ, ∀ i, pointDiscIdeal A.offDisc.tuple i = Ideal.span {ϖ})
    (hunit : ∀ ϖ, (∀ i, pointDiscIdeal A.offDisc.tuple i = Ideal.span {ϖ}) →
      ∃ u : k⟦X⟧ˣ, ψ ((toPuncturedAt A.offDisc.tuple A.offDisc.puncturedLabels).hom ϖ) =
        LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.X * (u : k⟦X⟧)))
    {s : Disc A.point.chain ((ChainPoint.endNode A.isHecke).around Set.univ) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
    {hs : s ≫ (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).proj = 𝟙 _}
    {b : Disc A.point.chain A.offNode ⟶ hopfGroup k H}
    (hb : IsMove h₀ ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs b)
    (l : Λ →+ ℤ) :
    A.HasPosition P l ↔
      loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ.toAlgHom b) ∈ P.arcOrbit l := by
  set C := A.point.chain
  set he := (ChainPoint.endNode A.isHecke).around_le_offPoints (ρ := C.operation) Set.univ
  let j := functionsTestHom X (ChainNode.discHom C.disjoint he)
  have arc : ∀ a, testPointsEquiv ψ (j ≫ a) =
      ArcGroup.toLoopGroup k H k (testPointsEquiv φ a) := testPointsEquiv_comp hres
  rw [pointMap_toAlgHom]
  refine hasPosition_iff_shape.trans ⟨?_, fun ⟨a₁, ha₁⟩ => ?_⟩
  · rintro ⟨-, s', hs', a, ϖ, v, hϖ, hv, hmove⟩
    obtain ⟨c₁, rfl, -⟩ := existsUnique_lift_act (C.torsor _) s s' (hs.trans hs'.symm)
    obtain ⟨w, hw⟩ := hunit ϖ hϖ
    have key := congrArg (testPointsEquiv ψ) ((hb.act_right c₁).unique hmove)
    rw [map_mul, map_mul, testPointsEquiv_cocharacterPoint,
      torusPoint_uniformiser P l w ((congrArg ψ hv).trans hw), arc, arc] at key
    refine ⟨testPointsEquiv φ a, loopQuotientPoint_ground_eq_iff.2 ?_⟩
    rw [eq_mul_inv_of_mul_eq key, ← map_inv, mul_assoc, mul_assoc, ← map_mul, ← mul_assoc,
      ← mul_assoc, mul_assoc _ _ (P.loopPoint l), inv_mul_cancel, one_mul]
    exact ⟨_, rfl⟩
  · obtain ⟨b₁, hb₁⟩ := loopQuotientPoint_ground_eq_iff.1 ha₁
    obtain ⟨ϖ₀, hϖ₀⟩ := hgen
    obtain ⟨w, hw⟩ := hunit ϖ₀ hϖ₀
    have hne : LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.X * (w : k⟦X⟧)) ≠ 0 :=
      (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2
        (mul_ne_zero PowerSeries.X_ne_zero w.ne_zero)
    obtain ⟨v, hv'⟩ := (IsUnit.mk0 _ (hw.symm ▸ hne)).map ψ.symm
    have hv := hv'.trans (ψ.symm_apply_apply _)
    let T : ArcGroup k H k := torusPoint (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)
      ((Units.coeHom _).comp (zpowersHom (PowerSeries k)ˣ w))
    let a := (testPointsEquiv φ).symm a₁
    let c₁ := (testPointsEquiv φ).symm (b₁⁻¹ * T)
    have e : b * (discMap he ≫ c₁) = (j ≫ a) * GrassmannianPoint.cocharacterPoint P l v := by
      refine (testPointsEquiv ψ).injective ?_
      rw [map_mul, map_mul, testPointsEquiv_cocharacterPoint,
        torusPoint_uniformiser P l w ((congrArg ψ hv).trans hw), arc, arc,
        MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_mul, map_inv, hb₁]
      group
      rfl
    exact ⟨hA, lift s c₁ ≫ (C.torsor _).act, act_proj_eq_id _ hs c₁, a, ϖ₀, v, hϖ₀, hv,
      e ▸ hb.act_right c₁⟩

end LanglandsTheory.ChainMoves

end
