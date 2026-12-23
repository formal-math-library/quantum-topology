import Canon.LanglandsStatement.HalfTwist
import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegationDescent
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegationSigns

/-!
# A half-twisted sheaf that is free of rank one on the points with signs

For a trivialised line the free module twisted by the sign descends to the gerbe of square roots,
where minus one acts on it by negation at every dg point.

## Main results

* `LanglandsTheory.exists_halfTwisted_twist`: twists by the signs are half-twisted.
* `LanglandsTheory.signedSection X`: the twisted free module.
* `LanglandsTheory.exists_halfTwisted_signedSection`: the half-twisted sheaf.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsStatement
open LanglandsTheory.SignTwist (twist)

noncomputable section

namespace LanglandsTheory

section Generalities

variable {k : Type u} [CommRing k] (Z : ClassicalPrestack k)

/-- The map of de Rham prestacks of the identity. -/
theorem deRhamMap_basedId : deRhamMap (BasedFunctor.id Z.toBasedCategory) = 𝟙 Z.deRham := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext d z
  rfl

/-- The homotopy of a transformation of the identity is the identity at both ends. -/
theorem lift_const_deRhamHomotopy
    (α : BasedFunctor.id Z.toBasedCategory ⟶ BasedFunctor.id Z.toBasedCategory) (i : Fin 2) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ deRhamHomotopy α =
      Hom.points (𝟙 Z.deRham) := by
  rw [← deRhamMap_basedId Z]
  fin_cases i
  · exact ι₀_deRhamHomotopy α
  · exact ι₁_deRhamHomotopy α

variable {X : ClassicalPrestack k} (L : StackLine X)

/-- A loop of `-1` is the loop of the homotopy of `-1` at its start. -/
theorem homotopyLoop_negLoop {l : (dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌}
    (hl : l ∈ negLoops L) :
    homotopyLoop (deRhamHomotopy (gerbeNegBased X L)) (deRhamHomotopy_proj _)
      ((dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 l) = l := by
  obtain ⟨P, a, R, h1, h2⟩ := hl
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := l
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ ((gerbeNeg L).hom.app P) ∧
      b = (animatedAlgebras k).σ 0 a := Prod.ext_iff.1 h1
  obtain rfl : S = (DGAlgebra k).σ 0 R := h2
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg ((gerbeNeg L).hom.app P ≫ ·) rfl).trans (Category.comp_id _)
  · exact congrArg ((animatedAlgebras k).σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a)
  · exact congrArg ((DGAlgebra k).σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R)

end Generalities

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k) {L : StackLine X}

omit [CharZero k] in
/-- The free modules of rank one at the dg points lie over one position. -/
theorem nfin_free_points :
    (dgPoints.algebra (signedPoints X).deRham ≫
        freeSection (k := k) fun _ : PUnit.{u + 1} => (0 : ℤ)) ≫
      moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  rw [Category.assoc, freeSection_toNFin, SSet.comp_const]

/-- The free module of rank one twisted by the signs, on the dg points. -/
def signedSection : (dgPoints (signedPoints X).deRham : SSet.{u + 1}) ⟶ moduleFamily k :=
  twist (dgPoints.algebra (signedPoints X).deRham ≫ freeSection fun _ : PUnit.{u + 1} => (0 : ℤ))
    (nfin_free_points X) (pointSigns X)

variable {X}

/-- **Modules that minus one fixes, twisted by the signs, descend to a half-twisted sheaf.** -/
theorem exists_halfTwisted_twist (e : StackLine.Iso (StackLine.trivial X) L)
    {s : (dgPoints (signedPoints X).deRham : SSet.{u + 1}) ⟶ moduleFamily k}
    (hs : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
    (ha : s ≫ moduleFamilyToAlgebra k = dgPoints.algebra _)
    (hc : ∀ a, IsCoCartesianEdge (moduleFamilyProj k) (s.app _ a))
    (hν : dgPointsHomotopy (deRhamHomotopy (signedNeg X)) (deRhamHomotopy_proj _) ≫ s =
      fst _ _ ≫ s) :
    ∃ (F : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (G : (QCoh (signedPoints X).deRham : SSet.{u + 1}) _⦋0⦌)
      (r : Edge ((underlyingPullback (deRhamMap (signedToGerbe e))).app _ F) G),
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ∧
        (QCoh (signedPoints X).deRham : SSet.{u + 1}).IsInvertibleEdge r.edge ∧
        sectionMap (signedPoints X).deRham G = twist s hs (pointSigns X) := by
  obtain ⟨G, hG⟩ := exists_sectionMap_eq (twist s hs (pointSigns X))
    ((SignTwist.twist_comp_algebra _ _ _).trans ha) (SignTwist.twist_comp_nFin _ _ _)
    (fun a => SignTwist.isCoCartesianEdge_twist _ _ _ _ (hc a))
  have hneg := parameterFamily_eq_negFamily (deRhamHomotopy (signedNeg X)) (deRhamHomotopy_proj _)
    hν hs (pointSigns X) (signOf_pointSigns_homotopy X) G hG
  obtain ⟨F, r, hr, hF⟩ := exists_negated_preimage (deRhamMap (signedToGerbe e))
    (isEquivalence_pullback_signedToGerbe e) (deRhamHomotopy_proj _) (deRhamHomotopy_proj _)
    (deRhamHomotopy_signedNeg_comp e) (lift_const_deRhamHomotopy _ (signedNeg X))
    (lift_const_deRhamHomotopy _ (gerbeNegBased X L)) G hneg
  refine ⟨F, G, r, (vertex_mem_fullSubcomplex_iff _).2 fun l hl => ?_, hr, hG⟩
  have hy := hF ((dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 l)
  rw [homotopyLoop_negLoop L hl] at hy
  exact hy

/-- **A half-twisted sheaf is the twisted free module on the points with signs.** -/
theorem exists_halfTwisted_signedSection (e : StackLine.Iso (StackLine.trivial X) L) :
    ∃ (F : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (G : (QCoh (signedPoints X).deRham : SSet.{u + 1}) _⦋0⦌)
      (r : Edge ((underlyingPullback (deRhamMap (signedToGerbe e))).app _ F) G),
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ∧
        (QCoh (signedPoints X).deRham : SSet.{u + 1}).IsInvertibleEdge r.edge ∧
        sectionMap (signedPoints X).deRham G = signedSection X :=
  exists_halfTwisted_twist e (nfin_free_points X)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (freeSection_toAlgebra _)).trans
      (Category.comp_id _)))
    (fun _ => isCoCartesianEdge_freeSection _ _)
    (by rw [← Category.assoc, dgPointsHomotopy_algebra, Category.assoc])

end LanglandsTheory

end
