import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.RelativeRestriction
import Canon.Lemmas.SingularCohomology.FreeRank
import Canon.Manifold.OrientedCobordism

/-!
# Rational homology cobordisms as bordisms

An oriented cobordism has a collar of its boundary, and the two halves of the collar make it a
bordism with the same manifold, orientation and ends.  When one end is a rational homology sphere
and carries the rational homology in degree two, the second Betti number of the cobordism is zero.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.bordismOfCollar`: the bordism of a
  collared cobordism.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.exists_collar`: the collar.
*
  `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.finrank_singularCohomologyB_two_eq_zero`:
  `b₂ = 0`. -/

open scoped Manifold ContDiff

open Set Manifold CategoryTheory AlgebraicTopology Module

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance

open FurtherProofs.DInvariant

section SecondBetti

/-- A map onto which the rational homology of degree `n` is carried isomorphically carries the
absence of rational cohomology in that degree. -/
theorem subsingleton_singularCohomologyB_rat_of_isIso {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] {n : ℕ} [Subsingleton (singularCohomologyB ℚ Y ℚ n)] (f : C(Y, X))
    (hf : IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom f))) :
    Subsingleton (singularCohomologyB ℚ X ℚ n) := by
  obtain ⟨eY⟩ := nonempty_singularCohomologyB_rat_equiv_dual Y n
  obtain ⟨eX⟩ := nonempty_singularCohomologyB_rat_equiv_dual X n
  let c : ModuleCat.of ℚ (ULift.{0} ℚ) ≅ ModuleCat.of ℚ ℚ := ULift.moduleEquiv.toModuleIso
  let i := (singularHomologyFunctor (ModuleCat ℚ) n).mapIso c
  let e : (singularChainComplexB ℚ Y).homology n ≃ₗ[ℚ] (singularChainComplexB ℚ X).homology n :=
    ((i.app (TopCat.of Y)).trans
      ((@asIso _ _ _ _ _ hf).trans (i.app (TopCat.of X)).symm)).toLinearEquiv
  exact (eX.trans (e.dualMap.trans eY.symm)).toEquiv.subsingleton

/-- A space whose rational homology in degree two is that of a rational homology sphere has second
Betti number zero. -/
theorem finrank_singularCohomologyB_two_eq_zero
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (o : Manifold.Orientation (𝓡 3) Y) {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (f : C(Y, X))
    (hf : IsIso (((singularHomologyFunctor (ModuleCat ℚ) 2).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom f))) :
    finrank ℤ (singularCohomologyB ℤ X ℤ 2) = 0 := by
  have := hY.subsingleton_singularCohomologyB_two o
  have := subsingleton_singularCohomologyB_rat_of_isIso f hf
  rw [finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) X 1]
  exact finrank_zero_of_subsingleton

end SecondBetti

variable {M N : BordismB.ClosedOrientedManifold 3}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (3 + 1)) X] [IsManifold (𝓡∂ (3 + 1)) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ (3 + 1)) X}

/-- A collar of both ends of an oriented cobordism, reversing the orientation of their disjoint
union with the incoming one reversed. -/
theorem exists_collar {j : M.carrier ⊕ N.carrier → X}
    (h : Manifold.IsOrientedCobordism M.orientation N.orientation oX j) :
    ∃ c : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ c ∧ Function.Injective c ∧
        (∀ x, c (halfLineMk 0, x) = j x) ∧
        (BordismB.halfLine.prod ((-M.orientation).sum N.orientation)).Reverses oX c :=
  h.2.exists_collar_reverses h.1

/-- An oriented cobordism with a collar of its ends, as a bordism between them. -/
@[reducible] def bordismOfCollar {j : M.carrier ⊕ N.carrier → X}
    {c : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → X}
    (h : Manifold.IsOrientedCobordism M.orientation N.orientation oX j)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ c) (hci : Function.Injective c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = j x)
    (hrev : (BordismB.halfLine.prod ((-M.orientation).sum N.orientation)).Reverses oX c) :
    BordismB M N where
  carrier := X
  orientation := oX
  inCollar := c ∘ Prod.map id Sum.inl
  outCollar := c ∘ Prod.map id Sum.inr
  isLocalDiffeomorph_inCollar p :=
    (((isLocalDiffeomorphAt_inl p).comp ((𝓡∂ 1).prod (𝓡 3)) _
      ((Diffeomorph.prodSumDistrib (𝓡 3) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
        ∞).symm.isLocalDiffeomorph _))).comp (𝓡∂ (3 + 1)) X (hc _)
  injective_inCollar := hci.comp (Function.injective_id.prodMap Sum.inl_injective)
  preserves_inCollar := by
    have h1 : (BordismB.halfLine.prod (-M.orientation)).Reverses oX (c ∘ Prod.map id Sum.inl) :=
      ((Orientation.preserves_prod_sum_iff BordismB.halfLine (-M.orientation) N.orientation (-oX)
        c).1 hrev).1
    rw [Orientation.prod_neg] at h1
    exact Orientation.neg_reverses_iff.1 h1
  isLocalDiffeomorph_outCollar p :=
    (((isLocalDiffeomorphAt_inr p).comp ((𝓡∂ 1).prod (𝓡 3)) _
      ((Diffeomorph.prodSumDistrib (𝓡 3) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
        ∞).symm.isLocalDiffeomorph _))).comp (𝓡∂ (3 + 1)) X (hc _)
  injective_outCollar := hci.comp (Function.injective_id.prodMap Sum.inr_injective)
  reverses_outCollar :=
    ((Orientation.preserves_prod_sum_iff BordismB.halfLine (-M.orientation) N.orientation (-oX)
      c).1 hrev).2
  disjoint_range := Set.disjoint_left.2 fun z ⟨p, hp⟩ ⟨q, hq⟩ =>
    Sum.inl_ne_inr (congrArg Prod.snd (hci (hp.trans hq.symm)))
  boundary_eq := by
    rw [← h.2.2.2.1]
    have hz : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t ht =>
      halfLine_ext (by
        show t.1 0 = _
        rw [ht]
        simp [halfLineCoord, halfLineMk])
    refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
    · rintro _ ⟨x | y, rfl⟩
      · exact Or.inl ⟨(halfLineMk 0, x), by simp [halfLineMk], hc0 _⟩
      · exact Or.inr ⟨(halfLineMk 0, y), by simp [halfLineMk], hc0 _⟩
    · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
      exact ⟨Sum.inl x, by rw [hz t ht]; exact (hc0 _).symm⟩
    · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
      exact ⟨Sum.inr y, by rw [hz t ht]; exact (hc0 _).symm⟩

/-- The zero of the half line is its point of coordinate zero. -/
theorem halfLine_zero : (0 : EuclideanHalfSpace 1) = halfLineMk 0 :=
  halfLine_ext (by simp [halfLineCoord, halfLineMk]; rfl)

end FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance
