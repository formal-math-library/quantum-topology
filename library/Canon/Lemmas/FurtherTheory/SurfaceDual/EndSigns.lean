import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.FurtherTheory.SurfaceDual.FaceCoefficient
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# The boundary of the signs of a triangulated manifold

The signs of a triangulated manifold with boundary, summed to a fundamental cycle, cancel at the
faces inside.  At the faces on an end they add up to the signs of the end.

## Main results

* `FurtherTheory.SurfaceDual.faceCoefficient_eq_zero`: the faces inside.
* `FurtherTheory.SurfaceDual.faceCoefficient_end`: the faces on an end.
-/

open Finset Function AlgebraicTopology DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurfaceDual

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The simplices of a triangulation are different singular simplices. -/
theorem toSSet_injective : Injective (TriangulationB.Simplex.toSSet (T := T) (d := d)) :=
  fun t t' h => TriangulationB.Simplex.eq_of_toSingular_eq
    (b := (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1)))) (y := stdSimplex.barycenter)
    (fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (by
      rw [← TriangulationB.Simplex.toMap_toSSet, ← TriangulationB.Simplex.toMap_toSSet, h])

/-- The boundary of the signed chain has the coefficients of the faces. -/
theorem boundary_signedChain_apply (ε : T.Simplex (d + 1) → ℤˣ) (t : T.Simplex d) :
    singularChainBoundary X (d + 1) (T.signedChain ε) t.toSSet = faceCoefficient ε t := by
  rw [TriangulationB.singularChainBoundary_signedChain, Finsupp.finsetSum_apply,
    sum_eq_single t (fun t' _ h => Finsupp.single_eq_of_ne (toSSet_injective.ne h.symm))
      fun h => absurd (mem_univ t) h, Finsupp.single_eq_same, faceCoefficient]

/-- **Signs cancel inside**: the coefficient of a face with an interior point is zero. -/
theorem faceCoefficient_eq_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I 1 X]
    {o : Manifold.Orientation I X} {ε : T.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (t : T.Simplex d)
    {b : stdSimplex ℝ (Fin (d + 1))} (hb : I.IsInteriorPoint (t.toSingular b)) :
    faceCoefficient ε t = 0 := by
  by_contra hne
  have h := (mem_singularChainsIn_iff _).1 hε.2.1 t.toSSet
    (Finsupp.mem_support_iff.2 (by rwa [boundary_signedChain_apply])) b
  rw [TriangulationB.Simplex.toMap_toSSet, ← I.compl_interior] at h
  exact h hb

/-- **The coefficients at an end.**  If the boundary is `e` times a fundamental cycle of an end and
a chain off the end, then a simplex of the end has `e` times its sign as coefficient. -/
theorem faceCoefficient_end {S S' : BordismB.ClosedOrientedManifold (d + 1)}
    {ε : T.Simplex (d + 1 + 1) → ℤˣ} (τ : OrderedTriangulation S) {j : C(S.carrier, X)}
    (hj : Injective j) {j' : C(S'.carrier, X)} (hdisj : ∀ a b, j a ≠ j' b)
    {y : singularChain S.carrier (d + 1)} (hy : Manifold.IsFundamentalCycle S.orientation y)
    {y' : singularChain S'.carrier (d + 1)} (e : ℤˣ)
    (hbd : singularChainBoundary X (d + 1 + 1) (T.signedChain ε) =
      (e : ℤ) • singularChainPush (d + 1) j y + singularChainPush (d + 1) j' y')
    (r : τ.toTriangulation.Simplex (d + 1)) (t : T.Simplex (d + 1))
    (ht : ∀ q, t.toSingular q = j (r.toSingular q)) :
    faceCoefficient ε t = e * τ.sign r := by
  set D := singularChainBoundary X (d + 1 + 1) (T.signedChain ε) with hD
  have hpush : singularSimplexMap (d + 1) j r.toSSet = t.toSSet :=
    SingularSimplex.ext_toMap fun q => by
      rw [toMap_singularSimplexMap, TriangulationB.Simplex.toMap_toSSet,
        TriangulationB.Simplex.toMap_toSSet]
      exact (ht q).symm
  have happ : ∀ σ, D (singularSimplexMap (d + 1) j σ) = e * y σ := fun σ => by
    have h0 : singularChainPush (d + 1) j' y' (singularSimplexMap (d + 1) j σ) = 0 := by
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨σ', h⟩
      have := congrArg (fun s => SingularSimplex.toMap s stdSimplex.barycenter) h
      simp only [toMap_singularSimplexMap] at this
      exact hdisj _ _ this.symm
    rw [hbd, Finsupp.add_apply, h0, add_zero, Finsupp.smul_apply, smul_eq_mul, singularChainPush,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply (singularSimplexMap_injective (d + 1) hj)]
  rw [← boundary_signedChain_apply, ← hpush]
  refine (happ _).trans (congrArg _ ?_)
  -- near an inner point of the simplex the cycle is the simplex with its coefficient
  set b : stdSimplex ℝ (Fin (d + 1 + 1)) := stdSimplex.barycenter
  have hb : ∀ i, b i ≠ 0 := fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  set x := r.toSingular b
  have hrest : y - Finsupp.single r.toSSet (y r.toSSet) ∈
      singularChainsIn S.carrier {x}ᶜ (d + 1) := by
    refine (mem_singularChainsIn_iff _).2 fun σ hσ q hq => ?_
    obtain rfl | hne := eq_or_ne σ r.toSSet
    · simp at hσ
    have hσ' : D (singularSimplexMap (d + 1) j σ) ≠ 0 := by
      rw [happ]
      refine mul_ne_zero e.ne_zero ?_
      simpa [Finsupp.single_eq_of_ne hne] using hσ
    obtain ⟨t', ht'⟩ : ∃ t' : T.Simplex (d + 1), t'.toSSet = singularSimplexMap (d + 1) j σ := by
      by_contra! h
      refine hσ' ?_
      rw [hD, TriangulationB.singularChainBoundary_signedChain, Finsupp.finsetSum_apply]
      exact sum_eq_zero fun t' _ => Finsupp.single_eq_of_ne (h t').symm
    have : t' = t := TriangulationB.Simplex.eq_of_toSingular_eq hb (y := q) (by
      rw [ht, ← TriangulationB.Simplex.toMap_toSSet, ht', toMap_singularSimplexMap]
      exact congrArg j hq)
    exact hne (singularSimplexMap_injective (d + 1) hj (by rw [← ht', this, hpush]))
  have hx : (𝓡 (d + 1)).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hrel : HomologousRel {x}ᶜ y (Finsupp.single r.toSSet (τ.sign r : ℤ)) :=
    (Manifold.IsLocalCycleAt.homologousRel hy.1 hx (hy.2.2 x hx)
      (τ.isFundamentalCycle.2.2 x hx)).trans
        (TriangulationB.homologousRel_signedChain_single τ.sign r hb).symm
  have hself : HomologousRel {x}ᶜ (Finsupp.single r.toSSet (y r.toSSet)) y :=
    .of_sub (.of_mem hrest)
  have h0 : HomologousRel {x}ᶜ (Finsupp.single r.toSSet (y r.toSSet - (τ.sign r : ℤ))) 0 := by
    have h₂ := (hself.trans hrel).add
      (HomologousRel.refl {x}ᶜ (-Finsupp.single r.toSSet (τ.sign r : ℤ)))
    rwa [add_neg_cancel, ← sub_eq_add_neg, ← Finsupp.single_sub] at h₂
  by_contra hN
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero finrank_euclideanSpace_fin hx
    (hy.2.2 x hx) (mul_ne_zero (sub_ne_zero.2 hN) (τ.sign r).ne_zero) ((hrel.zsmul _).trans ?_)
  rwa [Finsupp.smul_single, smul_eq_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, mul_one]

end FurtherTheory.SurfaceDual

end
