/-
The fundamental class of the boundary dies in the homology of the fundamental group.
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Manifold.FundamentalCycleCover
import Canon.Lemmas.FurtherProofs.UniversalPairing.BoundaryClass.GroupCochain
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount
import Canon.Lemmas.UniversalPairing.Union

/-!
# The boundary class in the homology of the fundamental group

Let `A` be a compact connected oriented manifold of dimension three whose boundary is the surface
`S`, with components `Sᵢ`.  A two-cocycle of the fundamental group of `A` takes the value zero on
the sum of the fundamental classes of the surfaces `Sᵢ`, which are carried to the fundamental
group of `A` along paths.

## Main results

* `UniversalPairing.exists_singularChainBoundary_eq`: a fundamental cycle of the boundary bounds.
* `UniversalPairing.sum_boundaryClass_eq_zero`: the value of a two-cocycle on the boundary.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite Goldman BordismB TopologicalSpace
open FieldTheoryResults.UniversalPairing Function
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- **A fundamental cycle of the boundary bounds** in the manifold. -/
theorem exists_singularChainBoundary_eq {m : ℕ} {S : ClosedOrientedManifold m}
    (A : SigmaManifold S) {z : singularChain S.carrier m}
    (hz : Manifold.IsFundamentalCycle S.orientation z) :
    ∃ w : singularChain A.carrier (m + 1),
      singularChainBoundary A.carrier (m + 1) w = singularChainPush m (boundaryInclusion A) z := by
  obtain ⟨α, hα⟩ := A.exists_isCollar
  obtain ⟨y, hy⟩ := (ClosedOrientedManifold.empty m).exists_isFundamentalCycle
  obtain ⟨w, -, hw⟩ := (A.toBordism α hα).exists_isFundamentalCycle_boundary_eq hy hz
  have hy0 : y = 0 := Finsupp.ext fun σ =>
    isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  have he : (A.toBordism α hα).outEnd = boundaryInclusion A :=
    ContinuousMap.ext fun p => hα.2.2 p
  rw [hy0, map_zero, sub_zero, he] at hw
  exact ⟨w, hw⟩

section Components

variable {S : ClosedOrientedManifold 2} {I : Type} [Fintype I] {U : I → Opens S.carrier}
  (A : SigmaManifold S) [PathConnectedSpace A.carrier] {a : A.carrier}

/-- The inclusion of a part of the boundary. -/
def partInclusion (i : I) : C(U i, A.carrier) :=
  (boundaryInclusion A).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Paths from the base point to all points which extend given paths to the boundary. -/
theorem exists_forall_path (hd : Pairwise fun i j => Disjoint (U i : Set S.carrier) (U j))
    (r : ∀ i (y : U i), Path a (partInclusion A i y)) :
    ∃ q : ∀ p, Path a p, ∀ i (y : U i), q (partInclusion A i y) = r i y := by
  have hinj : Injective A.boundaryMap := A.isBoundary_boundaryMap.2.1.injective
  have h : ∀ p, ∃ q : Path a p, ∀ i (y : U i) (e : p = partInclusion A i y),
      q = (r i y).cast rfl e := fun p => by
    by_cases hp : ∃ i, ∃ y : U i, partInclusion A i y = p
    · obtain ⟨i, y, rfl⟩ := hp
      refine ⟨r i y, fun j y' e => ?_⟩
      have e' : (y : S.carrier) = y' := hinj e
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hd hij) y.2 (e' ▸ y'.2)
      obtain rfl : y = y' := Subtype.ext e'
      rfl
    · exact ⟨PathConnectedSpace.somePath a p, fun i y e => (hp ⟨i, y, e.symm⟩).elim⟩
  choose q hq using h
  exact ⟨q, fun i y => hq _ i y rfl⟩

/-- **A two-cocycle of the fundamental group vanishes on the boundary**: its value on the sum of
the fundamental classes of the components of the boundary is zero. -/
theorem sum_boundaryClass_eq_zero
    (hd : Pairwise fun i j => Disjoint (U i : Set S.carrier) (U j)) (hU : ∀ p, ∃ i, p ∈ U i)
    {s : ∀ i, U i}
    {c : ∀ i, (FundamentalGroup (U i) (s i))ᵐᵒᵖ × (FundamentalGroup (U i) (s i))ᵐᵒᵖ →₀ ℤ}
    (hc : ∀ i, IsFundamentalGroupCycle (S.orientation.restrictOpens (U i)) (s i) (c i))
    (γ : ∀ i, Path a (partInclusion A i (s i))) {M : Type} [AddCommGroup M]
    {b : FundamentalGroup A.carrier a → FundamentalGroup A.carrier a → M}
    (hb : ∀ x y z, b y z + b x (y * z) = b (x * y) z + b x y) :
    ∑ i, Finsupp.linearCombination ℤ (fun gh => b (peripheral (partInclusion A i) (γ i) gh.2.unop)
      (peripheral (partInclusion A i) (γ i) gh.1.unop)) (c i) = 0 := by
  choose z q hz hval using fun i => (hc i).exists_linearCombination_eq
    (S.orientation.restrictOpens (U i))
  obtain ⟨q', hq'⟩ := exists_forall_path A hd fun i y =>
    (γ i).trans ((q i y).map (partInclusion A i).continuous)
  let b' : (FundamentalGroup A.carrier a)ᵐᵒᵖ → (FundamentalGroup A.carrier a)ᵐᵒᵖ → M :=
    fun x y => b y.unop x.unop
  have hb' : ∀ x y z, b' y z + b' x (y * z) = b' (x * y) z + b' x y := fun x y z => by
    have h := hb z.unop y.unop x.unop
    simp only [b', unop_mul]
    rw [add_comm, ← h, add_comm]
  let β : singularCochain A.carrier M 2 := fun τ => b' (edgePair q' τ).1 (edgePair q' τ).2
  have h1 : ∀ i, Finsupp.linearCombination ℤ
      (fun gh => b (peripheral (partInclusion A i) (γ i) gh.2.unop)
        (peripheral (partInclusion A i) (γ i) gh.1.unop)) (c i) =
      Finsupp.linearCombination ℤ β (singularChainPush 2 (partInclusion A i) (z i)) := fun i => by
    rw [hval i (fun x y => b (peripheral (partInclusion A i) (γ i) y.unop)
      (peripheral (partInclusion A i) (γ i) x.unop)) fun x y w => by
        have h := hb (peripheral (partInclusion A i) (γ i) w.unop)
          (peripheral (partInclusion A i) (γ i) y.unop)
          (peripheral (partInclusion A i) (γ i) x.unop)
        simp only [unop_mul, map_mul]
        rw [add_comm, ← h, add_comm]]
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun τ => ?_)) _
    show _ = b' (edgePair q' (singularSimplexMap 2 (partInclusion A i) τ)).1
      (edgePair q' (singularSimplexMap 2 (partInclusion A i) τ)).2
    rw [edgePair_singularSimplexMap (partInclusion A i) (γ i) (q i) q' (hq' i)]
    rfl
  have hzS := Manifold.IsFundamentalCycle.sum_restrictOpens (o := S.orientation)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hd hU hz
  obtain ⟨w, hw⟩ := exists_singularChainBoundary_eq A hzS
  simp only [h1]
  have h2 : ∑ i, singularChainPush 2 (partInclusion A i) (z i) =
      singularChainBoundary A.carrier 3 w := by
    rw [hw, map_sum]
    exact Finset.sum_congr rfl fun i _ => singularChainPush_comp _ _ _ _
  rw [← map_sum, h2, ← linearCombination_singularCoboundary_eq (R := ℤ),
    singularCoboundary_edgePair q' hb']
  exact Finsupp.linearCombination_zero_apply ..

end Components

end UniversalPairing
