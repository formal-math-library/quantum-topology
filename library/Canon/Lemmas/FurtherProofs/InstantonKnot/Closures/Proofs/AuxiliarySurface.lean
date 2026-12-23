/-
The auxiliary surfaces of two closures of one genus correspond.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureRims
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RimHomeomorph

/-!
# Auxiliary surfaces of one genus

The boundary circles of the auxiliary surface of a closure are parametrised by the sutures, and all
of them run round the surface in one direction. So the auxiliary surfaces of two closures of one
sutured manifold are homeomorphic, circle to circle and point by point, if they have one genus.

## Main results

* `InstantonKnot.exists_hasRims`: the auxiliary surface in the surface of a closure.
* `InstantonKnot.exists_homeomorph_auxiliary`: the homeomorphism.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y Z : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- The auxiliary surface of a closure, at the top of the product, in the surface of the closure:
its boundary circles run round it in one direction. -/
theorem exists_hasRims {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {u : S × ℝ → Y} (C : γ.Closure oY)
    (hu : IsOpenEmbedding u) (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod Manifold.lineOrientation).Preserves oY u) (hd : IsDual C.dual u) :
    ∃ (j : C.T → S) (κ : Fin γ.numAnnuli → Circle × ℝ → S), HasRims oS j C.edge κ := by
  have hj : ∀ y, ∃ p, u (p, 0) = C.inclT (⟨1, by norm_num⟩, y) := fun y =>
    (hd.eq_one_iff _).1 ((C.dual_eq_one _).2 (.inr ⟨_, rfl, rfl⟩))
  have hκ : ∀ i (q : Circle × ℝ), ∃ p, u (p, 0) = C.inclM (γ.collar i (q.1, 1 + max q.2 0)) :=
    fun i q => (hd.eq_one_iff _).1 ((C.dual_eq_one _).2 (.inl
      ⟨_, (γ.mem_rPlus_iff i _).2 (le_add_of_nonneg_right (le_max_right _ _)), rfl⟩))
  choose j hj using hj
  choose κ hκ using hκ
  exact ⟨j, κ, hasRims_top C hu hs ho hd hj fun i z t ht => by rw [hκ, max_eq_left ht]⟩

variable [T2Space Y] [CompactSpace Y] [T2Space Z] [CompactSpace Z]

/-- The auxiliary surfaces of the closures of two sutured manifolds, whose sutures correspond, are
homeomorphic, suture by suture and point by point, if they have one genus. -/
theorem exists_homeomorph_auxiliary_of_equiv {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (hb' : ∀ x ∈ (𝓡∂ 3).boundary M',
      (connectedComponentIn ((𝓡∂ 3).boundary M') x ∩ γ'.annuli).Nonempty)
    (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) (C : γ.Closure oY) (D : γ'.Closure oZ)
    (h : C.genusT = D.genusT) : ∃ τ : C.T ≃ₜ D.T, ∀ i z, τ (C.edge i z) = D.edge (e i) z := by
  obtain ⟨S, _, _, _, _, _, _, g, s, u, -, hs, hu, hd, ho⟩ := exists_closureCollar hb C
  obtain ⟨S', _, _, _, _, _, _, g', s', u', -, hs', hu', hd', ho'⟩ := exists_closureCollar hb' D
  obtain ⟨j, κ, hj⟩ := exists_hasRims C hu hs ho hd
  obtain ⟨j', κ', hj'⟩ := exists_hasRims D hu' hs' ho' hd'
  have hn : γ.numAnnuli = γ'.numAnnuli := by simpa using Fintype.card_congr e
  refine HasRims.exists_homeomorph C.isOfType (h ▸ hn ▸ D.isOfType) C.edge_isEmbedding
    C.edge_disjoint C.boundary_eq (fun i => D.edge_isEmbedding (e i))
    (fun i k hik => D.edge_disjoint (e.injective.ne hik)) ?_ hj
    (κ' := fun i => κ' (e i)) ⟨hj'.continuous, hj'.exists_injOn, fun i => hj'.continuousOn (e i),
      fun i => hj'.injOn (e i), fun i => hj'.apply_zero (e i), fun i => hj'.eventually_ne (e i),
      fun i => hj'.hasLocalSign (e i)⟩
  rw [D.boundary_eq]
  exact (e.surjective.iUnion_comp fun i => range (D.edge i)).symm

/-- **The auxiliary surfaces of two closures of one sutured manifold correspond**, suture by suture
and point by point, if they have one genus. -/
theorem exists_homeomorph_auxiliary (hγ : γ.IsBalanced) (C : γ.Closure oY) (D : γ.Closure oZ)
    (h : C.genusT = D.genusT) : ∃ τ : C.T ≃ₜ D.T, ∀ i z, τ (C.edge i z) = D.edge i z :=
  exists_homeomorph_auxiliary_of_equiv hγ.2.2 hγ.2.2 (.refl _) C D h

end FurtherProofs.InstantonKnot
