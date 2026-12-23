/-
The topological concordance group as a quotient of the smooth one.
-/
import Canon.Knot.Solvable.TopologicalConcordanceGroup
import Canon.Lemmas.Knot.StackedConcordance
import Canon.Lemmas.Knot.TopologicallySlice.Annulus
import Canon.Lemmas.Knot.TopologicallySlice.Concordance
import Canon.Lemmas.Knot.TopologicallySlice.Subgroup

/-!
# The topological concordance group

The smooth concordance group modulo the classes of the topologically slice knots is the topological
concordance group.  Maps from the knots to an abelian group that are additive under the connected
sum and zero on the topologically slice knots are the homomorphisms out of it, so it is unique.  Two
knots of the same class are joined by a locally flat annulus.

## Main results

* `Knot.IsConcordanceGroup.isTopologicalConcordanceGroup_quotient`: the quotient of the smooth
  group.
* `Knot.IsTopologicalConcordanceGroup.existsUnique_addMonoidHom`: homomorphisms out of the group.
* `Knot.IsTopologicalConcordanceGroup.topologicallyConcordant`: the annulus between two knots of
  the same class.
* `Knot.IsTopologicalConcordanceGroup.of_topologicallyConcordant`: groups of classes of knots
  joined by annuli.

This file contains lemmas only.
-/

open scoped Manifold
open Metric TopManifold

namespace Knot

variable {G : Type*} [AddCommGroup G]
  {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}
  {K K' J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k k' : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A connected sum of a knot with its reversed mirror image is topologically slice. -/
theorem IsSphereConnectedSum.isTopologicallySliceKnot_of_sphereMirror_reverse
    (h : IsSphereConnectedSum K K.sphereMirror.reverse J) :
    IsTopologicallySliceKnot J.carrier := by
  obtain ⟨G, _, c, hc⟩ := exists_isConcordanceGroup
  refine ((hc.eq_iff_concordant J unknot.toSphere).1 ?_).isTopologicallySliceKnot
    isTopologicallySliceKnot_unknot
  rw [hc.map_connectedSum _ _ _ h, GridConcordance.map_sphereMirror_reverse hc, add_neg_cancel,
    hc.map_unknot]

/-- **The topological concordance group is a quotient of the smooth one**, by the classes of the
topologically slice knots. -/
theorem IsConcordanceGroup.isTopologicalConcordanceGroup_quotient (h : IsConcordanceGroup G c)
    {T : AddSubgroup G} (hT : (T : Set G) = c '' {K | IsTopologicallySliceKnot K.carrier}) :
    IsTopologicalConcordanceGroup (G ⧸ T) fun K => (c K : G ⧸ T) where
  surjective := QuotientAddGroup.mk_surjective.comp h.surjective
  map_eq_zero_iff K := by
    rw [QuotientAddGroup.eq_zero_iff, ← SetLike.mem_coe, hT]
    constructor
    · rintro ⟨J, hJ, e⟩
      exact ((h.eq_iff_concordant _ _).1 e.symm).isTopologicallySliceKnot hJ
    · exact fun hK => ⟨K, hK, rfl⟩
  map_connectedSum K₁ K₂ K hK := by rw [h.map_connectedSum _ _ _ hK, QuotientAddGroup.mk_add]

/-- **The topological concordance group exists.** -/
theorem exists_isTopologicalConcordanceGroup :
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsTopologicalConcordanceGroup G c := by
  obtain ⟨G, _, c, h⟩ := exists_isConcordanceGroup
  obtain ⟨T, hT⟩ := h.exists_addSubgroup_topologicallySlice
  exact ⟨G ⧸ T, inferInstance, _, h.isTopologicalConcordanceGroup_quotient hT⟩

namespace IsTopologicalConcordanceGroup

/-- The class of the reversed mirror image of a knot is the negative of the class of the knot. -/
theorem map_sphereMirror_reverse (h : IsTopologicalConcordanceGroup G c)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    c K.sphereMirror.reverse = -c K := by
  obtain ⟨J, hJ⟩ := exists_isSphereConnectedSum K K.sphereMirror.reverse
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← h.map_connectedSum _ _ _ hJ, h.map_eq_zero_iff]
  exact hJ.isTopologicallySliceKnot_of_sphereMirror_reverse

/-- Two knots have the same class exactly when a connected sum of the first with the reversed
mirror image of the second is topologically slice. -/
theorem map_eq_iff (h : IsTopologicalConcordanceGroup G c)
    (hJ : IsSphereConnectedSum K K'.sphereMirror.reverse J) :
    c K = c K' ↔ IsTopologicallySliceKnot J.carrier := by
  rw [← h.map_eq_zero_iff, h.map_connectedSum _ _ _ hJ, h.map_sphereMirror_reverse,
    ← sub_eq_add_neg, sub_eq_zero]

/-- **Two knots of the same class are joined by a locally flat annulus.** -/
theorem topologicallyConcordant (h : IsTopologicalConcordanceGroup G c) (hc : c K = c K')
    (hk : ∀ i t, k (i, Circle.exp t) = K i t) (hk' : ∀ i t, k' (i, Circle.exp t) = K' i t) :
    TopologicallyConcordant k k' := by
  obtain ⟨L, hL⟩ := exists_isSphereConnectedSum K K'.sphereMirror.reverse
  obtain ⟨S, hS⟩ := exists_isSphereConnectedSum K' L
  obtain ⟨G₀, _, c₀, h₀⟩ := exists_isConcordanceGroup
  have hKS : Concordant K S := by
    rw [← h₀.eq_iff_concordant, h₀.map_connectedSum _ _ _ hS, h₀.map_connectedSum _ _ _ hL,
      GridConcordance.map_sphereMirror_reverse h₀, add_comm (c₀ K), add_neg_cancel_left]
  exact (hKS.topologicallyConcordant (j := fun p => S.toCircle p.1 p.2) hk S.toCircle_exp).trans
    (.of_isSphereConnectedSum ((h.map_eq_iff hL).1 hc) hS hk' S.toCircle_exp)

/-- **The group of the classes of knots joined by locally flat annuli is the topological
concordance group.**  Let an abelian group have the classes of knots as its elements, two knots
having the same class exactly when a locally flat annulus joins them, and let the class of a
connected sum be the sum of the classes.  Then it is a topological concordance group. -/
theorem of_topologicallyConcordant (hs : Function.Surjective c)
    (hc : ∀ (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (k k' : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i t, k (i, Circle.exp t) = K i t) → (∀ i t, k' (i, Circle.exp t) = K' i t) →
        (c K = c K' ↔ TopologicallyConcordant k k'))
    (hadd : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → c K = c K₁ + c K₂) :
    IsTopologicalConcordanceGroup G c := by
  have h0 : c unknot.toSphere = 0 := left_eq_add.1 (hadd _ _ _
    ⟨unknot, unknot, unknot, Link.IsotopicB.refl _, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      isConnectedSum_unknot_right unknot⟩)
  refine ⟨hs, fun K => ?_, hadd⟩
  constructor
  · intro h
    rw [← h0] at h
    exact ((hc K _ (fun p => K.toCircle p.1 p.2) (fun p => unknot.toSphere.toCircle p.1 p.2)
      K.toCircle_exp (Link.toCircle_exp _)).1 h).isTopologicallySliceKnot K.toCircle_exp
        (Link.toCircle_exp _) isTopologicallySliceKnot_unknot
  · intro h
    obtain ⟨S, hS⟩ := exists_isSphereConnectedSum unknot.toSphere K
    have := (hc S _ (fun p => S.toCircle p.1 p.2) (fun p => unknot.toSphere.toCircle p.1 p.2)
      S.toCircle_exp (Link.toCircle_exp _)).2
        (.of_isSphereConnectedSum h hS (Link.toCircle_exp _) S.toCircle_exp)
    rwa [hadd _ _ _ hS, h0, zero_add] at this

/-- **Homomorphisms out of the topological concordance group.**  A map from the knots to an abelian
group that is additive under the connected sum and zero on the topologically slice knots factors
through the class map by exactly one homomorphism. -/
theorem existsUnique_addMonoidHom (h : IsTopologicalConcordanceGroup G c) {A : Type*}
    [AddCommGroup A] (f : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A)
    (hf : ∀ K, IsTopologicallySliceKnot K.carrier → f K = 0)
    (hadd : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → f K = f K₁ + f K₂) :
    ∃! φ : G →+ A, ∀ K, φ (c K) = f K := by
  have hneg : ∀ K, f K.sphereMirror.reverse = -f K := fun K => by
    obtain ⟨J, hJ⟩ := exists_isSphereConnectedSum K K.sphereMirror.reverse
    refine eq_neg_of_add_eq_zero_right ?_
    rw [← hadd _ _ _ hJ]
    exact hf J hJ.isTopologicallySliceKnot_of_sphereMirror_reverse
  have heq : ∀ K K', c K = c K' → f K = f K' := fun K K' e => by
    obtain ⟨J, hJ⟩ := exists_isSphereConnectedSum K K'.sphereMirror.reverse
    have h0 := hf J ((h.map_eq_iff hJ).1 e)
    rwa [hadd _ _ _ hJ, hneg, ← sub_eq_add_neg, sub_eq_zero] at h0
  choose r hr using h.surjective
  have hφ : ∀ K, f (r (c K)) = f K := fun K => heq _ _ (hr _)
  refine ⟨AddMonoidHom.mk' (fun g => f (r g)) fun x y => ?_, hφ, fun ψ hψ => ?_⟩
  · obtain ⟨J, hJ⟩ := exists_isSphereConnectedSum (r x) (r y)
    rw [← hadd _ _ _ hJ]
    refine heq _ _ ?_
    rw [hr, h.map_connectedSum _ _ _ hJ, hr, hr]
  · ext g
    obtain ⟨K, rfl⟩ := h.surjective g
    exact (hψ K).trans (hφ K).symm

/-- **The topological concordance group is unique**: two of them are isomorphic by exactly one
isomorphism that respects the classes of knots. -/
theorem existsUnique_addEquiv (h : IsTopologicalConcordanceGroup G c) {G' : Type*}
    [AddCommGroup G'] {c' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G'}
    (h' : IsTopologicalConcordanceGroup G' c') : ∃! e : G ≃+ G', ∀ K, e (c K) = c' K := by
  obtain ⟨φ, hφ, -⟩ := h.existsUnique_addMonoidHom c' (fun K => (h'.map_eq_zero_iff K).2)
    h'.map_connectedSum
  obtain ⟨ψ, hψ, -⟩ := h'.existsUnique_addMonoidHom c (fun K => (h.map_eq_zero_iff K).2)
    h.map_connectedSum
  refine ⟨AddMonoidHom.toAddEquiv φ ψ ?_ ?_, hφ, fun e he => ?_⟩
  · ext g
    obtain ⟨K, rfl⟩ := h.surjective g
    simp [hφ, hψ]
  · ext g
    obtain ⟨K, rfl⟩ := h'.surjective g
    simp [hφ, hψ]
  · ext g
    obtain ⟨K, rfl⟩ := h.surjective g
    exact (he K).trans (hφ K).symm

end IsTopologicalConcordanceGroup

end Knot
