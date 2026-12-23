/-
The knot concordance group: existence and uniqueness.
-/
import Canon.Knot.ConcordanceGroup
import Canon.Knot.Standard
import Canon.Lemmas.Knot.ConcordanceClasses

/-!
# The knot concordance group

`Knot.IsConcordanceGroup G c` says that the abelian group `G` is the concordance group of the
knots of the 3-sphere, with class map `c`.

* `Knot.exists_isConcordanceGroup`: there is such a group.
* `Knot.IsConcordanceGroup.existsUnique_addMonoidHom`: a concordance invariant with values in
  an abelian group that is additive under connected sum factors through the class map by a
  unique homomorphism.
* `Knot.IsConcordanceGroup.existsUnique_addEquiv`: two such groups are isomorphic by a unique
  isomorphism that respects the class maps.
* `Knot.IsConcordanceGroup.map_unknot`, `Knot.IsConcordanceGroup.map_mirror_reverse`: the class
  of the unknot is zero, and the class of the reversed mirror image of a knot is the negative
  of the class of the knot.
-/

open scoped Manifold
open Metric

namespace Knot

variable {G : Type*} [AddCommGroup G]
  {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}
  {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The knot concordance group exists**: the concordance classes of the knots of the 3-sphere
form an abelian group under the operation induced by the connected sum. -/
theorem exists_isConcordanceGroup :
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c := by
  obtain ⟨G, i, c, h1, h2, h3, -, -⟩ := exists_addCommGroup_concordant
  exact ⟨G, i, c, ⟨h1, h2, h3⟩⟩

namespace IsConcordanceGroup

/-- Isotopic knots have the same concordance class. -/
theorem map_eq_of_isotopic (h : IsConcordanceGroup G c) (hi : K.IsotopicB K') : c K = c K' :=
  (h.eq_iff_concordant K K').2 hi.concordant

/-- The class of the unknot is the zero of the concordance group. -/
theorem map_unknot (h : IsConcordanceGroup G c) : c unknot.toSphere = 0 := by
  have hU : IsSphereConnectedSum unknot.toSphere unknot.toSphere unknot.toSphere :=
    ⟨unknot, unknot, unknot, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, isConnectedSum_unknot_right unknot⟩
  have e := h.map_connectedSum _ _ _ hU
  exact left_eq_add.1 e

/-- A knot has the zero class exactly when it is concordant to the unknot. -/
theorem map_eq_zero_iff (h : IsConcordanceGroup G c) :
    c K = 0 ↔ Concordant K unknot.toSphere := by
  rw [← h.map_unknot]
  exact h.eq_iff_concordant _ _

/-- The class of the reversed mirror image of a knot of `ℝ³` is the negative of the class of
the knot. -/
theorem map_mirror_reverse (h : IsConcordanceGroup G c)
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    c k.mirror.reverse.toSphere = -c k.toSphere := by
  obtain ⟨J, hJ⟩ := exists_isConnectedSum k k.mirror.reverse
  have e := h.map_connectedSum _ _ _
    ⟨k, k.mirror.reverse, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, hJ⟩
  rw [h.map_eq_zero_iff.2 hJ.concordant_unknot_of_mirror_reverse.toSphere] at e
  exact eq_neg_of_add_eq_zero_right e.symm

/-- Any two knots of the 3-sphere have a connected sum, whose class is the sum of the
classes. -/
theorem exists_map_eq_add (h : IsConcordanceGroup G c)
    (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ K, IsSphereConnectedSum K₁ K₂ K ∧ c K = c K₁ + c K₂ := by
  obtain ⟨k₁, i₁⟩ := K₁.exists_isotopic_toSphere
  obtain ⟨k₂, i₂⟩ := K₂.exists_isotopic_toSphere
  obtain ⟨k, hk⟩ := exists_isConnectedSum k₁ k₂
  have hs : IsSphereConnectedSum K₁ K₂ k.toSphere :=
    ⟨k₁, k₂, k, i₁, i₂, Link.IsotopicB.refl _, hk⟩
  exact ⟨_, hs, h.map_connectedSum _ _ _ hs⟩

/-- **Homomorphisms out of the concordance group.**  A map `f` from the knots of the 3-sphere
to an abelian group that takes the same value on concordant knots and is additive under
connected sum factors through the class map by a unique homomorphism. -/
theorem existsUnique_addMonoidHom (h : IsConcordanceGroup G c) {A : Type*} [AddCommGroup A]
    (f : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A)
    (hf : ∀ K K', Concordant K K' → f K = f K')
    (hadd : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → f K = f K₁ + f K₂) :
    ∃! φ : G →+ A, ∀ K, φ (c K) = f K := by
  have hφ : ∀ K, f (h.surjective (c K)).choose = f K := fun K =>
    hf _ _ ((h.eq_iff_concordant _ _).1 (h.surjective (c K)).choose_spec)
  refine ⟨AddMonoidHom.mk' (fun g => f (h.surjective g).choose) fun g₁ g₂ => ?_, hφ, ?_⟩
  · obtain ⟨K, hK, e⟩ := h.exists_map_eq_add (h.surjective g₁).choose (h.surjective g₂).choose
    rw [(h.surjective g₁).choose_spec, (h.surjective g₂).choose_spec] at e
    rw [← e, hφ K]
    exact hadd _ _ _ hK
  · intro ψ hψ
    ext g
    obtain ⟨K, rfl⟩ := h.surjective g
    rw [hψ K]
    exact (hφ K).symm

/-- **The concordance group is unique.**  Two concordance groups are isomorphic by a unique
isomorphism that carries the class of each knot to its class. -/
theorem existsUnique_addEquiv (h : IsConcordanceGroup G c) {G' : Type*} [AddCommGroup G']
    {c' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G'}
    (h' : IsConcordanceGroup G' c') : ∃! e : G ≃+ G', ∀ K, e (c K) = c' K := by
  obtain ⟨φ, hφ, -⟩ := h.existsUnique_addMonoidHom c'
    (fun K K' hc => (h'.eq_iff_concordant K K').2 hc) h'.map_connectedSum
  obtain ⟨ψ, hψ, -⟩ := h'.existsUnique_addMonoidHom c
    (fun K K' hc => (h.eq_iff_concordant K K').2 hc) h.map_connectedSum
  refine ⟨AddMonoidHom.toAddEquiv φ ψ ?_ ?_, hφ, ?_⟩
  · ext g
    obtain ⟨K, rfl⟩ := h.surjective g
    simp [hφ, hψ]
  · ext g
    obtain ⟨K, rfl⟩ := h'.surjective g
    simp [hφ, hψ]
  · intro e he
    ext g
    obtain ⟨K, rfl⟩ := h.surjective g
    rw [he K]
    exact (hφ K).symm

/-- A concordance group stays one under an isomorphism of groups. -/
theorem comp_addEquiv (h : IsConcordanceGroup G c) {G' : Type*} [AddCommGroup G']
    (e : G ≃+ G') : IsConcordanceGroup G' fun K => e (c K) where
  surjective := e.surjective.comp h.surjective
  eq_iff_concordant K K' := e.apply_eq_iff_eq.trans (h.eq_iff_concordant K K')
  map_connectedSum K₁ K₂ K hK := by rw [h.map_connectedSum K₁ K₂ K hK, map_add]

end IsConcordanceGroup

end Knot
