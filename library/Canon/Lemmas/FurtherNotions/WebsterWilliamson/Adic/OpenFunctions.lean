import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport

/-!
# Open substacks of a closed braid and semi-invariant functions

Every open substack of the quotient stack of a closed braid is the union of finitely many open
substacks where a semi-invariant function is invertible.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_openPart`: the open substack of several functions.
* `FurtherNotions.WebsterWilliamson.exists_list_semiInvariant`: the functions of an open substack.
-/

open MvPolynomial WebsterWilliamson QuotientStack braidStack

namespace FurtherNotions.WebsterWilliamson

/-- The points where several semi-invariant functions generate the unit ideal form an open
substack. -/
theorem exists_openPart {k : Type} [CommRing k] {S : QuotientStack k} (Z : Set (SemiInvariant S)) :
    ∃ U : OpenPart S, ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A ↔ Ideal.span ((fun c ↦ c.value x) '' Z) = ⊤ := by
  let I (A : Type) [CommRing A] [Algebra k A] (x : S.Points A) : Ideal A :=
    Ideal.span ((fun c ↦ c.value x) '' Z)
  refine ⟨⟨fun A _ _ ↦
      ⟨{x | I A x = ⊤}, fun g x h ↦ top_le_iff.1 (h.ge.trans (Ideal.span_le.2 ?_))⟩,
    fun A _ _ x ↦ ⟨I A x, fun B _ _ f ↦ .of_eq (congrArg (· = ⊤) ?_)⟩⟩, fun _ _ _ _ ↦ .rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact Ideal.mem_of_dvd _ (c.associated_value_smul g x).dvd
      (Ideal.subset_span (Set.mem_image_of_mem _ hc))
  · simp only [I, Ideal.map_span, Set.image_image, SemiInvariant.map_value]

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

/-- An open substack of a closed braid consists of the points where finitely many semi-invariant
functions generate the unit ideal. -/
theorem exists_list_semiInvariant (U : OpenPart (braidStack w k)) :
    ∃ l : List (SemiInvariant (braidStack w k)), ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : (braidStack w k).Points A),
        x ∈ U.1 A ↔ Ideal.span ((fun c ↦ c.value x) '' {c | c ∈ l}) = ⊤ := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (complementIdeal U)
  let T : Set (SemiInvariant (braidStack w k)) := ⋃ p ∈ s, (fun m ↦ homogeneousFunction
    (weightedHomogeneousComponent_isWeightedHomogeneous (w := placeWeight) m p)) ''
      Function.support fun m ↦ weightedHomogeneousComponent placeWeight m p
  have hT : T.Finite := s.finite_toSet.biUnion fun p _ ↦
    (weightedHomogeneousComponent_finsupp (w := placeWeight) p).image _
  refine ⟨hT.toFinset.toList, fun A _ _ x ↦ ?_⟩
  have h : {c | c ∈ hT.toFinset.toList} = T := Set.ext fun c ↦ by simp
  rw [h, mem_iff_map_complementIdeal_eq_top]
  refine .of_eq (congrArg (· = ⊤) (le_antisymm ?_ (Ideal.span_le.2 ?_)))
  · rw [← hs, Ideal.submodule_span_eq, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨p, hp, rfl⟩
    have h' := finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := placeWeight) p)
    rw [sum_weightedHomogeneousComponent] at h'
    rw [h', map_sum]
    exact Ideal.sum_mem _ fun m hm ↦ Ideal.subset_span ⟨_, Set.mem_biUnion hp
      ⟨m, (Set.Finite.mem_toFinset _).1 hm, rfl⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    simp only [T, Set.mem_iUnion] at hc
    obtain ⟨p, hp, m, -, rfl⟩ := hc
    exact Ideal.mem_map_of_mem _ (weightedHomogeneousComponent_mem_complementIdeal
      (hs ▸ Submodule.subset_span hp) m)

end FurtherNotions.WebsterWilliamson
