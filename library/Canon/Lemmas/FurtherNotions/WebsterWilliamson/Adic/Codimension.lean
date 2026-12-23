import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport

/-!
# Codimensions in the space of a closed braid

The complement of an open substack of a closed braid is given near a general point by the vanishing
of the entries of some crossings and of some other functions. So its codimension is at most the
number of these functions.

## Main results

* `FurtherNotions.WebsterWilliamson.ringKrullDim_le_topologicalKrullDim_zeroLocus_add`: closed subsets
  of the spectrum of a domain.
* `FurtherNotions.WebsterWilliamson.ringKrullDim_coordinateRing`: the dimension of the space of a closed
  braid.
* `FurtherNotions.WebsterWilliamson.le_topologicalKrullDim_add`: the complement of an open substack.
-/

open WebsterWilliamson PrimeSpectrum

namespace FurtherNotions.WebsterWilliamson

/-- If a closed subset of the spectrum of a domain of finite type over a field is given by the
elements of a finite set `s` near one of its points, then its codimension is at most the number of
elements of `s`. -/
theorem ringKrullDim_le_topologicalKrullDim_zeroLocus_add (k : Type*) {A : Type*} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {I : Ideal A} {f : A}
    {s : Set A} (hs : s.Finite) (hf : ∀ P : Ideal A, P.IsPrime → f ∉ P → (I ≤ P ↔ s ⊆ P))
    {P : Ideal A} [P.IsPrime] (hP : I ≤ P) (hfP : f ∉ P) :
    ringKrullDim A ≤ topologicalKrullDim (zeroLocus (I : Set A)) + s.ncard := by
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (Ideal.span_le.2 ((hf P ‹_› hfP).1 hP))
  have := hQ.1.1
  have hQI : I ≤ Q := (hf Q ‹_› fun h ↦ hfP (hQP h)).2 (Ideal.span_le.1 hQ.1.2)
  rw [← Algebra.FiniteType.height_add_ringKrullDim_quotient k Q, add_comm]
  refine add_le_add ?_ (WithBot.coe_le_coe.2 (Ideal.height_le_card_of_mem_minimalPrimes_span hs hQ))
  rw [← topologicalKrullDim_eq_ringKrullDim]
  have h (x : PrimeSpectrum (A ⧸ Q)) : comap (Ideal.Quotient.mk Q) x ∈ zeroLocus I := fun a ha ↦ by
    change Ideal.Quotient.mk Q a ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hQI ha)]
    exact x.asIdeal.zero_mem
  exact ((isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk Q)
    Ideal.Quotient.mk_surjective).isInducing.codRestrict h).topologicalKrullDim_le

open QuotientStack braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

instance : IsDomain (CoordinateRing w k) := by
  obtain ⟨v, -, hv⟩ := exists_eval (w := w) (k := k) ∅
  exact IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hv (by rw [h, map_zero]))

/-- The dimension of the space of a closed braid. -/
theorem ringKrullDim_coordinateRing :
    ringKrullDim (CoordinateRing w k) = (w.length * (n + 2) + n : ℕ) := by
  obtain ⟨v, -, hv⟩ := exists_eval (w := w) (k := k) ∅
  have h := topologicalKrullDim_locus (A := CoordinateRing w k) hv Empty.elim ∅ (fun a ↦ a.elim)
  rw [Set.image_empty, Set.compl_empty, Nat.card_univ, card_place] at h
  rw [← topologicalKrullDim_eq_ringKrullDim, ← h]
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).symm.trans
    (congrArg (fun s : Set (PrimeSpectrum (CoordinateRing w k)) ↦ topologicalKrullDim s)
      (Set.eq_univ_of_forall fun P a ↦ a.elim).symm)

/-- A map to a field takes an ideal to the unit ideal if it does not vanish on it. -/
theorem map_eq_top_iff_not_le_ker {A L : Type*} [CommRing A] [Field L] (g : A →+* L)
    (I : Ideal A) : I.map g = ⊤ ↔ ¬ I ≤ RingHom.ker g := by
  rw [← Ideal.map_eq_bot_iff_le_ker]
  exact ⟨fun h h' ↦ bot_ne_top (h'.symm.trans h), (Ideal.eq_bot_or_top _).resolve_left⟩

/-- Every prime ideal is the kernel of a map to a field. -/
theorem exists_ker_eq (k : Type*) {A : Type} [CommRing k] [CommRing A] [Algebra k A] (P : Ideal A)
    [P.IsPrime] : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (g : A →ₐ[k] L),
      RingHom.ker g.toRingHom = P :=
  ⟨FractionRing (A ⧸ P), inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k (A ⧸ P) _).comp (Ideal.Quotient.mkₐ k P), Ideal.ext fun _ ↦
      (map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) _)).trans Ideal.Quotient.eq_zero_iff_mem⟩

/-- If the complement of an open substack of a closed braid is given by `r` functions and the
vanishing of the entries of the crossings in `J` near one of its points, then its dimension is at
least that of the space minus `r` and the number of elements of `J`. -/
theorem le_topologicalKrullDim_add {U : OpenPart (braidStack w k)} {J : Finset (Fin w.length)}
    {f : SemiInvariant (braidStack w k)} {r : ℕ} {c : Fin r → SemiInvariant (braidStack w k)}
    (hf : ¬ f.openPart.1 ≤ U.1)
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      IsUnit (f.value x) →
        (x ∈ U.1 A ↔ Ideal.span ((fun a ↦ entry a x) '' J ∪ Set.range fun i ↦ (c i).value x) = ⊤))
    {I : Ideal (CoordinateRing w k)} (hI : ∀ (B : Type) [CommRing B] [Algebra k B]
      (g : CoordinateRing w k →ₐ[k] B), mapPoint g (universalPoint w k) ∈ U.1 B ↔ I.map g = ⊤) :
    (w.length * (n + 2) + n : ℕ) ≤ topologicalKrullDim (zeroLocus (I : Set (CoordinateRing w k))) +
      (J.card + r : ℕ) := by
  let s : Set (CoordinateRing w k) := (fun a ↦ entry a (universalPoint w k)) '' J ∪
    Set.range fun i ↦ (c i).value (universalPoint w k)
  have hs : s.Finite := (J.finite_toSet.image _).union (Set.finite_range _)
  have hsJ : s.ncard ≤ J.card + r := by
    refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (Set.ncard_image_le J.finite_toSet).trans_eq (Set.ncard_coe_finset J)
    · rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)
  have key {L : Type} [Field L] [Algebra k L] (g : CoordinateRing w k →ₐ[k] L)
      (hg : g (f.value (universalPoint w k)) ≠ 0) :
      I ≤ RingHom.ker g.toRingHom ↔ s ⊆ RingHom.ker g.toRingHom := by
    have h := hU L (mapPoint g (universalPoint w k)) (by
      rw [← f.map_value]
      exact hg.isUnit)
    have h' : (Ideal.span s).map g =
        Ideal.span ((fun a ↦ entry a (mapPoint g (universalPoint w k))) '' J ∪
          Set.range fun i ↦ (c i).value (mapPoint g (universalPoint w k))) := by
      simp only [s, Ideal.map_span, Set.image_union, Set.image_image, ← Set.range_comp,
        Function.comp_def, SemiInvariant.map_value]
      rfl
    rw [hI, ← h'] at h
    rw [← not_iff_not, ← Ideal.span_le]
    exact (map_eq_top_iff_not_le_ker g.toRingHom I).symm.trans
      (h.trans (map_eq_top_iff_not_le_ker g.toRingHom _))
  -- a point outside
  obtain ⟨L, _, _, x, hx, hxU⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
      (x : (braidStack w k).Points L), IsUnit (f.value x) ∧ x ∉ U.1 L := by
    by_contra! h
    exact hf fun A _ _ x hx ↦ OpenPart.mem_of_forall_field fun L _ _ g ↦
      h L inferInstance inferInstance _ (OpenPart.map (U := f.openPart) g hx)
  obtain ⟨g, rfl, -⟩ := existsUnique_mapPoint x
  rw [← f.map_value] at hx
  have := RingHom.ker_isPrime g.toRingHom
  rw [← ringKrullDim_coordinateRing (k := k)]
  refine (ringKrullDim_le_topologicalKrullDim_zeroLocus_add k hs (fun P hP hfP ↦ ?_) (I := I)
    (f := f.value (universalPoint w k)) (P := RingHom.ker g.toRingHom) ?_ hx.ne_zero).trans ?_
  · obtain ⟨L, _, _, g, rfl⟩ := exists_ker_eq k P
    exact key g hfP
  · by_contra h
    exact hxU ((hI _ _).2 ((map_eq_top_iff_not_le_ker g.toRingHom I).2 h))
  · gcongr

end FurtherNotions.WebsterWilliamson
