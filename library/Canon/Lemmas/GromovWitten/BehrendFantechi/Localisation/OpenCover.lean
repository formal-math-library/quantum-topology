/-
Classes on a space with an open cover on whose overlaps a class vanishes.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.CoverProduct
import Canon.Lemmas.SingularCohomology.MayerVietoris
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing

/-!
# Localisation at a class that vanishes on the overlaps of a cover

Let a class `t` of even degree vanish on an open set `W` of a space `X`.  Let open sets `U i` cover
the rest of `X`, and let `W` contain the points that lie in two of them.  After the localisation at
`t` the cohomology of `X` is the product of those of the sets `U i`.

## Main results

* `GromovWitten.mul_pow_eq_zero_of_restrictClass`: a class that vanishes on the sets `U i` is killed
  by a power of `t`.
* `GromovWitten.exists_restrictClass_eq_mul`: classes of the sets `U i`, multiplied by `t`, are the
  restrictions of one class of `X`.
-/

open Set AlgebraicTopology StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {X ι : Type} {U : ι → Set X} {W : Set X}

/-- The union of `W` with all sets of a family but one. -/
private def others (U : ι → Set X) (W : Set X) (i : ι) : Set X :=
  W ∪ ⋃ k ∈ ({i} : Set ι)ᶜ, U k

private theorem union_others (hUW : W ∪ ⋃ i, U i = univ) (i : ι) : U i ∪ others U W i = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases hUW.superset (mem_univ x) with hx | hx
  · exact .inr (.inl hx)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    by_cases h : k = i
    · exact .inl (h ▸ hk)
    · exact .inr (.inr (mem_biUnion (show k ∈ ({i} : Set ι)ᶜ from h) hk))

private theorem inter_others_subset (h : ∀ i k, i ≠ k → U i ∩ U k ⊆ W) (i : ι) :
    U i ∩ others U W i ⊆ W := by
  rintro x ⟨hx, hx' | hx'⟩
  · exact hx'
  · obtain ⟨k, hk, hx'⟩ := mem_iUnion₂.1 hx'
    exact h i k (Ne.symm hk) ⟨hx, hx'⟩

private theorem subset_others {i k : ι} (h : i ≠ k) : U i ⊆ others U W k :=
  (subset_biUnion_of_mem (show i ∈ ({k} : Set ι)ᶜ from h)).trans subset_union_right

variable [TopologicalSpace X]

private theorem isOpen_others (hU : ∀ i, IsOpen (U i)) (hW : IsOpen W) (i : ι) :
    IsOpen (others U W i) :=
  hW.union (isOpen_biUnion fun k _ => hU k)

/-- The restriction of classes to a subset. -/
abbrev restrictClass (S : Set X) : ComplexCohomology X →ₐ[ℂ] ComplexCohomology S :=
  ComplexCohomology.pullback ((ContinuousMap.id X).restrict S)

theorem restrictClass_eq_zero_of_subset {S T : Set X} (h : S ⊆ T) {x : ComplexCohomology X}
    (hx : restrictClass T x = 0) : restrictClass S x = 0 :=
  (singularCohomologyRingMap_map ℂ ((ContinuousMap.id X).restrict T) (inclusionMap h) x).symm.trans
    ((congrArg _ hx).trans (map_zero _))

/-- **Extension by zero**: a class of an open set that vanishes on the overlap with another one. -/
theorem exists_restrictClass_eq {S T : Set X} (hS : IsOpen S) (hT : IsOpen T)
    (hST : S ∪ T = univ) (a : ComplexCohomology S)
    (ha : ComplexCohomology.pullback (inclusionMap (inter_subset_left : S ∩ T ⊆ S)) a = 0) :
    ∃ c : ComplexCohomology X, restrictClass S c = a ∧ restrictClass T c = 0 := by
  have h (k : ℕ) : ∃ c : singularCohomologyB ℂ X ℂ k,
      singularCohomologyB.map ℂ ℂ k (subsetInclusion S) c = a k ∧
        singularCohomologyB.map ℂ ℂ k (subsetInclusion T) c = 0 :=
    singularCohomologyB.exists_map_eq_of_openCover hS hT hST (a k) 0 (by
      rw [← ComplexCohomology.pullback_apply, ha, map_zero]
      rfl)
  choose c hc hc' using h
  classical
  refine ⟨∑ k ∈ DFinsupp.support a, ComplexCohomology.of k (c k), ?_, ?_⟩
  · rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (DirectSum.sum_support_of a)
    exact (singularCohomologyRingMap_of _ _ _ _).trans (congrArg _ (hc k))
  · rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (singularCohomologyRingMap_of _ _ _ _).trans ((congrArg _ (hc' k)).trans (map_zero _))

variable [Fintype ι]

/-- **Classes of the sets, multiplied by `t`,** are the restrictions of one class. -/
theorem exists_restrictClass_eq_mul (hU : ∀ i, IsOpen (U i)) (hW : IsOpen W)
    (hUW : W ∪ ⋃ i, U i = univ) (h : ∀ i k, i ≠ k → U i ∩ U k ⊆ W) {t : ComplexCohomology X}
    (ht : restrictClass W t = 0) (y : ∀ i, ComplexCohomology (U i)) :
    ∃ x, ∀ i, restrictClass (U i) x = y i * restrictClass (U i) t := by
  have key (i : ι) := exists_restrictClass_eq (hU i) (isOpen_others hU hW i) (union_others hUW i)
    (y i * restrictClass (U i) t) (by
      rw [map_mul]
      refine mul_eq_zero_of_right _ ?_
      exact (singularCohomologyRingMap_map ℂ _ _ _).trans
        (restrictClass_eq_zero_of_subset (inter_others_subset h i) ht))
  choose c hc hc' using key
  refine ⟨∑ i, c i, fun i => ?_⟩
  rw [map_sum]
  refine (Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ i) h).trans
    (hc i)
  exact restrictClass_eq_zero_of_subset (subset_others hk.symm) (hc' k)

/-- **A class that vanishes on the sets** is killed by a power of `t`. -/
theorem mul_pow_eq_zero_of_restrictClass (hU : ∀ i, IsOpen (U i)) (hW : IsOpen W)
    (hUW : W ∪ ⋃ i, U i = univ) (h : ∀ i k, i ≠ k → U i ∩ U k ⊆ W) {p : ℕ} (hp : Even p)
    {t x : ComplexCohomology X} (htp : IsPureDegree p t) (ht : restrictClass W t = 0)
    (hx : ∀ i, restrictClass (U i) x = 0) : x * t ^ (Fintype.card ι + 1) = 0 := by
  obtain ⟨t, rfl⟩ := htp
  have hof (S : Set X) (e : singularCohomologyB ℂ X ℂ p) :
      restrictClass S (ComplexCohomology.of p e) =
        ComplexCohomology.of p (singularCohomologyB.map ℂ ℂ p (subsetInclusion S) e) :=
    singularCohomologyRingMap_of _ _ _ _
  have hof0 {S : Set X} {e : singularCohomologyB ℂ X ℂ p}
      (h : restrictClass S (ComplexCohomology.of p e) = 0) :
      singularCohomologyB.map ℂ ℂ p (subsetInclusion S) e = 0 :=
    (map_eq_zero_iff _ (DirectSum.of_injective p)).1 ((hof S e).symm.trans h)
  have key (i : ι) := singularCohomologyB.exists_map_eq_of_openCover (hU i)
    (isOpen_others hU hW i) (union_others hUW i)
    (singularCohomologyB.map ℂ ℂ p (subsetInclusion (U i)) t) 0 (by
      rw [map_zero, singularCohomologyB.map_map]
      exact hof0 (restrictClass_eq_zero_of_subset (inter_others_subset h i) ht))
  choose e he he' using key
  have h1 (i : ι) : restrictClass (U i) (ComplexCohomology.of p (e i)) =
      restrictClass (U i) (ComplexCohomology.of p t) := by rw [hof, hof, he]
  have h2 (i : ι) : restrictClass (others U W i) (ComplexCohomology.of p (e i)) = 0 := by
    rw [hof, he', map_zero]
  have h3 : restrictClass W (ComplexCohomology.of p (t - ∑ i, e i)) = 0 := by
    rw [map_sub, map_sum, map_sub, map_sum, ht, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ => restrictClass_eq_zero_of_subset subset_union_left (h2 i)
  have h4 (i : ι) : restrictClass (U i) (ComplexCohomology.of p (t - ∑ i, e i)) = 0 := by
    rw [map_sub, map_sum, map_sub, map_sum, sub_eq_zero, ← h1]
    exact (Finset.sum_eq_single i (fun k _ hk => restrictClass_eq_zero_of_subset
      (subset_others hk.symm) (h2 k)) fun h => absurd (Finset.mem_univ i) h).symm
  have hz : ComplexCohomology.of p (t - ∑ i, e i) ^ (Fintype.card ι + 1) = 0 := by
    have hz {S : Set X} (hS : restrictClass S (ComplexCohomology.of p (t - ∑ i, e i)) = 0) :
        ∃ c, relativeCohomology.forget ℂ X ℂ S p c = t - ∑ i, e i := by
      obtain ⟨φ, hφ, hS⟩ := ComplexCohomology.exists_rep_isVanishingOn (hof0 hS)
      exact ⟨Submodule.Quotient.mk ⟨φ.1, mem_relativeCochains_iff_isVanishingOn.2 hS, φ.2⟩, hφ⟩
    refine FurtherNotions.ChernClass.pow_eq_zero_of_iUnion_eq_univ
      (S := Fin.cases W fun j => U ((Fintype.equivFin ι).symm j)) (Fin.cases hW fun j => hU _)
      (eq_univ_of_forall fun y => mem_iUnion.2 ?_) (Fin.cases (hz h3) fun j => hz (h4 _))
    refine (hUW.superset (mem_univ y)).elim (fun hy => ⟨0, hy⟩) fun hy => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨(Fintype.equivFin ι i).succ, by simpa using hi⟩
  have hx' (i : ι) : x * ComplexCohomology.of p (e i) = 0 :=
    ComplexCohomology.mul_eq_zero_of_cover (hU i) (isOpen_others hU hW i) (union_others hUW i)
      (hx i) (h2 i)
  have hxt : x * ComplexCohomology.of p t = x * ComplexCohomology.of p (t - ∑ i, e i) := by
    rw [map_sub, map_sum, mul_sub, Finset.mul_sum, Finset.sum_eq_zero fun i _ => hx' i, sub_zero]
  have hpow (n : ℕ) : x * ComplexCohomology.of p t ^ n =
      x * ComplexCohomology.of p (t - ∑ i, e i) ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc,
        ← ((isEvenClass_of_isPureDegree hp ⟨t, rfl⟩).commute _).eq, ← mul_assoc, hxt, mul_assoc,
        ← pow_succ']
  rw [hpow, hz, mul_zero]

end GromovWitten
