/-
Chains that represent the same class of link homology.
-/
import Canon.Lemmas.KhovanovRozansky.ChainClasses
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homologous chains of a link diagram

The homology of a link is that of the complex of the cohomology spaces of the factorizations.  So
two cycles represent one class exactly when they differ by a boundary of the factorizations and the
image of a cycle under the differential of the complex.

## Main result

* `KhovanovRozansky.represents_iff_homologous`
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {n : ℕ} {X : Σ P : Diagram.PD, P.Orientation} {ε : ZMod 2} {i j : ℤ}

/-- The inclusion of the part of one parity is injective. -/
private theorem parityInclusion_injective (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation) (i j : ℤ)
    (ε : ZMod 2) : Function.Injective (parityInclusion n X i j ε) :=
  match ε with
  | ⟨0, _⟩ => LinearMap.inl_injective
  | ⟨1, _⟩ => LinearMap.inr_injective

/-- A cycle that represents zero is the sum of a boundary of the factorizations and of the image of
a cycle. -/
private theorem exists_eq_of_represents_zero {v : (minimalMarking X).Chain n}
    (hv : (minimalMarking X).IsInDegree n i v) (h : Represents n X ε i j v 0) :
    ∃ x w, (minimalMarking X).HasTridegree n ε (i - 1) j w ∧
      (minimalMarking X).factorDifferential n w = 0 ∧
      v = (minimalMarking X).factorDifferential n x + (minimalMarking X).edgeDifferential n w := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by ring⟩
  obtain ⟨hx, c, hc, h0⟩ := h
  have hc0 : ((linkComplex n X.1 X.2 ε j).homologyπ (k + 1)).hom c = 0 :=
    parityInclusion_injective n X (k + 1) j ε (h0.trans (map_zero _).symm)
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
      ((linkComplex n X.1 X.2 ε j).toCycles_comp_homologyπ k (k + 1)))
      ((linkComplex n X.1 X.2 ε j).homologyIsCokernel k (k + 1) (by simp)))
  obtain ⟨y, rfl⟩ := hex c hc0
  obtain ⟨⟨u, hu⟩, rfl⟩ := GradedFactorization.cohomologyClass_surjective (linkTerm n X k) ε j y
  obtain ⟨w, hw, rfl⟩ := (linkCoordinates_bijOn n X k).surjOn (Set.mem_univ u)
  have hd : (minimalMarking X).factorDifferential n w = 0 := by
    refine (linkCoordinates_bijOn n X k).injOn
      (LinkMarking.IsInDegree.factorDifferential _ _ hw) (fun γ hγ => absurd rfl hγ) ?_
    rw [linkCoordinates_factorDifferential, linkCoordinates_zero]
    exact hu.1
  have h1 : (linkTerm n X (k + 1)).cohomologyClass ε j ⟨linkCoordinates n X (k + 1) v, hx⟩ =
      (linkTerm n X (k + 1)).cohomologyClass ε j
        ⟨linkCoordinates n X (k + 1) ((minimalMarking X).edgeDifferential n w), by
          rw [linkCoordinates_edgeDifferential]
          exact GradedFactorization.reduce_mem_cocycles (linkTermMap n X k) ε j _ hu⟩ := by
    refine hc.symm.trans (Eq.trans ?_ ((linkComplex_d_cohomologyClass ε k j ⟨_, hu⟩).trans
      (congrArg _ (Subtype.ext (linkCoordinates_edgeDifferential n X k w).symm))))
    exact congrArg (fun f => f.hom ((linkTerm n X k).cohomologyClass ε j ⟨_, hu⟩))
      ((linkComplex n X.1 X.2 ε j).toCycles_i k (k + 1))
  rw [← sub_eq_zero, ← map_sub, GradedFactorization.cohomologyClass_eq_zero_iff] at h1
  obtain ⟨t, ht⟩ := h1
  obtain ⟨x, hx', rfl⟩ := (linkCoordinates_bijOn n X (k + 1)).surjOn (Set.mem_univ t)
  rw [add_sub_cancel_right]
  refine ⟨x, w, hasTridegree_of_linkCoordinates hw hu.2, hd,
    (linkCoordinates_bijOn n X (k + 1)).injOn hv (fun γ hγ => ?_) ?_⟩
  · by_cases h : (minimalMarking X).factorDifferential n x γ = 0
    · exact LinkMarking.IsInDegree.edgeDifferential _ _ hw γ fun h' =>
        hγ (by rw [Finsupp.add_apply, h, h', add_zero])
    · exact LinkMarking.IsInDegree.factorDifferential _ _ hx' γ h
  · rw [linkCoordinates_add, linkCoordinates_factorDifferential, ht]
    exact (sub_add_cancel _ _).symm

/-- **Homologous chains.**  Let the cycle `v'` represent the class `z`.  A cycle `v` represents `z`
exactly when `v - v'` is the sum of a boundary of the factorizations and of the image, under the
differential of the complex, of a cycle of the factorizations. -/
theorem represents_iff_homologous {v v' : (minimalMarking X).Chain n}
    {z : linkHomology n X.1 X.2 i j} (hv : (minimalMarking X).IsCycle n ε i j v)
    (hv' : (minimalMarking X).IsCycle n ε i j v') (hz : Represents n X ε i j v' z) :
    Represents n X ε i j v z ↔ ∃ x w, (minimalMarking X).HasTridegree n ε (i - 1) j w ∧
      (minimalMarking X).factorDifferential n w = 0 ∧ v - v' =
        (minimalMarking X).factorDifferential n x + (minimalMarking X).edgeDifferential n w := by
  have hsub : (minimalMarking X).HasTridegree n ε i j (v - v') := fun γ a ha => by
    by_cases h : a ∈ (v γ).support
    · exact hv.1 γ a h
    · refine hv'.1 γ a ?_
      rw [MvPolynomial.notMem_support_iff] at h
      rwa [MvPolynomial.mem_support_iff, Finsupp.sub_apply, MvPolynomial.coeff_sub, h, zero_sub,
        neg_ne_zero, ← MvPolynomial.mem_support_iff] at ha
  constructor
  · intro h
    refine exists_eq_of_represents_zero hsub.isInDegree ?_
    have := h.add (hz.smul (-1))
    rwa [neg_smul, neg_smul, one_smul, one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self]
      at this
  · rintro ⟨x, w, hw, hwd, e⟩
    have := hz.add (represents_zero_of_eq hsub (by rw [map_sub, hv.2.1, hv'.2.1, sub_zero]) hw hwd e)
    rwa [add_zero, add_sub_cancel] at this

end KhovanovRozansky
