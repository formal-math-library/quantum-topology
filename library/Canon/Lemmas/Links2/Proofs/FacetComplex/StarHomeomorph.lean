/-
The homeomorphism of a starring and that of a stellar subdivision.
-/
import Canon.Lemmas.Links2.Proofs.FacetComplex.Star
import Canon.Lemmas.Links2.SimplicialRealization
import Canon.Published2.StellarMove.Homeomorph

/-!
# The homeomorphism of a starring

The realisation of a list of facets in the proofs is a set of weight functions on the natural
numbers.  It is homeomorphic to the official geometric realisation of the complex with these facets,
by the map that keeps all weights.  Starring a face at a new vertex gives a homeomorphism of the
realisations: the new vertex is placed at any point of the open face.  If this point is the
barycentre, it is the official homeomorphism of the stellar subdivision; for another point, the
image of a point `y` is translated along the face by a multiple of the weight of `y` at the new
vertex.

## Main results

* `Published2.Links.FacetComplex.realizationHomeomorph`: the realisations agree.
* `Published2.Links.FacetComplex.isCanonicalHomeomorph_starHomeo`: the homeomorphisms agree.
* `Published2.Links.FacetComplex.weights_starHomeo`: the homeomorphisms for the other points.
-/

noncomputable section

open Canon.FacetComplex Convexity

namespace Published2.Links.FacetComplex

variable {N : ℕ} {L : List ℕ} {K : PreAbstractSimplicialComplex ℕ}

/-- A vertex of a facet below `2 ^ N` is less than `N`. -/
theorem lt_of_testBit {t i : ℕ} (ht : t < 2 ^ N) (hi : t.testBit i) : i < N :=
  lt_of_not_ge fun h => by
    simp [Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right two_pos h))] at hi

/-- The points of the official realisation of the complex with the facets `L` as weight functions.
The vertices are less than `N`. -/
def realizationEquiv (hK : K = complexOf L) (hL : ∀ t ∈ L, t < 2 ^ N) :
    SimplicialRealization K ≃ realization N L where
  toFun x := ⟨x.1.weights, by
    subst hK
    obtain ⟨-, t, ht, h⟩ := x.2
    have hr : x.1.weights.support ⊆ Finset.range N := fun i hi =>
      Finset.mem_range.2 (lt_of_testBit (hL t ht) (h i hi))
    refine ⟨t, ht, x.1.nonneg, fun i hi => ?_, ?_⟩
    · exact Finsupp.notMem_support_iff.1 fun hi' => hi ⟨Finset.mem_range.1 (hr hi'), h i hi'⟩
    · rw [← x.1.total]
      exact (Finsupp.sum_of_support_subset _ hr (fun _ r => r) fun _ _ => rfl).symm⟩
  invFun y := ⟨⟨Finsupp.onFinset (Finset.range N) y.1 fun i hi => by
      obtain ⟨t, -, h⟩ := y.2
      by_contra hi'
      exact hi (h.2.1 i fun hh => hi' (Finset.mem_range.2 hh.1)), by
      obtain ⟨t, -, h⟩ := y.2
      exact h.1, by
      obtain ⟨t, -, h⟩ := y.2
      rw [Finsupp.onFinset_sum _ fun _ => rfl]
      exact h.2.2⟩, by
    rw [hK]
    obtain ⟨t, ht, h⟩ := y.2
    refine ⟨StdSimplex.support_weights_nonempty _, t, ht, fun i hi => ?_⟩
    by_contra hi'
    exact Finsupp.mem_support_iff.1 hi (h.2.1 i fun hh => hi' hh.2)⟩
  left_inv x := Subtype.ext (StdSimplex.ext (Finsupp.ext fun _ => rfl))
  right_inv y := rfl

/-- **Realisations agree.**  The official geometric realisation of the complex with the facets `L`,
whose vertices are less than `N`, is homeomorphic to the realisation of the proofs, by the map that
keeps the weights of all vertices. -/
def realizationHomeomorph (hK : K = complexOf L) (hL : ∀ t ∈ L, t < 2 ^ N) :
    SimplicialRealization K ≃ₜ realization N L :=
  have hf : K.faces.Finite := by
    refine (Finset.range N).powerset.finite_toSet.subset fun s hs => Finset.mem_powerset.2 ?_
    subst hK
    obtain ⟨-, t, ht, h⟩ := hs
    exact fun i hi => Finset.mem_range.2 (lt_of_testBit (hL t ht) (h i hi))
  have : CompactSpace (SimplicialRealization K) := SimplicialRealization.compactSpace hf
  Continuous.homeoOfEquivCompactToT2 (f := realizationEquiv hK hL)
    (Continuous.subtype_mk (continuous_pi SimplicialRealization.continuous_weights) _)

/-- The homeomorphism keeps the weights. -/
theorem coe_realizationHomeomorph (hK : K = complexOf L) (hL : ∀ t ∈ L, t < 2 ^ N)
    (x : SimplicialRealization K) (i : ℕ) :
    (realizationHomeomorph hK hL x : ℕ → ℝ) i = x.1.weights i :=
  rfl

/-- The inverse homeomorphism keeps the weights. -/
theorem weights_realizationHomeomorph_symm (hK : K = complexOf L) (hL : ∀ t ∈ L, t < 2 ^ N)
    (y : realization N L) (i : ℕ) :
    ((realizationHomeomorph hK hL).symm y).1.weights i = (y : ℕ → ℝ) i := by
  rw [← coe_realizationHomeomorph hK hL, Homeomorph.apply_symm_apply]

variable {w : ℕ} {σ : List ℕ} {c : ℕ → ℝ}

/-- The facets of a starred list have their vertices below `N` too. -/
theorem lt_of_mem_star (h : IsStarring N w σ c L) (hL : ∀ t ∈ L, t < 2 ^ N) :
    ∀ t ∈ star w σ L, t < 2 ^ N := by
  intro u hu
  obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨-, rfl⟩⟩ := mem_star.1 hu
  · exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow (hL t ht)
      (Nat.pow_lt_pow_right one_lt_two (h.lt_of_mem i hi))) (Nat.pow_lt_pow_right one_lt_two h.lt)
  · exact hL _ ht

/-- **The homeomorphisms agree.**  Let the face with the vertices `σ` be starred at its barycentre,
which has the same weight `c i` at all vertices `i` of `σ`.  Then the homeomorphism of the proofs is
the canonical homeomorphism of the stellar subdivision, between the official realisations. -/
theorem isCanonicalHomeomorph_starHomeo (h : IsStarring N w σ c L) (hL : ∀ t ∈ L, t < 2 ^ N)
    (hc : ∀ i ∈ σ, c i = 1 / σ.toFinset.card) :
    StellarMove.IsCanonicalHomeomorph (K := complexOf L) (s := σ.toFinset) (a := w)
      (((realizationHomeomorph (complexOf_star w σ L).symm (lt_of_mem_star h hL)).trans
        (starHomeo h)).trans (realizationHomeomorph rfl hL).symm) := by
  intro y v
  rw [Homeomorph.trans_apply, weights_realizationHomeomorph_symm, Homeomorph.trans_apply,
    coe_starHomeo]
  simp only [starMap, coe_realizationHomeomorph]
  congr 1
  by_cases hv : v ∈ σ
  · rw [if_pos (List.mem_toFinset.2 hv), hc v hv, mul_one_div]
  · rw [if_neg fun hv' => hv (List.mem_toFinset.1 hv'), h.eq_zero v hv, mul_zero]

/-- **Other points of the face.**  Let the face with the vertices `σ` be starred at the point of it
with the weights `c`, and let `H` be the canonical homeomorphism of the stellar subdivision.  The
homeomorphism of the proofs sends `y` to the point `H y`, translated by the vector from the
barycentre of the face to the point `c`, times the weight of `y` at the new vertex. -/
theorem weights_starHomeo (h : IsStarring N w σ c L) (hL : ∀ t ∈ L, t < 2 ^ N)
    {H : SimplicialRealization ((complexOf L).stellarSubdivisionB σ.toFinset w) ≃ₜ
      SimplicialRealization (complexOf L)} (hH : StellarMove.IsCanonicalHomeomorph H)
    (y : SimplicialRealization ((complexOf L).stellarSubdivisionB σ.toFinset w)) (v : ℕ) :
    ((((realizationHomeomorph (complexOf_star w σ L).symm (lt_of_mem_star h hL)).trans
        (starHomeo h)).trans (realizationHomeomorph rfl hL).symm) y).1.weights v =
      (H y).1.weights v +
        y.1.weights w * (c v - if v ∈ σ then (1 / σ.toFinset.card : ℝ) else 0) := by
  rw [Homeomorph.trans_apply, weights_realizationHomeomorph_symm, Homeomorph.trans_apply,
    coe_starHomeo, hH]
  simp only [starMap, coe_realizationHomeomorph, List.mem_toFinset]
  split_ifs <;> ring

end Published2.Links.FacetComplex
