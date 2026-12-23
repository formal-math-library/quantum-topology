/-
Integrals over fixed loci as values of elements of the field of the equivariant parameters.
-/
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex

/-!
# Integrals over fixed loci and the equivariant parameters

The weights of a torus lie in a field `K` over `ℚ`, as `ℚ(s₁, s₂)`.  The integrals over the fixed
loci are then the values of elements of `K` at all points of the parameters with coordinates in `ℂ`
that are homomorphisms `K → ℂ`.

## Main results

* `FurtherNotions.FixedLocus.map_coverClass`: homomorphisms and the factors of the lines.
* `FurtherNotions.FixedLocus.map_markedVertexContribution`: homomorphisms and the vertices.
* `FurtherNotions.FixedLocus.exists_map_eq_integral`: the element of `K`.
-/

open Finset FurtherTheory GromovWitten StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherNotions.FixedLocus

open StableNodalCurve (Moduli)

variable {K L : Type*} [Field K] [Field L]

section Cover

/-- **A homomorphism carries the factor of a cover** to that of the images of the weights. -/
theorem map_coverClass (φ : K →+* L) {r : ℕ} (t : K) (a : Fin r → K) (l : Fin r → ℤ) (d : ℕ) :
    φ (coverClass t a l d) = coverClass (φ t) (fun i => φ (a i)) l d := by
  classical
  have h (i : Fin r) (k : ℤ) : φ (a i) - k * (φ t / d) = φ (a i - k * (t / d)) := by
    rw [map_sub, map_mul, map_div₀, map_intCast, map_natCast]
  simp only [coverClass_eq_prod, h, ne_eq, map_eq_zero, map_prod, map_div₀]

/-- **A homomorphism carries the contribution of an edge** to that of the images. -/
theorem map_edgeContribution (φ : K →+* L) (t a₁ a₂ : K) (l₁ l₂ : ℤ) (d : ℕ) :
    φ (edgeContribution t a₁ a₂ l₁ l₂ d) = edgeContribution (φ t) (φ a₁) (φ a₂) l₁ l₂ d := by
  simp only [edgeContribution, lineBundleFactor, apply_ite φ, map_mul, map_div₀, map_inv₀, map_pow,
    map_neg, map_one, map_natCast, map_prod, map_sub, map_add]

end Cover

section Vertex

variable [Algebra ℚ K] [Algebra ℚ L]

/-- **A field homomorphism carries a vertex** with marked points to that of the images. -/
theorem map_markedVertexContribution (φ : K →+* L) (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K)
    (a : Multiset ℕ) : φ (markedVertexContribution g w z a) =
      markedVertexContribution g (fun i => φ (w i)) (fun j => φ (z j)) a := by
  by_cases h : a = 0
  · rw [h, map_vertex]
  · unfold markedVertexContribution
    rw [if_neg h, if_neg h]
    split_ifs <;>
      simp [map_prod, map_sum, map_zpow₀, map_hodgeIntegral, map_dualHodgePolynomial]

/-- A node that is smoothed with the weight zero has no inverse Euler class. -/
theorem vertexClass_eq_zero {r g : ℕ} (w : Fin r → ℂ) {z : List ℂ} (hz : 0 ∈ z) {a : List ℕ}
    (h : 2 < 2 * g + z.length + a.length) : vertexClass g w z a = 0 := by
  obtain ⟨j, hj, h0⟩ := List.mem_iff_getElem.1 hz
  rcases subsingleton_or_nontrivial (vertexRing g z a) with _ | _
  · exact Subsingleton.elim _ _
  have hn : IsNilpotent (psi g z a j) := by
    rw [psi]
    split_ifs
    · exact ⟨_, Subtype.ext (DeligneMumford.psi_pow_eq_zero _ (Nat.lt_succ_self _))⟩
    · exact IsNilpotent.zero
  rw [vertexClass, curveClass, if_pos h, prod_eq_zero (mem_univ ⟨j, hj⟩), mul_zero, zero_mul]
  refine Ring.inverse_non_unit _ fun hu => hn.neg.not_isUnit ?_
  rwa [Fin.getElem_fin, h0, map_zero, zero_sub] at hu

/-- The integral over the space of a vertex is the value of an element of the field of the
weights. -/
theorem exists_map_eq_integral_vertexClass (g : ℕ) (w : Fin 3 → K) (z : List K) (a : List ℕ) :
    ∃ x : K, ∀ φ : K →+* ℂ, φ x = DeligneMumford.integral g (numPoints g (z.map φ).length a.length)
      (vertexClass g (fun i => φ (w i)) (z.map φ) a).1 := by
  by_cases hz : 0 ∈ z
  · by_cases h : 2 < 2 * g + z.length + a.length
    · refine ⟨0, fun φ => ?_⟩
      rw [vertexClass_eq_zero _ (List.mem_map.2 ⟨0, hz, map_zero φ⟩) (by rwa [List.length_map]),
        ZeroMemClass.coe_zero, map_zero, map_zero]
    · obtain rfl : g = 0 := by have := List.length_pos_of_mem hz; omega
      refine ⟨(∏ t, w t) ^ (z.length - 1 : ℤ) * (if z.length + a.length = 1 then z.sum
        else if z.length = 1 then 1 else z.sum⁻¹) * ∏ j : Fin a.length, (-z.sum) ^ a[j],
        fun φ => ?_⟩
      rw [integral_vertexClass_point _ (by simpa using List.ne_nil_of_mem hz)
        (by rwa [List.length_map])]
      simp only [map_mul, map_zpow₀, map_prod, map_pow, map_neg, apply_ite φ, map_inv₀, map_one,
        map_list_sum, List.length_map]
  · have hc : ∀ {m n : ℕ} (h : m = n) (w : Fin 3 → ℂ) (u : Fin n → ℂ),
        markedVertexContribution g w (fun j : Fin m => u (Fin.cast h j)) a =
          markedVertexContribution g w u a := by
      rintro _ _ rfl _ _
      rfl
    refine ⟨markedVertexContribution g w (fun j : Fin z.length => z[j]) a, fun φ => ?_⟩
    rw [integral_vertexClass _ (by rintro _ hx rfl; exact hz (by simpa using hx)),
      map_markedVertexContribution, ← hc (List.length_map φ)]
    simp

omit [Algebra ℚ K] [Algebra ℚ L] in
/-- A homomorphism carries the weights of the tangent lines at a vertex to those of the images. -/
theorem map_branches (φ : K →+* L) {V E r : ℕ} (w : Fin V → Fin r → K)
    (ends : Fin E → Bool → Fin V × Fin r) (d : Fin E → ℕ) (x : Fin V → List K) (i : Fin V) :
    (branches w ends d x i).map φ =
      branches (fun i t => φ (w i t)) ends d (fun i => (x i).map φ) i := by
  simp only [branches, List.map_append, List.map_map, Function.comp_def, map_div₀, map_natCast]

/-- **The integral over a fixed locus is the value of an element of the field of the weights**, at
every point of the parameters where this field has values. -/
theorem exists_map_eq_integral {V E : ℕ} (g : Fin V → ℕ) (w : Fin V → Fin 3 → K)
    (ends : Fin E → Bool → Fin V × Fin 3) (l : Fin E → Fin 3 → ℤ) (d : Fin E → ℕ)
    (a : Fin V → List ℕ) (x : Fin V → List K := fun _ => []) : ∃ y : K, ∀ φ : K →+* ℂ,
      φ y = integral g (fun i t => φ (w i t)) ends l d a fun i => (x i).map φ := by
  choose y hy using fun i =>
    exists_map_eq_integral_vertexClass (g i) (w i) (branches w ends d x i) (a i)
  refine ⟨(∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
    (∏ i, y i) / ∏ e, (d e : K), fun φ => ?_⟩
  rw [integral_eq_prod_integral, map_div₀, map_mul, map_prod, map_prod, map_prod]
  simp only [map_coverClass, map_natCast]
  exact congrArg (fun y => _ * y / _) (prod_congr rfl fun i _ => by rw [hy, map_branches])

end Vertex

end FurtherNotions.FixedLocus
