/-
Integrals over the loci of torus-fixed stable maps to a threefold as products of Hodge integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.Vertex
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.ForgetPoint
import Canon.Lemmas.FurtherNotions.FixedLocus.Point

/-!
# Integrals over fixed loci as products over the vertices

The space of the fixed maps of one shape is a product with a factor for each vertex, and so is the
class under the integral.  On a threefold the integral over the factor of a vertex is the Hodge
integral `GromovWitten.markedVertexContribution`.

## Main results

* `FurtherNotions.FixedLocus.markedVertexContribution_eq_integral`: the inverses of the `z_j - ψ_j` under
  a Hodge integral.
* `FurtherNotions.FixedLocus.integral_vertexClass`: one vertex.
* `FurtherNotions.FixedLocus.integral_eq_prod`: the integral over a fixed locus.
-/

open Finset FurtherTheory GromovWitten MvPolynomial StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

namespace FurtherNotions.FixedLocus

open StableNodalCurve (Moduli)

variable {g n m l : ℕ}

/-- The Hodge integral of a polynomial, the cotangent line classes in the ring of even classes. -/
theorem hodgeIntegral_eq_integral_prod (P : MvPolynomial ℕ ℂ) (k : Fin n → ℕ) :
    hodgeIntegral g (univ.val.map k) P = DeligneMumford.integral g n
      (aeval (hodgeClass g n) P * ∏ i, cotangentClass i ^ k i : evenRing (Moduli g n)).1 := by
  rw [hodgeIntegral_eq_integral, Subalgebra.coe_mul, ← List.prod_ofFn,
    SubmonoidClass.coe_list_prod, List.map_ofFn]
  rfl

/-- The exponents of the nodes and of the marked points. -/
theorem map_append {α : Type*} (k : Fin m → α) (a : Fin l → α) :
    univ.val.map (Fin.append k a) = univ.val.map k + univ.val.map a := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append,
    Multiset.coe_add]

/-- The sum over the exponents of the nodes is the integral against the inverses of the
`z_j - ψ_j`. -/
theorem sum_hodgeIntegral_eq_integral (P : MvPolynomial ℕ ℂ) {z : Fin m → ℂ} (hz : ∀ j, z j ≠ 0)
    (a : Fin l → ℕ) {N : ℕ} (hN : 3 * g + (m + l) - 3 < N) :
    ∑ k : Fin m → Fin N, (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
        hodgeIntegral g ((univ.val.map fun j => (k j : ℕ)) + univ.val.map a) P =
      DeligneMumford.integral g (m + l) (aeval (hodgeClass g (m + l)) P *
        ((∏ j, Ring.inverse
          (algebraMap ℂ (evenRing _) (z j) - cotangentClass (Fin.castAdd l j))) *
          ∏ i, cotangentClass (Fin.natAdd m i) ^ a i) : evenRing (Moduli g (m + l))).1 := by
  have h : ∀ j, Ring.inverse (algebraMap ℂ (evenRing (Moduli g (m + l))) (z j) -
      cotangentClass (Fin.castAdd l j)) =
        ∑ k : Fin N, (z j)⁻¹ ^ ((k : ℕ) + 1) • cotangentClass (Fin.castAdd l j) ^ (k : ℕ) :=
    fun j => by
      rw [inverse_algebraMap_sub (N := N) (Subtype.ext (DeligneMumford.psi_pow_eq_zero _ hN)) (hz j),
        ← Fin.sum_univ_eq_sum_range
          fun k => (z j)⁻¹ ^ (k + 1) • cotangentClass (Fin.castAdd l j) ^ k]
  simp only [h]
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul, mul_sum, AddSubmonoidClass.coe_finsetSum,
    map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← map_append, hodgeIntegral_eq_integral_prod, Fin.prod_univ_add, prod_smul, smul_mul_assoc,
    mul_smul_comm, Subalgebra.coe_smul, map_smul, smul_eq_mul]
  simp only [Fin.append_left, Fin.append_right]

/-- **The factor of a contracted curve** with `m` nodes and `l` marked points is the integral
`∫ ∏ᵢ Λ^∨(wᵢ) wᵢ ^ (m - 1) ∏ ψ ^ a / ∏ⱼ (z_j - ψ_j)` over `M̄_{g,m+l}`. -/
theorem markedVertexContribution_eq_integral (h : 2 < 2 * g + (m + l)) (w : Fin 3 → ℂ)
    {z : Fin m → ℂ} (hz : ∀ j, z j ≠ 0) (a : Fin l → ℕ) :
    markedVertexContribution g w z (univ.val.map a) = (∏ i, w i) ^ ((m : ℤ) - 1) *
      DeligneMumford.integral g (m + l)
        (aeval (hodgeClass g (m + l)) (∏ i, dualHodgePolynomial g (w i)) *
          ((∏ j, Ring.inverse
            (algebraMap ℂ (evenRing _) (z j) - cotangentClass (Fin.castAdd l j))) *
            ∏ i, cotangentClass (Fin.natAdd m i) ^ a i) : evenRing (Moduli g (m + l))).1 := by
  have hc : (univ.val.map a).card = l := by rw [Multiset.card_map]; simp
  by_cases h0 : univ.val.map a = 0
  · obtain rfl : l = 0 := by rw [← hc, h0, Multiset.card_zero]
    rw [h0, vertex_eq_sum g w z fun hg => ⟨by omega, by omega⟩,
      ← sum_hodgeIntegral_eq_integral _ hz a (N := 3 * g + m + 1) (by omega), h0]
    simp only [add_zero]
  · rw [markedVertexContribution, if_neg h0, if_neg (by omega), ← sum_hodgeIntegral_eq_integral _ hz a
      (N := 3 * g + m + (univ.val.map a).card) (by omega)]

/-- The Euler class of the dual Hodge bundle is the value of the dual Hodge polynomial. -/
theorem dualHodgeClass_eq (g n : ℕ) (w : ℂ) :
    dualHodgeClass g n w = aeval (hodgeClass g n) (dualHodgePolynomial g w) := by
  rw [dualHodgeClass, (existsUnique_hodgeClasses g n).unique
    (existsUnique_hodgeClasses g n).choose_spec.1 (isHodgeClasses_hodgeClass g n),
    dualHodgePolynomial, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, aeval_C, aeval_X, Algebra.smul_def]

/-- A contracted curve, the number `N` of its special points written in any way. -/
theorem integral_contractedCurve {N : ℕ} (hN : N = m + l) (h : 2 < 2 * g + (m + l))
    (w : Fin 3 → ℂ) {z : Fin m → ℂ} (hz : ∀ j, z j ≠ 0) (a : Fin l → ℕ)
    (ψ : ℕ → evenRing (Moduli g N)) (hψ : ∀ j (hj : j < N), ψ j = cotangentClass ⟨j, hj⟩) :
    DeligneMumford.integral g N
      (algebraMap ℂ (evenRing (Moduli g N)) ((∏ t, w t) ^ ((m : ℤ) - 1)) *
        (∏ t, dualHodgeClass g N (w t)) *
        (∏ j : Fin m, Ring.inverse (algebraMap ℂ (evenRing (Moduli g N)) (z j) - ψ j)) *
          ∏ j : Fin l, ψ (m + j) ^ a j : evenRing (Moduli g N)).1 =
      markedVertexContribution g w z (univ.val.map a) := by
  subst hN
  rw [markedVertexContribution_eq_integral h w hz a, mul_assoc, mul_assoc, ← Algebra.smul_def,
    Subalgebra.coe_smul, map_smul, smul_eq_mul, map_prod]
  simp only [dualHodgeClass_eq]
  congr 4
  refine congrArg₂ _ (prod_congr rfl fun j _ => ?_) (prod_congr rfl fun j _ => ?_)
  · rw [hψ j (by omega)]
    rfl
  · rw [hψ (m + j) (by omega)]
    rfl

/-- **The integral over the space of a vertex** of a threefold. -/
theorem integral_vertexClass (w : Fin 3 → ℂ) {z : List ℂ} (hz : ∀ x ∈ z, x ≠ 0) (a : List ℕ) :
    DeligneMumford.integral g (numPoints g z.length a.length) (vertexClass g w z a).1 =
      markedVertexContribution g w (fun j : Fin z.length => z[j]) a := by
  have ha : univ.val.map (fun j : Fin a.length => a[j]) = (a : Multiset ℕ) := by
    rw [Fin.univ_val_map]
    exact congrArg _ List.ofFn_getElem
  by_cases h : 2 < 2 * g + z.length + a.length
  · rw [← ha, ← integral_contractedCurve (N := numPoints g z.length a.length) ?_ (by omega) w
      (z := fun j : Fin z.length => z[j]) (fun j => hz _ (List.getElem_mem _)) _ (psi g z a)
      fun j hj => dif_pos hj]
    · rw [vertexClass, mapClass, curveClass, if_pos h]
      simp only [markClass, if_pos h]
    · rw [numPoints]
      split_ifs <;> omega
  rcases z with - | ⟨x, z⟩
  · have hn : numPoints g ([] : List ℂ).length a.length = a.length := by simp [numPoints]
    have h0 : 2 * g + a.length ≤ 2 := by simpa using h
    have := isEmpty_moduli_of_le_two (g := g) (n := numPoints g ([] : List ℂ).length a.length)
      (by rwa [hn])
    have := DeligneMumford.subsingleton_cohomology_of_isEmpty
      (X := Moduli g (numPoints g ([] : List ℂ).length a.length))
    have hI : ∀ d : Multiset ℕ, d.card = a.length → ∀ P : MvPolynomial ℕ ℂ,
        hodgeIntegral g d P = 0 := fun d hd P =>
      sum_eq_zero fun s _ => by rw [monomialIntegral_of_le_two _ _ _ (by omega), map_zero, mul_zero]
    rw [Subsingleton.elim (vertexClass g w [] a).1 0, map_zero]
    by_cases h1 : (a : Multiset ℕ) = 0
    · have := congrArg Multiset.card h1
      rw [h1, vertex_eq_sum g w _ fun _ => ⟨by simp, by simp⟩,
        sum_eq_zero fun k _ => by rw [hI _ (by simpa using this.symm), mul_zero], mul_zero]
    · rw [markedVertexContribution, if_neg h1, if_neg (by simp),
        sum_eq_zero fun k _ => by rw [hI _ (by simp), mul_zero], mul_zero]
  obtain rfl : g = 0 := by simp at h; omega
  rw [integral_vertexClass_point w (List.cons_ne_nil x z) h]
  rcases z with - | ⟨y, z⟩
  · rcases a with - | ⟨b, a⟩
    · exact Eq.trans (by simp) (vertex_zero_one w fun _ : Fin 1 => x).symm
    · obtain rfl : a = [] := List.length_eq_zero_iff.1 (by simp at h; omega)
      rw [markedVertexContribution, if_neg (by simp), if_pos (by simp)]
      simp
  · obtain ⟨rfl, rfl⟩ : z = [] ∧ a = [] := by
      simp only [← List.length_eq_zero_iff]
      simp at h
      omega
    refine Eq.trans ?_ (vertex_zero_two w (z := fun j : Fin 2 => [x, y][(j : ℕ)])
      fun j => hz _ (List.getElem_mem _)).symm
    simp [Fin.prod_univ_three, div_eq_mul_inv]

/-- **The integral over a fixed locus** of maps to a threefold is a product over the vertices, where
the tangent lines have the weights `z`. -/
theorem integral_eq_prod {V E : ℕ} (g : Fin V → ℕ) {w : Fin V → Fin 3 → ℂ}
    {ends : Fin E → Bool → Fin V × Fin 3} (l : Fin E → Fin 3 → ℤ) {d : Fin E → ℕ}
    (a : Fin V → List ℕ) {x z : Fin V → List ℂ} (h : ∀ i, branches w ends d x i = z i)
    (hz : ∀ i, ∀ y ∈ z i, y ≠ 0) : integral g w ends l d a x =
      (∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
        (∏ i, markedVertexContribution (g i) (w i) (fun j : Fin (z i).length => (z i)[j]) (a i)) /
          ∏ e, (d e : ℂ) := by
  obtain rfl : branches w ends d x = z := funext h
  simp only [integral_eq_prod_integral, integral_vertexClass _ (hz _)]

end FurtherNotions.FixedLocus
