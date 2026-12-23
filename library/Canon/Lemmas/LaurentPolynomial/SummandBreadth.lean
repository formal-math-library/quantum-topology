/-
The breadth of the first elementary ideal of a module that splits off one free summand.
-/
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.RingTheory.FittingMatrix

/-!
# A module with one free summand over the Laurent polynomials of a field

Let `k` be a field and `V` a module over `k[T;T⁻¹]`.  If a relation matrix `B` presents the
module `V × k[T;T⁻¹]` and its first elementary ideal is not zero, then `V` is finite dimensional
over `k`, and every common divisor of the first elementary ideal has breadth at most that
dimension.

* `LaurentPolynomial.exists_elementaryIdeal_one_eq_zero`: the first elementary ideal of `B` is
  the zeroth one of a relation matrix of `V`.
* `LaurentPolynomial.breadth_le_of_dvd`: a divisor has at most the breadth of a nonzero multiple.
* `LaurentPolynomial.finite_and_breadth_le_of_summand`: the two claims.
-/

open scoped Polynomial LaurentPolynomial

namespace LaurentPolynomial

/-- Over a domain, a divisor of a nonzero Laurent polynomial has at most its breadth. -/
theorem breadth_le_of_dvd {R : Type*} [CommRing R] [IsDomain R] {f g : R[T;T⁻¹]} (hg : g ≠ 0)
    (h : f ∣ g) : breadth f ≤ breadth g := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨r, s, -, -, -, -, hb⟩ := exists_extremes_breadth (left_ne_zero_of_mul hg)
  obtain ⟨r', s', -, -, -, -, hb'⟩ := exists_extremes_breadth (right_ne_zero_of_mul hg)
  rw [breadth_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg), hb, hb', ← Nat.cast_add]
  exact WithBot.coe_le_coe.2 (Nat.le_add_right _ _)

/-- A polynomial that is not zero, read as a Laurent polynomial, has breadth at most its
degree. -/
theorem breadth_toLaurent_le_natDegree {R : Type*} [CommRing R] {p : R[X]} (hp : p ≠ 0) :
    breadth (Polynomial.toLaurent p) ≤ (p.natDegree : WithBot ℕ) := by
  have h0 : Polynomial.toLaurent p ≠ 0 := by
    rw [Ne, ← map_zero (Polynomial.toLaurent (R := R))]
    exact fun h => hp (Polynomial.toLaurent_injective h)
  obtain ⟨r, s, -, hr, hs, -, hb⟩ := exists_extremes_breadth h0
  have hrange : ∀ n : ℤ, (Polynomial.toLaurent p).coeff n ≠ 0 → 0 ≤ n ∧ n ≤ p.natDegree := by
    intro n hn
    rw [coeff_toLaurent] at hn
    by_cases h : n ∈ Set.range (Nat.cast : ℕ → ℤ)
    · obtain ⟨m, rfl⟩ := h
      replace hn : p.coeff m ≠ 0 := by
        rwa [show ((m : ℕ) : ℤ) = Nat.castEmbedding m from rfl,
          Finsupp.mapDomain_apply Nat.castEmbedding.injective] at hn
      exact ⟨Int.natCast_nonneg m, by exact_mod_cast Polynomial.le_natDegree_of_ne_zero hn⟩
    · exact absurd (Finsupp.mapDomain_of_notMem_range _ _ (by simpa using h)) hn
  have h1 := hrange r hr
  have h2 := hrange s hs
  rw [hb]
  refine WithBot.coe_le_coe.2 ?_
  change (s - r).toNat ≤ p.natDegree
  omega

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k[T;T⁻¹] V]

/-- If the rows of `B` span the relations of a surjection onto `V × k[T;T⁻¹]`, then some matrix
`Q` presents `V` and its zeroth elementary ideal is the first one of `B`. -/
theorem exists_elementaryIdeal_one_eq_zero {s : ℕ} {ι : Type*} (B : Matrix ι (Fin s) k[T;T⁻¹])
    (π : (Fin s → k[T;T⁻¹]) →ₗ[k[T;T⁻¹]] V × k[T;T⁻¹]) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = Submodule.span k[T;T⁻¹] (Set.range B)) :
    ∃ (r : ℕ) (Q : Matrix (Fin r) (Fin s) k[T;T⁻¹])
      (ρ : (Fin s → k[T;T⁻¹]) →ₗ[k[T;T⁻¹]] V), Function.Surjective ρ ∧
        LinearMap.ker ρ = Submodule.span k[T;T⁻¹] (Set.range Q) ∧
        B.elementaryIdeal 1 = Q.elementaryIdeal 0 := by
  have := isNoetherianRing k
  let ρ : (Fin s → k[T;T⁻¹]) →ₗ[k[T;T⁻¹]] V := LinearMap.fst _ _ _ ∘ₗ π
  have hρ : Function.Surjective ρ := fun v => by
    obtain ⟨x, hx⟩ := hπ (v, 0)
    exact ⟨x, congrArg Prod.fst hx⟩
  obtain ⟨r, Q, hQ⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker ρ))
  refine ⟨r, Q, ρ, hρ, hQ.symm, ?_⟩
  let π' : (Option (Fin s) → k[T;T⁻¹]) →ₗ[k[T;T⁻¹]] V × k[T;T⁻¹] :=
    (ρ ∘ₗ LinearMap.funLeft _ _ some).prod (LinearMap.proj none)
  have hπ' : Function.Surjective π' := fun y => by
    obtain ⟨x, hx⟩ := hρ y.1
    exact ⟨fun o => o.elim y.2 x, Prod.ext hx rfl⟩
  let Q₀ : Matrix (Fin r) (Option (Fin s)) k[T;T⁻¹] := fun i o => o.elim 0 (Q i)
  have hker' : LinearMap.ker π' = Submodule.span k[T;T⁻¹] (Set.range Q₀) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [LinearMap.mem_ker] at hx
      have h1 : x ∘ some ∈ LinearMap.ker ρ := LinearMap.mem_ker.2 (congrArg Prod.fst hx)
      have h2 : x none = 0 := congrArg Prod.snd hx
      rw [← hQ] at h1
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, ?_⟩
      funext o
      rw [Finset.sum_apply]
      cases o with
      | none => simp [Q₀, h2]
      | some j =>
        have h3 := congrFun ha j
        rw [Finset.sum_apply] at h3
        exact h3
    · rintro _ ⟨i, rfl⟩
      refine LinearMap.mem_ker.2 (Prod.ext ?_ rfl)
      exact LinearMap.mem_ker.1 (hQ.le (Submodule.subset_span ⟨i, rfl⟩))
  rw [Matrix.elementaryIdeal_eq_of_surjective B Q₀ π π' hπ hπ' hker hker' 1]
  exact Matrix.elementaryIdeal_succ_of_zero_column Q Q₀ (fun _ => rfl) (fun _ _ => rfl) 0

variable [Module k V] [IsScalarTower k k[T;T⁻¹] V]

/-- **One free summand.**  If the rows of `B` span the relations of a surjection onto
`V × k[T;T⁻¹]` and the first elementary ideal of `B` is not zero, then `V` is finite dimensional
and the common divisors of that ideal have breadth at most its dimension. -/
theorem finite_and_breadth_le_of_summand {s : ℕ} {ι : Type*} (B : Matrix ι (Fin s) k[T;T⁻¹])
    (π : (Fin s → k[T;T⁻¹]) →ₗ[k[T;T⁻¹]] V × k[T;T⁻¹]) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = Submodule.span k[T;T⁻¹] (Set.range B))
    (h0 : B.elementaryIdeal 1 ≠ ⊥) :
    Module.Finite k V ∧ ∀ d : k[T;T⁻¹], B.elementaryIdeal 1 ≤ Ideal.span {d} →
      breadth d ≤ (Module.finrank k V : WithBot ℕ) := by
  obtain ⟨r, Q, ρ, hρ, hQ, hE⟩ := exists_elementaryIdeal_one_eq_zero B π hπ hker
  have hdvd : ∀ d : k[T;T⁻¹], Module.DvdMinors k[T;T⁻¹] V d ↔
      B.elementaryIdeal 1 ≤ Ideal.span {d} := fun d => by
    rw [hE]
    exact Module.dvdMinors_iff_elementaryIdeal_le_of_surjective Q ρ hρ hQ d
  have hnot : ¬ Module.DvdMinors k[T;T⁻¹] V 0 := fun h => h0 (by
    simpa using (hdvd 0).1 h)
  simp only [Module.DvdMinors, not_forall] at hnot
  obtain ⟨s', r', P, hP, c, hc⟩ := hnot
  have : Module.Finite k[T;T⁻¹] V := Module.Finite.of_surjective ρ hρ
  have hfin : Module.Finite k V := finite_of_smul_eq_zero
    (fun h => hc (zero_dvd_iff.2 h)) (hP.det_smul_eq_zero c)
  refine ⟨hfin, fun d hd => ?_⟩
  have h1 := (hdvd d).2 hd _ _ _
    (isPresentationMatrix_laurentCharmatrix (Module.finBasis k V))
    (Function.Embedding.refl _)
  have h2 : (laurentCharmatrix (LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k V)
      (mulT k V))).det = Polynomial.toLaurent (LinearMap.charpoly (mulT k V)) := by
    rw [det_laurentCharmatrix, LinearMap.charpoly_toMatrix]
  rw [Function.Embedding.coe_refl, Matrix.submatrix_id_id, h2] at h1
  have hne := (LinearMap.charpoly_monic (mulT k V)).ne_zero
  have hne' : Polynomial.toLaurent (LinearMap.charpoly (mulT k V)) ≠ 0 := by
    rw [Ne, ← map_zero (Polynomial.toLaurent (R := k))]
    exact fun h => hne (Polynomial.toLaurent_injective h)
  refine (breadth_le_of_dvd hne' h1).trans ((breadth_toLaurent_le_natDegree hne).trans ?_)
  rw [LinearMap.charpoly_natDegree]

end LaurentPolynomial
