import Canon.Lemmas.Links.Proofs.QHolonomic.QWeylAlgebra
import Canon.Lemmas.QHolonomic.Glue

/-!
# q-holonomic functions for the two q-Weyl algebras

The library defines q-holonomic functions of `r` natural numbers twice, by the growth of the
operators of bounded degree modulo the recursion ideal: in `QHolonomic.IsQHolonomic` for the q-Weyl
algebra given by generators and relations, and in `Canon.IsQHolonomic` for the q-Weyl algebra that
is a skew monoid algebra. This file proves that the two predicates agree.

## Main results

* `Published.Links.QWeyl.map_filtration`: the operators of bounded degree agree.
* `Published.Links.QWeyl.isQHolonomic_iff`: the two predicates agree.
-/

noncomputable section

namespace Published.Links.QWeyl

open MvPolynomial LaurentPolynomial

section Filtration

variable {R : Type*} [CommRing R]

/-- For a filtration of an algebra by degree, a monomial in elements of degree one lies in the step
of its total degree. -/
theorem commutingAeval_monomial_mem {B : Type*} [Ring B] [Algebra R B] {r : ℕ} {x : Fin r → B}
    (hx : ∀ i j, x i * x j = x j * x i) {W : ℕ → Submodule R B} (h1 : 1 ∈ W 0)
    (hmul : ∀ {m n a b}, a ∈ W m → b ∈ W n → a * b ∈ W (m + n)) (hW : ∀ i, x i ∈ W 1)
    (s : Fin r →₀ ℕ) : commutingAeval (R := R) x hx (monomial s 1) ∈ W (∑ i, s i) := by
  induction s using Finsupp.induction_linear with
  | zero => simpa using h1
  | add s t hs ht =>
    have h : (monomial (s + t) (1 : R)) = monomial s 1 * monomial t 1 := by
      rw [monomial_mul, one_mul]
    rw [h, map_mul]
    simpa [Finset.sum_add_distrib] using hmul hs ht
  | single i n =>
    have h : ∑ j, (Finsupp.single i n : Fin r →₀ ℕ) j = n := by simp [Finsupp.single_apply]
    rw [h, ← X_pow_eq_monomial, map_pow, commutingAeval_X]
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul (ih (by simp [Finsupp.single_apply])) (hW i)

variable (q : Rˣ) (r : ℕ)

/-- The isomorphism of the two q-Weyl algebras carries the operators of total degree at most `m`
onto each other. -/
theorem map_filtration (m : ℕ) :
    (Canon.QWeylAlgebra.filtration q r m).map (algebraEquiv q r).toLinearMap =
      _root_.QHolonomic.QWeylAlgebra.degreeLE (q : R) (Fin r) m := by
  refine le_antisymm ?_ ?_
  · rw [Canon.QWeylAlgebra.filtration, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
    have h1 : (1 : _root_.QHolonomic.QWeylAlgebra R (q : R) (Fin r)) ∈
        _root_.QHolonomic.QWeylAlgebra.degreeLE (q : R) (Fin r) 0 :=
      Submodule.subset_span ⟨[], le_rfl, by simp⟩
    have hgen (x : Fin r ⊕ Fin r) : Sum.elim (_root_.QHolonomic.QWeylAlgebra.Q (q : R))
        (_root_.QHolonomic.QWeylAlgebra.E (q : R)) x ∈
        _root_.QHolonomic.QWeylAlgebra.degreeLE (q : R) (Fin r) 1 :=
      Submodule.subset_span ⟨[x], le_rfl, by simp⟩
    refine _root_.QHolonomic.QWeylAlgebra.degreeLE_mono h ?_
    have h2 := _root_.QHolonomic.QWeylAlgebra.mul_mem_degreeLE
      (commutingAeval_monomial_mem _root_.QHolonomic.QWeylAlgebra.Q_mul_Q h1
        _root_.QHolonomic.QWeylAlgebra.mul_mem_degreeLE (fun i => hgen (.inl i))
        (Finsupp.equivFunOnFinite.symm a))
      (commutingAeval_monomial_mem _root_.QHolonomic.QWeylAlgebra.E_mul_E h1
        _root_.QHolonomic.QWeylAlgebra.mul_mem_degreeLE (fun i => hgen (.inr i))
        (Finsupp.equivFunOnFinite.symm b))
    have h3 := skewLift_term (q := q) _root_.QHolonomic.QWeylAlgebra.Q_mul_Q
      _root_.QHolonomic.QWeylAlgebra.E_mul_E
      (fun _ _ h => _root_.QHolonomic.QWeylAlgebra.Q_mul_E h) _root_.QHolonomic.QWeylAlgebra.E_mul_Q
      (monomial (Finsupp.equivFunOnFinite.symm a) 1) b
    exact h3 ▸ h2
  · rw [_root_.QHolonomic.QWeylAlgebra.degreeLE, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (Sum.elim (Canon.QWeylAlgebra.Q q) (Canon.QWeylAlgebra.E q))).prod, ?_, ?_⟩
    · refine Canon.QWeylAlgebra.filtration_mono q hl ?_
      clear hl
      induction l with
      | nil =>
        exact Submodule.subset_span ⟨0, 0, by simp, (Canon.QWeylAlgebra.monomial_zero_zero q).symm⟩
      | cons x l ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
        refine Canon.QWeylAlgebra.mul_mem_filtration q ?_ ih
        rcases x with i | i
        · refine Submodule.subset_span ⟨Pi.single i 1, 0, by simp, ?_⟩
          simp [Canon.QWeylAlgebra.Q, Canon.QWeylAlgebra.monomial, X]
        · refine Submodule.subset_span ⟨0, Pi.single i 1, by simp, ?_⟩
          have h : Finsupp.equivFunOnFinite.symm (0 : Fin r → ℕ) = 0 := by ext; simp
          simp [Canon.QWeylAlgebra.E, Canon.QWeylAlgebra.monomial, h]
    · rw [AlgEquiv.toLinearMap_apply, map_list_prod, List.map_map]
      congr 2
      funext x
      rcases x with i | i <;> simp

variable {r} {V : Type*} [AddCommGroup V] [Module R V]

/-- An isomorphism that carries a submodule and a second one to given submodules carries the first
modulo the second to the corresponding quotient. -/
def mapMkQEquiv {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) {F N : Submodule R A} {F' N' : Submodule R B} (hF : F.map e.toLinearMap = F')
    (hN : N.map e.toLinearMap = N') : F.map N.mkQ ≃ₗ[R] F'.map N'.mkQ :=
  ((Submodule.Quotient.equiv N N' e hN).submoduleMap _).trans (LinearEquiv.ofEq _ _ (by
    rw [← hF, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl))

/-- The operators of total degree at most `m` modulo the recursion ideal of a function: the two
q-Weyl algebras give isomorphic modules. -/
def filtrationQuotientEquiv (f : (Fin r → ℕ) → V) (m : ℕ) :
    (Canon.QWeylAlgebra.filtration q r m).map
        ((Canon.recursionIdeal q f).restrictScalars R).mkQ ≃ₗ[R]
      (_root_.QHolonomic.QWeylAlgebra.degreeLE (q : R) (Fin r) m).map
        ((_root_.QHolonomic.recursionIdeal (q : R) f).restrictScalars R).mkQ :=
  mapMkQEquiv (algebraEquiv q r).toLinearEquiv (map_filtration q r m) (by
    ext P
    refine ⟨?_, fun hP => ⟨(algebraEquiv q r).symm P, ?_, (algebraEquiv q r).apply_symm_apply P⟩⟩
    · rintro ⟨P, hP, rfl⟩
      exact (mem_recursionIdeal_iff q).2 hP
    · exact (mem_recursionIdeal_iff q).1 (by rwa [AlgEquiv.apply_symm_apply]))

end Filtration

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V]

theorem coe_laurentVariable : (Canon.laurentVariable : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _

/-- The dimension in `Canon.IsQHolonomic` is the rank in `QHolonomic.IsQHolonomic`. -/
theorem rank_map_degreeLE (f : (Fin r → ℕ) → V) (m : ℕ) :
    Module.rank ℤ[T;T⁻¹]
      ((_root_.QHolonomic.QWeylAlgebra.degreeLE (T 1 : ℤ[T;T⁻¹]) (Fin r) m).map
        ((_root_.QHolonomic.recursionIdeal (T 1 : ℤ[T;T⁻¹]) f).restrictScalars ℤ[T;T⁻¹]).mkQ) =
      Canon.holonomicDimension f m := by
  rw [← coe_laurentVariable, ← (filtrationQuotientEquiv Canon.laurentVariable f m).rank_eq,
    Canon.holonomicDimension]
  have : Module.Finite ℤ[T;T⁻¹] ((Canon.QWeylAlgebra.filtration Canon.laurentVariable r m).map
      ((Canon.recursionIdeal Canon.laurentVariable f).restrictScalars ℤ[T;T⁻¹]).mkQ) :=
    inferInstance
  rw [Module.finrank_eq_rank]

/-- The predicates `Canon.IsQHolonomic` and `QHolonomic.IsQHolonomic` agree on all functions of `r`
natural numbers with values in a module over `ℤ[q^±1]`: the latter, for the parameter `q = T 1` of
this ring, says the same as the former. -/
theorem isQHolonomic_iff (f : (Fin r → ℕ) → V) :
    _root_.QHolonomic.IsQHolonomic (T 1 : ℤ[T;T⁻¹]) f ↔ Canon.IsQHolonomic f := by
  rw [_root_.QHolonomic.IsQHolonomic, Canon.IsQHolonomic]
  simp only [rank_map_degreeLE, Fintype.card_fin, Nat.cast_le]
  exact ⟨fun h => h.2.2, fun h => ⟨inferInstance, _root_.QHolonomic.pow_T_one_injective, h⟩⟩

end Published.Links.QWeyl
