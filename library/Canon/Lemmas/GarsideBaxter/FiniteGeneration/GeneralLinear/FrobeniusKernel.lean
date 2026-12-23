import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HopfExtension

/-!
# The first Frobenius kernel inside the higher ones

Raising the entries to the power `p` embeds the coordinate algebra of level `r` into that of level
`r + 1`.  Its transpose maps the group algebra of level `r + 1` onto that of level `r`, and the
kernel is the left ideal of the augmentation ideal of level one.

## Main definitions

* `GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate.frobenius`: entries to the power `p`.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate.restrict`: lowering the level.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution.frobenius`: the projection
  `H (r + 1) → H r`.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution.inclusion`: the map `H s → H r`.

## Main statements

* `GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution.ker_frobenius`: the kernel.
-/

noncomputable section

open Coalgebra
open scoped TensorProduct

namespace GarsideBaxter.FiniteGeneration.GeneralLinear

universe u

variable (k : Type u) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
  [CharP k p]

namespace Coordinate

/-- The map of the entries to the powers of exponent `p`, as a map of algebras. -/
def frobeniusAlg (r : ℕ) : Coordinate k ι p r →ₐ[k] Coordinate k ι p (r + 1) :=
  lift ((entry k ι p (r + 1)).map (· ^ p)) <| by
    refine Eq.trans ?_ (map_entry_pow (k := k) (ι := ι) (p := p) (r := r + 1))
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, ← pow_mul, pow_succ']

omit [Fintype ι] in
/-- The image of an entry. -/
theorem frobeniusAlg_entry (r : ℕ) (i j : ι) :
    frobeniusAlg k ι p r (entry k ι p r i j) = entry k ι p (r + 1) i j ^ p :=
  lift_entry _ _ i j

/-- **Frobenius**: the homomorphism of bialgebras raising the entries to the power `p`. -/
def frobenius (r : ℕ) : Coordinate k ι p r →ₐc[k] Coordinate k ι p (r + 1) :=
  BialgHom.ofAlgHom (frobeniusAlg k ι p r)
    (algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, frobeniusAlg_entry,
        Bialgebra.counit_pow, counit_entry]
      rcases eq_or_ne i j with rfl | h <;> simp [(Fact.out : p.Prime).ne_zero, *])
    (algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, frobeniusAlg_entry,
        Bialgebra.comul_pow, comul_entry, map_sum, Algebra.TensorProduct.map_tmul]
      have h := sum_pow_prime_pow k (p := p) 1 Finset.univ
        fun l => entry k ι p (r + 1) i l ⊗ₜ[k] entry k ι p (r + 1) l j
      simp only [pow_one, Algebra.TensorProduct.tmul_pow] at h
      exact h.symm)

variable {k ι p}

/-- The image of an entry under Frobenius. -/
theorem frobenius_entry (r : ℕ) (i j : ι) :
    frobenius k ι p r (entry k ι p r i j) = entry k ι p (r + 1) i j ^ p :=
  frobeniusAlg_entry k ι p r i j

/-- The image of a coordinate under Frobenius. -/
theorem frobenius_coord (r : ℕ) (a : ι × ι) :
    frobenius k ι p r (coord k p r a) = coord k p (r + 1) a ^ p := by
  obtain ⟨i, j⟩ := a
  have h := frobenius_entry (k := k) (p := p) r i j
  have hadd := add_pow_prime_pow k (p := p) 1
    ((1 : Matrix ι ι (Coordinate k ι p (r + 1))) i j) (coord k p (r + 1) (i, j))
  rw [pow_one] at hadd
  rw [entry_apply, entry_apply, hadd, map_add] at h
  rcases eq_or_ne i j with rfl | hij
  · simpa using h
  · simpa [hij, (Fact.out : p.Prime).ne_zero] using h

/-- The exponents after Frobenius are below the bound. -/
theorem mul_lt_pow_succ {r : ℕ} (n : Fin (p ^ r)) : p * n < p ^ (r + 1) := by
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left n.2 (Fact.out : p.Prime).pos

/-- **Frobenius is injective**: it sends different monomials to different monomials. -/
theorem frobenius_injective (r : ℕ) : Function.Injective (frobenius k ι p r) := by
  let e : (ι × ι → Fin (p ^ r)) → ι × ι → Fin (p ^ (r + 1)) := fun m a =>
    ⟨p * m a, mul_lt_pow_succ (m a)⟩
  have he : Function.Injective e := fun m m' h => funext fun a => Fin.ext
    (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Fin.ext_iff.1 (congrFun h a)))
  have himage : ∀ m, frobenius k ι p r (basis k ι p r m) = basis k ι p (r + 1) (e m) := fun m => by
    rw [basis_apply, basis_apply, map_prod]
    exact Finset.prod_congr rfl fun a _ => by rw [map_pow, frobenius_coord, ← pow_mul]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [← (basis k ι p r).sum_repr x] at hx ⊢
  simp only [map_sum, map_smul, himage] at hx
  have h0 := Fintype.linearIndependent_iff.1
    ((basis k ι p (r + 1)).linearIndependent.comp e he) _ hx
  simp [h0]

variable (k ι p)

/-- The map lowering the level, as a map of algebras. -/
def restrictAlg {s r : ℕ} (h : s ≤ r) : Coordinate k ι p r →ₐ[k] Coordinate k ι p s :=
  lift (entry k ι p s) <| by
    ext i j
    have hs := congrFun₂ (map_entry_pow (k := k) (ι := ι) (p := p) (r := s)) i j
    rw [Matrix.map_apply] at hs ⊢
    rw [← Nat.add_sub_of_le h, pow_add, pow_mul, hs]
    rcases eq_or_ne i j with rfl | hij <;> simp [(Fact.out : p.Prime).ne_zero, *]

omit [Fintype ι] in
/-- The image of an entry when the level is lowered. -/
theorem restrictAlg_entry {s r : ℕ} (h : s ≤ r) (i j : ι) :
    restrictAlg k ι p h (entry k ι p r i j) = entry k ι p s i j :=
  lift_entry _ _ i j

/-- **Restriction** to a lower level. -/
def restrict {s r : ℕ} (h : s ≤ r) : Coordinate k ι p r →ₐc[k] Coordinate k ι p s :=
  BialgHom.ofAlgHom (restrictAlg k ι p h)
    (algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, restrictAlg_entry, counit_entry])
    (algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, restrictAlg_entry, comul_entry,
        map_sum, Algebra.TensorProduct.map_tmul])

variable {k ι p}

/-- The image of an entry under restriction. -/
theorem restrict_entry {s r : ℕ} (h : s ≤ r) (i j : ι) :
    restrict k ι p h (entry k ι p r i j) = entry k ι p s i j :=
  restrictAlg_entry k ι p h i j

/-- Restriction is surjective. -/
theorem restrict_surjective {s r : ℕ} (h : s ≤ r) : Function.Surjective (restrict k ι p h) := by
  intro y
  obtain ⟨f, rfl⟩ := mk_surjective k ι p s y
  refine ⟨mk k ι p r f, AlgHom.congr_fun (MvPolynomial.algHom_ext (f :=
    (restrictAlg k ι p h).comp (mk k ι p r)) fun a => ?_) f⟩
  have hentry := restrictAlg_entry k ι p h a.1 a.2
  obtain ⟨i, j⟩ := a
  rw [entry_apply, entry_apply, map_add] at hentry
  rcases eq_or_ne i j with rfl | heq <;> simpa [coord, *] using hentry

/-- On level one a power of exponent `p` is trivial. -/
theorem restrict_comp_frobenius {r : ℕ} (h : 1 ≤ r + 1) (x : Coordinate k ι p r) :
    restrict k ι p h (frobenius k ι p r x) = algebraMap k _ (counit (R := k) x) := by
  refine AlgHom.congr_fun (φ₁ := (restrictAlg k ι p h).comp (frobeniusAlg k ι p r))
    (φ₂ := (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k _)) (algHom_ext fun i j => ?_) x
  have hs := congrFun₂ (map_entry_pow (k := k) (ι := ι) (p := p) (r := 1)) i j
  rw [Matrix.map_apply, pow_one] at hs
  simp only [AlgHom.comp_apply, frobeniusAlg_entry, map_pow, restrictAlg_entry, hs,
    Algebra.ofId_apply, Bialgebra.counitAlgHom_apply, counit_entry]
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

end Coordinate

namespace Distribution

/-- **The projection to the level below**, the transpose of Frobenius. -/
def frobenius (r : ℕ) : Distribution k ι p (r + 1) →ₐc[k] Distribution k ι p r :=
  dualMap (Coordinate.frobenius k ι p r)

/-- **The inclusion of a lower level**, the transpose of restriction. -/
def inclusion {s r : ℕ} (h : s ≤ r) : Distribution k ι p s →ₐc[k] Distribution k ι p r :=
  dualMap (Coordinate.restrict k ι p h)

variable {k ι p}

/-- The projection is surjective. -/
theorem frobenius_surjective (r : ℕ) : Function.Surjective (frobenius k ι p r) :=
  dualMap_surjective (Coordinate.frobenius_injective r)

/-- The inclusions are injective. -/
theorem inclusion_injective {s r : ℕ} (h : s ≤ r) : Function.Injective (inclusion k ι p h) :=
  dualMap_injective (Coordinate.restrict_surjective h)

/-- The projection is the counit on level one. -/
theorem frobenius_inclusion (r : ℕ) (x : Distribution k ι p 1) :
    frobenius k ι p r (inclusion k ι p r.succ_pos x) =
      algebraMap k (Distribution k ι p r) (counit (R := k) x) := by
  refine Hopf.Dual.ext fun y => ?_
  rw [frobenius, inclusion, dualMap_apply, dualMap_apply,
    Coordinate.restrict_comp_frobenius (h := r.succ_pos) y, Algebra.algebraMap_eq_smul_one,
    map_smul, Algebra.algebraMap_eq_smul_one, Hopf.Dual.smul_apply, Hopf.Dual.one_apply,
    smul_eq_mul]
  exact mul_comm _ _

/-- **The kernel of the projection** is the left ideal generated by the augmentation ideal of
level one. -/
theorem ker_frobenius (r : ℕ) :
    RingHom.ker (frobenius k ι p r) =
      Ideal.span (inclusion k ι p r.succ_pos '' {x | counit (R := k) x = 0}) :=
  ker_eq_span_augmentation (inclusion k ι p r.succ_pos) (inclusion_injective _)
    (frobenius k ι p r : Distribution k ι p (r + 1) →ₐ[k] Distribution k ι p r)
    (frobenius_surjective r) (frobenius_inclusion r) <| by
      rw [finrank_distribution, finrank_distribution, finrank_distribution, pow_one, ← mul_pow,
        ← pow_succ']

end Distribution

end GarsideBaxter.FiniteGeneration.GeneralLinear
