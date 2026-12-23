/-
Sums of two-term complexes joined by linking differentials, and their base change.
-/
import Canon.Lemmas.KTheory.BaseChangeIso
import Canon.Lemmas.KTheory.TwistedSimpleBasis

/-!
# Sums of two-term complexes with linking differentials

`BasedChainComplex.linkedSimple k hk a b hab hba` is the based complex with the module
`R^{k m} × R^{k (m + 1)}` in degree `m`, the standard bases and the differential
`(x, y) ↦ (b m · Σ y, a (m + 1) x)`: the complexes `R^{k m} → R^{k m}`, `x ↦ a m x`, placed in
the degrees `m` and `m - 1`, and joined by the maps `b m` from the degree `m + 1` to the degree
`m`.  For ranks `k` with values `0` and `1` that vanish in every second degree this is a complex
`⋯ → R → R → R → R → ⋯` whose differentials are, in turn, the multiplications by `a m` and by
`b m`; the cellular chain complex of the universal cover of a lens space is one.

* `BasedChainComplex.exists_simpleStabilization_baseChange_linkedSimple`: if a ring homomorphism
  `f` sends the `b m` to zero and the `a m` to units `u m`, the base change along `f` has a
  simple stabilization, whose torsion is the alternating product of the classes of the `u m`.
* `BasedChainComplex.fourTerm`, `BasedChainComplex.exists_simpleStabilization_baseChange_fourTerm`:
  the complex `R → R → R → R` with the differentials `a₃`, `a₂`, `a₁`, and its torsion after a
  base change that sends `a₂` to zero and `a₁`, `a₃` to units.
* `BasedChainComplex.fourTerm_rank`, `BasedChainComplex.fourTerm_d_one`,
  `BasedChainComplex.fourTerm_d_two`, `BasedChainComplex.fourTerm_d_three`: the ranks and the
  differentials of the four-term complex, in its bases.
* `BasedChainComplex.exists_simpleStabilization_baseChange_lens`: the four-term complex over
  `ℤ[ℤ/p]` with the differentials `t - 1`, `1 + t + ⋯ + t ^ (p - 1)`, `t ^ r - 1`, after the
  base change along a character.
-/

universe u v

open CategoryTheory AlgebraicKTheory BasedModule

noncomputable section

namespace BasedChainComplex

section Def

variable {R : Type u} [Ring R]

/-- The map `R^p → R^q` that sends `x` to the vector with all coordinates `b (x₁ + ⋯ + x_p)`; for
`p = q = 1` it is the left multiplication by `b`. -/
def linkMap (p q : ℕ) (b : R) : (Fin p → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin q → Rᵐᵒᵖ) where
  toFun x := fun _ => (∑ j, x j) * MulOpposite.op b
  map_add' x y := by
    ext i
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' c x := by
    ext i
    show (∑ j, c * x j) * MulOpposite.op b = c * ((∑ j, x j) * MulOpposite.op b)
    rw [← Finset.mul_sum, mul_assoc]

/-- The complex with the module `R^{k m} × R^{k (m + 1)}` in degree `m`, the standard bases and
the differential `(x, y) ↦ (b m · Σ y, a (m + 1) x)`, for ring elements with `a m * b m = 0` and
`b m * a (m + 2) = 0`. -/
def linkedSimple (k : ℤ → ℕ) (hk : (Function.support k).Finite) (a b : ℤ → R)
    (hab : ∀ m, a m * b m = 0) (hba : ∀ m, b m * a (m + 1 + 1) = 0) : BasedChainComplex R where
  complex := ChainComplex.of
    (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
    (fun m => ModuleCat.ofHom
      (((linkMap (k (m + 1 + 1)) (k m) (b m)).comp (LinearMap.snd Rᵐᵒᵖ _ _)).prod
        ((scaleMap (k (m + 1)) (a (m + 1))).comp (LinearMap.fst Rᵐᵒᵖ _ _))))
    (fun m => ModuleCat.hom_ext (LinearMap.ext fun x => by
      obtain ⟨x, y⟩ := x
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · show (∑ j, x j * MulOpposite.op (a (m + 1 + 1))) * MulOpposite.op (b m) = 0
        rw [← Finset.sum_mul, mul_assoc, ← MulOpposite.op_mul, hba, MulOpposite.op_zero,
          mul_zero]
      · show (∑ j, y j) * MulOpposite.op (b (m + 1)) * MulOpposite.op (a (m + 1)) = 0
        rw [mul_assoc, ← MulOpposite.op_mul, hab, MulOpposite.op_zero, mul_zero]))
  rank m := k m + k (m + 1)
  finite_support := (hk.union (hk.preimage (add_left_injective 1).injOn)).subset fun m hm => by
    simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_preimage] at hm ⊢; omega
  basis m := ((Pi.basisFun Rᵐᵒᵖ _).prod (Pi.basisFun Rᵐᵒᵖ _)).reindex finSumFinEquiv

/-- The differential of the linked complex. -/
theorem linkedSimple_d_apply (k : ℤ → ℕ) (hk : (Function.support k).Finite) (a b : ℤ → R)
    (hab : ∀ m, a m * b m = 0) (hba : ∀ m, b m * a (m + 1 + 1) = 0) (n : ℤ)
    (x : Fin (k (n + 1)) → Rᵐᵒᵖ) (y : Fin (k (n + 1 + 1)) → Rᵐᵒᵖ) :
    ((linkedSimple k hk a b hab hba).complex.d (n + 1) n).hom (x, y) =
      (linkMap (k (n + 1 + 1)) (k n) (b n) y, scaleMap (k (n + 1)) (a (n + 1)) x) := by
  have hd : (linkedSimple k hk a b hab hba).complex.d (n + 1) n =
      ModuleCat.ofHom
        (((linkMap (k (n + 1 + 1)) (k n) (b n)).comp
          (LinearMap.snd Rᵐᵒᵖ (Fin (k (n + 1)) → Rᵐᵒᵖ) (Fin (k (n + 1 + 1)) → Rᵐᵒᵖ))).prod
        ((scaleMap (k (n + 1)) (a (n + 1))).comp
          (LinearMap.fst Rᵐᵒᵖ (Fin (k (n + 1)) → Rᵐᵒᵖ) (Fin (k (n + 1 + 1)) → Rᵐᵒᵖ)))) :=
    ChainComplex.of_d
      (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
      (fun m => ModuleCat.ofHom
        (((linkMap (k (m + 1 + 1)) (k m) (b m)).comp (LinearMap.snd Rᵐᵒᵖ _ _)).prod
          ((scaleMap (k (m + 1)) (a (m + 1))).comp (LinearMap.fst Rᵐᵒᵖ _ _)))) n
  rw [hd]
  rfl

end Def

section BaseChange

variable {S : Type v} [Ring S] {R : Type u} [Ring R]

/-- If the ring homomorphism `f` sends the linking elements `b m` to zero and the elements
`a m` to units `u m`, in the degrees where the rank is not zero, the base change of the linked
complex along `f` is the sum of the two-term complexes `R^{k m} → R^{k m}`, `x ↦ u m x`, by a
chain isomorphism that matches the bases. -/
def baseChangeLinkedSimpleIso (f : S →+* R) (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (a b : ℤ → S) (hab : ∀ m, a m * b m = 0) (hba : ∀ m, b m * a (m + 1 + 1) = 0)
    (u : ℤ → Rˣ) (hu : ∀ m, k m ≠ 0 → f (a m) = u m) (hb : ∀ m, f (b m) = 0) :
    ((linkedSimple k hk a b hab hba).baseChange f).complex ≅
      (twistedSimple k hk fun m => (scaleEquiv (k m) (u m)).toLinearMap).complex :=
  baseChangeIso f (linkedSimple k hk a b hab hba)
    (twistedSimple k hk fun m => (scaleEquiv (k m) (u m)).toLinearMap) (fun _ => rfl)
    (fun n => prodMapOp f (k n) (k (n + 1))) (fun n i => prodMapOp_basis f (k n) (k (n + 1)) i)
    (fun n x => by
      obtain ⟨x, y⟩ := x
      refine (twistedSimple_d_apply k hk _ n _ _).trans ?_
      refine (congrArg (prodMapOp f (k n) (k (n + 1)))
        (linkedSimple_d_apply k hk a b hab hba n x y)).symm ▸ ?_
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · show (0 : Rᵐᵒᵖ) = RingHom.op f ((∑ j, y j) * MulOpposite.op (b n))
        rw [map_mul, show RingHom.op f (MulOpposite.op (b n)) = MulOpposite.op (f (b n)) from rfl,
          hb, MulOpposite.op_zero, mul_zero]
      · show RingHom.op f (x i) * MulOpposite.op ((u (n + 1) : Rˣ) : R) =
          RingHom.op f (x i * MulOpposite.op (a (n + 1)))
        rw [map_mul, ← hu (n + 1) (Fin.pos i).ne']
        rfl)

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- If the ring homomorphism `f` sends the linking elements `b m` to zero and the elements
`a m` to units `u m`, in the degrees where the rank is not zero, the base change of the linked
complex along `f` has a simple stabilization, whose torsion is the alternating product of the
classes of the scalar matrices `u (n + 1) · 1_{k (n + 1)}`. -/
theorem exists_simpleStabilization_baseChange_linkedSimple (f : S →+* R) (k : ℤ → ℕ)
    (hk : (Function.support k).Finite) (a b : ℤ → S) (hab : ∀ m, a m * b m = 0)
    (hba : ∀ m, b m * a (m + 1 + 1) = 0) (u : ℤ → Rˣ) (hu : ∀ m, k m ≠ 0 → f (a m) = u m)
    (hb : ∀ m, f (b m) = 0) :
    ∃ s : ((linkedSimple k hk a b hab hba).baseChange f).SimpleStabilization,
      isoTorsion s.iso s.rank_eq =
        ∏ᶠ n : ℤ, (QuotientGroup.mk (scalarClass (k (n + 1)) (u (n + 1))) : ReducedK₁ R) ^
          ((n.negOnePow : ℤˣ) : ℤ) :=
  ⟨(twistedSimpleStab k hk fun m => scaleEquiv (k m) (u m)).transport
    (baseChangeLinkedSimpleIso f k hk a b hab hba u hu hb).symm (fun _ => rfl),
    (SimpleStabilization.isoTorsion_transport _ _ _).trans
      ((congrArg (isoTorsion (twistedSimpleStab k hk fun m => scaleEquiv (k m) (u m)).iso
        (twistedSimpleStab k hk fun m => scaleEquiv (k m) (u m)).rank_eq * ·)
          (isoTorsion_baseChangeIso_symm f _ _ (fun _ => rfl) _ _ _)).trans
        ((mul_one _).trans ((isoTorsion_twistedSimpleStab k hk _).trans
          (finprod_congr fun n => by rw [k1Class_scaleEquiv]))))⟩

end BaseChange

section FourTerm

variable {S : Type v} [Ring S] {R : Type u} [Ring R]

/-- The ranks of the two-term complexes in the degrees `1, 0` and `3, 2` whose sum has the
module `R` in the degrees `0`, `1`, `2`, `3`. -/
def fourRank : ℤ → ℕ := fun n => if n = 1 ∨ n = 3 then 1 else 0

/-- The ranks `fourRank` have finite support. -/
theorem fourRank_finite : (Function.support fourRank).Finite :=
  ((Set.finite_singleton (3 : ℤ)).insert 1).subset fun n hn => by
    by_contra h
    exact hn (if_neg fun h' => h (by
      rcases h' with h' | h'
      · exact Set.mem_insert_iff.2 (Or.inl h')
      · exact Set.mem_insert_iff.2 (Or.inr h')))

/-- The based complex `R → R → R → R` in the degrees `3`, `2`, `1`, `0` with the differentials
`x ↦ a₃ x`, `x ↦ a₂ x` and `x ↦ a₁ x`, for `a₁ a₂ = 0` and `a₂ a₃ = 0`, and the standard
bases. -/
def fourTerm (a₁ a₂ a₃ : R) (h₁₂ : a₁ * a₂ = 0) (h₂₃ : a₂ * a₃ = 0) : BasedChainComplex R :=
  linkedSimple fourRank fourRank_finite (fun m => if m = 1 then a₁ else if m = 3 then a₃ else 0)
    (fun m => if m = 1 then a₂ else 0)
    (fun m => by
      by_cases h : m = 1
      · simp [h, h₁₂]
      · simp [h])
    (fun m => by
      by_cases h : m = 1
      · subst h
        norm_num [h₂₃]
      · simp [h])

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- If the ring homomorphism `f` sends `a₂` to zero and `a₁`, `a₃` to the units `u₁`, `u₃`, the
base change along `f` of the complex `S → S → S → S` with the differentials `a₃`, `a₂`, `a₁`
has a simple stabilization with the torsion `[u₁] [u₃]`. -/
theorem exists_simpleStabilization_baseChange_fourTerm (f : S →+* R) (a₁ a₂ a₃ : S)
    (h₁₂ : a₁ * a₂ = 0) (h₂₃ : a₂ * a₃ = 0) (u₁ u₃ : Rˣ) (h₁ : f a₁ = u₁) (h₂ : f a₂ = 0)
    (h₃ : f a₃ = u₃) :
    ∃ s : ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).baseChange f).SimpleStabilization,
      isoTorsion s.iso s.rank_eq = ReducedK₁.unitClass u₁ * ReducedK₁.unitClass u₃ := by
  obtain ⟨s, hs⟩ := exists_simpleStabilization_baseChange_linkedSimple f fourRank fourRank_finite
    (fun m => if m = 1 then a₁ else if m = 3 then a₃ else 0) (fun m => if m = 1 then a₂ else 0)
    (fun m => by
      by_cases h : m = 1
      · simp [h, h₁₂]
      · simp [h])
    (fun m => by
      by_cases h : m = 1
      · subst h
        norm_num [h₂₃]
      · simp [h])
    (fun m => if m = 1 then u₁ else if m = 3 then u₃ else 1)
    (fun m hm => by
      have hm' : m = 1 ∨ m = 3 := by
        by_contra h
        exact hm (if_neg h)
      rcases hm' with rfl | rfl
      · simp [h₁]
      · norm_num [h₃])
    (fun m => by
      by_cases h : m = 1
      · simp [h, h₂]
      · simp [h])
  refine ⟨s, hs.trans ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset (s := ({0, 2} : Finset ℤ)) _ fun n hn => ?_]
  · rw [Finset.prod_pair (by norm_num : (0 : ℤ) ≠ 2),
      show fourRank ((0 : ℤ) + 1) = 1 from if_pos (Or.inl (zero_add 1)),
      show fourRank ((2 : ℤ) + 1) = 1 from if_pos (Or.inr (by norm_num)), scalarClass_one,
      scalarClass_one, Int.negOnePow_zero, Units.val_one, zpow_one,
      show Int.negOnePow 2 = 1 from Int.negOnePow_even 2 (by decide), Units.val_one, zpow_one]
    norm_num
    rfl
  · by_contra h
    rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at h
    refine hn ?_
    beta_reduce
    rw [show fourRank (n + 1) = 0 from if_neg fun h' => by
      rcases h' with h' | h'
      · exact h.1 (by omega)
      · exact h.2 (by omega), scalarClass_zero, QuotientGroup.mk_one, one_zpow]

end FourTerm

section Shape

variable {R : Type u} [Ring R]

/-- The first basis vectors of the linked complex in the degree `m`. -/
theorem linkedSimple_basis_castAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite) (a b : ℤ → R)
    (hab : ∀ m, a m * b m = 0) (hba : ∀ m, b m * a (m + 1 + 1) = 0) (m : ℤ) (i : Fin (k m)) :
    (linkedSimple k hk a b hab hba).basis m (Fin.castAdd (k (m + 1)) i) =
      ((Pi.single i 1 : Fin (k m) → Rᵐᵒᵖ), (0 : Fin (k (m + 1)) → Rᵐᵒᵖ)) := by
  show (((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))).reindex
    finSumFinEquiv) (Fin.castAdd (k (m + 1)) i) = _
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_apply,
    Sum.elim_inl, Function.comp_apply, Pi.basisFun_apply]
  rfl

/-- The last basis vectors of the linked complex in the degree `m`. -/
theorem linkedSimple_basis_natAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite) (a b : ℤ → R)
    (hab : ∀ m, a m * b m = 0) (hba : ∀ m, b m * a (m + 1 + 1) = 0) (m : ℤ)
    (j : Fin (k (m + 1))) :
    (linkedSimple k hk a b hab hba).basis m (Fin.natAdd (k m) j) =
      ((0 : Fin (k m) → Rᵐᵒᵖ), (Pi.single j 1 : Fin (k (m + 1)) → Rᵐᵒᵖ)) := by
  show (((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))).reindex
    finSumFinEquiv) (Fin.natAdd (k m) j) = _
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_apply,
    Sum.elim_inr, Function.comp_apply, Pi.basisFun_apply]
  rfl

/-- The differential of the linked complex on the first basis vectors: the multiplication by
`a (n + 1)`. -/
theorem linkedSimple_d_basis_castAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (a b : ℤ → R) (hab : ∀ m, a m * b m = 0) (hba : ∀ m, b m * a (m + 1 + 1) = 0) (n : ℤ)
    (i : Fin (k (n + 1))) :
    ((linkedSimple k hk a b hab hba).complex.d (n + 1) n).hom
        ((linkedSimple k hk a b hab hba).basis (n + 1) (Fin.castAdd (k (n + 1 + 1)) i)) =
      MulOpposite.op (a (n + 1)) •
        (linkedSimple k hk a b hab hba).basis n (Fin.natAdd (k n) i) := by
  rw [linkedSimple_basis_castAdd, linkedSimple_basis_natAdd]
  refine (linkedSimple_d_apply k hk a b hab hba n _ _).trans ?_
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
  · show (∑ j, (0 : Fin (k (n + 1 + 1)) → Rᵐᵒᵖ) j) * MulOpposite.op (b n) =
      MulOpposite.op (a (n + 1)) * 0
    simp
  · show (Pi.single i 1 : Fin (k (n + 1)) → Rᵐᵒᵖ) l * MulOpposite.op (a (n + 1)) =
      MulOpposite.op (a (n + 1)) * (Pi.single i 1 : Fin (k (n + 1)) → Rᵐᵒᵖ) l
    by_cases h : l = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]

/-- The differential of the linked complex on the last basis vectors, between ranks one: the
multiplication by `b n`. -/
theorem linkedSimple_d_basis_natAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (a b : ℤ → R) (hab : ∀ m, a m * b m = 0) (hba : ∀ m, b m * a (m + 1 + 1) = 0) (n : ℤ)
    (h1 : k n = 1) (j : Fin (k (n + 1 + 1))) (i : Fin (k n)) :
    ((linkedSimple k hk a b hab hba).complex.d (n + 1) n).hom
        ((linkedSimple k hk a b hab hba).basis (n + 1) (Fin.natAdd (k (n + 1)) j)) =
      MulOpposite.op (b n) •
        (linkedSimple k hk a b hab hba).basis n (Fin.castAdd (k (n + 1)) i) := by
  rw [linkedSimple_basis_castAdd, linkedSimple_basis_natAdd]
  refine (linkedSimple_d_apply k hk a b hab hba n _ _).trans ?_
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
  · show (∑ j', (Pi.single j 1 : Fin (k (n + 1 + 1)) → Rᵐᵒᵖ) j') * MulOpposite.op (b n) =
      MulOpposite.op (b n) * (Pi.single i 1 : Fin (k n) → Rᵐᵒᵖ) l
    have hl : l = i := Fin.ext (by have := l.isLt; have := i.isLt; omega)
    rw [hl, Finset.sum_pi_single', if_pos (Finset.mem_univ j), Pi.single_eq_same, one_mul,
      mul_one]
  · show (0 : Fin (k (n + 1)) → Rᵐᵒᵖ) l * MulOpposite.op (a (n + 1)) =
      MulOpposite.op (b n) * 0
    simp

end Shape


section FourTermShape

variable {R : Type u} [Ring R]

/-- The four-term complex has the rank one in the degrees `0`, `1`, `2`, `3` and the rank zero
in the other degrees. -/
theorem fourTerm_rank (a₁ a₂ a₃ : R) (h₁₂ : a₁ * a₂ = 0) (h₂₃ : a₂ * a₃ = 0) (m : ℤ) :
    (fourTerm a₁ a₂ a₃ h₁₂ h₂₃).rank m = if 0 ≤ m ∧ m ≤ 3 then 1 else 0 := by
  show fourRank m + fourRank (m + 1) = _
  unfold fourRank
  split_ifs <;> omega

/-- The differential of the four-term complex from the degree `1` to the degree `0` is the
multiplication by `a₁`, in the bases. -/
theorem fourTerm_d_one (a₁ a₂ a₃ : R) (h₁₂ : a₁ * a₂ = 0) (h₂₃ : a₂ * a₃ = 0)
    (i : Fin ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).rank 1))
    (j : Fin ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).rank 0)) :
    ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).complex.d 1 0).hom ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).basis 1 i) =
      MulOpposite.op a₁ • (fourTerm a₁ a₂ a₃ h₁₂ h₂₃).basis 0 j := by
  obtain ⟨i', rfl⟩ := exists_castAdd_of_eq_zero
    (show fourRank ((0 : ℤ) + 1 + 1) = 0 from if_neg (by norm_num)) i
  obtain ⟨j', rfl⟩ := exists_natAdd_of_eq_zero
    (show fourRank (0 : ℤ) = 0 from if_neg (by norm_num)) j
  have h1 : fourRank (1 : ℤ) = 1 := if_pos (Or.inl rfl)
  have h1' : fourRank ((0 : ℤ) + 1) = 1 := if_pos (Or.inl (zero_add 1))
  have hij : j' = i' := Fin.ext (by have := j'.isLt; have := i'.isLt; omega)
  rw [hij]
  refine (linkedSimple_d_basis_castAdd fourRank fourRank_finite _ _ _ _ 0 i').trans ?_
  rw [if_pos (zero_add (1 : ℤ))]
  rfl

/-- The differential of the four-term complex from the degree `2` to the degree `1` is the
multiplication by `a₂`, in the bases. -/
theorem fourTerm_d_two (a₁ a₂ a₃ : R) (h₁₂ : a₁ * a₂ = 0) (h₂₃ : a₂ * a₃ = 0)
    (i : Fin ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).rank 2))
    (j : Fin ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).rank 1)) :
    ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).complex.d 2 1).hom ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).basis 2 i) =
      MulOpposite.op a₂ • (fourTerm a₁ a₂ a₃ h₁₂ h₂₃).basis 1 j := by
  obtain ⟨i', rfl⟩ := exists_natAdd_of_eq_zero
    (show fourRank ((1 : ℤ) + 1) = 0 from if_neg (by norm_num)) i
  obtain ⟨j', rfl⟩ := exists_castAdd_of_eq_zero
    (show fourRank ((1 : ℤ) + 1) = 0 from if_neg (by norm_num)) j
  have h1 : fourRank (1 : ℤ) = 1 := if_pos (Or.inl rfl)
  refine (linkedSimple_d_basis_natAdd fourRank fourRank_finite _ _ _ _ 1 h1 i' j').trans ?_
  rw [if_pos rfl]
  rfl

/-- The differential of the four-term complex from the degree `3` to the degree `2` is the
multiplication by `a₃`, in the bases. -/
theorem fourTerm_d_three (a₁ a₂ a₃ : R) (h₁₂ : a₁ * a₂ = 0) (h₂₃ : a₂ * a₃ = 0)
    (i : Fin ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).rank 3))
    (j : Fin ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).rank 2)) :
    ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).complex.d 3 2).hom ((fourTerm a₁ a₂ a₃ h₁₂ h₂₃).basis 3 i) =
      MulOpposite.op a₃ • (fourTerm a₁ a₂ a₃ h₁₂ h₂₃).basis 2 j := by
  obtain ⟨i', rfl⟩ := exists_castAdd_of_eq_zero
    (show fourRank ((2 : ℤ) + 1 + 1) = 0 from if_neg (by norm_num)) i
  obtain ⟨j', rfl⟩ := exists_natAdd_of_eq_zero
    (show fourRank (2 : ℤ) = 0 from if_neg (by norm_num)) j
  have h1 : fourRank (3 : ℤ) = 1 := if_pos (Or.inr rfl)
  have h1' : fourRank ((2 : ℤ) + 1) = 1 := if_pos (Or.inr (by norm_num))
  have hij : j' = i' := Fin.ext (by have := j'.isLt; have := i'.isLt; omega)
  rw [hij]
  refine (linkedSimple_d_basis_castAdd fourRank fourRank_finite _ _ _ _ 2 i').trans ?_
  rw [if_neg (by norm_num : ¬ ((2 : ℤ) + 1 = 1)), if_pos (by norm_num : (2 : ℤ) + 1 = 3)]
  rfl

end FourTermShape

section Lens

variable (p : ℕ)

/-- In the group ring `ℤ[ℤ/p]` the generator `t` has `t ^ p = 1`. -/
theorem of_ofAdd_one_pow_self :
    MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) ^ p = 1 := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]

/-- In the group ring `ℤ[ℤ/p]` with generator `t`, the product of `t ^ r - 1` and the norm
element `1 + t + ⋯ + t ^ (p - 1)` is zero. -/
theorem of_ofAdd_one_pow_sub_one_mul_norm (r : ℕ) :
    (MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) ^ r - 1) *
      ∑ i ∈ Finset.range p,
        MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) ^ i = 0 := by
  rw [← mul_geom_sum _ r, mul_assoc, mul_comm (∑ i ∈ Finset.range r, _), ← mul_assoc,
    mul_geom_sum, of_ofAdd_one_pow_self, sub_self, zero_mul]

/-- In the group ring `ℤ[ℤ/p]` with generator `t`, the product of the norm element
`1 + t + ⋯ + t ^ (p - 1)` and `t - 1` is zero. -/
theorem norm_mul_of_ofAdd_one_sub_one :
    (∑ i ∈ Finset.range p,
        MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) ^ i) *
      (MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) - 1) = 0 := by
  rw [geom_sum_mul, of_ofAdd_one_pow_self, sub_self]

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The chain complex `ℤ[ℤ/p] → ℤ[ℤ/p] → ℤ[ℤ/p] → ℤ[ℤ/p]` with the differentials `t - 1`,
`1 + t + ⋯ + t ^ (p - 1)` and `t ^ r - 1`: if the ring homomorphism induced by a character `φ`
of `ℤ/p` sends `t ^ r - 1` and `t - 1` to the units `u₁` and `u₃`, the base change has a simple
stabilization with the torsion `[u₁] [u₃]`. -/
theorem exists_simpleStabilization_baseChange_lens {R : Type u} [CommRing R] (r : ℕ)
    (φ : Multiplicative (ZMod p) →* R) (u₁ u₃ : Rˣ)
    (h₁ : (u₁ : R) = φ (Multiplicative.ofAdd 1) ^ r - 1)
    (h₃ : (u₃ : R) = φ (Multiplicative.ofAdd 1) - 1) :
    ∃ s : ((fourTerm
        (MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) ^ r - 1)
        (∑ i ∈ Finset.range p,
          MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) ^ i)
        (MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) - 1)
        (of_ofAdd_one_pow_sub_one_mul_norm p r) (norm_mul_of_ofAdd_one_sub_one p)).baseChange
          (MonoidAlgebra.lift ℤ R (Multiplicative (ZMod p)) φ).toRingHom).SimpleStabilization,
      isoTorsion s.iso s.rank_eq = ReducedK₁.unitClass u₁ * ReducedK₁.unitClass u₃ := by
  have ht : (MonoidAlgebra.lift ℤ R (Multiplicative (ZMod p)) φ).toRingHom
      (MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1)) =
        φ (Multiplicative.ofAdd 1) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_of]
  have hp : φ (Multiplicative.ofAdd 1) ^ p = 1 := by
    rw [← ht, ← map_pow, of_ofAdd_one_pow_self, map_one]
  refine exists_simpleStabilization_baseChange_fourTerm _ _ _ _ _ _ u₁ u₃ ?_ ?_ ?_
  · rw [map_sub, map_pow, ht,
      map_one (MonoidAlgebra.lift ℤ R (Multiplicative (ZMod p)) φ).toRingHom, h₁]
  · have h0 : (u₃ : R) * (MonoidAlgebra.lift ℤ R (Multiplicative (ZMod p)) φ).toRingHom
        (∑ i ∈ Finset.range p,
          MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) ^ i) = 0 := by
      rw [map_sum, h₃]
      simp only [map_pow, ht]
      rw [mul_geom_sum, hp, sub_self]
    exact (Units.mul_right_eq_zero u₃).1 h0
  · rw [map_sub, ht, map_one (MonoidAlgebra.lift ℤ R (Multiplicative (ZMod p)) φ).toRingHom, h₃]

end Lens

end BasedChainComplex
