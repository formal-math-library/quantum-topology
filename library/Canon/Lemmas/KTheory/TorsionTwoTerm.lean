/-
The torsion of a based complex with two nonzero terms.
-/
import Canon.Lemmas.KTheory.TorsionOfStabChain

/-!
# The torsion of a complex with two terms

Let `C` be a based complex that vanishes outside the degrees `n + 1` and `n` and whose
differential `C_{n+1} → C_n` is an isomorphism `e`.  Then `C` has a simple stabilization whose
torsion is the class of `e` in the bases of `C`, to the power `(-1)ⁿ`
(`BasedChainComplex.exists_simpleStabilization_of_two_term`): the third of the properties that
characterise the torsion in Theorem 11.12 of Davis and Kirk,
`τ(0 → C_{n+1} → C_n → 0) = (-1)ⁿ [∂]`.

The stabilization is the chain isomorphism from the simple complex with `R^{rank C_{n+1}}` in the
degrees `n + 1` and `n` that sends the standard basis to the basis of `C_{n+1}` in the degree
`n + 1` and to its image under the differential in the degree `n`
(`BasedChainComplex.twoTermMap`, a chain map for every based complex).
-/

universe u

open CategoryTheory AlgebraicKTheory BasedModule

namespace BasedChainComplex

variable {R : Type u} [Ring R] (C : BasedChainComplex R)

/-- The linear map `R^j → C_m`, `x ↦ Σ_i b_i x_i`, on the first `j` vectors of the basis of
`C_m`. -/
noncomputable def partialSum (m : ℤ) (j : ℕ) (hj : j ≤ C.rank m) :
    (Fin j → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] C.complex.X m :=
  Fintype.linearCombination Rᵐᵒᵖ (fun i : Fin j => C.basis m (Fin.castLE hj i))

/-- The map `x ↦ Σ_i b_i x_i` sends the `i`-th standard vector to the `i`-th basis vector. -/
theorem partialSum_single (m : ℤ) (j : ℕ) (hj : j ≤ C.rank m) (i : Fin j) :
    C.partialSum m j hj (Pi.single i 1) = C.basis m (Fin.castLE hj i) := by
  rw [partialSum, Fintype.linearCombination_apply_single, one_smul]

/-- The map `x ↦ Σ_i b_i x_i` on the first `j` basis vectors is injective. -/
theorem partialSum_injective (m : ℤ) (j : ℕ) (hj : j ≤ C.rank m) :
    Function.Injective (C.partialSum m j hj) :=
  linearIndependent_iff_injective_fintypeLinearCombination.1
    ((C.basis m).linearIndependent.comp _ (Fin.castLE_injective hj))

/-- The map `x ↦ Σ_i b_i x_i` on all the basis vectors is surjective. -/
theorem partialSum_surjective (m : ℤ) (j : ℕ) (hj : j ≤ C.rank m) (h : j = C.rank m) :
    Function.Surjective (C.partialSum m j hj) := by
  subst h
  refine (span_range_eq_top_iff_surjective_fintypeLinearCombination Rᵐᵒᵖ _).1 ?_
  have h1 : (fun i : Fin (C.rank m) => C.basis m (Fin.castLE hj i)) = C.basis m :=
    funext fun i => rfl
  rw [h1]
  exact (C.basis m).span_eq

/-- A module of a based complex of rank zero is trivial. -/
theorem eq_zero_of_rank_eq_zero {m : ℤ} (h : C.rank m = 0) (x : C.complex.X m) : x = 0 := by
  have : IsEmpty (Fin (C.rank m)) := by rw [h]; infer_instance
  exact (C.basis m).repr.injective (Subsingleton.elim _ _)

/-- The ranks of the simple complex with `R^{rank C_{n+1}}` in the degrees `n + 1` and `n`. -/
def singleRank (n : ℤ) : ℤ → ℕ := fun m => if m = n + 1 then C.rank m else 0

/-- The rank of the two term simple complex in the degree `n + 1`. -/
theorem singleRank_self (n : ℤ) : C.singleRank n (n + 1) = C.rank (n + 1) := if_pos rfl

/-- The rank of the two term simple complex in the other degrees. -/
theorem singleRank_of_ne (n : ℤ) {m : ℤ} (h : m ≠ n + 1) : C.singleRank n m = 0 := if_neg h

/-- The ranks of the two term simple complex are at most those of `C`. -/
theorem singleRank_le (n m : ℤ) : C.singleRank n m ≤ C.rank m := by
  by_cases h : m = n + 1
  · exact (if_pos h).le
  · exact (if_neg h).le.trans (Nat.zero_le _)

/-- The ranks of the two term simple complex vanish outside one degree. -/
theorem singleRank_finite (n : ℤ) : (Function.support (C.singleRank n)).Finite :=
  (Set.finite_singleton (n + 1)).subset fun m hm => by
    by_contra h
    exact hm (C.singleRank_of_ne n h)

/-- The chain map from the two term simple complex to `C` in the degree `m`:
`(x, y) ↦ Σ_i b_i x_i + ∂ (Σ_i b_i y_i)`. -/
noncomputable def twoTermMap (n m : ℤ) :
    ((Fin (C.singleRank n m) → Rᵐᵒᵖ) × (Fin (C.singleRank n (m + 1)) → Rᵐᵒᵖ)) →ₗ[Rᵐᵒᵖ]
      C.complex.X m :=
  (C.partialSum m _ (C.singleRank_le n m)).coprod
    ((C.complex.d (m + 1) m).hom ∘ₗ C.partialSum (m + 1) _ (C.singleRank_le n (m + 1)))

/-- The value of the chain map from the two term simple complex. -/
theorem twoTermMap_apply (n m : ℤ) (x : Fin (C.singleRank n m) → Rᵐᵒᵖ)
    (y : Fin (C.singleRank n (m + 1)) → Rᵐᵒᵖ) :
    C.twoTermMap n m (x, y) = C.partialSum m _ (C.singleRank_le n m) x +
      (C.complex.d (m + 1) m).hom (C.partialSum (m + 1) _ (C.singleRank_le n (m + 1)) y) :=
  rfl

/-- The maps from the two term simple complex commute with the differentials. -/
theorem d_twoTermMap (n m : ℤ) (x : Fin (C.singleRank n (m + 1)) → Rᵐᵒᵖ)
    (y : Fin (C.singleRank n (m + 1 + 1)) → Rᵐᵒᵖ) :
    (C.complex.d (m + 1) m).hom (C.twoTermMap n (m + 1) (x, y)) = C.twoTermMap n m (0, x) := by
  have hdd : (C.complex.d (m + 1) m).hom ((C.complex.d (m + 1 + 1) (m + 1)).hom
      (C.partialSum (m + 1 + 1) _ (C.singleRank_le n (m + 1 + 1)) y)) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.complex.d_comp_d, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  rw [twoTermMap_apply, twoTermMap_apply, map_add, hdd, add_zero, map_zero, zero_add]

/-- If `C` vanishes outside the degrees `n + 1` and `n` and its differential
`C_{n+1} → C_n` is bijective, the chain map from the two term simple complex is bijective in
every degree. -/
theorem twoTermMap_bijective (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0)
    (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) (m : ℤ) :
    Function.Bijective (C.twoTermMap n m) := by
  by_cases h1 : m = n + 1
  · subst h1
    have : IsEmpty (Fin (C.singleRank n (n + 1 + 1))) := by
      rw [C.singleRank_of_ne n (by omega)]; infer_instance
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun z => ?_⟩
    · rintro ⟨x, y⟩ h
      obtain rfl : y = 0 := Subsingleton.elim _ _
      rw [twoTermMap_apply, map_zero, map_zero, add_zero] at h
      rw [C.partialSum_injective _ _ _ (h.trans (map_zero _).symm)]
      rfl
    · obtain ⟨x, hx⟩ := C.partialSum_surjective (n + 1) _ (C.singleRank_le n (n + 1))
        (C.singleRank_self n) z
      exact ⟨(x, 0), by rw [twoTermMap_apply, hx, map_zero, map_zero, add_zero]⟩
  by_cases h2 : m = n
  · obtain rfl : n = m := h2.symm
    have : IsEmpty (Fin (C.singleRank n n)) := by
      rw [C.singleRank_of_ne n h1]; infer_instance
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun z => ?_⟩
    · rintro ⟨x, y⟩ h
      obtain rfl : x = 0 := Subsingleton.elim _ _
      rw [twoTermMap_apply, map_zero, zero_add, ← he] at h
      rw [C.partialSum_injective _ _ _ ((e.map_eq_zero_iff.1 h).trans (map_zero _).symm)]
      rfl
    · obtain ⟨y, hy⟩ := C.partialSum_surjective (n + 1) _ (C.singleRank_le n (n + 1))
        (C.singleRank_self n) (e.symm z)
      exact ⟨(0, y), by
        rw [twoTermMap_apply, map_zero, zero_add, hy, ← he, e.apply_symm_apply]⟩
  · have : IsEmpty (Fin (C.singleRank n m)) := by
      rw [C.singleRank_of_ne n h1]; infer_instance
    have : IsEmpty (Fin (C.singleRank n (m + 1))) := by
      rw [C.singleRank_of_ne n (by omega)]; infer_instance
    exact ⟨Function.injective_of_subsingleton _, fun z =>
      ⟨0, (map_zero _).trans (C.eq_zero_of_rank_eq_zero (h0 m h1 h2) z).symm⟩⟩

/-- The linear equivalence `M ≃ M × N`, `x ↦ (x, 0)`, for a trivial module `N`. -/
def prodZeroEquiv (S M N : Type*) [Semiring S] [AddCommMonoid M] [Module S M] [AddCommMonoid N]
    [Module S N] [Subsingleton N] : M ≃ₗ[S] (M × N) where
  toFun x := (x, 0)
  invFun x := x.1
  map_add' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_smul' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

/-- The linear equivalences `R^{k m} × R^{k (m+1)} ≃ C_m × (0 × 0)` of the simple stabilization
of a complex with two terms. -/
noncomputable def twoTermEquiv (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0)
    (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) (m : ℤ) :
    ((Fin (C.singleRank n m) → Rᵐᵒᵖ) × (Fin (C.singleRank n (m + 1)) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ]
      (C.complex.X m × ((Fin 0 → Rᵐᵒᵖ) × (Fin 0 → Rᵐᵒᵖ))) :=
  (LinearEquiv.ofBijective (C.twoTermMap n m) (C.twoTermMap_bijective n h0 e he m)).trans
    (prodZeroEquiv Rᵐᵒᵖ (C.complex.X m) ((Fin 0 → Rᵐᵒᵖ) × (Fin 0 → Rᵐᵒᵖ)))

/-- The first component of the linear equivalences of the stabilization of a complex with two
terms is the chain map from the two term simple complex. -/
theorem twoTermEquiv_apply_fst (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0)
    (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) (m : ℤ)
    (z : (Fin (C.singleRank n m) → Rᵐᵒᵖ) × (Fin (C.singleRank n (m + 1)) → Rᵐᵒᵖ)) :
    (C.twoTermEquiv n h0 e he m z).1 = C.twoTermMap n m z :=
  rfl

/-- The linear equivalences of the stabilization of a complex with two terms commute with the
differentials. -/
theorem isStabChain_twoTermEquiv (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0)
    (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) :
    SimpleType.IsStabChain (A := fun m => Fin (C.singleRank n m) → Rᵐᵒᵖ)
      (B := fun _ => Fin 0 → Rᵐᵒᵖ) (fun m => (C.complex.d (m + 1) m).hom)
      (C.twoTermEquiv n h0 e he) := by
  intro m x y
  exact Prod.ext (C.d_twoTermMap n m x y).symm (Subsingleton.elim _ _)

/-- The value of a product basis at an index of the first factor. -/
theorem prod_basis_inl {ι κ X Y : Type*} [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y]
    [Module Rᵐᵒᵖ Y] (b : Module.Basis ι Rᵐᵒᵖ X) (c : Module.Basis κ Rᵐᵒᵖ Y) (i : ι) :
    (b.prod c) (Sum.inl i) = (b i, 0) := by
  rw [Module.Basis.prod_apply]
  rfl

/-- The value of a product basis at an index of the second factor. -/
theorem prod_basis_inr {ι κ X Y : Type*} [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y]
    [Module Rᵐᵒᵖ Y] (b : Module.Basis ι Rᵐᵒᵖ X) (c : Module.Basis κ Rᵐᵒᵖ Y) (j : κ) :
    (b.prod c) (Sum.inr j) = (0, c j) := by
  rw [Module.Basis.prod_apply]
  rfl

/-- Outside the degree `n` the linear equivalences of the stabilization of a complex with two
terms have trivial class: they take the basis to the basis. -/
theorem reducedClass_twoTermEquiv_of_ne (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0)
    (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) {m : ℤ} (hm : m ≠ n) :
    reducedClass ((Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n m))).prod
        (Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n (m + 1)))))
      ((C.basis m).prod ((Pi.basisFun Rᵐᵒᵖ (Fin 0)).prod (Pi.basisFun Rᵐᵒᵖ (Fin 0))))
      (C.twoTermEquiv n h0 e he m) = 1 := by
  by_cases h1 : m = n + 1
  · subst h1
    have : IsEmpty (Fin (C.singleRank n (n + 1 + 1))) := by
      rw [C.singleRank_of_ne n (by omega)]; infer_instance
    refine reducedClass_eq_one_of_forall _ _ _
      (Equiv.sumCongr (finCongr (C.singleRank_self n)) (Equiv.equivOfIsEmpty _ _)) ?_
    rintro (i | i)
    · refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [twoTermEquiv_apply_fst, prod_basis_inl, Pi.basisFun_apply, twoTermMap_apply,
        partialSum_single, map_zero, map_zero, add_zero, Equiv.sumCongr_apply, Sum.map_inl,
        prod_basis_inl]
      rfl
    · exact isEmptyElim i
  · have : IsEmpty (Fin (C.singleRank n m)) := by
      rw [C.singleRank_of_ne n h1]; infer_instance
    have : IsEmpty (Fin (C.singleRank n (m + 1))) := by
      rw [C.singleRank_of_ne n (by omega)]; infer_instance
    have : IsEmpty (Fin (C.rank m)) := by
      rw [h0 m h1 hm]; infer_instance
    exact reducedClass_of_isEmpty _ _ _

/-- In the degree `n` the linear equivalence of the stabilization of a complex with two terms
has the class of the differential `C_{n+1} → C_n` in the bases of `C`. -/
theorem reducedClass_twoTermEquiv_self (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0)
    (hr : C.rank (n + 1) = C.rank n) (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) :
    reducedClass ((Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n n))).prod
        (Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n (n + 1)))))
      ((C.basis n).prod ((Pi.basisFun Rᵐᵒᵖ (Fin 0)).prod (Pi.basisFun Rᵐᵒᵖ (Fin 0))))
      (C.twoTermEquiv n h0 e he n) =
      (QuotientGroup.mk (k1Class ⟨C.complex.X (n + 1), C.rank (n + 1), C.basis (n + 1)⟩
        ⟨C.complex.X n, C.rank n, C.basis n⟩ e hr) : ReducedK₁ R) := by
  have hk0 : C.singleRank n n = 0 := C.singleRank_of_ne n (by omega)
  have hk1 : C.singleRank n (n + 1) = C.rank (n + 1) := C.singleRank_self n
  have : IsEmpty (Fin (C.singleRank n n)) := by rw [hk0]; infer_instance
  have hc1 : Fintype.card (Fin (C.singleRank n n) ⊕ Fin (C.singleRank n (n + 1))) =
      Fintype.card (Fin (C.rank (n + 1))) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hk0, hk1,
      zero_add]
  have hc2 : Fintype.card (Fin (C.rank (n + 1))) = Fintype.card (Fin (C.rank n)) := by
    rw [Fintype.card_fin, Fintype.card_fin, hr]
  have hc3 : Fintype.card (Fin (C.rank n)) =
      Fintype.card (Fin (C.rank n) ⊕ (Fin 0 ⊕ Fin 0)) := by
    simp only [Fintype.card_sum, Fintype.card_fin, add_zero]
  let P := LinearEquiv.ofBijective (C.twoTermMap n n) (C.twoTermMap_bijective n h0 e he n)
  have hP : P = (P.trans e.symm).trans e :=
    LinearEquiv.ext fun z => (e.apply_symm_apply (P z)).symm
  have hA : reducedClass ((Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n n))).prod
      (Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n (n + 1))))) (C.basis (n + 1))
      (P.trans e.symm) = 1 := by
    refine reducedClass_eq_one_of_forall _ _ _
      ((Equiv.emptySum _ _).trans (finCongr hk1)) ?_
    rintro (i | j)
    · exact isEmptyElim i
    · rw [prod_basis_inr, Pi.basisFun_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
      show C.twoTermMap n n (0, Pi.single j 1) = _
      rw [twoTermMap_apply, map_zero, zero_add, partialSum_single, he]
      rfl
  have hB : reducedClass (C.basis n)
      ((C.basis n).prod ((Pi.basisFun Rᵐᵒᵖ (Fin 0)).prod (Pi.basisFun Rᵐᵒᵖ (Fin 0))))
      (prodZeroEquiv Rᵐᵒᵖ (C.complex.X n) ((Fin 0 → Rᵐᵒᵖ) × (Fin 0 → Rᵐᵒᵖ))) = 1 := by
    refine reducedClass_eq_one_of_forall _ _ _ (Equiv.sumEmpty _ _).symm fun i => ?_
    rw [Equiv.sumEmpty_symm_apply, prod_basis_inl]
    rfl
  have hPe : reducedClass ((Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n n))).prod
      (Pi.basisFun Rᵐᵒᵖ (Fin (C.singleRank n (n + 1))))) (C.basis n) P =
      reducedClass (C.basis (n + 1)) (C.basis n) e := by
    rw [hP, reducedClass_trans _ (C.basis (n + 1)) _ _ _ hc1 hc2, hA, one_mul]
  show reducedClass _ _ (P.trans _) = _
  rw [reducedClass_trans _ (C.basis n) _ _ _ (hc1.trans hc2) hc3, hB, mul_one, hPe,
    reducedClass_fin _ _ e hr]

/-- **The torsion of a complex with two terms** (Davis–Kirk, Theorem 11.12 (3)): a based
complex `C` that vanishes outside the degrees `n + 1` and `n` and whose differential
`C_{n+1} → C_n` is an isomorphism `e` has a simple stabilization whose torsion is the class of
`e` in the bases of `C`, to the power `(-1)ⁿ`. -/
theorem exists_simpleStabilization_of_two_term (n : ℤ)
    (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0) (hr : C.rank (n + 1) = C.rank n)
    (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) :
    ∃ s : C.SimpleStabilization, isoTorsion s.iso s.rank_eq =
      (QuotientGroup.mk (k1Class ⟨C.complex.X (n + 1), C.rank (n + 1), C.basis (n + 1)⟩
        ⟨C.complex.X n, C.rank n, C.basis n⟩ e hr) : ReducedK₁ R) ^
          ((n.negOnePow : ℤˣ) : ℤ) := by
  have hl : (Function.support (fun _ : ℤ => (0 : ℕ))).Finite :=
    Set.finite_empty.subset fun m hm => hm rfl
  have hrank : ∀ m, C.singleRank n m + C.singleRank n (m + 1) = C.rank m + (0 + 0) := by
    intro m
    by_cases h1 : m = n + 1
    · subst h1
      rw [C.singleRank_self n, C.singleRank_of_ne n (by omega)]
    by_cases h2 : m = n
    · subst h2
      rw [C.singleRank_self m, C.singleRank_of_ne m h1, hr]
      omega
    · rw [C.singleRank_of_ne n h1, C.singleRank_of_ne n (by omega), h0 m h1 h2]
  refine ⟨SimpleStabilization.ofStabChain C (C.singleRank n) (fun _ => 0)
    (C.singleRank_finite n) hl (C.twoTermEquiv n h0 e he) (C.isStabChain_twoTermEquiv n h0 e he)
    hrank, ?_⟩
  rw [SimpleStabilization.isoTorsion_eq_finprod_equiv,
    @finprod_eq_single _ _ (ReducedK₁.commGroup R).toCommMonoid _ n fun m hm => ?_]
  · exact congrArg (· ^ ((n.negOnePow : ℤˣ) : ℤ)) (C.reducedClass_twoTermEquiv_self n h0 hr e he)
  · exact (congrArg (· ^ ((m.negOnePow : ℤˣ) : ℤ))
      (C.reducedClass_twoTermEquiv_of_ne n h0 e he hm)).trans (one_zpow _)

end BasedChainComplex
