/-
The torsion of an acyclic based complex does not depend on the simple stabilization.
-/
import Canon.Algebra.Homology.WhiteheadTorsion
import Canon.Lemmas.KTheory.SimpleTypeUnique

/-!
# Independence of the simple stabilization

For a based chain complex `C` and two simple stabilizations `s`, `s'` of it, the torsions
`τ(E ≅ C ⊕ F)` and `τ(E' ≅ C ⊕ F')` in `K̄₁` are equal
(`BasedChainComplex.isoTorsion_eq_of_simpleStabilization`): part (3) of Theorem 11.14 of
Davis and Kirk.
-/

universe u

open CategoryTheory AlgebraicKTheory BasedModule

namespace BasedChainComplex

variable {R : Type u} [Ring R]

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The torsion of a chain isomorphism of based complexes as a product over all degrees. -/
theorem isoTorsion_eq_finprod {C' C : BasedChainComplex R} (f : C'.complex ≅ C.complex)
    (h : ∀ n, C'.rank n = C.rank n) :
    isoTorsion f h = ∏ᶠ n : ℤ, reducedClass (C'.basis n) (C.basis n)
      (HomologicalComplex.Hom.isoApp f n).toLinearEquiv ^ ((n.negOnePow : ℤˣ) : ℤ) := by
  have h1 : ∀ n : ℤ, (QuotientGroup.mk (k1Class ⟨C'.complex.X n, C'.rank n, C'.basis n⟩
      ⟨C.complex.X n, C.rank n, C.basis n⟩ (HomologicalComplex.Hom.isoApp f n).toLinearEquiv
        (h n)) : ReducedK₁ R) = reducedClass (C'.basis n) (C.basis n)
      (HomologicalComplex.Hom.isoApp f n).toLinearEquiv :=
    fun n => (reducedClass_fin _ _ _ (h n)).symm
  unfold isoTorsion
  simp_rw [h1]
  rw [finprod_eq_prod_of_mulSupport_subset (s := C.finite_support.toFinset)]
  · rw [← Finset.sort_toFinset (s := C.finite_support.toFinset) (r := (· ≤ ·)),
      List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  · intro n hn
    simp only [Function.mem_mulSupport, ne_eq] at hn
    simp only [Set.Finite.coe_toFinset, Function.mem_support, ne_eq]
    intro h0
    have h0' : C'.rank n = 0 := (h n).trans h0
    have e1 : IsEmpty (Fin (C.rank n)) := by rw [h0]; infer_instance
    have e2 : IsEmpty (Fin (C'.rank n)) := by rw [h0']; infer_instance
    exact hn (by rw [reducedClass_of_isEmpty, one_zpow])

/-- A product basis whose second factor is reindexed is the product basis reindexed. -/
theorem prod_reindex_right {ι κ κ' : Type*} {X Y : Type*} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] (b : Module.Basis ι Rᵐᵒᵖ X) (c : Module.Basis κ Rᵐᵒᵖ Y)
    (σ : κ ≃ κ') :
    b.prod (c.reindex σ) = (b.prod c).reindex (Equiv.sumCongr (Equiv.refl ι) σ) := by
  apply Module.Basis.eq_of_apply_eq
  rintro (i | j) <;>
    simp [Module.Basis.prod_apply, Module.Basis.reindex_apply]

namespace SimpleStabilization

variable {C : BasedChainComplex R} (s : C.SimpleStabilization)

/-- The chain isomorphism of a simple stabilization in degree `n`, as a linear equivalence
`Rᵏ⁽ⁿ⁾ × Rᵏ⁽ⁿ⁺¹⁾ ≃ C_n × (Rˡ⁽ⁿ⁾ × Rˡ⁽ⁿ⁺¹⁾)`. -/
noncomputable def equiv (n : ℤ) :
    ((Fin (s.k n) → Rᵐᵒᵖ) × (Fin (s.k (n + 1)) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ]
      (C.complex.X n × ((Fin (s.l n) → Rᵐᵒᵖ) × (Fin (s.l (n + 1)) → Rᵐᵒᵖ))) :=
  (HomologicalComplex.Hom.isoApp s.iso n).toLinearEquiv

/-- The linear equivalence of a simple stabilization in degree `n` is its chain map. -/
theorem equiv_apply (n : ℤ) (x : (Fin (s.k n) → Rᵐᵒᵖ) × (Fin (s.k (n + 1)) → Rᵐᵒᵖ)) :
    s.equiv n x = (s.iso.hom.f n).hom x := rfl

/-- The linear equivalences of a simple stabilization commute with the differentials. -/
theorem isStabChain_equiv :
    SimpleType.IsStabChain (fun n => (C.complex.d (n + 1) n).hom) s.equiv := by
  intro n x y
  have key : ∀ z : (simple (R := R) s.k s.k_finite).complex.X (n + 1),
      (s.iso.hom.f n).hom (((simple (R := R) s.k s.k_finite).complex.d (n + 1) n).hom z) =
        ((C.sum (simple s.l s.l_finite)).complex.d (n + 1) n).hom ((s.iso.hom.f (n + 1)).hom z) :=
    fun z => (congrArg (fun φ => φ.hom z) (s.iso.hom.comm (n + 1) n)).symm
  have hd : (simple (R := R) s.k s.k_finite).complex.d (n + 1) n =
      ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ (Fin (s.k n) → Rᵐᵒᵖ) (Fin (s.k (n + 1)) → Rᵐᵒᵖ)).comp
        (LinearMap.fst Rᵐᵒᵖ (Fin (s.k (n + 1)) → Rᵐᵒᵖ) (Fin (s.k (n + 1 + 1)) → Rᵐᵒᵖ))) :=
    ChainComplex.of_d
      (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (s.k m) → Rᵐᵒᵖ) × (Fin (s.k (m + 1)) → Rᵐᵒᵖ)))
      (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp (LinearMap.fst Rᵐᵒᵖ _ _))) n
  have hd' : (simple (R := R) s.l s.l_finite).complex.d (n + 1) n =
      ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ (Fin (s.l n) → Rᵐᵒᵖ) (Fin (s.l (n + 1)) → Rᵐᵒᵖ)).comp
        (LinearMap.fst Rᵐᵒᵖ (Fin (s.l (n + 1)) → Rᵐᵒᵖ) (Fin (s.l (n + 1 + 1)) → Rᵐᵒᵖ))) :=
    ChainComplex.of_d
      (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (s.l m) → Rᵐᵒᵖ) × (Fin (s.l (m + 1)) → Rᵐᵒᵖ)))
      (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp (LinearMap.fst Rᵐᵒᵖ _ _))) n
  have h := key (x, y)
  rw [hd] at h
  have h' : ∀ z : C.complex.X (n + 1) × ((Fin (s.l (n + 1)) → Rᵐᵒᵖ) ×
      (Fin (s.l (n + 1 + 1)) → Rᵐᵒᵖ)),
      ((C.sum (simple s.l s.l_finite)).complex.d (n + 1) n).hom z =
        ((C.complex.d (n + 1) n).hom z.1, (0, z.2.1)) := by
    intro z
    show ((C.complex.d (n + 1) n).hom z.1,
      ((simple (R := R) s.l s.l_finite).complex.d (n + 1) n).hom z.2) = _
    rw [hd']
    rfl
  rw [equiv_apply, equiv_apply]
  exact h.trans (h' _)

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The torsion of a simple stabilization, as the alternating product of the classes of its
linear equivalences in the product bases. -/
theorem isoTorsion_eq_finprod_equiv :
    isoTorsion s.iso s.rank_eq = ∏ᶠ n : ℤ, reducedClass
      ((Pi.basisFun Rᵐᵒᵖ (Fin (s.k n))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (s.k (n + 1)))))
      ((C.basis n).prod ((Pi.basisFun Rᵐᵒᵖ (Fin (s.l n))).prod
        (Pi.basisFun Rᵐᵒᵖ (Fin (s.l (n + 1)))))) (s.equiv n) ^ ((n.negOnePow : ℤˣ) : ℤ) := by
  rw [isoTorsion_eq_finprod]
  refine finprod_congr fun n => congrArg (· ^ ((n.negOnePow : ℤˣ) : ℤ)) ?_
  have hr := s.rank_eq n
  have h1 : (simple (R := R) s.k s.k_finite).basis n =
      ((Pi.basisFun Rᵐᵒᵖ (Fin (s.k n))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (s.k (n + 1))))).reindex
        finSumFinEquiv := rfl
  have h2 : (C.sum (simple s.l s.l_finite)).basis n =
      ((C.basis n).prod ((Pi.basisFun Rᵐᵒᵖ (Fin (s.l n))).prod
        (Pi.basisFun Rᵐᵒᵖ (Fin (s.l (n + 1)))))).reindex
          ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv) := by
    show ((C.basis n).prod (((Pi.basisFun Rᵐᵒᵖ (Fin (s.l n))).prod
      (Pi.basisFun Rᵐᵒᵖ (Fin (s.l (n + 1))))).reindex finSumFinEquiv)).reindex finSumFinEquiv = _
    rw [prod_reindex_right]
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp only [Module.Basis.reindex_apply, Equiv.symm_trans_apply]
  rw [h1, h2]
  exact reducedClass_reindex _ _ _ _ _ (by
    have h3 : (simple (R := R) s.k s.k_finite).rank n = s.k n + s.k (n + 1) := rfl
    have h4 : (C.sum (simple s.l s.l_finite)).rank n = C.rank n + (s.l n + s.l (n + 1)) := rfl
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega)

end SimpleStabilization

/-- **Independence of the simple stabilization** (Davis–Kirk, Theorem 11.14 (3)): two simple
stabilizations of a based complex give the same torsion in `K̄₁`. -/
theorem isoTorsion_eq_of_simpleStabilization (C : BasedChainComplex R)
    (s s' : C.SimpleStabilization) :
    isoTorsion s.iso s.rank_eq = isoTorsion s'.iso s'.rank_eq := by
  rw [s.isoTorsion_eq_finprod_equiv, s'.isoTorsion_eq_finprod_equiv]
  have hk : ∀ (k : ℤ → ℕ), (Function.support k).Finite →
      {n | Fintype.card (Fin (k n)) ≠ 0}.Finite := fun k hk =>
    hk.subset fun n hn => Function.mem_support.2 (by
      simpa only [Fintype.card_fin, Set.mem_ofPred_eq] using hn)
  exact SimpleType.finprod_reducedClass_eq s.isStabChain_equiv s'.isStabChain_equiv C.basis
    (fun n => Pi.basisFun Rᵐᵒᵖ (Fin (s.k n))) (fun n => Pi.basisFun Rᵐᵒᵖ (Fin (s.l n)))
    (fun n => Pi.basisFun Rᵐᵒᵖ (Fin (s'.k n))) (fun n => Pi.basisFun Rᵐᵒᵖ (Fin (s'.l n)))
    (fun n => by simp only [Fintype.card_fin]; exact s.rank_eq n)
    (fun n => by simp only [Fintype.card_fin]; exact s'.rank_eq n)
    (hk _ s.k_finite) (hk _ s.l_finite) (hk _ s'.k_finite) (hk _ s'.l_finite)

end BasedChainComplex
