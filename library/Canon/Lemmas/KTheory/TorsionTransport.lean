/-
Simple stabilizations of based complexes: transport along chain isomorphisms.
-/
import Canon.Lemmas.KTheory.TorsionUnique

/-!
# Transport of simple stabilizations

* `BasedChainComplex.isoTorsion_comp`: the torsion of a composite of chain isomorphisms.
* `BasedChainComplex.isoTorsion_eq_one_of_forall`: a chain isomorphism that carries the basis
  of each degree to the basis, up to a bijection of the indices, has trivial torsion.
* `BasedChainComplex.SimpleStabilization.ofIso`: a chain isomorphism from a simple complex to
  `C` is a simple stabilization of `C` (with `F = 0`), with the same torsion.
* `BasedChainComplex.SimpleStabilization.transport`: a simple stabilization of `C` and a chain
  isomorphism `φ : C ≅ D` give a simple stabilization of `D`, whose torsion is the product of
  the two torsions.
-/

universe u

open CategoryTheory AlgebraicKTheory BasedModule

namespace BasedChainComplex

variable {R : Type u} [Ring R]

/-- The classes of the degrees of a family of linear equivalences between two based complexes
are trivial outside a finite set of degrees. -/
theorem mulSupport_reducedClass_finite {C' C : BasedChainComplex R}
    (h : ∀ n, C'.rank n = C.rank n) (e : ∀ n, C'.complex.X n ≃ₗ[Rᵐᵒᵖ] C.complex.X n) :
    (Function.mulSupport fun n : ℤ => reducedClass (C'.basis n) (C.basis n) (e n) ^
      ((n.negOnePow : ℤˣ) : ℤ)).Finite := by
  refine C.finite_support.subset fun n hn => ?_
  simp only [Function.mem_mulSupport, ne_eq] at hn
  simp only [Function.mem_support, ne_eq]
  intro h0
  have h0' : C'.rank n = 0 := (h n).trans h0
  have e1 : IsEmpty (Fin (C.rank n)) := by rw [h0]; infer_instance
  have e2 : IsEmpty (Fin (C'.rank n)) := by rw [h0']; infer_instance
  exact hn (by rw [reducedClass_of_isEmpty, one_zpow])

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The torsion of a composite of chain isomorphisms is the product of the torsions. -/
theorem isoTorsion_comp {C'' C' C : BasedChainComplex R} (f : C''.complex ≅ C'.complex)
    (g : C'.complex ≅ C.complex) (hf : ∀ n, C''.rank n = C'.rank n)
    (hg : ∀ n, C'.rank n = C.rank n) :
    isoTorsion (f ≪≫ g) (fun n => (hf n).trans (hg n)) = isoTorsion f hf * isoTorsion g hg := by
  rw [isoTorsion_eq_finprod, isoTorsion_eq_finprod, isoTorsion_eq_finprod,
    ← finprod_mul_distrib (mulSupport_reducedClass_finite hf _)
      (mulSupport_reducedClass_finite hg _)]
  refine finprod_congr fun n => ?_
  rw [← mul_zpow]
  refine congrArg (· ^ ((n.negOnePow : ℤˣ) : ℤ)) ?_
  exact reducedClass_trans (C''.basis n) (C'.basis n) (C.basis n)
    (HomologicalComplex.Hom.isoApp f n).toLinearEquiv
    (HomologicalComplex.Hom.isoApp g n).toLinearEquiv
    (by simp only [Fintype.card_fin, hf n]) (by simp only [Fintype.card_fin, hg n])

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- A chain isomorphism that carries the basis of each degree to the basis, up to a bijection
of the indices, has trivial torsion. -/
theorem isoTorsion_eq_one_of_forall {C' C : BasedChainComplex R} (f : C'.complex ≅ C.complex)
    (h : ∀ n, C'.rank n = C.rank n)
    (hσ : ∀ n, ∃ σ : Fin (C'.rank n) ≃ Fin (C.rank n),
      ∀ i, (f.hom.f n).hom (C'.basis n i) = C.basis n (σ i)) :
    isoTorsion f h = 1 := by
  rw [isoTorsion_eq_finprod]
  refine finprod_eq_one_of_forall_eq_one fun n => ?_
  obtain ⟨σ, hσ⟩ := hσ n
  rw [reducedClass_eq_one_of_forall _ _ _ σ fun i => hσ i, one_zpow]

/-- The sum of a chain isomorphism `φ : C ≅ D` with the identity of a based complex `F`. -/
noncomputable def sumIso {C D : BasedChainComplex R} (φ : C.complex ≅ D.complex)
    (F : BasedChainComplex R) : (C.sum F).complex ≅ (D.sum F).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.prodCongr (HomologicalComplex.Hom.isoApp φ n).toLinearEquiv
      (LinearEquiv.refl Rᵐᵒᵖ (F.complex.X n))).toModuleIso)
    (fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun x => by
      have h := congrArg (fun ψ => ψ.hom x.1) (φ.hom.comm i j)
      exact Prod.ext h rfl))

/-- The sum of a chain isomorphism with an identity, on elements. -/
theorem sumIso_hom_apply {C D : BasedChainComplex R} (φ : C.complex ≅ D.complex)
    (F : BasedChainComplex R) (n : ℤ) (x : C.complex.X n × F.complex.X n) :
    ((sumIso φ F).hom.f n).hom x = ((φ.hom.f n).hom x.1, x.2) := rfl

/-- The ranks of the sums of two complexes of equal ranks with one complex are equal. -/
theorem sum_rank_congr {C D : BasedChainComplex R} (F : BasedChainComplex R)
    (h : ∀ n, C.rank n = D.rank n) (n : ℤ) : (C.sum F).rank n = (D.sum F).rank n :=
  congrArg (· + F.rank n) (h n)

/-- The first vectors of the basis of a sum of based complexes. -/
theorem sum_basis_castAdd (C F : BasedChainComplex R) (n : ℤ) (i : Fin (C.rank n)) :
    (C.sum F).basis n (Fin.castAdd (F.rank n) i) = (C.basis n i, 0) := by
  show (((C.basis n).prod (F.basis n)).reindex finSumFinEquiv) (Fin.castAdd (F.rank n) i) = _
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_apply]
  rfl

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The sum of a chain isomorphism with an identity has the torsion of the isomorphism. -/
theorem isoTorsion_sumIso {C D : BasedChainComplex R} (φ : C.complex ≅ D.complex)
    (F : BasedChainComplex R) (h : ∀ n, C.rank n = D.rank n) :
    isoTorsion (sumIso φ F) (sum_rank_congr F h) = isoTorsion φ h := by
  rw [isoTorsion_eq_finprod, isoTorsion_eq_finprod]
  refine finprod_congr fun n => congrArg (· ^ ((n.negOnePow : ℤˣ) : ℤ)) ?_
  have h1 : (C.sum F).basis n = ((C.basis n).prod (F.basis n)).reindex finSumFinEquiv := rfl
  have h2 : (D.sum F).basis n = ((D.basis n).prod (F.basis n)).reindex finSumFinEquiv := rfl
  rw [h1, h2]
  exact (reducedClass_reindex _ _ _ _ _ (by simp only [Fintype.card_sum, Fintype.card_fin,
    h n])).trans (reducedClass_prodCongr_refl (C.basis n) (D.basis n) (F.basis n)
    (HomologicalComplex.Hom.isoApp φ n).toLinearEquiv (by simp only [Fintype.card_fin, h n]))

/-- The zero ranks have finite support. -/
theorem support_zero_finite : (Function.support fun _ : ℤ => (0 : ℕ)).Finite :=
  Set.finite_empty.subset fun _ hn => (hn rfl).elim

/-- The linear equivalence `M ≃ M × 0`. -/
def zeroStabEquiv (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    M ≃ₗ[Rᵐᵒᵖ] (M × ((Fin 0 → Rᵐᵒᵖ) × (Fin 0 → Rᵐᵒᵖ))) where
  toFun x := (x, 0)
  invFun p := p.1
  map_add' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_smul' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

/-- The chain isomorphism `C ≅ C ⊕ 0`, the zero complex being the simple complex of the zero
ranks. -/
noncomputable def zeroStabIso (C : BasedChainComplex R) :
    C.complex ≅ (C.sum (simple (fun _ => 0) support_zero_finite)).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (zeroStabEquiv (C.complex.X n)).toModuleIso)
    (fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Prod.ext rfl (Subsingleton.elim (α := (Fin 0 → Rᵐᵒᵖ) × (Fin 0 → Rᵐᵒᵖ)) _ _)))

/-- The chain isomorphism `C ≅ C ⊕ 0` on elements. -/
theorem zeroStabIso_hom_apply (C : BasedChainComplex R) (n : ℤ) (x : C.complex.X n) :
    ((zeroStabIso C).hom.f n).hom x = (x, 0) := rfl

/-- The chain isomorphism `C ≅ C ⊕ 0` has trivial torsion. -/
theorem isoTorsion_zeroStabIso (C : BasedChainComplex R) :
    isoTorsion (zeroStabIso C) (fun _ => rfl) = 1 := by
  refine isoTorsion_eq_one_of_forall _ _ fun n =>
    ⟨finCongr (show C.rank n = (C.sum (simple (fun _ => 0) support_zero_finite)).rank n from rfl),
      fun i => ?_⟩
  rw [zeroStabIso_hom_apply]
  exact (sum_basis_castAdd C (simple (fun _ => 0) support_zero_finite) n i).symm

namespace SimpleStabilization

/-- A chain isomorphism from a simple complex to `C`, of equal ranks, is a simple stabilization
of `C`, with the zero complex as second simple complex. -/
noncomputable def ofIso {C : BasedChainComplex R} (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (ψ : (simple (R := R) k hk).complex ≅ C.complex)
    (h : ∀ n, (simple (R := R) k hk).rank n = C.rank n) : C.SimpleStabilization where
  k := k
  k_finite := hk
  l := fun _ => 0
  l_finite := support_zero_finite
  iso := ψ ≪≫ zeroStabIso C
  rank_eq := h

/-- The torsion of the simple stabilization given by a chain isomorphism from a simple complex
is the torsion of this isomorphism. -/
theorem isoTorsion_ofIso {C : BasedChainComplex R} (k : ℤ → ℕ)
    (hk : (Function.support k).Finite) (ψ : (simple (R := R) k hk).complex ≅ C.complex)
    (h : ∀ n, (simple (R := R) k hk).rank n = C.rank n) :
    isoTorsion (ofIso k hk ψ h).iso (ofIso k hk ψ h).rank_eq = isoTorsion ψ h := by
  have h1 := isoTorsion_comp ψ (zeroStabIso C) h (fun _ => rfl)
  rw [isoTorsion_zeroStabIso, mul_one] at h1
  exact h1

/-- A simple stabilization of `C` and a chain isomorphism `φ : C ≅ D`, of equal ranks, give a
simple stabilization of `D`. -/
noncomputable def transport {C D : BasedChainComplex R} (s : C.SimpleStabilization)
    (φ : C.complex ≅ D.complex) (h : ∀ n, C.rank n = D.rank n) : D.SimpleStabilization where
  k := s.k
  k_finite := s.k_finite
  l := s.l
  l_finite := s.l_finite
  iso := s.iso ≪≫ sumIso φ (simple s.l s.l_finite)
  rank_eq n := (s.rank_eq n).trans (sum_rank_congr (simple s.l s.l_finite) h n)

/-- The torsion of the transported simple stabilization is the product of the torsion of the
stabilization and the torsion of the chain isomorphism. -/
theorem isoTorsion_transport {C D : BasedChainComplex R} (s : C.SimpleStabilization)
    (φ : C.complex ≅ D.complex) (h : ∀ n, C.rank n = D.rank n) :
    isoTorsion (s.transport φ h).iso (s.transport φ h).rank_eq =
      isoTorsion s.iso s.rank_eq * isoTorsion φ h := by
  have h1 := isoTorsion_comp s.iso (sumIso φ (simple s.l s.l_finite)) s.rank_eq
    (sum_rank_congr (simple s.l s.l_finite) h)
  rw [isoTorsion_sumIso] at h1
  exact h1

end SimpleStabilization

/-- Over a ring with invariant basis number, isomorphic based complexes have the same ranks. -/
theorem rank_eq_of_iso [InvariantBasisNumber Rᵐᵒᵖ] {C' C : BasedChainComplex R}
    (f : C'.complex ≅ C.complex) (n : ℤ) : C'.rank n = C.rank n :=
  eq_of_fin_equiv Rᵐᵒᵖ ((C'.basis n).equivFun.symm.trans
    ((HomologicalComplex.Hom.isoApp f n).toLinearEquiv.trans (C.basis n).equivFun))

end BasedChainComplex
