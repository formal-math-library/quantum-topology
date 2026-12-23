import Canon.ClassicalLanglands.Representation.Regular
import Canon.Lemmas.Links3.Proofs.Hopf.FiniteComodules

/-!
# Direct sums and monomorphisms of comodules in the two parts of the library

* `exists_prodObj_equiv`: the direct sum of two finite-dimensional comodules is that of the family
  which they form.
* `exists_normalMono`: a monomorphism of finite-dimensional comodules, as the kernel of its
  cokernel, is a normal monomorphism.
-/

open Canon CategoryTheory DirectSum Published3.Links.FiniteComodules

universe u v

namespace Published3.Links.ComoduleSums

variable {k : Type u} [Field k] {H : Type v} [AddCommGroup H] [Module k H] [Coalgebra k H]
  {V W : FDComodule k H}

/-- The direct sum of a family with two members is their product. -/
theorem exists_prod_equiv_directSum (M : ULift.{u} Bool → Type u) [∀ b, AddCommGroup (M b)]
    [∀ b, Module k (M b)] [DecidableEq (ULift.{u} Bool)] :
    ∃ e : (M ⟨false⟩ × M ⟨true⟩) ≃ₗ[k] ⨁ b, M b,
      (∀ x, e (x, 0) = lof k _ M ⟨false⟩ x) ∧ ∀ y, e (0, y) = lof k _ M ⟨true⟩ y := by
  refine ⟨.ofLinearMap (.coprod (lof k _ M ⟨false⟩) (lof k _ M ⟨true⟩))
    (.prod (component k _ M ⟨false⟩) (component k _ M ⟨true⟩))
    (DirectSum.linearMap_ext k ?_) (LinearMap.prod_ext ?_ ?_), ?_, ?_⟩
  · rintro ⟨_ | _⟩ <;> ext <;> simp [component.of]
  · ext <;> simp [component.of]
  · ext <;> simp [component.of]
  · simp
  · simp

variable (V W) in
/-- Two finite-dimensional comodules as a family of comodules. -/
abbrev pair (b : ULift.{u} Bool) : Comod.{u, v, u} k H :=
  ((toFDComod k H).obj (bif b.down then W else V)).toComod

variable (V W) in
/-- The direct sum of two comodules is the direct sum of the family that they form. -/
theorem exists_prodObj_equiv : ∃ e : FDComodule.prodObj V W ≃ₗ[k] Comod.directSum (pair V W),
    (Comod.directSum (pair V W)).coact ∘ₗ e.toLinearMap =
      e.toLinearMap.rTensor H ∘ₗ (FDComodule.prodObj V W).coact := by
  classical
  obtain ⟨e, h₁, h₂⟩ := exists_prod_equiv_directSum (k := k) fun b => (pair V W b).carrier
  have h₁' : e.toLinearMap ∘ₗ LinearMap.inl k V W =
    lof k _ (fun b => (pair V W b).carrier) ⟨false⟩ := LinearMap.ext h₁
  have h₂' : e.toLinearMap ∘ₗ LinearMap.inr k V W =
    lof k _ (fun b => (pair V W b).carrier) ⟨true⟩ := LinearMap.ext h₂
  refine ⟨e, LinearMap.prod_ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun y => ?_)⟩
  · refine ((congrArg _ (h₁ x)).trans (Comod.directSumCoact_lof (pair V W) ⟨false⟩ x)).trans ?_
    refine (LinearMap.congr_fun (congrArg (LinearMap.rTensor H) h₁') _).symm.trans ?_
    exact (LinearMap.rTensor_comp_apply H e.toLinearMap (LinearMap.inl k V W) _).trans
      (congrArg _ (LinearMap.congr_fun (FDComodule.prodCoact_inl V W) x))
  · refine ((congrArg _ (h₂ y)).trans (Comod.directSumCoact_lof (pair V W) ⟨true⟩ y)).trans ?_
    refine (LinearMap.congr_fun (congrArg (LinearMap.rTensor H) h₂') _).symm.trans ?_
    exact (LinearMap.rTensor_comp_apply H e.toLinearMap (LinearMap.inr k V W) _).trans
      (congrArg _ (LinearMap.congr_fun (FDComodule.prodCoact_inr V W) y))

/-- A monomorphism of comodules is a normal monomorphism, the kernel of its cokernel. -/
theorem exists_normalMono (f : V ⟶ W) [Mono f] : ∃ N : NormalMono f,
    N.Z = FDComodule.cokerObj f ∧ HEq N.g (FDComodule.cokerπ f) ∧
      HEq N.isLimit (FDComodule.monoIsKernel f) :=
  ⟨⟨_, _, FDComodule.comp_cokerπ f, FDComodule.monoIsKernel f⟩, rfl, HEq.rfl, HEq.rfl⟩

end Published3.Links.ComoduleSums
