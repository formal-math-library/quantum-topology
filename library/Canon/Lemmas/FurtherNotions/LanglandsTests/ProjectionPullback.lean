import Canon.Lemmas.FurtherNotions.LanglandsTests.ExternalUniversal
import Canon.Lemmas.FurtherNotions.LanglandsTests.PullbackUniversal

/-!
# The pullback of a D-module along a projection

The pullback of `M` along the projection of a product of affine spaces to the first factor is the
external product of `M` with the structure sheaf of the second.

## Main results

* `FurtherNotions.LanglandsTests.exists_pullback_projection_iso`
-/

noncomputable section

open CategoryTheory AffineDModule

open MvPolynomial (pderiv rename)

universe u

namespace FurtherNotions.LanglandsTests

variable {k : Type u} [CommRing k] {σ τ ι : Type}

/-- The functions in some of the coordinates, as differential operators. -/
theorem operatorInclusion_ofPolynomial (φ : σ ↪ ι) (q : MvPolynomial σ k) :
    operatorInclusion φ (WeylAlgebra.ofPolynomial q) = WeylAlgebra.ofPolynomial (rename φ q) := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (operatorInclusion φ).comp WeylAlgebra.ofPolynomial)
    (g := WeylAlgebra.ofPolynomial.comp (rename φ)) fun i => ?_) q
  simp [operatorInclusion_X]

/-- The pullback along the projection to the first factor is the external product with the
structure sheaf of the second, the inverse image of `m` being `m ⊠ 1`. -/
theorem exists_pullback_projection_iso [Fintype σ] (M : ModuleCat.{u} (WeylAlgebra k σ)) :
    ∃ e : pullback (fun i : σ => (MvPolynomial.X (.inl i) : MvPolynomial (σ ⊕ τ) k)) M ≅
        externalProduct M (structureSheaf k τ),
      ∀ m : M, e.hom.hom (pullbackSection _ M m) =
        externalProductSection M (structureSheaf k τ) m (functionSection 1) := by
  let p : σ → MvPolynomial (σ ⊕ τ) k := fun i => MvPolynomial.X (.inl i)
  let O := structureSheaf k τ
  let one : O := functionSection (1 : MvPolynomial τ k)
  have hp : ∀ q, MvPolynomial.aeval p q = rename (Function.Embedding.inl : σ ↪ σ ⊕ τ) q :=
    DFunLike.congr_fun (MvPolynomial.algHom_ext fun i => by simp [p])
  have hpd : ∀ (i : σ ⊕ τ) {Q : ModuleCat.{u} (WeylAlgebra k (σ ⊕ τ))} (f : M → Q) (m : M),
      ∑ j, WeylAlgebra.ofPolynomial (pderiv i (p j)) • f ((WeylAlgebra.D j : WeylAlgebra k σ) • m) =
        i.elim (fun j => f ((WeylAlgebra.D j : WeylAlgebra k σ) • m)) fun _ => 0 := fun i Q f m => by
    classical
    rcases i with i | i
    · rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [MvPolynomial.pderiv_X_of_ne (by simpa using hj), map_zero, zero_smul]) (by simp)]
      rw [MvPolynomial.pderiv_X_self, map_one, one_smul]
      rfl
    · exact Finset.sum_eq_zero fun j _ => by
        rw [MvPolynomial.pderiv_X_of_ne (by simp), map_zero, zero_smul]
  obtain ⟨u, hu, -⟩ := existsUnique_pullback_hom p (M := M)
    ((externalSectionHom M O).flip one) (fun q m => by
      rw [AddMonoidHom.flip_apply, ← inl_smul_section, operatorInclusion_ofPolynomial, hp]
      rfl) fun i m => by
      rw [hpd]
      rcases i with i | i
      · exact D_inl_smul_section i m one
      · refine (D_inr_smul_section i m one).trans ?_
        rw [D_smul_functionSection, Derivation.map_one_eq_zero]
        exact map_zero (externalSectionHom M O m)
  let N := pullback p M
  let e : MvPolynomial τ k →+ M →+ N := AddMonoidHom.mk' (fun q =>
      (DistribSMul.toAddMonoidHom N (operatorInclusion (.inr : τ ↪ σ ⊕ τ)
        (WeylAlgebra.ofPolynomial q))).comp (sectionHom p M)) fun q q' =>
    AddMonoidHom.ext fun m => by
      show operatorInclusion (.inr : τ ↪ σ ⊕ τ) (WeylAlgebra.ofPolynomial (q + q')) •
        sectionHom p M m = _
      rw [map_add, map_add, add_smul]
      rfl
  let f : M →+ O →+ N := e.flip
  have hf : ∀ m (q : MvPolynomial τ k), f m (functionSection q) =
      operatorInclusion (.inr : τ ↪ σ ⊕ τ) (WeylAlgebra.ofPolynomial q) • sectionHom p M m :=
    fun _ _ => rfl
  have hs : ∀ (a : WeylAlgebra k σ) (m : M), sectionHom p M (a • m) =
      operatorInclusion (.inl : σ ↪ σ ⊕ τ) a • sectionHom p M m := fun a => by
    induction a using operator_induction with
    | const c =>
      intro m
      have h := sectionHom_smul p M (MvPolynomial.C c) m
      rwa [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
        ← AlgHom.commutes (operatorInclusion (.inl : σ ↪ σ ⊕ τ))] at h
    | X i =>
      intro m
      have h := sectionHom_smul p M (MvPolynomial.X i) m
      rw [operatorInclusion_X]
      rwa [MvPolynomial.aeval_X, WeylAlgebra.ofPolynomial_X, WeylAlgebra.ofPolynomial_X] at h
    | D i =>
      intro m
      rw [operatorInclusion_D]
      exact ((D_smul_pullbackSection p M (.inl i) m).trans (hpd _ (sectionHom p M) m)).symm
    | mul a b ha hb => intro m; rw [mul_smul, ha, hb, map_mul, mul_smul]
    | add a b ha hb => intro m; rw [add_smul, map_add, ha, hb, map_add, add_smul]
  have hfO : ∀ (r : MvPolynomial τ k) (m : M) (q : O), f m (WeylAlgebra.ofPolynomial r • q) =
      operatorInclusion (.inr : τ ↪ σ ⊕ τ) (WeylAlgebra.ofPolynomial r) • f m q := fun r m q => by
    refine (congrArg (f m) (Connection.ofPolynomial_smul_section
      (N := ModuleCat.of (MvPolynomial τ k) (MvPolynomial τ k)) _ r q)).trans
      ((hf m (r * (show MvPolynomial τ k from q))).trans ?_)
    rw [map_mul, map_mul, mul_smul]
    rfl
  have hD : ∀ (j : τ) (m : M),
      operatorInclusion (.inr : τ ↪ σ ⊕ τ) (WeylAlgebra.D j : WeylAlgebra k τ) •
        sectionHom p M m = 0 := fun j m => by
    rw [operatorInclusion_D]
    exact (D_smul_pullbackSection p M (.inr j) m).trans (hpd _ (sectionHom p M) m)
  have hfD : ∀ (j : τ) (m : M) (q : MvPolynomial τ k),
      f m ((WeylAlgebra.D j : WeylAlgebra k τ) • functionSection q) =
        operatorInclusion (.inr : τ ↪ σ ⊕ τ) (WeylAlgebra.D j) • f m (functionSection q) :=
    fun j m q => by
      rw [D_smul_functionSection, hf, hf, smul_smul, ← map_mul, WeylAlgebra.D_mul_ofPolynomial,
        map_add, add_smul, map_mul, mul_smul, hD, smul_zero, zero_add]
  obtain ⟨v, hv, -⟩ := existsUnique_externalProduct_hom (Q := N) f (fun a m q => by
      refine (hf (a • m) q).trans (Eq.trans ?_ (congrArg _ (hf m q).symm))
      rw [hs, smul_smul, smul_smul, (operatorInclusion_commute a _).eq]) fun b => by
      induction b using operator_induction with
      | const c =>
        rw [← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := τ))]
        exact hfO _
      | X j =>
        rw [← WeylAlgebra.ofPolynomial_X]
        exact hfO _
      | D j => exact hfD j
      | mul a b ha hb => intro m q; rw [mul_smul, ha, hb, map_mul, mul_smul]
      | add a b ha hb => intro m q; rw [add_smul, map_add, ha, hb, map_add, add_smul]
  refine ⟨⟨u, v, ?_, ?_⟩, hu⟩
  · obtain ⟨w, -, hw⟩ := existsUnique_pullback_hom p (N := N) (sectionHom p M) (sectionHom_smul p M)
      (D_smul_pullbackSection p M)
    refine (hw (u ≫ v) fun m => (congrArg v.hom (hu m)).trans ((hv m one).trans ?_)).trans
      (hw (𝟙 N) fun m => rfl).symm
    rw [hf, map_one, map_one, one_smul]
  · obtain ⟨w, -, hw⟩ := existsUnique_externalProduct_hom (externalSectionHom M O)
      (fun a m n => (inl_smul_section M O a m n).symm) fun b m n => (inr_smul_section M O b m n).symm
    refine (hw (v ≫ u) fun m q => (congrArg u.hom ((hv m q).trans (hf m q))).trans ?_).trans
      (hw (𝟙 _) fun m q => rfl).symm
    rw [map_smul]
    refine (congrArg _ (hu m)).trans ((inr_smul_section M O _ m one).trans ?_)
    exact congrArg (externalSectionHom M O m) ((Connection.ofPolynomial_smul_section
      (N := ModuleCat.of (MvPolynomial τ k) (MvPolynomial τ k)) _ q (1 : MvPolynomial τ k)).trans
        (mul_one (show MvPolynomial τ k from q)))

end FurtherNotions.LanglandsTests
