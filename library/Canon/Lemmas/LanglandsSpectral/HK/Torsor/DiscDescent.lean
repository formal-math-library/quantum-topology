import Canon.Lemmas.LanglandsSpectral.HK.Torsor.CompleteBase
import Canon.Lemmas.LanglandsStatement.Hecke.Modification
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctionsMap

/-!
# Torsors on discs descend to algebras of finite type

Let a tuple of points of the curve come from an algebra of finite type inside the parameters.
The functions on its disc are complete for the ideal of the graphs, with quotients that are
projective over the parameters and change with them by extension of scalars.  So a torsor on the
disc comes from that of a larger algebra of finite type inside the parameters.

## Main results

* `LanglandsSpectral.isAdicComplete_discKer`
* `LanglandsSpectral.exists_discTorsor_descended`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra RightComodule ClassicalLanglands
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {A : Type u} [CommRing A] [Algebra k A]
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}

omit [IsAlgClosed k] in
/-- The functions on the disc are complete for the ideal of the graphs. -/
theorem isAdicComplete_discKer (x : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)) :
    IsAdicComplete (discKer x 0) (discRing x) where
  haus' r hr := eq_zero_of_forall_mem_discKer x r fun n => by
    simpa [discKer_eq_pow x n, SModEq.sub_mem] using hr (n + 1)
  prec' f hf := by
    have hle : ∀ m n, m ≤ n → f m - f n ∈ discKer x 0 ^ m := fun m n h => by
      simpa [SModEq.sub_mem] using hf h
    obtain ⟨C, hC⟩ := exists_sub_mem_discKer x (fun n => f (n + 1)) fun n => by
      rw [discKer_eq_pow, ← neg_sub, neg_mem_iff]
      exact hle _ _ (Nat.le_succ _)
    refine ⟨C, fun n => ?_⟩
    have h₂ := hC n
    rw [discKer_eq_pow] at h₂
    simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [show f n - C = (f n - f (n + 1)) - (C - f (n + 1)) by abel]
    exact sub_mem (hle _ _ (Nat.le_succ _)) (Ideal.pow_le_pow_right (Nat.le_succ _) h₂)

/-- On a subalgebra to which the tuple descends the reduced functions on the disc are functions
on the disc. -/
theorem injective_quotientMap_discHom {S : Subalgebra k A}
    {x : I → ((Spec (.of S)).asOver (Spec (.of k)) ⟶ X)}
    (hy : ∀ j, y j = algHomEquivSpec S.val ≫ x j)
    (h : discKer x 0 ≤ (discKer y 0).comap (discHom hy)) :
    Function.Injective (Ideal.quotientMapₐ (discKer y 0) (discHom hy) h) := by
  obtain ⟨θ, hθ, hθe⟩ := exists_quotient_change_discHom hy 1
  let _ := (S.val : S →ₐ[k] A).toRingHom.toAlgebra
  have := (isBandIdeal_discKer x).projective_quotient 1
  let ε : (discRing x ⧸ discKer x 0) →ₗ[S] discRing x ⧸ discKer x 0 ^ 1 :=
    (Ideal.quotientEquivAlgOfEq S (pow_one (discKer x 0)).symm).toLinearMap
  have hflat : Function.Injective fun q : discRing x ⧸ discKer x 0 ^ 1 =>
      (1 : A) ⊗ₜ[S] q := by
    intro q q' e
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap
      (M := discRing x ⧸ discKer x 0 ^ 1) (Algebra.linearMap S A) Subtype.val_injective
    refine (TensorProduct.lid S (discRing x ⧸ discKer x 0 ^ 1)).symm.injective (hinj ?_)
    simp only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply,
      map_one]
    exact e
  intro q q' e
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective q'
  have key : θ (1 ⊗ₜ Ideal.Quotient.mk (discKer x 0 ^ 1) s) =
      θ (1 ⊗ₜ Ideal.Quotient.mk (discKer x 0 ^ 1) s') := by
    rw [hθe, hθe, map_one, one_mul, one_mul]
    simpa [Ideal.Quotient.eq] using e
  simpa [Ideal.Quotient.eq] using hflat (hθ.1 key)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- **A torsor on the disc descends to a finitely generated subalgebra** of the parameters over
one to which the tuple descends. -/
theorem exists_discTorsor_descended {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (T : AffineTorsor k H (discRing y)) {S : Subalgebra k A} (hS : S.FG)
    (x : I → ((Spec (.of S)).asOver (Spec (.of k)) ⟶ X))
    (hy : ∀ j, y j = algHomEquivSpec S.val ≫ x j) :
    ∃ (S' : Subalgebra k A) (h : S ≤ S') (hy' : ∀ j, y j = algHomEquivSpec S'.val ≫
        paramTuple x (Subalgebra.inclusion h) j), S'.FG ∧
      ∃ T' : AffineTorsor k H (discRing (paramTuple x (Subalgebra.inclusion h))),
        Nonempty (AffineTorsor.Hom (discHom hy') T' T) := by
  classical
  obtain ⟨C, _, _, hC, U, φ, ⟨e⟩⟩ := exists_hom_of_frames hμ T
  obtain ⟨θ, hθ, hθe⟩ := exists_quotient_change_discHom hy 1
  let _ := (S.val : S →ₐ[k] A).toRingHom.toAlgebra
  obtain ⟨gen, hgen⟩ := (inferInstance : Algebra.FiniteType k C).out
  choose t ht using fun c : gen => hθ.2 (Ideal.Quotient.mk _ (φ c))
  choose L hL using fun c : gen => TensorProduct.exists_finset (t c)
  let E : Finset A := Finset.univ.biUnion fun c => (L c).image Prod.fst
  let S' : Subalgebra k A := S ⊔ Algebra.adjoin k (E : Set A)
  have h : S ≤ S' := le_sup_left
  let x' := paramTuple x (Subalgebra.inclusion h)
  have hy' : ∀ j, y j = algHomEquivSpec S'.val ≫ x' j := fun j => by
    rw [hy j, show S.val = S'.val.comp (Subalgebra.inclusion h) from rfl, algHomEquivSpec_comp,
      Category.assoc]
  have hle : discKer x' 0 ≤ (discKer y 0).comap (discHom hy') :=
    Ideal.map_le_iff_le_comap.1 (map_discKer_discHom hy').le
  let M := Ideal.quotientMapₐ (discKer y 0) (discHom hy') hle
  have hM := injective_quotientMap_discHom hy' hle
  let φ' : C →ₐ[k] discRing y ⧸ discKer y 0 := (Ideal.Quotient.mkₐ k (discKer y 0)).comp φ
  have hrange : ∀ c, φ' c ∈ M.range := by
    suffices Algebra.adjoin k (gen : Set C) ≤ M.range.comap φ' from
      fun c => this (hgen ▸ Algebra.mem_top)
    refine Algebra.adjoin_le fun c hc => ?_
    have e₁ := ht ⟨c, hc⟩
    rw [hL, map_sum] at e₁
    let q := (Ideal.quotientEquivAlgOfEq k (pow_one (discKer y 0))).toAlgHom
    have e₂ : φ' c = ∑ p ∈ L ⟨c, hc⟩, q (θ (p.1 ⊗ₜ[S] p.2)) := by
      rw [← map_sum, e₁]
      rfl
    show φ' c ∈ M.range
    rw [e₂]
    refine sum_mem fun p hp => ?_
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective p.2
    have hp₁ : p.1 ∈ S' := le_sup_right (a := S) (Algebra.subset_adjoin (Finset.mem_biUnion.2
      ⟨⟨c, hc⟩, Finset.mem_univ _, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩))
    rw [← hs, hθe]
    refine ⟨Ideal.Quotient.mk _ (algebraMap S' (discRing x') ⟨p.1, hp₁⟩ *
      discHom (y := x') (g := Subalgebra.inclusion h) (fun _ => rfl) s), ?_⟩
    show Ideal.Quotient.mk _ (discHom hy' _) = Ideal.Quotient.mk _ _
    rw [map_mul, discHom_algebraMap]
    refine congrArg (fun z => Ideal.Quotient.mk _ (_ * z)) ?_
    exact DFunLike.congr_fun (discHom_comp (fun _ => rfl) hy' hy rfl) s
  let φ₀ : C →ₐ[k] discRing x' ⧸ discKer x' 0 :=
    (AlgEquiv.ofInjective M hM).symm.toAlgHom.comp (φ'.codRestrict M.range hrange)
  have hφ₀ : M.comp φ₀ = φ' := AlgHom.ext fun c => congrArg Subtype.val
    ((AlgEquiv.ofInjective M hM).apply_symm_apply (φ'.codRestrict M.range hrange c))
  have := isAdicComplete_discKer x'
  have := isAdicComplete_discKer y
  obtain ⟨T', hT'⟩ := exists_hom_of_complete_model e (discHom hy') hle φ₀ hφ₀
  exact ⟨S', h, hy', hS.sup (Subalgebra.fg_adjoin_finset E), T', hT'⟩

end LanglandsSpectral
