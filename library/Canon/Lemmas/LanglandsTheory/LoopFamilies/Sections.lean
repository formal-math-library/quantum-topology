import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lift
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Integral

/-!
# Sections of torsors on families of discs

A torsor under an affine group of finite type on the spectrum of `B⟦T⟧`, for a domain `B` of finite
type, has a point over `B'⟦T⟧` for a domain of finite type `B'` over `B` of the same dimension with
finitely many rational points over each one: a closed point of its generic closed fibre is defined
over such an algebra and lifts by smoothness.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.3.6.

## Main result

* `LanglandsTheory.LoopFamilies.exists_torsor_point`: the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open LanglandsStatement (testScheme testHom hopfGroup)
open scoped TensorProduct PowerSeries

namespace LanglandsTheory.LoopFamilies

variable {k : Type u} [Field k]

/-- Finitely many elements of a finite extension of the fraction field of a domain lie in an
algebra of finite type of the same dimension with finitely many rational points over each one. -/
theorem exists_finiteFibres_adjoin {B L : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [Field L] [Algebra B L] [Algebra k L] [IsScalarTower k B L]
    [FaithfulSMul B L] [Algebra.IsAlgebraic B L] (s : Finset L) :
    ∃ S : Subalgebra B L, ↑s ⊆ (S : Set L) ∧ Algebra.FiniteType k S ∧
      ringKrullDim S = ringKrullDim B ∧
      ∀ z : B →ₐ[k] k, {z' : S →ₐ[k] k | z'.comp (IsScalarTower.toAlgHom k B S) = z}.Finite := by
  classical
  have : ∀ x : L, ∃ c : B, c ≠ 0 ∧ IsIntegral B (c • x) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic x).exists_integral_multiple
  choose c hc hi using this
  let d := ∏ x ∈ s, c x
  have hd : algebraMap B L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective B L)).2
      (Finset.prod_ne_zero_iff.2 fun x _ => hc x)
  let s' := insert (algebraMap B L d)⁻¹ s
  let S := Algebra.adjoin B (s' : Set L)
  have : Algebra.FiniteType B S := (Subalgebra.fg_iff_finiteType S).1 ⟨s', rfl⟩
  have : Algebra.FiniteType k S := Algebra.FiniteType.trans ‹Algebra.FiniteType k B› this
  have hsub : (s : Set L) ⊆ S := fun x hx => Algebra.subset_adjoin (Finset.mem_insert_of_mem hx)
  refine ⟨S, hsub, this, ?_, fun z => ?_⟩
  · have : FaithfulSMul B S := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
      FaithfulSMul.algebraMap_injective B L (congrArg Subtype.val h)
    have : Algebra.IsAlgebraic B S :=
      .of_injective S.val Subtype.val_injective
    obtain ⟨n, hn, hdim⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := B)
    rw [hdim]
    refine Algebra.FiniteType.ringKrullDim_eq_of_trdeg_eq k ?_
    rw [← trdeg_add_eq k B (A := S), hn, trdeg_eq_zero (R := B), add_zero]
  · have hmem : ∀ x ∈ s', x ∈ S := fun x hx => Algebra.subset_adjoin hx
    let u : S := ⟨(algebraMap B L d)⁻¹, hmem _ (Finset.mem_insert_self _ _)⟩
    have hu : u * algebraMap B S d = 1 := Subtype.ext (inv_mul_cancel₀ hd)
    -- a value on every generator
    have key : ∀ x : s', {a : k | ∃ z' : S →ₐ[k] k, z'.comp (IsScalarTower.toAlgHom k B S) = z ∧
        z' ⟨x.1, hmem _ x.2⟩ = a}.Finite := by
      rintro ⟨x, hx⟩
      rcases Finset.mem_insert.1 hx with rfl | hxs
      · refine (Set.finite_singleton (z d)⁻¹).subset ?_
        rintro a ⟨z', hz', rfl⟩
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← show z' (algebraMap B S d) = z d from DFunLike.congr_fun hz' d, ← map_mul]
        exact (congrArg z' hu).trans (map_one z')
      · obtain ⟨f, hf, hfx⟩ := hi x
        have hfin : {b : k | (f.map z.toRingHom).IsRoot b}.Finite :=
          Polynomial.finite_setOfPred_isRoot (hf.map _).ne_zero
        refine (hfin.image fun b => b / z (c x)).subset ?_
        rintro a ⟨z', hz', rfl⟩
        have hzc : ∀ b, z' (algebraMap B S b) = z b := DFunLike.congr_fun hz'
        let y : S := ⟨x, hsub hxs⟩
        have hy : f.eval₂ (algebraMap B S) (algebraMap B S (c x) * y) = 0 := by
          refine Subtype.val_injective (α := L) ?_
          rw [← Subalgebra.coe_val, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
          change f.eval₂ (algebraMap B L) (algebraMap B L (c x) * x) = _
          rw [← Algebra.smul_def, hfx]
          rfl
        have hz0 : z (c x) ≠ 0 := fun h0 => by
          have h1 := congrArg z' hu
          rw [map_mul, hzc, map_one, map_prod, Finset.prod_eq_zero hxs h0, mul_zero] at h1
          exact zero_ne_one h1
        refine ⟨z (c x) * z' y, ?_, mul_div_cancel_left₀ _ hz0⟩
        have h := congrArg z'.toRingHom hy
        rw [Polynomial.hom_eval₂, map_zero] at h
        change f.eval₂ (z'.toRingHom.comp (algebraMap B S)) (z' _) = 0 at h
        rw [show z'.toRingHom.comp (algebraMap B S) = z.toRingHom from RingHom.ext hzc,
          map_mul, hzc, ← Polynomial.eval_map] at h
        exact h
    have hv : Set.InjOn (fun (z' : S →ₐ[k] k) (x : s') => z' ⟨x.1, hmem _ x.2⟩)
        {z' | z'.comp (IsScalarTower.toAlgHom k B S) = z} := fun z₁ h₁ z₂ h₂ h => by
      refine AlgHom.ext fun ⟨a, ha⟩ => ?_
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact congrFun h ⟨x, hx⟩
      | algebraMap b =>
        exact (DFunLike.congr_fun h₁ b).trans (DFunLike.congr_fun h₂ b).symm
      | add a b ha hb iha ihb =>
        exact (map_add z₁ ⟨a, ha⟩ ⟨b, hb⟩).trans
          ((congrArg₂ (· + ·) iha ihb).trans (map_add z₂ ⟨a, ha⟩ ⟨b, hb⟩).symm)
      | mul a b ha hb iha ihb =>
        exact (map_mul z₁ ⟨a, ha⟩ ⟨b, hb⟩).trans
          ((congrArg₂ (· * ·) iha ihb).trans (map_mul z₂ ⟨a, ha⟩ ⟨b, hb⟩).symm)
    refine Set.Finite.of_finite_image (Set.Finite.subset (Set.Finite.pi' key) ?_) hv
    rintro _ ⟨z', hz', rfl⟩ x
    exact ⟨z', hz', rfl⟩

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {B R : CommAlgCat.{u} k} [IsDomain B] [Algebra.FiniteType k B]

/-- **A torsor on a family of discs has a point after an extension with finite rational fibres.** -/
theorem exists_torsor_point (e : (R : Type u) ≃ₐ[k] (B : Type u)⟦X⟧)
    (P : SchemeTorsor (hopfGroup k H) (testScheme R)) :
    ∃ (B' : CommAlgCat.{u} k) (ι : B ⟶ B'), IsDomain B' ∧ Algebra.FiniteType k B' ∧
      Function.Injective ι.hom ∧ ringKrullDim B' = ringKrullDim B ∧
      (∀ z : B ⟶ CommAlgCat.of k k, {z' : B' ⟶ CommAlgCat.of k k | ι ≫ z' = z}.Finite) ∧
      ∃ q : testScheme (CommAlgCat.of k (B' : Type u)⟦X⟧) ⟶ P.tot,
        q ≫ P.proj = testHom (CommAlgCat.ofHom ((PowerSeries.mapAlgHom ι.hom).comp e.toAlgHom)) := by
  classical
  obtain ⟨A, _, _, _, _, ρ, hρ, i, hi⟩ := SchemeTorsor.exists_isModel (H := H) (S := R) P
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := hi.isTorsor.smooth
  have := hi.isTorsor.faithfullyFlat
  let _ : Algebra (B : Type u)⟦X⟧ R := e.symm.toRingHom.toAlgebra
  let _ : Algebra (B : Type u)⟦X⟧ A := ((algebraMap R A).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower (B : Type u)⟦X⟧ R A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth (B : Type u)⟦X⟧ R := .of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId _ R) e.symm.bijective)
  have : Algebra.FormallySmooth (B : Type u)⟦X⟧ A := .comp _ R A
  -- a closed point of the generic closed fibre
  let K := FractionRing (B : Type u)
  let _ : Algebra R K := ((algebraMap B K).comp
    (PowerSeries.constantCoeff.comp e.toRingHom)).toAlgebra
  obtain ⟨L, _, _, _, p, hp'⟩ : ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      Module.Finite K L ∧ ∃ p : A →+* L,
        ∀ r, p (algebraMap R A r) = algebraMap K L (algebraMap R K r) := by
    have : Nontrivial (K ⊗[R] A) := Module.FaithfullyFlat.rTensor_nontrivial R A K
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[R] A)
    refine ⟨(K ⊗[R] A) ⧸ m, Ideal.Quotient.field m, inferInstance, ?_, (Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A).toRingHom, fun r => ?_⟩
    · let := Ideal.Quotient.field m
      exact finite_of_finite_type_of_isJacobsonRing K ((K ⊗[R] A) ⧸ m)
    · exact congrArg (Ideal.Quotient.mk m) ((AlgHom.commutes
        (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) r).trans
        (Algebra.TensorProduct.algebraMap_apply r))
  let _ : Algebra B L := ((algebraMap K L).comp (algebraMap B K)).toAlgebra
  have : IsScalarTower B K L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra k L := ((algebraMap B L).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k B L := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((algebraMap K L).injective.comp (IsFractionRing.injective B K))
  have : Algebra.IsAlgebraic B K := IsLocalization.isAlgebraic K (nonZeroDivisors (B : Type u))
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Algebra.IsAlgebraic B L := Algebra.IsAlgebraic.trans B K L
  have hp : ∀ r, p (algebraMap R A r) = algebraMap B L (PowerSeries.constantCoeff (e r)) := hp'
  -- it is defined over an algebra with finite fibres
  obtain ⟨g, hg⟩ : (⊤ : Subalgebra R A).FG := Algebra.FiniteType.out
  obtain ⟨S, hsub, hS, hdim, hfib⟩ := exists_finiteFibres_adjoin (k := k) (B := B) (g.image p)
  have hpS : ∀ a, p a ∈ S := fun a => by
    have ha : a ∈ Algebra.adjoin R (g : Set A) := hg ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hsub (Finset.mem_image_of_mem _ hx)
    | algebraMap r => rw [hp]; exact S.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb
  have hinj : Function.Injective (algebraMap B S) := fun a b h =>
    FaithfulSMul.algebraMap_injective B L (congrArg Subtype.val h)
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp (R := B) (R' := S) (T := A)
    (p.codRestrict S.toSubsemiring hpS) fun f => Subtype.ext
      ((hp (e.symm f)).trans (congrArg (fun y => algebraMap B L (PowerSeries.constantCoeff y))
        (e.apply_symm_apply f)))
  refine ⟨CommAlgCat.of k S, CommAlgCat.ofHom (IsScalarTower.toAlgHom k B S), inferInstanceAs
    (IsDomain S), hS, hinj, hdim, fun z => ?_, ?_⟩
  · refine ((hfib z.hom).image CommAlgCat.ofHom).subset fun z' hz' =>
      ⟨z'.hom, congrArg CommAlgCat.Hom.hom hz', rfl⟩
  let σ : A →ₐ[k] S⟦X⟧ :=
    { q with
      commutes' := fun a => by
        change q (algebraMap k A a) = _
        rw [IsScalarTower.algebraMap_apply k R A]
        have h := hq (e (algebraMap k R a))
        rw [show algebraMap (B : Type u)⟦X⟧ A (e (algebraMap k R a)) =
          algebraMap R A (algebraMap k R a) from congrArg (algebraMap R A) (e.symm_apply_apply _),
          e.commutes, PowerSeries.algebraMap_apply] at h
        refine h.trans ?_
        rw [PowerSeries.map_C, PowerSeries.algebraMap_apply, ← IsScalarTower.algebraMap_apply] }
  refine ⟨algHomEquivSpec σ ≫ i.inv, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi.inv_proj).trans
    ((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun r => ?_))))
  have h := hq (e r)
  rwa [show algebraMap (B : Type u)⟦X⟧ A (e r) = algebraMap R A r from
    congrArg (algebraMap R A) (e.symm_apply_apply r)] at h

end LanglandsTheory.LoopFamilies

end
