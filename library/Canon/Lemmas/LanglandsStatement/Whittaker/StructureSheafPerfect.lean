import Canon.ClassicalLanglands.AffineDModule
import Canon.Lemmas.ClassicalLanglands.Exponential.Action
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The structure sheaf of affine space is a perfect D-module

Right multiplications by the derivations form a regular family on the Weyl algebra with quotient
the structure sheaf `k[X]`: in the normally ordered symbols they are multiplication by the fibre
variables. So the structure sheaf lies in every triangulated class containing the Weyl algebra.
This gives that de Rham cohomology on affine space commutes with direct sums.

## Main results

* `AffineDModule.isRegularFamily_structureSheaf`: the regular family.
* `AffineDModule.structureSheaf_mem`: perfectness of the structure sheaf.
-/

noncomputable section

open CategoryTheory MvPolynomial

universe w u

namespace AffineDModule

variable {k : Type u} [Field k] {n : ℕ}

open Monodromic (Weyl.induction_left Weyl.symbol_bijective Weyl.action_X Weyl.action_D)

/-- Restriction of a symbol to the zero section. -/
def zeroSection : MvPolynomial (Fin n ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval (Sum.elim MvPolynomial.X 0)

/-- The symbol action commutes with multiplication by the fibre variables. -/
theorem symbolAction_X_inr_mul (a : WeylAlgebra k (Fin n)) (i : Fin n)
    (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    WeylAlgebra.symbolAction k (Fin n) a (MvPolynomial.X (.inr i) * f) =
      MvPolynomial.X (.inr i) * WeylAlgebra.symbolAction k (Fin n) a f := by
  induction a using Weyl.induction_left generalizing f with
  | one => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | smul c a ha => simp [ha]
  | X j a ha =>
    rw [map_mul (WeylAlgebra.symbolAction k (Fin n)), Module.End.mul_apply, Module.End.mul_apply, ha, Weyl.action_X, Weyl.action_X,
      mul_left_comm]
  | D j a ha =>
    classical
    rw [map_mul (WeylAlgebra.symbolAction k (Fin n)), Module.End.mul_apply, Module.End.mul_apply, ha, Weyl.action_D, Weyl.action_D,
      pderiv_mul, pderiv_X_of_ne (by simp), zero_mul, zero_add]
    ring

/-- Right multiplication by a derivation is multiplication by a fibre variable on symbols. -/
theorem symbol_mul_D (a : WeylAlgebra k (Fin n)) (i : Fin n) :
    WeylAlgebra.symbol k (Fin n) (a * WeylAlgebra.D i) =
      MvPolynomial.X (.inr i) * WeylAlgebra.symbol k (Fin n) a := by
  show WeylAlgebra.symbolAction k (Fin n) (a * WeylAlgebra.D i) 1 = _
  rw [map_mul (WeylAlgebra.symbolAction k (Fin n)), Module.End.mul_apply, Weyl.action_D,
    pderiv_one, add_zero, symbolAction_X_inr_mul]
  rfl

theorem zeroSection_pderiv (i : Fin n) (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    zeroSection (pderiv (.inl i) f) = pderiv i (zeroSection f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [zeroSection, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    classical
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hp, pderiv_mul]
    rcases j with j | j <;>
      simp [zeroSection, pderiv_X, Pi.single_apply, apply_ite (aeval (Sum.elim MvPolynomial.X 0))]

/-- A coordinate acts on the structure sheaf by multiplication. -/
theorem X_smul_functionSection (i : Fin n) (p : MvPolynomial (Fin n) k) :
    (WeylAlgebra.X i : WeylAlgebra k (Fin n)) • functionSection p =
      functionSection (MvPolynomial.X i * p) := by
  rw [← WeylAlgebra.ofPolynomial_X]
  exact Connection.ofPolynomial_smul_section
    (N := ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) _ _ p

/-- A constant acts on the structure sheaf by multiplication. -/
theorem algebraMap_smul_functionSection (c : k) (p : MvPolynomial (Fin n) k) :
    algebraMap k (WeylAlgebra k (Fin n)) c • functionSection p = functionSection (c • p) := by
  rw [← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)), Algebra.smul_def c p]
  exact Connection.ofPolynomial_smul_section
    (N := ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) _ _ p

/-- The action on the section `1` of the structure sheaf is the symbol restricted to the zero
section. -/
theorem smul_one_structureSheaf (a : WeylAlgebra k (Fin n)) :
    a • functionSection (1 : MvPolynomial (Fin n) k) =
      functionSection (zeroSection (WeylAlgebra.symbol k (Fin n) a)) := by
  induction a using Weyl.induction_left with
  | one =>
    rw [one_smul]
    show (1 : MvPolynomial (Fin n) k) = zeroSection (WeylAlgebra.symbolAction k (Fin n) 1 1)
    simp
  | add a b ha hb => rw [add_smul, ha, hb, map_add, map_add]; rfl
  | smul c a ha =>
    rw [map_smul, map_smul, Algebra.smul_def, mul_smul, ha, algebraMap_smul_functionSection]
  | X i a ha =>
    rw [mul_smul, ha, X_smul_functionSection]
    show functionSection _ = functionSection
      (zeroSection (WeylAlgebra.symbolAction k (Fin n) (WeylAlgebra.X i * a) 1))
    rw [map_mul (WeylAlgebra.symbolAction k (Fin n)), Module.End.mul_apply, Weyl.action_X]
    congr 1
    simp [zeroSection]
    rfl
  | D i a ha =>
    rw [mul_smul, ha, D_smul_functionSection]
    show functionSection _ = functionSection
      (zeroSection (WeylAlgebra.symbolAction k (Fin n) (WeylAlgebra.D i * a) 1))
    rw [map_mul (WeylAlgebra.symbolAction k (Fin n)), Module.End.mul_apply, Weyl.action_D,
      map_add, zeroSection_pderiv]
    congr 1
    simp [zeroSection]
    rfl

/-- Right multiplication by a derivation, as a map of left modules. -/
abbrev mulRightD (i : Fin n) : WeylAlgebra k (Fin n) →ₗ[WeylAlgebra k (Fin n)]
    WeylAlgebra k (Fin n) :=
  LinearMap.toSpanSingleton _ _ (WeylAlgebra.D i)

theorem mulRightD_comm (i j : Fin n) :
    mulRightD (k := k) i ∘ₗ mulRightD j = mulRightD j ∘ₗ mulRightD i := by
  refine LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc,
    WeylAlgebra.D_mul_comm]

/-- The sum of the images of right multiplications by derivations is, on symbols, the ideal of
the corresponding fibre variables. -/
theorem mem_iSup_range_mulRightD (p : Fin n → Prop) (a : WeylAlgebra k (Fin n)) :
    a ∈ ⨆ i : {i // p i}, LinearMap.range (mulRightD (k := k) i.1) ↔
      WeylAlgebra.symbol k (Fin n) a ∈
        Ideal.span (MvPolynomial.X '' {x | ∃ i, p i ∧ x = Sum.inr i}) := by
  classical
  constructor
  · intro h
    refine Submodule.iSup_induction _ (motive := fun a ↦ WeylAlgebra.symbol k (Fin n) a ∈ _) h
      (fun i a ⟨b, hb⟩ ↦ ?_) (by simp) fun a b ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb
    rw [← hb]
    show WeylAlgebra.symbol k (Fin n) (b * WeylAlgebra.D i.1) ∈ _
    rw [symbol_mul_D]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨i.1, i.2, rfl⟩, rfl⟩)
  · intro h
    have hset : MvPolynomial.X '' {x | ∃ i, p i ∧ x = Sum.inr i} =
        Set.range fun i : {i // p i} ↦
          (MvPolynomial.X (Sum.inr i.1) : MvPolynomial (Fin n ⊕ Fin n) k) := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [hset, Ideal.mem_span_range_iff_exists_fun] at h
    obtain ⟨c, hc⟩ := h
    choose b hb using fun i ↦ (Weyl.symbol_bijective (k := k) (ι := Fin n)).2 (c i)
    have : a = ∑ i : {i // p i}, b i * WeylAlgebra.D i.1 := by
      refine (Weyl.symbol_bijective (k := k) (ι := Fin n)).1 ?_
      rw [← hc, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [symbol_mul_D, hb, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i ⟨b i, by simp⟩

/-- The section of `k[X]` spanning it over the Weyl algebra. -/
abbrev weylToStructureSheaf : WeylAlgebra k (Fin n) →ₗ[WeylAlgebra k (Fin n)]
    structureSheaf k (Fin n) :=
  LinearMap.toSpanSingleton _ _ (functionSection 1)

theorem sub_rename_zeroSection_mem (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    f - rename Sum.inl (zeroSection f) ∈
      Ideal.span (MvPolynomial.X '' {x | ∃ i, True ∧ x = Sum.inr i}) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [zeroSection, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    rcases j with j | j
    · have : zeroSection (p * MvPolynomial.X (.inl j)) = zeroSection p * MvPolynomial.X j := by
        simp [zeroSection]
      rw [this, map_mul, rename_X, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
    · have : zeroSection (p * MvPolynomial.X (.inr j)) = 0 := by simp [zeroSection]
      rw [this, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨j, trivial, rfl⟩, rfl⟩)

/-- Right multiplications by the derivations are a regular family with quotient the structure
sheaf. -/
theorem isRegularFamily_structureSheaf :
    CochainComplex.IsRegularFamily (fun i ↦ mulRightD (k := k) (n := n) i) weylToStructureSheaf := by
  have happ : ∀ a, weylToStructureSheaf a =
      functionSection (zeroSection (WeylAlgebra.symbol k (Fin n) a)) := fun a ↦
    smul_one_structureSheaf a
  refine ⟨fun y ↦ ?_, ?_, fun j m hm ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (Weyl.symbol_bijective (k := k) (ι := Fin n)).2
      (rename Sum.inl (show MvPolynomial (Fin n) k from y))
    refine ⟨a, (happ a).trans ?_⟩
    show zeroSection (WeylAlgebra.symbol k (Fin n) a) = (show MvPolynomial (Fin n) k from y)
    rw [ha, zeroSection, aeval_rename]
    exact aeval_X_left_apply _
  · ext a
    have h := mem_iSup_range_mulRightD (k := k) (fun _ : Fin n ↦ True) a
    rw [show (⨆ i, LinearMap.range (mulRightD (k := k) i)) =
      ⨆ i : {_i : Fin n // True}, LinearMap.range (mulRightD (k := k) i.1) from
      le_antisymm (iSup_le fun i ↦ le_iSup_of_le ⟨i, trivial⟩ le_rfl)
        (iSup_le fun i ↦ le_iSup_of_le i.1 le_rfl), h, LinearMap.mem_ker, happ]
    constructor
    · intro hz
      have := sub_rename_zeroSection_mem (WeylAlgebra.symbol k (Fin n) a)
      rwa [show zeroSection (WeylAlgebra.symbol k (Fin n) a) = 0 from hz, map_zero,
        sub_zero] at this
    · intro hmem
      have hle : Ideal.span (MvPolynomial.X '' {x | ∃ i, True ∧ x = Sum.inr i}) ≤
          RingHom.ker (zeroSection (k := k) (n := n)).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
        simp [zeroSection]
      exact hle hmem
  · rw [mem_iSup_range_mulRightD] at hm ⊢
    rw [show mulRightD j m = m * WeylAlgebra.D j by simp, symbol_mul_D,
      MvPolynomial.mem_ideal_span_X_image] at hm
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro e he
    classical
    obtain ⟨_, ⟨i, hi, rfl⟩, hne⟩ := hm (Finsupp.single (Sum.inr j) 1 + e) (by
      rw [mem_support_iff, coeff_X_mul]
      exact mem_support_iff.1 he)
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    have hij : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := by
      simpa using (ne_of_lt hi).symm
    simpa [Finsupp.single_eq_of_ne' hij] using hne

/-- A quotient of the free module of rank one by a regular family of right multiplications by
derivations lies in every triangulated class containing the free module. -/
theorem mem_of_isRegularFamily_mulRightD
    [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin n)))]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : P (DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of (WeylAlgebra k (Fin n)) (WeylAlgebra k (Fin n))))))
    {N : ModuleCat.{u} (WeylAlgebra k (Fin n))}
    (a : WeylAlgebra k (Fin n) →ₗ[WeylAlgebra k (Fin n)] N)
    (hreg : CochainComplex.IsRegularFamily (fun i ↦ mulRightD (k := k) (n := n) i) a)
    (ha : ∀ i, a ∘ₗ mulRightD i = 0) :
    P (DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) :=
  DerivedCategory.mem_of_regular P (fun i ↦ ModuleCat.ofHom (mulRightD i))
    (fun i j ↦ ModuleCat.hom_ext (mulRightD_comm j i)) (ModuleCat.ofHom a)
    (fun i ↦ ModuleCat.hom_ext (ha i)) hreg hP

/-- The structure sheaf of affine space lies in every triangulated class of the derived category of
modules over the Weyl algebra that contains the free module: it is perfect. -/
theorem structureSheaf_mem [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin n)))]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : P (DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of (WeylAlgebra k (Fin n)) (WeylAlgebra k (Fin n)))))) :
    P (DerivedCategory.Q.obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (structureSheaf k (Fin n)))) := by
  refine mem_of_isRegularFamily_mulRightD P hP (N := structureSheaf k (Fin n)) weylToStructureSheaf
    isRegularFamily_structureSheaf ?_
  intro i
  refine LinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  refine (smul_one_structureSheaf _).trans ?_
  have e : zeroSection (WeylAlgebra.symbol k (Fin n) (mulRightD i a)) = 0 := by
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, symbol_mul_D, map_mul]
    simp [zeroSection]
  rw [LinearMap.id_apply, e]
  rfl

end AffineDModule

end
