import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Canon.Lemmas.LanglandsStatement.Semipurity.RegularExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Extensions out of the trivial connection

Over a ring `D` with a differential frame, a module `N` with an element `ν` killed by the lifts of
the frame and a bijection `r ↦ r ν` from the functions is the trivial connection: right
multiplications by the lifts are a regular family on `D` with quotient `N`. Hence if the first `c`
lifts act regularly on a module `L` with quotient `K`, the extensions of `N` by `L` vanish below
degree `c`, and in degree `c` they are the elements of `K` killed by the other lifts: de Rham
cohomology of `L`.

## Main results

* `Semipurity.isRegularFamily_rightMul`: the Spencer family.
* `Semipurity.ext_trivialConnection`: the extensions in degrees up to `c`.
-/

universe w t u

open CategoryTheory Limits Abelian CochainComplex MvPolynomial

open scoped ModuleCat

noncomputable section

namespace Semipurity

variable {k : Type t} [Field k] {R D : Type u} [CommRing R] [Ring D] {n : ℕ}
  (Φ : DifferentialFrame R D n)

/-- Right multiplication by a lift of the frame. -/
def rightMul (i : Fin n) : ModuleCat.of D D ⟶ ModuleCat.of D D :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton D D (Φ.op i))

theorem rightMul_apply (i : Fin n) (P : D) : (rightMul Φ i).hom P = P * Φ.op i :=
  rfl

theorem rightMul_comm (i l : Fin n) :
    (rightMul Φ i).hom ∘ₗ (rightMul Φ l).hom = (rightMul Φ l).hom ∘ₗ (rightMul Φ i).hom :=
  LinearMap.ext fun P => (mul_assoc _ _ _).trans
    ((congrArg (P * ·) (Φ.op_commute l i).eq).trans (mul_assoc _ _ _).symm)

/-- The operators in the left ideal of some lifts are those whose normal form lies in the ideal
of their variables. -/
theorem mem_iSup_range_rightMul {ι : Type*} (σ : ι → Fin n) {s : MvPolynomial (Fin n) R} :
    Φ.nf s ∈ (⨆ i, LinearMap.range (rightMul Φ (σ i)).hom) ↔
      s ∈ Ideal.span (MvPolynomial.X '' Set.range σ) := by
  constructor
  · intro h
    suffices ∀ P ∈ (⨆ i, LinearMap.range (rightMul Φ (σ i)).hom),
        Φ.nf.symm P ∈ Ideal.span (MvPolynomial.X '' Set.range σ) by simpa using this _ h
    intro P hP
    induction hP using Submodule.iSup_induction' with
    | mem i P hP =>
      obtain ⟨Q, rfl⟩ := hP
      rw [rightMul_apply, ← Φ.nf.apply_symm_apply Q, ← Φ.nf_mul_X, AddEquiv.symm_apply_apply]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ i, ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add P Q _ _ hP hQ => simpa using add_mem hP hQ
  · intro h
    rw [mem_ideal_span_X_image] at h
    rw [s.as_sum, map_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h α hα
    refine Submodule.mem_iSup_of_mem i ⟨Φ.nf (monomial (α - Finsupp.single (σ i) 1) (coeff α s)), ?_⟩
    rw [rightMul_apply, ← Φ.nf_mul_X, X, monomial_mul, mul_one]
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))]

variable {N : ModuleCat.{u} D} {ν : N}

/-- The map out of the operators given by the generator. -/
def toTrivial (ν : N) : ModuleCat.of D D ⟶ N :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton D N ν)

theorem nf_smul_trivial (hop : ∀ i, Φ.op i • ν = 0) (s : MvPolynomial (Fin n) R) :
    Φ.nf s • ν = Φ.coeff (coeff 0 s) • ν := by
  induction s using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [Φ.nf_monomial, coeff_monomial]
    by_cases hα : α = 0
    · subst hα
      simp [Φ.opMonomial_zero]
    · obtain ⟨β, i, rfl⟩ := DifferentialFrame.exists_eq_add_single hα
      rw [if_neg hα, map_zero, zero_smul, Φ.opMonomial_add, Φ.opMonomial_single, mul_smul,
        mul_smul, hop, smul_zero, smul_zero]
  | add p q hp hq => rw [map_add, add_smul, hp, hq, coeff_add, map_add, add_smul]

variable (hgen : Function.Bijective fun r : R => Φ.coeff r • ν) (hop : ∀ i, Φ.op i • ν = 0)

include hgen hop in
/-- Right multiplications by the lifts, in any order, form a regular family on the operators with
quotient the trivial connection. -/
theorem isRegularFamily_rightMul (σ : Equiv.Perm (Fin n)) :
    IsRegularFamily (fun i => (rightMul Φ (σ i)).hom) (toTrivial ν).hom := by
  refine ⟨fun m => ?_, ?_, fun j P hP => ?_⟩
  · obtain ⟨r, hr⟩ := hgen.2 m
    exact ⟨Φ.coeff r, hr⟩
  · ext P
    obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    rw [mem_iSup_range_rightMul Φ σ, σ.range_eq_univ, mem_ideal_span_X_image, LinearMap.mem_ker,
      toTrivial, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, nf_smul_trivial Φ hop]
    constructor
    · intro h α hα
      by_contra hne
      push Not at hne
      have hα0 : α = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
      subst hα0
      exact mem_support_iff.1 hα (hgen.1 (by simpa using h))
    · intro h
      have : coeff 0 s = 0 := by
        by_contra hne
        obtain ⟨i, -, hi⟩ := h 0 (mem_support_iff.2 hne)
        exact hi rfl
      simp [this]
  · obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    rw [rightMul_apply, ← Φ.nf_mul_X, mem_iSup_range_rightMul Φ (fun i : {i // i < j} => σ i.1),
      mem_ideal_span_X_image] at hP
    rw [mem_iSup_range_rightMul Φ (fun i : {i // i < j} => σ i.1), mem_ideal_span_X_image]
    intro α hα
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hP (α + Finsupp.single (σ j) 1) (by
      rw [mem_support_iff, coeff_mul_X]
      exact mem_support_iff.1 hα)
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (σ.injective.ne i.2.ne), add_zero] at hi

variable [Algebra k D] [HasExt.{w} (ModuleCat.{u} D)]

variable (k) in
/-- Extensions of degree zero out of the operators are the elements of the module. -/
def extOperatorsEquiv (L : ModuleCat.{u} D) : Ext.{w} (ModuleCat.of D D) L 0 ≃ₗ[k] L :=
  Ext.linearEquiv₀.trans
    { toFun := fun φ => φ.hom (1 : D)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ℓ => ModuleCat.ofHom (LinearMap.toSpanSingleton D L ℓ)
      left_inv := fun _ => ModuleCat.hom_ext (LinearMap.ext_ring (one_smul D _))
      right_inv := fun ℓ => one_smul D ℓ }

theorem extOperatorsEquiv_rightMul (L : ModuleCat.{u} D) (i : Fin n)
    (α : Ext.{w} (ModuleCat.of D D) L 0) :
    extOperatorsEquiv k L (extPrecomp k (rightMul Φ i) L 0 α) =
      Φ.op i • extOperatorsEquiv k L α := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Ext.mk₀ φ = α := (Ext.mk₀_bijective _ _).2 α
  have h : ∀ ψ : ModuleCat.of D D ⟶ L, extOperatorsEquiv k L (Ext.mk₀ ψ) = ψ.hom (1 : D) :=
    fun ψ => congrArg (fun χ : ModuleCat.of D D ⟶ L => χ.hom (1 : D))
      (Ext.addEquiv₀.apply_symm_apply ψ)
  change extOperatorsEquiv k L ((Ext.mk₀ _).comp (Ext.mk₀ φ) (zero_add 0)) = _
  rw [Ext.mk₀_comp_mk₀, h, h]
  change φ.hom ((rightMul Φ i).hom (1 : D)) = _
  rw [rightMul_apply, one_mul, ← φ.hom.map_smul, smul_eq_mul, mul_one]

include hgen hop in
/-- If `c` of the lifts act regularly on `L` with quotient `K`, the extensions of the trivial
connection by `L` vanish below `c` and in degree `c` are the elements of `K` killed by the
others. -/
theorem ext_trivialConnection (σ : Equiv.Perm (Fin n)) {c : ℕ} (hc : c ≤ n) (L : ModuleCat.{u} D)
    {K : Type w} [AddCommGroup K] [Module k K] (b : L →ₗ[k] K) (d : Fin n → Module.End k L)
    (hd : ∀ i (ℓ : L), d i ℓ = Φ.op i • ℓ) (hsurj : Function.Surjective b)
    (hker : LinearMap.ker b = ⨆ i : Fin c, LinearMap.range (d (σ (Fin.castLE hc i))))
    (hreg : ∀ (j : Fin c) ℓ, d (σ (Fin.castLE hc j)) ℓ ∈
        (⨆ i : {i // i < j}, LinearMap.range (d (σ (Fin.castLE hc i.1)))) →
      ℓ ∈ ⨆ i : {i // i < j}, LinearMap.range (d (σ (Fin.castLE hc i.1)))) :
    (∀ i, i < c → Subsingleton (Ext.{w} N L i)) ∧
      ∃ τ : Ext.{w} N L c →ₗ[k] K, Function.Injective τ ∧
        ∀ z, z ∈ LinearMap.range τ ↔
          ∃ ℓ, b ℓ = z ∧ ∀ l : Fin n, c ≤ l → b (Φ.op (σ l) • ℓ) = 0 := by
  let e := extOperatorsEquiv (k := k) L
  have : Projective (ModuleCat.of D D) :=
    (IsProjective.iff_projective (R := D) D).1 inferInstance
  have hrange : ∀ i : Fin c, LinearMap.range (extPrecomp k (rightMul Φ (σ (Fin.castLE hc i))) L 0) =
      (LinearMap.range (d (σ (Fin.castLE hc i)))).map e.symm.toLinearMap := fun i => by
    ext α
    constructor
    · rintro ⟨β, rfl⟩
      exact ⟨_, ⟨e β, rfl⟩, e.symm_apply_eq.2 (by rw [hd, extOperatorsEquiv_rightMul])⟩
    · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
      refine ⟨e.symm ℓ, (e.eq_symm_apply (y := _)).2 ?_⟩
      rw [extOperatorsEquiv_rightMul, e.apply_symm_apply, hd]
  obtain ⟨hN, τ, hτ, hτr⟩ := ext_quotient_of_isRegularFamily (k := k) c n hc
    (fun i => rightMul Φ (σ i)) (fun i l => rightMul_comm Φ _ _) (toTrivial ν)
    (isRegularFamily_rightMul Φ hgen hop σ) L 0
    (fun i hi => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact subsingleton_of_forall_eq 0 Ext.eq_zero_of_projective)
    (b ∘ₗ e.toLinearMap)
    ⟨hsurj.comp e.surjective, by
      simp only [hrange, ← Submodule.map_iSup, LinearMap.ker_comp, hker]
      rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm], fun j α h => by
      simp only [hrange, ← Submodule.map_iSup, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
        at h ⊢
      refine hreg j _ ?_
      rw [hd, ← extOperatorsEquiv_rightMul]
      exact h⟩ c (zero_add c).symm
  refine ⟨hN, τ, hτ, fun z => (hτr z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨α, rfl, h⟩
    refine ⟨e α, rfl, fun l hl => ?_⟩
    rw [← extOperatorsEquiv_rightMul]
    exact h l hl
  · rintro ⟨ℓ, rfl, h⟩
    refine ⟨e.symm ℓ, congrArg b (e.apply_symm_apply ℓ), fun l hl => ?_⟩
    change b (e _) = 0
    rw [extOperatorsEquiv_rightMul, e.apply_symm_apply]
    exact h l hl

end Semipurity
