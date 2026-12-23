import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FieldLattices
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Two lattices of index two over the power series

Let two free modules of rank three over `k⟦t⟧` agree on the pairs `(t² a, b, c)`, `(a, b, t² c)`.
For the powers of `t` these pairs are a common lattice of codimension two in both modules, so the
relative determinant has dimension one.

## Main results

* `LanglandsTheory.RunDetExamples.exists_commonLattice`
* `LanglandsTheory.RunDetExamples.exists_commonLattice_and_finrank`
-/

noncomputable section

universe u

open LanglandsStatement LanglandsStatement.RelativeDet
open scoped PowerSeries

namespace LanglandsTheory.RunDetExamples

variable {k A N N₀ N₁ : Type u} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
  [AddCommGroup N₀] [Module A N₀] [Module k N₀] [IsScalarTower k A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module k N₁] [IsScalarTower k A N₁]
  (φ : A ≃+* k⟦X⟧) (hC : ∀ r : k, φ (algebraMap k A r) = PowerSeries.C r)

include hC in
/-- A submodule cut out by divisibility of one coordinate by `t²` is a lattice of codimension
two. -/
theorem isLattice_of_coordinate (B : Module.Basis (Fin 3) A N) (i : Fin 3) {P : Submodule A N}
    (hP : ∀ v, v ∈ P ↔ PowerSeries.X ^ 2 ∣ φ (B.repr v i)) :
    IsLattice k (Ideal.span {φ.symm PowerSeries.X}) P ∧ Module.finrank k (N ⧸ P) = 2 := by
  let T : N →ₗ[k] k × k :=
    { toFun := fun v => (PowerSeries.coeff 0 (φ (B.repr v i)), PowerSeries.coeff 1 (φ (B.repr v i)))
      map_add' := fun v v' => by simp
      map_smul' := fun r v => by
        rw [← algebraMap_smul A r v, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
          hC]
        simp [PowerSeries.coeff_C_mul] }
  have hT : Function.Surjective T := fun c =>
    ⟨φ.symm (PowerSeries.C c.1 + PowerSeries.C c.2 * PowerSeries.X) • B i, by
      simp [T]⟩
  have hker : P.restrictScalars k = LinearMap.ker T := by
    ext v
    rw [Submodule.restrictScalars_mem, hP, PowerSeries.X_pow_dvd_iff, LinearMap.mem_ker]
    refine ⟨fun h => Prod.ext (h 0 two_pos) (h 1 one_lt_two), fun h m hm => ?_⟩
    interval_cases m
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  let e : (N ⧸ P) ≃ₗ[k] k × k := (Submodule.Quotient.restrictScalarsEquiv k P).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ T.quotKerEquivOfSurjective hT
  refine ⟨⟨Module.Finite.equiv e.symm, inferInstance, 2, Submodule.smul_le.2 fun r hr v _ => ?_⟩,
    by rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
  obtain ⟨c, rfl⟩ := hr
  rw [hP, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, map_pow,
    φ.apply_symm_apply, mul_assoc]
  exact dvd_mul_right _ _

variable (B₀ : Module.Basis (Fin 3) A N₀) (B₁ : Module.Basis (Fin 3) A N₁)
  {Γ : Submodule A (N₀ × N₁)}
  (hΓ : ∀ s t, (s, t) ∈ Γ ↔ φ (B₀.repr s 0) = PowerSeries.X ^ 2 * φ (B₁.repr t 0) ∧
    φ (B₀.repr s 1) = φ (B₁.repr t 1) ∧
    φ (B₁.repr t 2) = PowerSeries.X ^ 2 * φ (B₀.repr s 2))

omit [Algebra k A] [Module k N₀] [IsScalarTower k A N₀] [Module k N₁]
  [IsScalarTower k A N₁] in
include hΓ in
/-- The first members of the agreeing pairs. -/
theorem mem_map_fst_iff (s : N₀) :
    s ∈ Γ.map (LinearMap.fst A N₀ N₁) ↔ PowerSeries.X ^ 2 ∣ φ (B₀.repr s 0) := by
  refine ⟨?_, fun ⟨c, hc⟩ => ⟨(s, B₁.equivFun.symm ![φ.symm c, B₀.repr s 1,
    φ.symm (PowerSeries.X ^ 2 * φ (B₀.repr s 2))]), (hΓ _ _).2 ?_, rfl⟩⟩
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨_, ((hΓ a b).1 hp).1⟩
  · simp [Fin.sum_univ_three, hc]

omit [Algebra k A] [Module k N₀] [IsScalarTower k A N₀] [Module k N₁]
  [IsScalarTower k A N₁] in
include hΓ in
/-- The second members of the agreeing pairs. -/
theorem mem_map_snd_iff (t : N₁) :
    t ∈ Γ.map (LinearMap.snd A N₀ N₁) ↔ PowerSeries.X ^ 2 ∣ φ (B₁.repr t 2) := by
  refine ⟨?_, fun ⟨c, hc⟩ => ⟨(B₀.equivFun.symm ![φ.symm (PowerSeries.X ^ 2 *
    φ (B₁.repr t 0)), B₁.repr t 1, φ.symm c], t), (hΓ _ _).2 ?_, rfl⟩⟩
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨_, ((hΓ a b).1 hp).2.2⟩
  · simp [Fin.sum_univ_three, hc]

omit [Algebra k A] [Module k N₀] [IsScalarTower k A N₀] [Module k N₁]
  [IsScalarTower k A N₁] in
include hΓ in
/-- Either member of an agreeing pair determines the other. -/
theorem eq_zero_of_agreeing :
    (∀ p ∈ Γ, p.1 = 0 → p = 0) ∧ ∀ p ∈ Γ, p.2 = 0 → p = 0 := by
  have hX : (PowerSeries.X : k⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  refine ⟨?_, ?_⟩ <;> rintro ⟨a, b⟩ hp h <;> dsimp only at h <;> subst h <;>
    obtain ⟨e0, e1, e2⟩ := (hΓ _ _).1 hp <;>
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero] at e0 e1 e2
  · refine Prod.ext rfl (B₁.ext_elem fun i => φ.injective ?_)
    simp only [Prod.snd_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    fin_cases i
    · exact (mul_eq_zero.1 e0.symm).resolve_left hX
    · exact e1.symm
    · exact e2
  · refine Prod.ext (B₀.ext_elem fun i => φ.injective ?_) rfl
    simp only [Prod.fst_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    fin_cases i
    · exact e0
    · exact e1
    · exact (mul_eq_zero.1 e2.symm).resolve_left hX

include hC hΓ in
/-- **The agreeing pairs `(t² a, b, c)`, `(a, b, t² c)` are a common lattice** of codimension
two. -/
theorem exists_commonLattice :
    ∃ L : CommonLattice k (Ideal.span {φ.symm PowerSeries.X}) Γ, L.pairs = Γ ∧
      Module.finrank k (N₀ ⧸ L.left) = 2 ∧ Module.finrank k (N₁ ⧸ L.right) = 2 :=
  have h₀ := isLattice_of_coordinate φ hC B₀ 0 (mem_map_fst_iff φ B₀ B₁ hΓ)
  have h₁ := isLattice_of_coordinate φ hC B₁ 2 (mem_map_snd_iff φ B₀ B₁ hΓ)
  ⟨⟨Γ, le_rfl, h₀.1, h₁.1⟩, rfl, h₀.2, h₁.2⟩

/-- **The relative determinant has dimension one.**  This is stated for a ring that is a field. -/
theorem exists_commonLattice_and_finrank {R A N₀ N₁ : Type u} [CommRing R] (hR : IsField R)
    [CommRing A] [Algebra R A] [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
    [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] (φ : A ≃+* R⟦X⟧)
    (hC : ∀ r : R, φ (algebraMap R A r) = PowerSeries.C r) (B₀ : Module.Basis (Fin 3) A N₀)
    (B₁ : Module.Basis (Fin 3) A N₁) {Γ : Submodule A (N₀ × N₁)}
    (hΓ : ∀ s t, (s, t) ∈ Γ ↔ φ (B₀.repr s 0) = PowerSeries.X ^ 2 * φ (B₁.repr t 0) ∧
      φ (B₀.repr s 1) = φ (B₁.repr t 1) ∧ φ (B₁.repr t 2) = PowerSeries.X ^ 2 * φ (B₀.repr s 2))
    {J : Ideal A} (hJ : J = Ideal.span {φ.symm PowerSeries.X}) :
    (∃ L : CommonLattice R J Γ, L.pairs = Γ ∧ Module.finrank R (N₀ ⧸ L.left) = 2 ∧
      Module.finrank R (N₁ ⧸ L.right) = 2) ∧ Module.finrank R (relativeDetLine R J Γ) = 1 := by
  subst hJ
  let := hR.toField
  have hz := eq_zero_of_agreeing φ B₀ B₁ hΓ
  have hE := exists_commonLattice φ hC B₀ B₁ hΓ
  exact ⟨hE, hE.elim fun L _ => finrank_relativeDetLine hz.1 hz.2 L⟩

end LanglandsTheory.RunDetExamples

end
