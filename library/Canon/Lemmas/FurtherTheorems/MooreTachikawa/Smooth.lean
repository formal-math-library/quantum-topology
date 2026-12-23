/-
Smooth symplectic algebras are holonomic.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Canon.Lemmas.Unicity.Density
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Smooth symplectic algebras are holonomic

On a smooth affine variety the differentials form a finite projective module.  When the bracket
is nondegenerate at all closed points the Hamiltonian derivations span its dual, so every tangent
vector at every point, closed or not, is a combination of Hamiltonian ones.

## Main results

* `FurtherTheorems.MooreTachikawa.isHolonomic_of_isNondegenerateAt`: smooth algebras with a
  nondegenerate bracket are holonomic.
-/

noncomputable section

open scoped KaehlerDifferential

namespace FurtherTheorems.MooreTachikawa

open GarsideBaxter.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Modulo the ideal of a closed point each differential is exact, with a primitive that vanishes
at the point. -/
theorem exists_sub_mem_ker_smul_top (χ : A →ₐ[ℂ] ℂ) (ω : Ω[A⁄ℂ]) :
    ∃ a, χ a = 0 ∧ ω - KaehlerDifferential.D ℂ A a ∈
      RingHom.ker χ • (⊤ : Submodule A Ω[A⁄ℂ]) := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D ℂ A)) :=
    (KaehlerDifferential.span_range_derivation ℂ A).ge trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact ⟨b - algebraMap ℂ A (χ b), by simp, by simp⟩
  | zero => exact ⟨0, map_zero χ, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a + b, by rw [map_add, ha, hb, add_zero], ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hxa hyb
  | smul r x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨χ r • a, by rw [map_smul, ha, smul_zero], ?_⟩
    have hr : (r - algebraMap ℂ A (χ r)) • x ∈ RingHom.ker χ • (⊤ : Submodule A Ω[A⁄ℂ]) :=
      Submodule.smul_mem_smul (by simp) trivial
    have := add_mem hr (Submodule.smul_mem _ (algebraMap ℂ A (χ r)) hxa)
    rwa [sub_smul, smul_sub, sub_add_sub_cancel, algebraMap_smul, ← Derivation.map_smul] at this

/-- On a smooth affine variety whose bracket is nondegenerate at all closed points the tangent
vectors at all points are Hamiltonian. -/
theorem isHolonomic_of_isNondegenerateAt [Algebra.Smooth ℂ A] {P : PoissonAlgebra ℂ A}
    (hP : ∀ (m : Ideal A) [m.IsMaximal], P.IsNondegenerateAt m) : IsHolonomic P := by
  classical
  let M := Ω[A⁄ℂ]
  let D := KaehlerDifferential.D ℂ A
  let ham : A → M →ₗ[A] A := fun h ↦ (Derivation.mk' (P.bracket h) fun a b ↦ by
    rw [P.leibniz, smul_eq_mul, smul_eq_mul]; ring).liftKaehlerDifferential
  have hham : ∀ h a, ham h (D a) = P.bracket h a := fun h a ↦
    Derivation.liftKaehlerDifferential_comp_D _ _
  let N : Submodule A (M →ₗ[A] A) := Submodule.span A (Set.range ham)
  obtain ⟨n, p, q, -, -, hpq⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let w : Fin n → M := fun i ↦ p fun j ↦ if i = j then 1 else 0
  have hw : ∀ x, ∑ i, q x i • w i = x := fun x ↦
    (p.pi_apply_eq_sum_univ (q x)).symm.trans (LinearMap.congr_fun hpq x)
  have hdual : ∀ g : M →ₗ[A] A, g = ∑ i, g (w i) • LinearMap.proj i ∘ₗ q := fun g ↦
    LinearMap.ext fun x ↦ by
      conv_lhs => rw [← hw x, map_sum]
      simp [mul_comm]
  have hfin : Module.Finite A (M →ₗ[A] A) := ⟨Submodule.fg_def.mpr
    ⟨_, Set.finite_range fun i ↦ LinearMap.proj i ∘ₗ q, eq_top_iff.mpr fun g _ ↦ by
      rw [hdual g]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩⟩
  have htop : N = ⊤ := by
    by_contra hne
    obtain ⟨N', hN', hle⟩ := (eq_top_or_exists_le_coatom N).resolve_left hne
    have : IsSimpleModule A ((M →ₗ[A] A) ⧸ N') := isSimpleModule_iff_isCoatom.mpr hN'
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp this
    obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
    -- the functional with kernel `N'` is the value at a vector `ω` modulo the maximal ideal
    choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (e (N'.mkQ (LinearMap.proj i ∘ₗ q)))
    have hmem : ∀ g, g ∈ N' ↔ χ (g (∑ i, c i • w i)) = 0 := fun g ↦ by
      rw [← RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.Quotient.mk_eq_zero N',
        ← e.map_eq_zero_iff, ← Submodule.mkQ_apply]
      refine Eq.congr_left ?_
      conv_lhs => rw [hdual g]
      simp only [map_sum, map_smul, ← hc, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_comm, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    obtain ⟨a, ha, haω⟩ := exists_sub_mem_ker_smul_top χ (∑ i, c i • w i)
    have hsub : ∀ (g : M →ₗ[A] A) (x : M), x ∈ RingHom.ker χ • (⊤ : Submodule A M) → χ (g x) = 0 :=
      fun g x hx ↦ by
        have := Submodule.mem_map_of_mem (f := g) hx
        rw [Submodule.map_smul''] at this
        exact Ideal.mul_le_left (J := (⊤ : Submodule A M).map g) this
    have hχ : ∀ g : M →ₗ[A] A, χ (g (∑ i, c i • w i)) = χ (g (D a)) := fun g ↦ by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact hsub g _ haω
    have ha2 : a ∈ RingHom.ker χ ^ 2 := hP _ a ha fun b ↦ by
      rw [P.bracket_swap, neg_mem_iff, ← hham b a, RingHom.mem_ker]
      exact (hχ _).symm.trans ((hmem _).mp (hle (Submodule.subset_span ⟨b, rfl⟩)))
    have hD : ∀ x ∈ RingHom.ker χ ^ 2, D x ∈ RingHom.ker χ • (⊤ : Submodule A M) := fun x hx ↦ by
      rw [pow_two] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        rw [D.leibniz]
        exact add_mem (Submodule.smul_mem_smul hx trivial) (Submodule.smul_mem_smul hy trivial)
      | add x _ y _ hx hy =>
        rw [map_add]
        exact add_mem hx hy
    exact hN'.1 (eq_top_iff.mpr fun g _ ↦ (hmem g).mpr ((hχ g).trans (hsub g _ (hD a ha2))))
  intro K _ _ _ φ δ hδ _
  let _ : Algebra A K := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  let d : Derivation ℂ A K := Derivation.mk' δ fun x y ↦ by
    rw [hδ x y, Algebra.smul_def, Algebra.smul_def, mul_comm (δ x)]; rfl
  -- the pull-back of a derivation of the algebra to the point
  let pull : (M →ₗ[A] A) → A →ₗ[ℂ] K := fun g ↦ φ.toLinearMap ∘ₗ (g.compDer D).toLinearMap
  have hpull : ∀ g, pull g ∈ Submodule.span K (Set.range fun h ↦ φ.toLinearMap ∘ₗ P.bracket h) :=
    fun g ↦ by
      have hg : g ∈ N := htop ▸ trivial
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        exact Submodule.subset_span ⟨h, LinearMap.ext fun a ↦ congrArg φ (hham h a).symm⟩
      | zero =>
        rw [show pull 0 = 0 from LinearMap.ext fun _ ↦ map_zero φ]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [show pull (x + y) = pull x + pull y from LinearMap.ext fun _ ↦ map_add φ _ _]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [show pull (r • x) = φ r • pull x from LinearMap.ext fun _ ↦ map_mul φ _ _]
        exact Submodule.smul_mem _ _ hx
  have hsum : δ = ∑ i, d.liftKaehlerDifferential (w i) • pull (LinearMap.proj i ∘ₗ q) :=
    LinearMap.ext fun a ↦ by
      rw [← show d a = δ a from rfl, ← d.liftKaehlerDifferential_comp_D, ← hw (D a), map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Algebra.smul_def, mul_comm]
      rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hpull _)

end FurtherTheorems.MooreTachikawa
