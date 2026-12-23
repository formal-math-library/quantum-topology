import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantFermion
import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordExample
import Canon.Lemmas.FurtherTheory.StolzTeichner.PowerMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.StrictEquivalence

/-!
# The duality of the fermionic twists is not strict

The Clifford algebra of the circle has infinite dimension.  So the product of the twists of degree
one and minus one, which is equivalent to the constant twist, is not strictly equivalent to it: the
maps of finite rank are not all of its algebras.

## Main results

* `FurtherTheory.Collar.IsCliffordMap.linearIndependent_mode`: the Fourier modes are independent.
* `FurtherTheory.FermionicPowers.not_isTensor`: the duality is not strict.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over SuperCylinder

/-- In a nontrivial algebra with the Clifford relations the Fourier modes of the spinors on the
circle are linearly independent. -/
theorem Collar.IsCliffordMap.linearIndependent_mode {V : ModuleSheaf (superDomain 0 0 ⊤)}
    {m : Bilinear V V V} {e : V.sections ⊤}
    {j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}
    (h : (circle ⊤ 0).IsCliffordMap m e j) (he : e ≠ 0) :
    LinearIndependent ℂ fun k : ℤ => j (mode ⊤ 0 k) := by
  classical
  refine linearIndependent_iff'.2 fun s c hc i hi => ?_
  have h₀ : ∑ k ∈ s, c k • (m.app ⊤ (j (mode ⊤ 0 k)) (j (mode ⊤ 0 (-i))) +
      m.app ⊤ (j (mode ⊤ 0 (-i))) (j (mode ⊤ 0 k))) = 0 := by
    have h₁ := congrArg (fun x => m.app ⊤ x (j (mode ⊤ 0 (-i))) + m.app ⊤ (j (mode ⊤ 0 (-i))) x) hc
    simpa [Finset.sum_add_distrib, smul_add] using h₁
  simp_rw [h.anticommute] at h₀
  rw [Finset.sum_eq_single_of_mem i hi fun k _ hk => by
    rw [if_neg (by omega), smul_zero], if_pos (by omega)] at h₀
  exact (smul_eq_zero.1 h₀).resolve_right he

namespace FermionicPowers

/-- The twists of degree one and minus one are dual only up to completion: the algebra of the circle
in their product is not the tensor product of its module with another family, as maps of finite
rank. -/
theorem not_isTensor (P : FermionicPowers.{0}) {Q : Twist.{0} 𝓘(ℝ, Unit) Unit}
    (hQ : IsProduct (P.twist 1) (P.twist (-1)) Q) {Φ : FieldTheory Q 𝓘(ℝ, Unit) Unit}
    (hΦ : IsEquivalence Φ) {N : ModuleSheaf (superDomain 0 0 ⊤)}
    (m : Bilinear N (Φ.obj pointCircle) (functionsSheaf _))
    (l : Bilinear (Φ.obj pointCircle) N (Q.obj (refl pointCircle)))
    (h : ∀ x n y, (Φ.act (refl pointCircle)).app ⊤ (l.app ⊤ x n) y =
      (show (superDomain 0 0 ⊤).functions ⊤ from m.app ⊤ n y) • x) : ¬ l.IsTensor := by
  intro hl
  have hS := isPoint_superDomain
  obtain ⟨q, hq, -, -, h1, -⟩ := hQ
  have he (x) : (Φ.act (refl pointCircle)).app ⊤ (Q.one pointCircle) x = x :=
    (congrArg (fun a => (Φ.act (refl pointCircle)).app ⊤ a x)
      ((Q.obj (refl pointCircle)).restrict_refl ⊤ _).symm).trans (Φ.one_act pointCircle ⊤ x)
  have := finiteDimensional_of_isTensor hS hl h he
  have : FiniteDimensional ℂ ((Q.obj (refl pointCircle)).sections ⊤) :=
    .of_injective ((Φ.act (refl pointCircle)).app ⊤) (hΦ.2 (refl pointCircle) ⊤).1
  have h0 : (P.twist 1).one pointCircle ≠ 0 := fun h0 => by
    have := hΦ.nontrivial hS pointCircle
    obtain ⟨x, hx⟩ := exists_ne (0 : (Φ.obj pointCircle).sections ⊤)
    refine hx ((he x).symm.trans ?_)
    rw [← h1, h0, map_zero, LinearMap.zero_apply]
    exact LinearMap.map_zero₂ _ x
  have := FiniteDimensional.of_injective _
    ((hq (refl pointCircle)).injective_app hS h0 ((P.twist 1).parity_one _))
  have hF := P.isFermionic.some.isCliffordAlgebra hS (.reflRight (refl pointCircle)) rfl
  have := (hF.2.1.linearIndependent_mode hF.one_ne_zero).finite
  exact not_finite ℤ

end FermionicPowers

end FurtherTheory

end
