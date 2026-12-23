/-
The trisection invariant on diagrams with unequal parameters.
-/
import Canon.Lemmas.FurtherTheorems.TrisectionInvariant.Proofs.Invariance
import Canon.Trisection.Proofs.EulerChar

/-!
# The trisection invariant on unbalanced diagrams

The trisection invariant is defined by diagrams with one number of summands for the three pairs of
systems.  Its formula has a value on all diagrams.  On an unbalanced diagram of a 4-manifold this is
the invariant of the manifold times a factor that depends on the three numbers only.

## Main results

* `FurtherTheorems.TrisectionInvariant.exists_invariantValueAt_eq_mul`
-/

open HandleCalculus Trisection
open scoped Manifold ContDiff

namespace FurtherTheorems.TrisectionInvariant

universe u

variable {k A B C : Type u} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k} {ξ : kˣ}

/-- **The value of an unbalanced diagram** of a 4-manifold is the trisection invariant of the
manifold, which is the value of its balanced diagrams, times a factor that depends on the three
numbers of summands only.  The factor is `1` when these are equal, as `b 0 * b 1 * b 2 = 1`. -/
theorem exists_invariantValueAt_eq_mul (hA : Hopf.IsInvolutory k A) (hB : Hopf.IsInvolutory k B)
    (hC : Hopf.IsInvolutory k C) (h : Hopf.IsTriplet P Q R)
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket P Q R) :
    ∃ b : Fin 3 → k, b 0 * b 1 * b 2 = 1 ∧
      ∀ {X : Manifold.OrientedManifold.{0} (𝓡 4)} [CompactSpace X.carrier]
        [ConnectedSpace X.carrier] {T T' : Diagram}, IsDiagramOf T X → IsDiagramOf T' X →
        T'.k 0 = T'.k 1 → T'.k 1 = T'.k 2 → ∀ {z z' : k}, IsInvariantValueAt P Q R ξ T z →
          IsInvariantValueAt P Q R ξ T' z' → z = (∏ c, b c ^ T.k c) * z' := by
  obtain ⟨hb, hf⟩ := isBracketInput_of_admissible hA hB hC h hξ
  rw [Code.bracket_eq_stateSum] at hξ
  have hs := hξ ▸ pow_ne_zero 3 ξ.ne_zero
  obtain ⟨F, hF, hN⟩ : ∃ F : Fin 3 → k, ∏ c, F c = ξ ^ 3 ∧
      ∀ n, normalisation P Q R _ _ _ n = (∏ c, F c ^ n c)⁻¹ :=
    ⟨_, (Equiv.prod_comp (Equiv.addRight (2 : Fin 3)) _).trans ((prod_blockFactor ..).trans hξ.symm),
      fun _ => rfl⟩
  refine ⟨fun c => (ξ : k)⁻¹ * F c, ?_, fun {X _ _ T T'} hT hT' h0 h1 {z z'} hz hz' => ?_⟩
  · rw [Fin.prod_univ_three] at hF
    field_simp
    exact hF
  obtain ⟨-, -, D, hD, rfl⟩ := hz
  obtain ⟨-, -, D', hD', rfl⟩ := hz'
  have key := normalisation_mul_eq_of_isDiagramOf (exists_isTrisection_and_stably_unique_proved X).2
    hb hf hs (Diffeomorph.refl _ _ _) X.orientation.preserves_diffeomorph_refl hT hT' hD hD'
  have hg := (eulerCharacteristic_of_isDiagramOf hT).symm.trans
    (eulerCharacteristic_of_isDiagramOf hT')
  have hne (n : Fin 3 → ℕ) : ∏ c, F c ^ n c ≠ 0 := fun h0 =>
    normalisation_ne_zero hs n (by rw [hN, h0, inv_zero])
  rw [hN, hN, inv_mul_eq_iff_eq_mul₀ (hne _)] at key
  have hm : ∏ c, F c ^ T'.k c = (ξ : k) ^ (3 * T'.k 0) := by
    rw [pow_mul, ← hF, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun c _ => by fin_cases c <;> simp [h0, h1]
  have hk : T.genus + 3 * T'.k 0 = T'.genus + ∑ c, T.k c := by
    rw [Fin.sum_univ_three]
    omega
  have hξ' := congrArg (fun n => (ξ : k) ^ n) hk
  simp only [pow_add] at hξ'
  rw [Code.bracket_eq_stateSum, Code.bracket_eq_stateSum, key, hm]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [inv_pow]
  field_simp
  generalize D'.stateSum P Q R _ _ _ = s
  linear_combination -(∏ c, F c ^ T.k c) * s * hξ'

end FurtherTheorems.TrisectionInvariant
