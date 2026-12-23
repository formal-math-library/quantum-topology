/-
Regular maps to a closed set of pairs of subspaces, through regular functions.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Projective

/-!
# Regular maps pull back regular functions

A map between sets of pairs of subspaces is regular exactly when the functions that are regular at
the image of a point pull back to functions regular at the point.

## Main results

* `FurtherNotions.WeightFiltration.isRegularMap_of_normalCoord`: a map to a Grassmannian is regular when
  the entries of the coframes in the affine charts pull back to regular functions.
* `FurtherNotions.WeightFiltration.isRegularPairMap_iff_isRegularAt`: the criterion for sets of pairs.
* `FurtherNotions.WeightFiltration.isRegularMap_ofPair_iff`: the same for maps to a complex variety.
-/

open Module MvPolynomial Module.Grassmannian Set

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {V' : Type} [AddCommGroup V'] [Module ℂ V'] {a' b' c D : ℕ}
  {T : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')}

/-- Finitely many functions that are regular at a point have a common denominator. -/
theorem exists_common_denominator {κ : Type*} [Finite κ] {z : κ → S → ℂ} {x : S}
    (h : ∀ t, FurtherNotions.IsRegularAt (z t) x) :
    ∃ (P : κ → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ)
      (Q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ),
      (∀ φ ψ, x.1.1.IsCoframe φ → x.1.2.IsCoframe ψ → eval (pairCoord φ ψ) Q ≠ 0) ∧
      ∀ t (y : S) φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ →
        eval (pairCoord φ ψ) (P t) = eval (pairCoord φ ψ) Q * z t y := by
  classical
  have := Fintype.ofFinite κ
  choose P Q hQ hP using h
  refine ⟨fun t => (∏ t' ∈ Finset.univ.erase t, Q t') * P t, ∏ t, Q t, fun φ ψ hφ hψ => ?_,
    fun t y φ ψ hφ hψ => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun t _ => hQ t φ ψ hφ hψ
  · rw [map_mul, ← hP t y φ ψ hφ hψ, ← mul_assoc, ← map_mul,
      Finset.prod_erase_mul _ _ (Finset.mem_univ t)]

/-- A map to a Grassmannian is regular when near each point the entries of the coframe that is the
identity on chosen basis vectors are regular. -/
theorem isRegularMap_of_normalCoord (B : Basis (Fin D) ℂ V') {π : S → Grassmannian ℂ V' c}
    (h : ∀ x, ∃ I, π x ∈ normalSet B I ∧
      FurtherNotions.IsRegularAt ((π ⁻¹' normalSet B I).indicator 1) x ∧ ∀ s,
      FurtherNotions.IsRegularAt ((π ⁻¹' normalSet B I).indicator fun y => normalCoord B I (π y) s) x) :
    IsRegularMap π := by
  intro x
  obtain ⟨I, ⟨χ, hχ, hχI⟩, ⟨P₁, Q₁, hQ₁, h₁⟩, h⟩ := h x
  obtain ⟨P, Q, hQ, hP⟩ := exists_common_denominator h
  refine ⟨_, fun i v => P₁ * ∑ k, C (B.repr v k) * P (i, k), isCoframe_normalCoord hχ hχI,
    fun y φ ψ hφ hψ => ?_⟩
  have h₁ := h₁ y φ ψ hφ hψ
  by_cases hy : π y ∈ normalSet B I
  · have hco : (π y).IsCoframe
        (rowForms B (Matrix.of (Function.curry (normalCoord B I (π y))))) := by
      obtain ⟨ξ, hξ, hξI⟩ := hy
      exact isCoframe_normalCoord hξ hξI
    rw [indicator_of_mem (by exact hy), Pi.one_apply, mul_one] at h₁
    refine ⟨fun i => (eval (pairCoord φ ψ) P₁ * eval (pairCoord φ ψ) Q) •
      rowForms B (Matrix.of (Function.curry (normalCoord B I (π y)))) i, fun i v => ?_,
      fun i v hv => ?_, ?_⟩
    · simp only [map_mul, map_sum, eval_C, hP _ y φ ψ hφ hψ]
      simp only [indicator_of_mem (show y ∈ π ⁻¹' normalSet B I from hy)]
      rw [LinearMap.smul_apply, rowForms_apply, smul_eq_mul, mul_assoc, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by simp; ring)
    · rw [LinearMap.smul_apply, hco.mem_iff.1 hv i, smul_zero]
    · rintro rfl i
      exact ⟨_, mul_ne_zero (h₁ ▸ hQ₁ φ ψ hφ hψ) (hQ φ ψ hφ hψ), rfl⟩
  · rw [indicator_of_notMem (by exact hy), mul_zero] at h₁
    refine ⟨0, fun i v => ?_, fun _ _ _ => rfl, ?_⟩
    · rw [map_mul, ← h₁, zero_mul]
      rfl
    · rintro rfl
      exact absurd ⟨χ, hχ, hχI⟩ hy

/-- A map between sets of pairs of subspaces is regular exactly when the functions that are regular
at the image of a point pull back to functions regular at the point. -/
theorem isRegularPairMap_iff_isRegularAt [FiniteDimensional ℂ V'] {ε : S → T} :
    IsRegularPairMap S T ε ↔
      ∀ s z, FurtherNotions.IsRegularAt z (ε s) → FurtherNotions.IsRegularAt (z ∘ ε) s := by
  constructor
  · rintro hε s z ⟨P, Q, hQ, h⟩
    exact IsQuotientAt.comp hε (ι := id) (f := z ∘ ε) ⟨P, Q, hQ, fun y => h (ε y)⟩
  · intro h
    let B := finBasis ℂ V'
    have key (s : S) (I) (J) (hs : ε s ∈ pairNormalSet B I J T) {z : T → ℂ}
        {P : MvPolynomial ((Fin a' × Fin (finrank ℂ V')) ⊕ (Fin b' × Fin (finrank ℂ V'))) ℂ}
        (hz : ∀ y ∈ pairNormalSet B I J T, z y = eval (pairNormalCoord B I J y) P) :
        FurtherNotions.IsRegularAt (z ∘ ε) s :=
      h s z ((isRegularAt_iff_pairNormalCoord hs z).2
        ⟨P, 1, by simp, fun y hy => by rw [hz y hy, map_one, one_mul]⟩)
    refine isRegularPairMap_iff.2 ⟨isRegularMap_of_normalCoord B fun s => ?_,
      isRegularMap_of_normalCoord B fun s => ?_⟩ <;>
    obtain ⟨I, hI⟩ := exists_mem_normalSet B (ε s).1.1 <;>
    obtain ⟨J, hJ⟩ := exists_mem_normalSet B (ε s).1.2
    · refine ⟨I, hI, ?_, fun t => ?_⟩
      · exact key s I J ⟨hI, hJ⟩ (z := fun y => (normalSet B I).indicator 1 y.1.1) (P := 1)
          fun y hy => by simp [hy.1]
      · exact key s I J ⟨hI, hJ⟩ (P := X (.inl t))
          (z := fun y => (normalSet B I).indicator (fun W => normalCoord B I W t) y.1.1)
          fun y hy => by simp [hy.1, pairNormalCoord]
    · refine ⟨J, hJ, ?_, fun t => ?_⟩
      · exact key s I J ⟨hI, hJ⟩ (z := fun y => (normalSet B J).indicator 1 y.1.2) (P := 1)
          fun y hy => by simp [hy.2]
      · exact key s I J ⟨hI, hJ⟩ (P := X (.inr t))
          (z := fun y => (normalSet B J).indicator (fun W => normalCoord B J W t) y.1.2)
          fun y hy => by simp [hy.2, pairNormalCoord]

/-- The functions that are regular at a point of a projective variety. -/
theorem isRegularAt_ofPair [FiniteDimensional ℂ V] (hS : IsZariskiClosedPair S) :
    (ComplexVariety.ofPair hS).IsRegularAt = FurtherNotions.IsRegularAt := by
  ext z x
  obtain ⟨C, -, hC, h⟩ := exists_affineCover hS
  obtain ⟨U, hU, hxU⟩ := hC.ge (mem_univ x)
  obtain ⟨n, f, hf⟩ := h U hU
  exact hf.isRegularNear_iff (isGerms_pairFunctions hS) hxU

/-- A map of a projective variety is regular when the functions regular at the image of a point pull
back to functions regular at the point. -/
theorem isRegularMap_ofPair_iff [FiniteDimensional ℂ V] (hS : IsZariskiClosedPair S) {M : Type}
    [TopologicalSpace M] {X : ComplexVariety M} {ε : S → OnePoint M} :
    (ComplexVariety.ofPair hS).IsRegularMap X ε ↔ X.IsRegularOver ε := by
  rw [X.isRegularMap_iff, isRegularAt_ofPair]
  rfl

/-- A map to a closed set of pairs is regular over it as a complex variety exactly when it is a
regular map of sets of pairs. -/
theorem isRegularOver_coe_iff [FiniteDimensional ℂ V'] {hT : IsZariskiClosedPair T} {ε : S → T} :
    (ComplexVariety.ofPair hT).IsRegularOver (fun s => (ε s : OnePoint T)) ↔
      IsRegularPairMap S T ε := by
  rw [isRegularPairMap_iff_isRegularAt, ComplexVariety.IsRegularOver, isRegularAt_ofPair]
  refine forall_congr' fun s => ⟨fun h z hz => ?_, ?_⟩
  · exact h (ε s) rfl (fun y => y.elim 0 z) hz
  · rintro h x hx z hz
    obtain rfl := OnePoint.coe_injective hx
    exact h _ hz

end FurtherNotions.WeightFiltration
