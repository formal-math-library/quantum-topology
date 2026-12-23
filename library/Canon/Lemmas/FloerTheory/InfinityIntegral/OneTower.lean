/-
The infinity homology over the integers is one tower when it is one over every prime field.
-/
import Canon.Lemmas.FloerTheory.InfinityIntegral.FoldedRank
import Canon.Lemmas.FloerTheory.InfinityIntegral.PrimeFields
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.FoldedInfinity

/-!
# `HF^∞` over the integers from the prime fields

For counts over the integers that lower the degree by one and square to zero, the folded complex
modulo a prime `q` is that of the counts modulo `q`.  When its homology has dimension one for every
prime, the folded homology over the integers is free on one class of one parity, so `HF^∞` is
`ℤ[T, T⁻¹]`.

## Main results

* `FloerTheory.nonempty_infinity_equiv_laurent_of_prime_fields`: for graded counts.
* `FloerTheory.nonempty_infinity_equiv_laurent_of_forall_prime`: from a tower over every
  prime field.
* `FloerTheory.nonempty_infinityHomology_equiv_laurent`: for the signed counts of a diagram.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Module HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FloerTheory

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ}

/-- The folded differential of the counts modulo `q` is the reduction of the folded differential. -/
theorem foldedDifferential_reduceModulo (H : IsGradedBy c M) (q : ℕ) (v : G →₀ ℤ) :
    foldedDifferential (fun x y n => (c x y n : ZMod q)) (reduceModulo q v) =
      reduceModulo q (foldedDifferential c v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    ext y
    simp only [reduceModulo, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.mapRange_apply, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast,
      foldedDifferential_single_apply, Int.cast_mul]
    exact congrArg _ ((Int.castAddHom (ZMod q)).map_finsum (H.finite x y)).symm

/-- Counts that square to zero on `CF^∞` have a folded differential that squares to zero. -/
theorem foldedDifferential_foldedDifferential {R : Type*} [CommRing R] {c : G → G → ℤ → R}
    (H : IsGradedBy c M) (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) (v : G →₀ R) :
    foldedDifferential c (foldedDifferential c v) = 0 := by
  rw [← fold_lift (M := M) 0 v, ← mapDomain_fst_levelDifferential H,
    ← mapDomain_fst_levelDifferential H, hsq, map_zero]

/-- **`HF^∞` over the integers is `ℤ[T, T⁻¹]`** when, modulo every prime, the folded complex has
homology of dimension one. -/
theorem nonempty_infinity_equiv_laurent_of_prime_fields (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hq : ∀ q : ℕ, q.Prime →
      finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y n => (c x y n : ZMod q))) =
        finrank (ZMod q)
          (LinearMap.range (foldedDifferential fun x y n => (c x y n : ZMod q))) + 1) :
    Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) := by
  classical
  obtain ⟨v, hp, hv, hne, hgen⟩ := exists_generator_of_prime_fields
    (dq := fun q => foldedDifferential fun x y n => (c x y n : ZMod q)) {x | 2 ∣ 0 - M x}
    (foldedDifferential_foldedDifferential H hsq)
    (fun v => by
      have h : (v.filter fun x => x ∉ {x | 2 ∣ 0 - M x}) = v.filter fun x => 2 ∣ 1 - M x := by
        ext x
        simp only [Finsupp.filter_apply, Set.mem_ofPred_eq]
        split_ifs <;> first | rfl | omega
      rw [h, folded_filter H 1 v]
      simp only [sub_self, Set.mem_ofPred_eq])
    (foldedDifferential_reduceModulo H) hq
  rcases hp with hp | hp
  · exact nonempty_infinity_equiv_laurent H hp hv hne hgen
  · refine nonempty_infinity_equiv_laurent H (p := 1)
      ((Finsupp.mem_supported' ℤ v).2 fun x hx => (Finsupp.mem_supported' ℤ v).1 hp x ?_)
      hv hne hgen
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx ⊢
    omega

/-- **One tower over every prime field gives one tower over the integers.** -/
theorem nonempty_infinity_equiv_laurent_of_forall_prime (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hq : ∀ q : ℕ, q.Prime → Nonempty
      (levelHomology (fun x y n => (c x y n : ZMod q)) Flavour.infinity.levels ≃ₗ[(ZMod q)[X]]
        (ZMod q)[T;T⁻¹])) :
    Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) :=
  nonempty_infinity_equiv_laurent_of_prime_fields H hsq fun q hp => by
    have : Fact q.Prime := ⟨hp⟩
    have Hq : IsGradedBy (fun x y n => (c x y n : ZMod q)) M :=
      ⟨fun x y n hn => by simp [H.eq_zero_of_neg x y n hn],
        fun x y n hne => H.degree_eq x y n fun h => hne (by simp [h])⟩
    obtain ⟨e⟩ := hq q hp
    refine finrank_ker_folded_of_equiv_laurent Hq (fun v => ?_) e
    obtain ⟨u, rfl⟩ := reduceModulo_surjective q v
    rw [foldedDifferential_reduceModulo H, foldedDifferential_reduceModulo H,
      foldedDifferential_foldedDifferential H hsq, map_zero]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- **`HF^∞(Y, s; ℤ)` of a diagram is `ℤ[T, T⁻¹]`** when the signed counts square to zero and,
modulo every prime, their folded complex has homology of dimension one. -/
theorem nonempty_infinityHomology_equiv_laurent (or : D.Orientations) (J : D.StructurePath)
    {G : Set D.Generator} [Finite G] {M : D.Generator → ℤ} (hM : D.IsRelativeGrading G M)
    (h0 : D.gradingIndeterminacy G = 0)
    (hsq : ∀ v, levelDifferential (integralCoefficients or J G) infinityPairLevels
      (levelDifferential (integralCoefficients or J G) infinityPairLevels v) = 0)
    (hq : ∀ q : ℕ, q.Prime →
      finrank (ZMod q) (LinearMap.ker
          (foldedDifferential fun x y n => (integralCoefficients or J G x y n : ZMod q))) =
        finrank (ZMod q) (LinearMap.range
          (foldedDifferential fun x y n => (integralCoefficients or J G x y n : ZMod q))) + 1) :
    Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) :=
  nonempty_infinity_equiv_laurent_of_prime_fields (c := integralCoefficients or J G)
    (isGradedBy_integralCoefficients or J hM h0) hsq hq

end FloerTheory

end
