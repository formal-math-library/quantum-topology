/-
Degrees modulo eight turn the operators of surfaces on instanton homology.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Canon.Lemmas.InstantonFloer.Admissible.DegreePart
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator

/-!
# Degrees modulo eight

Instanton homology is graded modulo eight, relative to a generator.  Multiplication by eighth roots
of unity, according to the degree, is an automorphism which multiplies an operator of degree `-2` by
the imaginary unit and one of degree `-4` by `-1`.  So the eigenvalues of the operators of surfaces
are invariant under multiplication by the imaginary unit.

## Main results

* `InstantonFloer.Admissible.exists_linearEquiv_inducedEndomorphism`: an automorphism which commutes
  with operators up to factors, on homology.
* `InstantonFloer.Admissible.OrientationData.exists_turn`: the automorphism of the degrees.
-/

open scoped Manifold ContDiff
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W} {T : V ≃ₗ[ℂ] W} {c : ℂ}

private theorem map_ker_eq (hc : c ≠ 0) (hD : ∀ v, T (D v) = c • E (T v)) :
    (LinearMap.ker D).map (T : V →ₗ[ℂ] W) = LinearMap.ker E := by
  ext w
  obtain ⟨v, rfl⟩ := T.surjective w
  rw [Submodule.mem_map_equiv, T.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker,
    ← T.map_eq_zero_iff, hD, smul_eq_zero_iff_right hc]

private theorem apply_mem_range_iff (hc : c ≠ 0) (hD : ∀ v, T (D v) = c • E (T v)) (v : V) :
    T v ∈ LinearMap.range E ↔ v ∈ LinearMap.range D := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨c⁻¹ • T.symm w, T.injective ?_⟩
    rw [hD, map_smul, map_smul, smul_inv_smul₀ hc, T.apply_symm_apply, hw]
  · rintro ⟨w, rfl⟩
    exact ⟨c • T w, by rw [hD, map_smul]⟩

/-- An operator which keeps cycles and boundaries is carried to another one. -/
private theorem exists_restrict_of_equiv (hc : c ≠ 0) (hD : ∀ v, T (D v) = c • E (T v))
    {S : V →ₗ[ℂ] V} {R : W →ₗ[ℂ] W} {s : ℂ} (hs : s ≠ 0) (hS : ∀ v, T (S v) = s • R (T v))
    (h : ∃ h : ∀ z ∈ LinearMap.ker D, S z ∈ LinearMap.ker D,
      boundariesIn D ≤ (boundariesIn D).comap (S.restrict h)) :
    ∃ h : ∀ z ∈ LinearMap.ker E, R z ∈ LinearMap.ker E,
      boundariesIn E ≤ (boundariesIn E).comap (R.restrict h) := by
  obtain ⟨h, h'⟩ := h
  have hR (v : V) : R (T v) = T (s⁻¹ • S v) := by rw [map_smul, hS, inv_smul_smul₀ hs]
  have hk (v : V) : T v ∈ LinearMap.ker E ↔ v ∈ LinearMap.ker D := by
    rw [← map_ker_eq hc hD, Submodule.mem_map_equiv, T.symm_apply_apply]
  refine ⟨fun w hw => ?_, fun ⟨w, hw⟩ hw' => ?_⟩ <;> obtain ⟨v, rfl⟩ := T.surjective w
  · rw [hR, hk]
    exact Submodule.smul_mem _ _ (h v ((hk v).1 hw))
  · have h1 : S v ∈ LinearMap.range D :=
      h' (x := ⟨v, (hk v).1 hw⟩) ((apply_mem_range_iff hc hD v).1 hw')
    show R (T v) ∈ LinearMap.range E
    rw [hR, apply_mem_range_iff hc hD]
    exact Submodule.smul_mem _ _ h1

/-- **Commutation up to factors passes to the homology**, and so do subspaces. -/
theorem exists_linearEquiv_inducedEndomorphism (hc : c ≠ 0) (hD : ∀ v, T (D v) = c • E (T v)) :
    ∃ T' : CyclesModBoundaries D ≃ₗ[ℂ] CyclesModBoundaries E,
      (∀ (S : V →ₗ[ℂ] V) (R : W →ₗ[ℂ] W) (s : ℂ), s ≠ 0 → (∀ v, T (S v) = s • R (T v)) →
        ∀ x, T' (inducedEndomorphism D S x) = s • inducedEndomorphism E R (T' x)) ∧
      ∀ (U : Submodule ℂ V) (U' : Submodule ℂ W), (∀ v ∈ U, T v ∈ U') →
        ∀ x ∈ classesIn D U, T' x ∈ classesIn E U' := by
  have hb : (boundariesIn D).map (T.ofSubmodules _ _ (map_ker_eq hc hD)).toLinearMap =
      boundariesIn E := by
    ext w
    obtain ⟨v, rfl⟩ := (T.ofSubmodules _ _ (map_ker_eq hc hD)).surjective w
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact (apply_mem_range_iff hc hD v.1).symm
  refine ⟨Submodule.Quotient.equiv _ _ _ hb, fun S R s hs hS x => ?_, ?_⟩
  swap
  · rintro U U' h _ ⟨z, hz, rfl⟩
    exact ⟨T.ofSubmodules _ _ (map_ker_eq hc hD) z, h _ hz, rfl⟩
  by_cases h : ∃ h : ∀ z ∈ LinearMap.ker D, S z ∈ LinearMap.ker D,
    boundariesIn D ≤ (boundariesIn D).comap (S.restrict h)
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [inducedEndomorphism, dif_pos h, inducedEndomorphism,
      dif_pos (exists_restrict_of_equiv hc hD hs hS h)]
    exact congrArg (Submodule.Quotient.mk (p := boundariesIn E)) (Subtype.ext (hS z))
  · have h' := mt (exists_restrict_of_equiv (D := E) (S := R) (T := T.symm) (inv_ne_zero hc)
      (fun w => T.injective (by simp [hD, hc])) (inv_ne_zero hs)
      fun w => T.injective (by simp [hS, hs])) h
    rw [inducedEndomorphism, dif_neg h, inducedEndomorphism, dif_neg h']
    simp

end Algebra

/-- An automorphism which multiplies the generators by a character of their degrees commutes with an
operator of degree `-k` up to a factor. -/
theorem operatorOfMatrix_turn {α : Type*} {T : (α →₀ ℂ) ≃ₗ[ℂ] (α →₀ ℂ)} {δ : α → ZMod 8}
    {χ : AddChar (ZMod 8) ℂ} (hT : ∀ x, T (Finsupp.single x 1) = χ (-δ x) • Finsupp.single x 1)
    {n : α → α → ℂ} {k : ZMod 8} (hn : ∀ x y, n x y ≠ 0 → δ y = δ x - k) (v : α →₀ ℂ) :
    T (operatorOfMatrix n v) = χ k • operatorOfMatrix n (T v) := by
  refine LinearMap.congr_fun (f := T.toLinearMap ∘ₗ operatorOfMatrix n)
    (g := χ k • operatorOfMatrix n ∘ₗ T.toLinearMap) (Finsupp.basisSingleOne.ext fun x => ?_) v
  have h1 (y : α) : T (Finsupp.single y (n x y)) = (χ k * χ (-δ x)) • Finsupp.single y (n x y) := by
    rw [← mul_one (n x y), ← smul_eq_mul (n x y), ← Finsupp.smul_single, map_smul, hT, smul_comm]
    by_cases h : n x y = 0
    · simp [h]
    · rw [hn x y h, ← AddChar.map_add_eq_mul, neg_sub, sub_eq_add_neg]
  simp only [operatorOfMatrix, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    Finsupp.coe_basisSingleOne, hT, map_smul, Finsupp.linearCombination_single, one_smul,
    AddEquivClass.map_finsum T, h1, smul_finsum, smul_smul]

namespace OrientationData

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}

/-- **Degrees modulo eight turn the operators.**  If the index of a trajectory is the difference of
the degrees of its limits modulo eight, then the homology has an automorphism which multiplies the
operators of surfaces by `i` and that of a point by `-1`.  It keeps the parities. -/
theorem exists_turn [T2Space M] [CompactSpace M] (d : OrientationData a)
    {δ : a.CriticalClass → ZMod 8}
    (hδ : ∀ x y k, (d.trajectories x y k).Nonempty → δ y = δ x - k) :
    ∃ T : d.homology ≃ₗ[ℂ] d.homology, (∀ θ x, T (d.muOfMap θ x) = Complex.I • d.muOfMap θ (T x)) ∧
      (∀ x, T (d.muPoint x) = -d.muPoint (T x)) ∧
        ∀ ε p, ∀ x ∈ d.degreePart ε p, T x ∈ d.degreePart ε p := by
  let χ : AddChar (ZMod 8) ℂ := ZMod.stdAddChar
  let T : (a.CriticalClass →₀ ℂ) ≃ₗ[ℂ] (a.CriticalClass →₀ ℂ) := Finsupp.basisSingleOne.equiv
    (Finsupp.basisSingleOne.isUnitSMul fun x => χ.val_isUnit (-δ x)) (Equiv.refl _)
  have hT (x) : T (Finsupp.single x 1) = χ (-δ x) • Finsupp.single x 1 := by
    simpa [Module.Basis.isUnitSMul_apply] using Finsupp.basisSingleOne.equiv_apply (R := ℂ) x
      (Finsupp.basisSingleOne.isUnitSMul fun x => χ.val_isUnit (-δ x)) (Equiv.refl _)
  obtain ⟨T', hT', hT''⟩ := exists_linearEquiv_inducedEndomorphism (D := d.differential)
    (χ.val_isUnit 1).ne_zero (operatorOfMatrix_turn hT fun x y h => by
      refine mod_cast hδ x y 1 (Set.nonempty_iff_ne_empty.2 fun h1 => h ?_)
      simp [count, signedCount, Closed.signedSum, h1])
  have h2 {k : ℕ} (Ω) := hT' (d.capOperator (k := k) Ω) (d.capOperator Ω) (χ k)
    (χ.val_isUnit k).ne_zero (operatorOfMatrix_turn hT fun x y h => by
      refine mod_cast hδ x y k (Set.nonempty_iff_ne_empty.2 fun h1 => h ?_)
      split_ifs with h3
      · rw [eq_zero_of_isClassIntegral h1 h3.choose_spec, Complex.ofReal_zero]
      · rfl)
  have h3 : χ (2 : ℕ) = Complex.I := by
    have h := ZMod.stdAddChar_coe (N := 8) 2
    rw [show 2 * Real.pi * Complex.I * (2 : ℤ) / (8 : ℕ) = Real.pi / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I] at h
    exact mod_cast h
  have h4 : χ (4 : ℕ) = -1 := by
    have h := ZMod.stdAddChar_coe (N := 8) 4
    rw [show 2 * Real.pi * Complex.I * (4 : ℤ) / (8 : ℕ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I] at h
    exact mod_cast h
  refine ⟨T', fun θ x => ?_, fun x => ?_, fun ε p => hT'' _ _ ?_⟩
  · rw [← h3]
    exact h2 _ x
  · rw [← neg_one_smul ℂ, ← h4]
    exact h2 _ x
  · have h5 : Finsupp.supported ℂ ℂ {x | ε x = p} ≤
        (Finsupp.supported ℂ ℂ {x | ε x = p}).comap T.toLinearMap := by
      rw (occs := [1]) [Finsupp.supported_eq_span_single]
      exact Submodule.span_le.2 (Set.forall_mem_image.2 fun x hx => (congrArg (· ∈ _) (hT x)).mpr
        (Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℂ 1 hx)))
    exact h5

end OrientationData

end InstantonFloer.Admissible
