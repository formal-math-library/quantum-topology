/-
The Crane–Yetter state sums of graded lines on closed manifolds.
-/
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FurtherTheory.CraneYetter.CupSquareSum
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.Triangulation.Realization

/-!
# The state sums of graded lines on closed manifolds

For the graded vector spaces of a finite abelian group `A` whose braiding is a bicharacter, the
state sum of every triangulation of a closed oriented 4-manifold `W` is `|H⁰(W; A)| / |H¹(W; A)|`
times the sum over the classes `x` of `H²(W; A)` of the value of the square `x ∪ x` on a
fundamental cycle.  So all triangulations have the same state sum.

## Main results

* `FurtherTheory.LineStateSum.eq_finsum_cohomology`: the formula.
* `FurtherTheory.LineStateSum.eq_of_isStateSum`: two triangulations have one state sum.
* `FurtherTheory.LineStateSum.eq_conj_of_isStateSum_neg`: the reversed orientation conjugates it.
-/

universe u

open CategoryTheory Module groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG AlgebraicTopology CraneYetter
open scoped Manifold

namespace FurtherTheory.LineStateSum

variable {k : Type u} [Field k] {A : Type} [AddCommGroup A]
  {ζ : mulAbelianCocycles₃ (Multiplicative A) kˣ}

/-- The values of the squares of the classes of degree two on a cycle, read through the
braiding. -/
theorem exists_squareUnit (hζ : ∀ a b c, ζ.1.1 a b c = 1) {X : Type} [TopologicalSpace X]
    {c : singularChain X 4} (hc : singularChainBoundary X 4 c = 0) :
    ∃ Q : singularCohomologyB ℤ X A 2 → kˣ, ∀ φ : singularCocyclesB ℤ X A 2,
      Additive.ofMul (Q (Submodule.Quotient.mk φ)) =
        Finsupp.linearCombination ℤ (cochainCup (braidPairing hζ) 2 2 φ.1 φ.1) c := by
  let r : singularCohomologyB ℤ X A 2 → singularCocyclesB ℤ X A 2 :=
    Function.surjInv (Submodule.Quotient.mk_surjective _)
  exact ⟨fun x => Additive.toMul
      (Finsupp.linearCombination ℤ (cochainCup (braidPairing hζ) 2 2 (r x).1 (r x).1) c),
    fun φ => square_eq_of_mk_eq (braidPairing hζ) hc
      (Function.surjInv_eq (Submodule.Quotient.mk_surjective _) _)⟩

variable [Finite A] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] [BoundarylessManifold I W] {o : Manifold.Orientation I W}
  {T : TriangulationB W} {s : k}

/-- **The state sum of graded lines on a closed manifold.**  It is `|H⁰| / |H¹|` times the sum of
the values `Q x` of the squares of the classes `x` of degree two on a fundamental cycle. -/
theorem eq_finsum_cohomology {R : Type*} [CommRing R] [Module R A]
    (hζ : ∀ a b c, ζ.1.1 a b c = 1) (h : IsStateSum k (twist ζ) W o T s)
    {c : singularChain W 4} (hc : Manifold.IsFundamentalCycle o c)
    {Q : singularCohomologyB R W A 2 → kˣ}
    (hQ : ∀ φ : singularCocyclesB R W A 2, Additive.ofMul (Q (Submodule.Quotient.mk φ)) =
      Finsupp.linearCombination ℤ (cochainCup (braidPairing hζ) 2 2 φ.1 φ.1) c) :
    s = (Nat.card (singularCohomologyB R W A 0) : k) / Nat.card (singularCohomologyB R W A 1) *
      ∑ᶠ x, (Q x : k) := by
  obtain ⟨S, B, oT, hθ, hS, -, -, -, hN, hfc, rfl⟩ := h
  have : T2Space W := T.toHomeomorph.t2Space
  have : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 T.complex.isCompact_realization
  have : CompactSpace W := T.toHomeomorph.compactSpace
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [hfc.1]
    norm_num)
  obtain ⟨w, hw⟩ := hfc.exists_boundary_eq_sub hc
  refine stateSum_eq_finsum_cohomology hζ S B hS ?_ oT fun φ => ?_
  · rwa [finsum_ribbonScalarDim_sq_line hS, Nat.card_congr Multiplicative.toAdd] at hN
  · exact (hQ φ).trans (square_eq_of_boundary (R := ℤ) (braidPairing hζ)
      ⟨φ.1, mem_singularCocycles_iff.2 (mem_singularCocycles_iff.1 φ.2 :)⟩ hw)

/-- **All triangulations of a closed oriented 4-manifold have the same state sum** for graded lines
whose braiding is a bicharacter. -/
theorem eq_of_isStateSum (hζ : ∀ a b c, ζ.1.1 a b c = 1) (h : IsStateSum k (twist ζ) W o T s)
    {T' : TriangulationB W} {s' : k} (h' : IsStateSum k (twist ζ) W o T' s') : s = s' := by
  obtain ⟨-, -, oT, -, -, -, -, -, -, hfc, -⟩ := id h
  obtain ⟨Q, hQ⟩ := exists_squareUnit hζ hfc.boundary_eq_zero
  rw [eq_finsum_cohomology hζ h hfc hQ, eq_finsum_cohomology hζ h' hfc hQ]

/-- **Reversing the orientation conjugates the state sum** for complex graded lines whose braiding
is a bicharacter. -/
theorem eq_conj_of_isStateSum_neg {ζ : mulAbelianCocycles₃ (Multiplicative A) ℂˣ}
    (hζ : ∀ a b c, ζ.1.1 a b c = 1) {s s' : ℂ} (h : IsStateSum ℂ (twist ζ) W o T s)
    {T' : TriangulationB W} (h' : IsStateSum ℂ (twist ζ) W (-o) T' s') :
    s' = starRingEnd ℂ s := by
  obtain ⟨-, -, oT, -, -, -, -, -, -, hfc, -⟩ := id h
  obtain ⟨Q, hQ⟩ := exists_squareUnit hζ hfc.boundary_eq_zero
  have hcard : ∀ a b : A, (Nat.card A : ℤ) • braidPairing hζ a b = 0 := fun a b => by
    rw [← LinearMap.map_smul₂, natCast_zsmul, card_nsmul_eq_zero', LinearMap.map_zero₂]
  have hsum : ∀ {ι M : Type} [AddCommGroup M] (n : ℕ) (f : ι → M) (c : ι →₀ ℤ),
      (∀ i, (n : ℤ) • f i = 0) → n • Finsupp.linearCombination ℤ f c = 0 := by
    intro ι M _ n f c hf
    have hf' : ∀ i, n • f i = 0 := fun i => (natCast_zsmul (f i) n).symm.trans (hf i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_nsmul]
    exact Finset.sum_eq_zero fun i _ =>
      (smul_comm n (c i) (f i)).trans (by rw [hf', smul_zero])
  have hpow : ∀ x, Q x ^ Nat.card A = 1 := fun x => by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
    have hcup : (Nat.card A : ℤ) • cochainCup (braidPairing hζ) 2 2 φ.1 φ.1 = 0 :=
      funext fun σ => hcard _ _
    refine Additive.ofMul.injective ?_
    rw [ofMul_pow, hQ, ofMul_one]
    set_option backward.isDefEq.respectTransparency false in
    exact hsum _ _ _ fun σ => congrFun hcup σ
  have hconj : ∀ x, ((Q x)⁻¹ : ℂˣ) = starRingEnd ℂ (Q x : ℂ) := fun x => by
    have hn : ‖(Q x : ℂ)‖ = 1 := by
      refine Complex.norm_eq_one_of_pow_eq_one ?_ (Nat.card_pos (α := A)).ne'
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    rw [Units.val_inv_eq_inv_val, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp
  rw [eq_finsum_cohomology hζ h hfc hQ,
    eq_finsum_cohomology (Q := fun x => (Q x)⁻¹) hζ h' hfc.neg fun φ => by
      rw [ofMul_inv, hQ, map_neg]]
  rw [map_mul, map_div₀, map_natCast, map_natCast]
  exact congrArg _ ((finsum_congr hconj).trans
    ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective star_injective _).symm)

end FurtherTheory.LineStateSum
