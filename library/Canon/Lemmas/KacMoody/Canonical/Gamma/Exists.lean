import Canon.KLR.IndecomposableProjective
import Canon.Lemmas.KacMoody.Canonical.Gamma.Orientation
import Canon.Lemmas.KLR.Gamma.Exists
import Canon.Lemmas.KLR.Gamma.Injective
import Canon.Lemmas.KLR.RescaleK0

/-!
# The homomorphism `γ` for an orientation of a Dynkin graph

For an orientation of a graph of finite type and the matrix `±(u - v)` of the quiver, over any
field, there is a bijective ring homomorphism `γ : A_f → K₀(R)` that is linear over `ℤ[q, q⁻¹]`,
sends the products of divided powers to the classes of their sequences and commutes with the
bar involutions.  It is the homomorphism of Khovanov and Lauda for the matrix `u + v` of the
graph, followed by the isomorphism given by a change of signs of the generators.

## Main results

* `KLRAlgebra.exists_gamma_orientedDatum`: the homomorphism `γ` and its properties.
-/

universe u v w

open scoped DirectSum

namespace KLRAlgebra

open QuantumGroup

/-- For an orientation of a graph of finite type and a field `k` there is a bijective ring
homomorphism `γ : A_f → K₀(R)` for the matrix of the quiver that is linear over `ℤ[q, q⁻¹]`,
sends every product of divided powers to the class of the sequence and commutes with the bar
involutions. -/
theorem exists_gamma_orientedDatum {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
    [Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type w) [Field k] :
    ∃ γ : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+*
        grothendieckAlgebra (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
      (∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
        (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
          (RatFunc.X : RatFunc ℚ) •
            (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) →
        γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
      (∀ (w : List (I × ℕ))
          (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)),
        (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
          (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (graphCartanDatum D.toSimpleGraphInclusive) p.1) p.2).prod →
        γ x = K0.divClass (graphForm D.toSimpleGraphInclusive)
          (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) w) ∧
      Function.Bijective γ ∧
      (∀ (s : laurentSubalgebra ℤ ℚ)
          (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)),
        γ (s • x) = laurentEquiv.symm s • γ x) ∧
      ∀ x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
        ∃ y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
          (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
            LusztigAlgebraB.bar (graphCartanDatum D.toSimpleGraphInclusive)
              (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) ∧
          γ y = K0.bar (graphForm D.toSimpleGraphInclusive)
            (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) (γ x) := by
  obtain ⟨ε, η, h⟩ := exists_isRescaling_orientedDatum (k := k) D
    (isAcyclic_of_isFiniteType _ hfin).colorable_two
  obtain ⟨E, hdiv, hbar⟩ := h.exists_algEquiv_k0 (graphForm D.toSimpleGraphInclusive)
  obtain ⟨γ, hγ⟩ := exists_isGamma D.toSimpleGraphInclusive k
  refine ⟨E.toRingEquiv.toRingHom.comp γ, fun x y hxy => ?_, fun w x hx => ?_, ?_, fun s x => ?_,
    fun x => ?_⟩
  · change E (γ y) = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • E (γ x)
    rw [hγ.1 x y hxy, map_smul]
  · change E (γ x) = _
    rw [hγ.2 w x hx]
    exact hdiv w
  · exact E.bijective.comp ⟨hγ.injective _ k,
      hγ.surjective_of_span _ k (K0.span_divClass_graph _ k)⟩
  · change E (γ (s • x)) = laurentEquiv.symm s • E (γ x)
    rw [hγ.map_smul, map_smul]
  · obtain ⟨y, hy, hyx⟩ := hγ.bar_eq _ k x
    refine ⟨y, hy, ?_⟩
    change E (γ y) = _
    rw [hyx]
    exact hbar (γ x)

end KLRAlgebra
