import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartWeights

/-!
# The weights of the duals of finite sums

The dual of a finite sum of complexes is the sum of their duals. So finite sums and direct summands
of complexes with weights at least `v` have weights at least `v`.

## Main results

* `WebsterWilliamson.Weil.HasChartWeights.of_total`
-/

open CategoryTheory DerivedCategory Limits Opposite ZeroObject
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A property of the objects of an abelian category passes to finite sums, if it passes to
extensions. -/
theorem isClosedUnderFiniteProducts_of_extensions {A : Type*} [Category* A] [Abelian A]
    (P : ObjectProperty A) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderExtensions] : P.IsClosedUnderFiniteProducts :=
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    refine P.prop_of_iso ?_ (P.prop_biprod (p.prop_diag_obj (.mk .left))
      (p.prop_diag_obj (.mk .right)))
    exact biprod.isoProd _ _ ≪≫ IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)⟩
  .mk'

end FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ι : Type} [Fintype ι]

/-- The weights of a direct sum, in terms of the maps to and from the summands. -/
theorem HasPointwiseWeights.of_total {A : Set ℤ} {V : WeilSystem S F O} {Y : ι → WeilSystem S F O}
    (p : ∀ i, V ⟶ Y i) (q : ∀ i, Y i ⟶ V) (h : ∑ i, p i ≫ q i = 𝟙 V)
    (hY : ∀ i, HasPointwiseWeights (Y i) A) : HasPointwiseWeights V A := by
  let P := HasFiniteFiltration (hasPureWeight S F O A)
  have : P.ContainsZero := ⟨0, isZero_zero _, hasFiniteFiltration_of_isZero (isZero_zero _)⟩
  have := isClosedUnderFiniteProducts_of_extensions P
  have h' : Pi.lift p ≫ ∑ i, Pi.π Y i ≫ q i = 𝟙 V := by
    simpa [Preadditive.comp_sum] using h
  have := mono_of_mono_fac h'
  exact P.prop_of_mono (Pi.lift p) (P.prop_of_isLimit_fan (productIsProduct Y) hY)

/-- The weights of the values of a contravariant functor on a direct sum. -/
theorem hasPointwiseWeights_op_of_total {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (T : C ⥤ D) [T.Additive] (G : Dᵒᵖ ⥤ WeilSystem S F O) [G.Additive] {A : Set ℤ}
    {K : C} {X : ι → C} (p : ∀ i, K ⟶ X i) (q : ∀ i, X i ⟶ K) (h : ∑ i, p i ≫ q i = 𝟙 K)
    (hX : ∀ i, HasPointwiseWeights (G.obj (op (T.obj (X i)))) A) :
    HasPointwiseWeights (G.obj (op (T.obj K))) A := by
  refine .of_total (fun i ↦ G.map (T.map (q i)).op) (fun i ↦ G.map (T.map (p i)).op) ?_ hX
  rw [← G.map_id, ← op_id, ← T.map_id, ← h, T.map_sum, op_sum, G.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [T.map_comp, op_comp, G.map_comp]

/-- The weights of the duals of a direct sum, in terms of the maps to and from the summands. -/
theorem Weil.HasChartWeights.of_total {ℓ : ℕ} {v : ℤ} {K : Plus (WeilSystem S F O)}
    {X : ι → Plus (WeilSystem S F O)} (p : ∀ i, K ⟶ X i) (q : ∀ i, X i ⟶ K)
    (h : ∑ i, p i ≫ q i = 𝟙 K) (hX : ∀ i, HasChartWeights ℓ v (X i)) : HasChartWeights ℓ v K := by
  intro B _ _ _ I x hx j
  exact hasPointwiseWeights_op_of_total _ _ p q h fun i ↦ hX i B I x hx j

end WebsterWilliamson
