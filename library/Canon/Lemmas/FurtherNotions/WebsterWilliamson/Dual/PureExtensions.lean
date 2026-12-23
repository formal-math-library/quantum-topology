import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.UnionWeights

/-!
# Extensions of pure sheaves

Let some polynomials with roots of the right weight kill Frobenius on the stalks of the dual of an
`ℓ`-adic sheaf. This holds for constant sheaves of rank one on smooth closed substacks, and it is
stable under extensions and finite sums.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.HasDualEigenvalues v V`: the condition on the duals on the charts.
* `FurtherNotions.WebsterWilliamson.hasDualEigenvalues_constant`: constant sheaves.
* `FurtherNotions.WebsterWilliamson.HasDualEigenvalues.hasChartWeights`: lower bounds for the weights.
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {v : ℤ}

/-- On every chart, some polynomial with roots of weight `j - v` kills the Frobenius automorphism on
the stalks of the cohomology sheaf in degree `j` of the dual of `V`. -/
def HasDualEigenvalues (v : ℤ) : ObjectProperty (WeilSystem S F (IntegerRing E)) := fun V ↦
  ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B) (x : S.Points (B ⧸ I))
    (hx : IsSmooth x) (j : ℤ) (P : GeometricPoint (affineStack k B) F) (n : ℕ)
    (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
      IsKilledBy {α | IsWeilNumber (Nat.card k ^ n) (j - v) α} ((dualStalk φ j).obj
        (op ((Plus.singleFunctor _ 0).obj ((Weil.chartImage F hx (IntegerRing E)).obj V))))

/-- A constant sheaf of rank one and weight `v` on a smooth closed substack. -/
theorem hasDualEigenvalues_constant [NeZero (ℓ : k)] {Z : Set (SemiInvariant S)}
    (hZ : HasSmoothZeros Z) {u : (IntegerRing E)ˣ} (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    HasDualEigenvalues v ((toSystem S F _).obj (locallyConstantSheaf F
      (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z)) := fun B _ _ _ _ x hx j P n φ hn ↦ by
  have := hZ.formallySmooth hx
  obtain ⟨p, hp, h, h'⟩ := (IsKilledBy _).prop_of_iso ((dualStalk φ j).mapIso
    ((Plus.singleFunctor _ 0).mapIso (constantImageIso hx (scalarAut _ u)
      (haveSameZeros_functionsIn x Z)).symm ≪≫ ((singlePlusIso (toSystem (affineStack k B) F
        _)).app _).symm).op) (isKilledBy_dualStalk_functionsIn φ hu j)
  exact ⟨p, hp, fun α hα ↦ (h α hα).2 hn, h'⟩

namespace HasDualEigenvalues

variable {V : WeilSystem S F (IntegerRing E)}

/-- An extension. -/
theorem of_shortExact {T : ShortComplex (WeilSystem S F (IntegerRing E))} (hT : T.ShortExact)
    (h₁ : HasDualEigenvalues v T.X₁) (h₃ : HasDualEigenvalues v T.X₃) :
    HasDualEigenvalues v T.X₂ := fun B _ _ _ I x hx j P n φ hn ↦ by
  obtain ⟨δ, hδ⟩ := exists_distTriang_single
    (hT.map_of_exact (Weil.chartImage F hx (IntegerRing E)))
  exact isKilledBy_dualStalk_obj₂ φ hδ (h₁ B I x hx j P n φ hn) (h₃ B I x hx j P n φ hn)

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- A direct sum, in terms of the maps to and from the summands. -/
theorem of_total {ι : Type} [Fintype ι] {Y : ι → WeilSystem S F (IntegerRing E)} (p : ∀ i, V ⟶ Y i)
    (q : ∀ i, Y i ⟶ V) (h : ∑ i, p i ≫ q i = 𝟙 V) (hY : ∀ i, HasDualEigenvalues v (Y i)) :
    HasDualEigenvalues v V := fun B _ _ _ I x hx j P n φ hn ↦ by
  let G := Weil.chartImage F hx (IntegerRing E) ⋙ Plus.singleFunctor _ 0
  let D := G.op ⋙ dualStalk φ j
  refine .of_total (fun i ↦ D.map (q i).op) (fun i ↦ D.map (p i).op) ?_
    fun i ↦ hY i B I x hx j P n φ hn
  refine Eq.trans ?_ (D.map_id (op V))
  rw [← op_id, ← h, op_sum, D.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (D.map_comp _ _).symm

/-- Such a sheaf has weights at least `v`. -/
theorem hasChartWeights (h : HasDualEigenvalues v V) :
    Weil.HasChartWeights ℓ v ((Plus.singleFunctor _ 0).obj V) := fun B _ _ _ I x hx j ↦ by
  refine (HasStalkWeights.hasPointwiseWeights (u := j - v) (hasStalkWeights_of_isKilledBy
    (fun P n φ hn ↦ ?_) (𝟙 _)) (Set.mem_Iic.2 (by lia))).of_iso
      ((Weil.dualHomology _ F _ ℓ j).mapIso ((singlePlusIso (Weil.chartImage ..)).app V).op.symm)
  obtain ⟨p, hp, h, h'⟩ := h B I x hx j P n φ hn
  exact ⟨p, hp, fun α hα ↦ ⟨_, rfl, h α hα⟩, h'⟩

end HasDualEigenvalues

end FurtherNotions.WebsterWilliamson
