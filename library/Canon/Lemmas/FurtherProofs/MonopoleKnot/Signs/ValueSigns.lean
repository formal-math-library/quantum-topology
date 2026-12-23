/-
The signs over a manifold with ends become signs of operators on values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedHulls
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentSigns

/-!
# Signs of operators on values

Let `K` be an invertible operator over a manifold with ends.  If the values of `K` stand for the
unknowns, each operator over the manifold becomes an operator on values, and `K` becomes the
identity.  Coherent signs over the manifold become signs of these operators, which multiply if the
ends are cut off.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.valueOperators`: the operators on values.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.exists_valueSigns`: **their signs.**
-/

open scoped ContDiff
open Function Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum}
  {ε : κ → ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The operators with the limits `x`, and those which are comparable, on values: the operator `K`
becomes the identity.  Values are read as elements of `V`. -/
def valueOperators (W : S.Ends N ε) (K : S.pairs.jets ≃L[ℝ] Lp PairSpace 2 T.volume)
    (b : Lp PairSpace 2 T.volume ≃L[ℝ] V) (x : ∀ k, (N k).Label) (G : T.Metric) : Set (V →L[ℝ] V) :=
  hull (carriedClass (K.trans b) b (W.operators x G))

variable [DecidableEq κ] {W : S.Ends N ε}
  {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
  {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  [CompleteSpace V]

/-- **Signs over a manifold with ends** become signs of operators on values. -/
theorem AreCoherent.exists_valueSigns (hσ : W.AreCoherent χ σ₀ σ) (hN : ∀ k, (N k).IsRegular)
    {x₀ : ∀ k, (N k).Label} {G : T.Metric} {K : S.pairs.jets ≃L[ℝ] Lp PairSpace 2 T.volume}
    (hK : K.toContinuousLinearMap ∈ W.operators x₀ G) {b : Lp PairSpace 2 T.volume ≃L[ℝ] V}
    {a₀ : ∀ k, (N k).spinc.pairs.jets ≃L[ℝ] V}
    {b₀ : ∀ k, Lp PairSpace 2 (N k).metric.cylinder.volume ≃L[ℝ] V}
    (ha₀ : ∀ k u, a₀ k u = b₀ k ((x₀ k).operator u))
    {Q : κ → Ioi (0 : ℝ) → Pieces V V (V × V) (V × V)} (hQ : ∀ k, IsExhausting atTop (Q k))
    (hb : ∀ k r, (W.pieces k r).values.IsCarried (Q k r) b b (b.prodCongr (b₀ k))
      (b.prodCongr (b₀ k))) :
    ∃ ς : (∀ k, (N k).Label) → BorderFunction V V,
      (∀ x, Orients (W.valueOperators K b x G) (ς x) ∧
        ∀ p q, ∀ S : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ),
          corner S ∈ W.operators x G → S.IsInvertible →
            ς x (carried (K.trans b) b S) = σ x G S) ∧
      ∀ k x t, IsGlueing atTop (Q k) (W.valueOperators K b (update x k t) G)
          (W.valueOperators K b x G) (hull (carriedClass (a₀ k) (b₀ k)
            ((N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term))) ∧
        ∀ {τ : BorderFunction V V},
          Orients (hull (carriedClass (a₀ k) (b₀ k)
            ((N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term))) τ →
          (∀ p q (S : (N k).spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
            Lp PairSpace 2 (N k).metric.cylinder.volume × (Fin q → ℝ)),
              corner S ∈ (N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term →
                S.IsInvertible → τ (carried (a₀ k) (b₀ k) S) = σ₀ k (x k) t S) →
          Multiplies atTop (Q k) (χ x k t)
            (W.valueOperators K b (update x k t) G) (ς (update x k t))
            (W.valueOperators K b x G) (ς x)
            (hull (carriedClass (a₀ k) (b₀ k)
              ((N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term))) τ := by
  have hE := (W.hasEnds_isMoving hN).1 G
  choose σ' hσ' e using fun x => ((hσ.orientsMoving x).orients G).exists_hull (hE.isOperatorClass x)
  refine ⟨fun x => (σ' x).carried (K.trans b) b, fun x => ⟨?_, fun p q S hS i => ?_⟩,
    fun k x t => ?_⟩
  · rw [valueOperators, hull_carriedClass]
    exact (hσ' x).carried (hE.isOperatorClass x).hull
  · exact ((σ' x).carried_apply _ _ S).trans ((e x S hS i).trans (one_mul _))
  obtain ⟨K₀, h0⟩ : ∃ K₀, a₀ k = K₀.trans (b₀ k) := ⟨(a₀ k).trans (b₀ k).symm, by ext; simp⟩
  have hg := hE.isGlueing x k t
  have h1 : IsSplitting atTop (W.pieces k) (fun _ => K.toContinuousLinearMap)
      (K.prodCongr K₀).toContinuousLinearMap := by
    have h2 : K₀.toContinuousLinearMap = (x₀ k).operator := ContinuousLinearMap.ext fun u =>
      (b₀ k).injective ((DFunLike.congr_fun h0 u).symm.trans (ha₀ k u))
    have h3 := hK.2 k
    beta_reduce at h3
    rw [← h2] at h3
    exact h3
  have h2 (η : ℝ) (hη : 0 < η) : ∀ᶠ r in atTop, (W.pieces k r).IsNearlyCarried (Q k r)
      (K.trans b) b ((K.trans b).prodCongr (a₀ k)) (b.prodCongr (b₀ k)) η := by
    rw [h0]
    exact h1.eventually_isNearlyCarried (.of_forall (hb k)) hη
  simp only [valueOperators, hull_carriedClass]
  refine ⟨hg.hull.nearlyCarried (hQ k) h2, fun {τ} hτ e₂ => ?_⟩
  have h3 : Orients (hull ((N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term))
      (τ.carried (a₀ k).symm (b₀ k).symm) := by
    have h4 := hτ.carried (a := (a₀ k).symm) (b := (b₀ k).symm) hg.second.hull.carried
    rwa [carriedClass_symm_carriedClass] at h4
  have h4 : IsMultiple 1 ((N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term)
      (σ₀ k (x k) t) (τ.carried (a₀ k).symm (b₀ k).symm) := fun p q S hS i =>
    (e₂ p q S hS i).trans (one_mul _).symm
  have h5 := (hg.multiplies_hull (hσ.multiplies x k t G) (hσ' _) (hσ' _) h3 (e _) (e _)
    h4).nearlyCarried hg.hull (hσ' _) (hσ' _) h3 h2
  rwa [BorderFunction.carried_symm_carried] at h5

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
