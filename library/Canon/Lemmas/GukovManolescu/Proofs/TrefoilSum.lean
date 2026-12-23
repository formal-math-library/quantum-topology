import Canon.Lemmas.GukovManolescu.TrefoilSum.Slopes
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.LaplaceSurgery

/-!
# The surgery formula fails for the sum of two trefoils

Let `K` be a connected sum of two positive trefoils.  No series whose coefficients have limits as
`q → 1` has the surgery formula of Gukov and Manolescu for all surgeries on `K` with coefficients
`-1 / r`, unless none of its transforms `L_{-1/r}` is defined.

## Main results

* `GukovManolescu.TrefoilSum.surgery_formula_false`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff Topology
open Filter Knot Disproofs.GukovManolescu

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- **The sum of two positive trefoils has no series with the surgery formula.**  Let the
coefficients of `F = ½ ∑ f_m (x^{m/2} - x^{-m/2})` have integral multiples by powers of two and
limits as `q → 1`, and let some transform `L_{-1/r}` of `(x^{1/(2r)} - x^{-1/(2r)}) F` be defined.
Then for some `r ≥ 1` all these transforms are defined, the surgery on `K` with coefficient `-1 / r`
is the plumbed manifold of a weakly negative definite tree, and for one label of this tree the
q-series is none of these transforms, up to sign and a power of `q`. -/
theorem surgery_formula_false
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsSphereConnectedSum (torusKnot 2 3 (by decide)) (torusKnot 2 3 (by decide)) K)
    {f : ℤ → HahnSeries ℚ ℚ}
    (hint : ∀ m : ℤ, Odd m → 0 < m → ∃ (c : ℕ) (δ : ℚ), IsTwoPowerIntegral c δ (f m))
    (hlim : ∀ k : ℤ, (∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ =>
      ((antisymmetrization f k).coeff e : ℝ) * Real.exp ((e : ℝ) * h)) ∧
        ∃ a, Tendsto (fun h : ℝ => evalExp (antisymmetrization f k) h) (𝓝[<] 0) (𝓝 a))
    (hdef : ∃ (r : ℕ) (i : ℤ), 0 < r ∧ IsLaplaceDefined (-1) r (i + ((r : ℚ) - 1) / 2)
      (surgerySeries r (antisymmetrization f))) :
    ∃ (r : ℕ) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M)
      (ψ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 8) (V : Tube L),
      0 < r ∧ IsKnotSurgery K (-1) r o ψ ∧ (twinGraph r).IsWeaklyNegativeDefinite ∧
        (twinGraph r).IsPlumbingPresentation V o φ ∧ (twinGraph r).IsSpinCLabel 1 ∧
        (∀ i : ℤ, IsLaplaceDefined (-1) r (i + ((r : ℚ) - 1) / 2)
          (surgerySeries r (antisymmetrization f))) ∧
        ∀ (i : ℤ) (ε : ℤˣ) (e₀ : ℚ), ∃ e, (twinGraph r).zhatCoeff 1 e ≠ ((ε : ℤ) : ℚ) *
          laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r (antisymmetrization f))
            (e - e₀) := by
  obtain ⟨r₀, i₀, hr₀, hdef₀⟩ := hdef
  have heven : ∀ k, Even k → antisymmetrization f k = 0 := fun k hk => by
    rw [antisymmetrization_eq_ite, if_neg (Int.not_odd_iff_even.2 hk)]
  obtain ⟨C, hC, hgrow⟩ :=
    exists_growth_of_isLaplaceDefined (antisymmetrization_neg f) heven hr₀ hdef₀
  by_contra hcon
  refine false_of_surgery_formula hC hgrow (antisymmetrization_neg f) heven
    (fun k N => finite_antisymmetrization hint k N) hlim fun r hr hdef => ?_
  obtain ⟨M, i₁, i₂, i₃, o, ψ, φ, L, V, hψ, hφ⟩ := exists_isPlumbingPresentation hK r
  by_contra hno
  refine hcon ⟨r, M, i₁, i₂, i₃, o, ψ, φ, L, V, hr, hψ, isWeaklyNegativeDefinite_twinGraph hr, hφ,
    isSpinCLabel_one r, hdef, fun i ε e₀ => ?_⟩
  by_contra he
  exact hno ⟨i, ε, e₀, fun e => not_not.1 fun hne => he ⟨e, hne⟩⟩

end GukovManolescu.TrefoilSum

end
