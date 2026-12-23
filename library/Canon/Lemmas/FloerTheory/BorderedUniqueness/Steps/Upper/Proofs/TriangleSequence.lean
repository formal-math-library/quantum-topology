/-
Lemmas only: regular families near a given family of a based triple give chain maps modulo two.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NearbyFamilies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TriangleMatrix

/-!
# Chain maps along paths near those of a family

A path regular in both readings is good at a vertex of an admissible triple: its non-constant
discs have index at least one and finitely many are counted.  So along such paths tending to
those of a family over the triangle there are regular families tending to it, and their triangles
through a cycle of the middle pair commute with the hat differentials modulo two (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.12).

## Main results

* `FloerTheory.BorderedUniqueness.isGoodPath_of_isRegularBothWays`: the good paths.
* `FloerTheory.BorderedUniqueness.exists_seq_hatMatrix_mul_triangleMatrix`: the chain maps.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FarFloer.Based hiding MultiDiagram

noncomputable section

namespace FloerTheory.BorderedUniqueness

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **A path regular in both readings is good** at the vertices of an admissible pair. -/
theorem isGoodPath_of_isRegularBothWays {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
    (Δ : MultiAnalyticData N) {i j : Fin n} (hij : i ≠ j) (hadm : (N.pair i j hij).IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    (hreg : IsRegularBothWays (N.pair i j hij) J) : Δ.IsGoodPath 4 i j hij J := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set A := Δ.pairData i j hij
  have hJ' : A.IsPath J := hJ
  have hr : ∀ x y u, TR.IsDisc A ⟨J, hJ'⟩ x y u → (∃ z z', u z ≠ u z') →
      TR.IsRegularDisc 4 J (TR.lowerTorus (N.pair i j hij)) (TR.upperTorus (N.pair i j hij))
        x.1 y.1 u :=
    fun x y u hu hne => hreg.1 x.1 y.1 u hu.1 hu.2 hne
  have hT := TR.moduli_of_regular hp hp' (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    (TR.hasSmoothDiscs A) (J := ⟨J, hJ'⟩) hr
  refine ⟨⟨hJ, fun _ => hr, fun _ x y u hu hne => hreg.2 x.1 y.1 u hu.1 hu.2 hne⟩,
    MultiDiagram.hasPositiveDiscs_of_transversality fun p q φ => ?_, fun p q => ?_⟩
  · obtain ⟨μ, hμ, hem, -⟩ := hT p q φ
    exact ⟨μ, (hμ μ).2 rfl, hem⟩
  · let T := {φ : N.DiscClass p q | IsWFree (range ∘ N.curve i) (range ∘ N.curve j) N.w φ ∧
      IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve j) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.curve i))
        (torus (range ∘ N.curve j)) p.1 q.1 φ).Nonempty}
    have : Finite T := (finite_classes_with_disc A.toNearlySymmetricData hJ' hadm (x := p.1)
      (y := q.1) 1 fun M => finite_bounded_classes A hJ' p q 1 M).to_subtype
    have : ∀ φ : T, Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) p.1 q.1 φ.1) :=
      fun φ => (A.finite_unparametrizedModuli_of_transversality hJ'
        (fun x y ψ _ => hT x y ψ) φ.2.1 φ.2.2.1).to_subtype
    refine Finite.of_injective (β := Σ φ : T, ↥(unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) p.1 q.1 φ.1))
      (fun r => ⟨⟨r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2⟩, r.2⟩) ?_
    rintro ⟨⟨φ, hφ⟩, u⟩ ⟨⟨φ', hφ'⟩, u'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : φ = φ' := congrArg Subtype.val h₁
    exact congrArg _ (eq_of_heq h₂)

/-- **Chain maps near a family.**  Along paths regular in both readings that tend to those of a
family, regular families tend to it and their triangles through a cycle are chain maps. -/
theorem exists_seq_hatMatrix_mul_triangleMatrix {N : FarFloer.Based.MultiDiagram 3}
    (Δ : MultiAnalyticData N) (hadm : N.IsAdmissible)
    {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
    {T : ℝ} (hT : 1 ≤ T)
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hF₀ : IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (P₀ k)))
    (h01 : ∀ n, IsRegularBothWays (N.pair 0 1 (by decide)) (J n 0))
    (h12 : ∀ n, IsRegularBothWays (N.pair 1 2 (by decide)) (J n 1))
    (h02 : ∀ n, IsRegularBothWays (N.pair 0 2 (by decide)) (J n 2))
    (θ : N.Generator 1 2)
    (hθ : ∀ n, (N.pair 1 2 (by decide)).hatDifferential (J n 1) (Finsupp.single θ 1) = 0)
    [Fintype (N.Generator 0 1)] [Fintype (N.Generator 0 2)] :
    ∃ F : ℕ → N.FamilyOn, Tendsto
        (β := EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
        F atTop (𝓝 F₀) ∧
      ∀ᶠ n in atTop,
        IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
          Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n) ∧
        hatMatrix (N.pair 0 1 (by decide)) (J n 0) * triangleMatrix (F n) θ =
          triangleMatrix (F n) θ * hatMatrix (N.pair 0 2 (by decide)) (J n 2) := by
  have : CompactSpace N.Surface := N.isOfType.compactSpace
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have k01 : (0 : Fin 3) ≠ 1 := by decide
  have k12 : (1 : Fin 3) ≠ 2 := by decide
  have k02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨K, hK, hKlim⟩ := exists_seq_tendsto_triangleFamily (hJ₀ 0 1).1 (hJ₀ 1 2).1 hT hP₀ hF₀ hJ
    hlim fun n => Δ.holdsForGenericTriangleFamily_hasRegularTriangles k01 k12 k02 (hJ n 0)
      (hJ n 1) (hJ n 2) hp hp' (fun T _ => Δ.hasTriangleCoefficients k01 k12 _ _ _ T)
      fun T _ => Δ.hasTriangleFredholm k01 k12 k02 (hJ n 0) (hJ n 1) (hJ n 2) hp hp' T
  refine ⟨K, hKlim, hK.mono fun n hn => ⟨hn.1, ?_⟩⟩
  let P : Fin 3 → Fin 3 → N.PathOn := fun i j =>
    if (i, j) = (0, 1) then J n 0 else if (i, j) = (1, 2) then J n 1 else J n 2
  exact hatMatrix_mul_triangleMatrix Δ k01 k12 k02 hp hp' (J := P)
    (isGoodPath_of_isRegularBothWays Δ k01 (hadm.pair k01) (hJ n 0) (h01 n))
    (isGoodPath_of_isRegularBothWays Δ k12 (hadm.pair k12) (hJ n 1) (h12 n))
    (isGoodPath_of_isRegularBothWays Δ k02 (hadm.pair k02) (hJ n 2) (h02 n))
    (K := K n) ⟨hn.2, T, hT, hn.1⟩ hadm (hθ n)

end FloerTheory.BorderedUniqueness

end
