/-
Spaces of paths of vectors over a cylinder and the operators which realise equations on them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DecayingPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareCongr

/-!
# Spaces of paths of vectors over a cylinder

Let the vectors of an inner product space be the smooth sections of a bundle over a closed manifold.
A space of paths of vectors, described by exponential weights, consists of sections over the
cylinder.  An evolution equation on these paths is realised by an operator on the sections of class
`L²_1`, if its weak solutions have the weights of their right hand sides.

## Main results

* `FurtherProofs.InstantonKnot.IsPathSpace.isSquareSpace_pathsCongr`: the paths as square
  integrable sections.
* `FurtherProofs.InstantonKnot.IsPathSpace.realises_pathsCongr`: **the operator.**
* `FurtherProofs.InstantonKnot.IsPathSpace.exists_realises_decaying`: a Fredholm operator for
  decaying paths.
* `FurtherProofs.InstantonKnot.IsSlowSpace.exists_realises_slow`: Fredholm operators for paths
  which decay late and grow slowly early.
-/

open Set Module Filter Topology MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {U : S ≃ₗᵢ[ℝ] SmoothSection F}
  {Φ : U₀ →ₗ[ℝ] ℝ → S} {A : End ℝ S} {hA : SolvableOperator A}

section Paths

variable {ι κ : Type*} [Nonempty ι] [Nonempty κ] {lo hi : ι → κ → ℝ} (h : IsPathSpace hA Φ lo hi)
  {φ : ℝ → ℝ} (hm : ∀ u, MemLp (fun t => Real.exp (φ t) • (Φ u t : Completion S)) 2 volume)

include h hm

omit [MeasurableSpace N] [BorelSpace N] in
/-- The paths of the space are square integrable over the cylinder. -/
theorem IsPathSpace.isSquareSpace_pathsCongr : IsSquareSpace (pathsCongr U Φ) φ where
  injective u v e := h.injective (funext fun t => U.injective (congrFun e t))
  continuous u := by
    obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
    simp only [coe_pathsCongr]
    exact (completionCongr U).continuous.comp
      (coe_mem_weightedBounded (hi (Classical.arbitrary κ))).1
  memLp u := by
    let L := (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap
    simp only [coe_pathsCongr, ← map_smul]
    exact L.comp_memLp' (hm u)
  exists_eq_smul {θ} hθ hc v := by
    obtain ⟨w, rfl⟩ := U.surjective v
    obtain ⟨u, hu⟩ := (h.mem_range_iff _).2
      ⟨Classical.arbitrary ι, fun _ => smul_mem_weightedPaths (hT := hA) hθ hc w _ _⟩
    exact ⟨u, funext fun t => (congrArg U (congrFun hu t)).trans (map_smul U _ _)⟩

end Paths

variable {β : Fin n → V →L[ℝ] V} (hβ : IsParallelSymbol F F β)
  (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hβA : ∀ v, (-hβ.operator) (U v) = U (A v)) (hc : HasSmoothCore hA) {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {D : X → X}

include hs hcl hβA hc

/-- **The operator on a space of paths** of vectors is realised over the cylinder, if weighted weak
solutions gain the weights of their right hand sides. -/
theorem IsPathSpace.realises_pathsCongr {ι κ : Type*} [Nonempty ι] [Nonempty κ] {lo hi : ι → κ → ℝ}
    (h : IsPathSpace hA Φ lo hi) {φ : ℝ → ℝ}
    (hm : ∀ u, MemLp (fun t => Real.exp (φ t) • (Φ u t : Completion S)) 2 volume)
    {a b : ℝ} (hφ : HasRates φ a b) (hK : IsOrderZero hA K B) (hD : IsPathOperator A K Φ D)
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ weightedBounded φ → IsWeak toCompletion (-(toCompletion ∘ₗ A)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k) :
    ((h.isSquareSpace_pathsCongr (U := U) hm).weakSpaces hφ.contDiff).Realises D
      (F.evolution β (weightedTerm U hφ B)) :=
  (h.isSquareSpace_pathsCongr hm).realises_evolution hφ hβ hs hcl hβA hK (h.isLinearMap hc hK hD)
    (fun _ _ => (h.solvesPath_iff hc hK hD).symm) fun f x hx hw => by
      obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨f, rfl⟩
      obtain ⟨i', hi'⟩ := hdecay i _ _ (fun j => coe_mem_weightedBounded (hi j)) hx hw
      obtain ⟨u, hu, hux⟩ := h.exists_apply_eq hc hK hD hi hi' hw
      exact ⟨u, hux, (h.solvesPath_iff hc hK hD).2 hu⟩

variable [Nonempty N] {B₀ B₁ : Completion S →L[ℝ] Completion S} {Q Q' : End ℝ S}
  (hK : IsOrderZero hA K B) (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁))
  (hD : IsPathOperator A K Φ D)

include hK hB₀ hB₁ hD

/-- **Equations on decaying paths** are realised by Fredholm operators, if the limits are injective
regular operators without imaginary eigenvalues. -/
theorem IsPathSpace.exists_realises_decaying
    (h : IsPathSpace hA Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hQ : ∀ v : S, B₀ v = Q v) (hQ' : ∀ v : S, B₁ v = Q' v) (hr : RegularOperator (Q - A))
    (hr' : RegularOperator (Q' - A)) (h₀ : ∀ v, (Q - A) v = 0 → v = 0)
    (h₁ : ∀ v, (Q' - A) v = 0 → v = 0) (g₀ : HasGap A 0 B₀) (g₁ : HasGap A 0 B₁) :
    ∃ L, ContinuousLinearMap.IsFredholm L ∧
      ((h.isSquareSpace_pathsCongr (U := U) h.memLp).weakSpaces contDiff_const).Realises D L := by
  have hφ : HasRates (0 : ℝ → ℝ) 0 0 := by simpa [Pi.zero_def] using hasRates_mul 0
  obtain ⟨c, hc', h1⟩ := g₀.exists_isHyperbolic hA.toRegularOperator (m := 0) abs_zero.le
  obtain ⟨R, R', hR, hR', g₁⟩ := g₁
  refine ⟨F.evolution β (weightedTerm U hφ B), IsGappedTerm.isFredholm_evolution ⟨hK, hB₀, B₁, R,
    R', hB₁, hR, hR', fun τ x y => g₁ 0 τ x y abs_zero.le⟩ hβ hs hcl hβA hc' h1 hφ,
      h.realises_pathsCongr hβ hs hcl hβA hc h.memLp hφ hK hD fun i f x hf hx hw => ?_⟩
  obtain ⟨ε, hε, h2⟩ := exists_mem_weightedBounded_of_isWeak hA.toRegularOperator hB₀ hB₁ hQ hQ'
    hr hr' h₀ h₁ i.2 (hf ()) hx hw
  exact ⟨⟨ε, hε.1⟩, fun _ => ⟨h2, (), neg_le_neg hε.2, hε.2⟩⟩

/-- **Equations on paths which decay late and grow slowly early** are realised by Fredholm operators
after every small weight, if the late limit has no imaginary eigenvalue. -/
theorem IsSlowSpace.exists_realises_slow (h : IsSlowSpace hA Φ 0) (hQ : ∀ v : S, B₀ v = Q v)
    (hQ' : ∀ v : S, ContinuousLinearMap.adjoint B₀ v = Q' v) (g₁ : HasGap A 0 B₁) :
    ∃ η₀ > 0, ∀ {η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η) (hφ : HasRates φ η 0), η ≤ η₀ →
      ∃ L, ContinuousLinearMap.IsFredholm L ∧ ((IsPathSpace.isSquareSpace_pathsCongr (U := U) h
        (h.memLp hη hφ)).weakSpaces hφ.contDiff).Realises D L := by
  obtain ⟨R, R', hR, hR', g₁⟩ := g₁
  obtain ⟨γ, hγ, h1⟩ := exists_isHyperbolic_sub_smul hA.toRegularOperator.neg hQ hQ'
  obtain ⟨η₀, hη₀, key⟩ := hA.toRegularOperator.exists_mem_weightedBounded B₀
  refine ⟨min γ η₀, lt_min hγ hη₀, fun {η φ} hη hφ hle => ?_⟩
  obtain ⟨c, hc', h2⟩ := h1 η hη (hle.trans (min_le_left _ _))
  refine ⟨F.evolution β (weightedTerm U hφ B), IsGappedTerm.isFredholm_evolution ⟨hK, hB₀, B₁, R,
    R', hB₁, hR, hR', fun τ x y => g₁ 0 τ x y abs_zero.le⟩ hβ hs hcl hβA hc' h2 hφ,
      IsPathSpace.realises_pathsCongr hβ hs hcl hβA hc h (h.memLp hη hφ) hφ hK hD
        fun r f x hf hx hw => ?_⟩
  obtain ⟨r', hr', hrr', h3⟩ := key B.continuous hB₀ hB₁ hR' (fun τ x y => g₁ 0 τ x y abs_zero.le)
    hw r r.2 (fun ε hε => hf ⟨ε, hε⟩) η (hle.trans (min_le_right _ _))
      (hφ.weightedBounded_le (hasRates_weightExponent η 0) hx)
  exact ⟨⟨r', hr'⟩, fun j => ⟨h3 j j.2, j, le_rfl, hrr'⟩⟩

end FurtherProofs.InstantonKnot
