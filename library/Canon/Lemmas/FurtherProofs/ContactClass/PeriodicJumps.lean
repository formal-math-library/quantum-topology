/-
The jumps of a periodic domain across the circles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk

/-!
# The jumps of a periodic domain

A periodic domain of two crossing families has no corners, so its jump across a circle is the same
before and after each crossing.  The families need not have a generator
(`FloerAnalysis.SpinPairing.exists_jumps` takes one).

## Main results

* `FurtherProofs.ContactClass.exists_jumps_of_isPeriodicDomain`: one jump on each circle.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b : Fin d → Circle → S}

/-- A function on the regions without corners has one jump on each circle of the first family. -/
theorem exists_jumps_of_hasCorners (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {f : S → ℤ}
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    {x : SymmetricProductSpace S d}
    (hx : DomainBoundary.HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x x) :
    ∃ A : Fin d → ℤ, ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) → HasJump f (a k) θ (A k) := by
  classical
  suffices h : ∀ i, ∃ n : ℤ, ∀ θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump f (a i) θ n from
    ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  intro i
  let J : ℝ → ℤ := fun θ => Classical.epsilon (HasJump f (a i) θ)
  have hJ : ∀ {θ : ℝ} {n : ℤ}, HasJump f (a i) θ n → J θ = n := fun h =>
    (Classical.epsilon_spec ⟨_, h⟩).unique h
  have hex : ∀ θ, a i (Circle.exp θ) ∉ ⋃ j, range (b j) →
      ∃ n, ∀ᶠ t in 𝓝 θ, HasJump f (a i) t n := fun θ hθ => by
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
      (ha.velocity_ne_zero i) (mem_chart_source ℂ (a i (Circle.exp θ)))
      (DomainBoundary.eventually_locallyConstant ha hb hf hθ)
    exact ⟨n, hn.mono fun t ht => ht.1⟩
  obtain ⟨m, hm⟩ := DomainBoundary.exists_eq_of_eventually_punctured
    (P := {θ | a i (Circle.exp θ) ∈ ⋃ j, range (b j)}) (g := J) fun θ => by
      by_cases hθ : a i (Circle.exp θ) ∈ ⋃ j, range (b j)
      · obtain ⟨j, u, hju⟩ := mem_iUnion.1 hθ
        obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
        obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing
          (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hju.symm (U := univ) univ_mem
        obtain ⟨h1, h2⟩ := DomainBoundary.eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
        obtain ⟨Ψ₀, hΨ₀, hax₀, h3⟩ := hx _ ⟨mem_iUnion.2 ⟨i, _, rfl⟩, hθ⟩
        rw [sub_self, ← CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero
          hΨ hΨ₀ hax hax₀, CornerChart.alternatingSum] at h3
        refine ⟨f (quadrantPoint (CornerChart.onUniv Ψ) 1) -
          f (quadrantPoint (CornerChart.onUniv Ψ) 2), ?_, fun h => absurd hθ h⟩
        rw [punctured_nhds_eq_nhdsWithin_sup_nhdsWithin, eventually_sup]
        exact ⟨h2.mono fun t => hJ, h1.mono fun t ht => (hJ ht).trans (by omega)⟩
      · obtain ⟨n, hn⟩ := hex θ hθ
        exact ⟨n, (hn.mono fun t => hJ).filter_mono nhdsWithin_le_nhds, fun _ => hJ hn.self_of_nhds⟩
  refine ⟨m, fun θ hθ => ?_⟩
  have hθ' : a i (Circle.exp θ) ∉ ⋃ j, range (b j) := by simpa using hθ
  obtain ⟨n, hn⟩ := hex θ hθ'
  rw [← hm θ hθ', hJ hn.self_of_nhds]
  exact hn.self_of_nhds

/-- **One jump on each circle.** -/
theorem exists_jumps_of_isPeriodicDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {O : Set S} {P : S → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O P) :
    ∃ A B : Fin d → ℤ,
      (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) → HasJump P (a k) θ (A k)) ∧
      ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) → HasJump P (b k) θ (B k) := by
  have hf := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  have hx := DomainBoundary.hasCorners_of_isPeriodicDomain ha hb hab hP
    (SymmetricProductSpace.mk fun k => a k 1)
  obtain ⟨A, hA⟩ := exists_jumps_of_hasCorners ha hb hab hf hx
  obtain ⟨B, hB⟩ := exists_jumps_of_hasCorners hb ha (Duality.crosses_symm hab)
    (by rwa [union_comm]) hx.swap
  exact ⟨A, B, hA, hB⟩

end FurtherProofs.ContactClass
