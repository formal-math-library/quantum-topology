/-
Torsion passes through triangles with a torsion corner of two systems with one span.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Torsion and triangles

Let two systems have one span of windings, as equivalent families do, and let a torsion generator
of this pair be a corner of a class of triangles with a third system.  A loop at this corner makes
the jumps of two classes of triangles across one of the two systems equal, so they differ by a loop
at one of the other two corners.  So if one of these corners is a torsion generator, all classes of
triangles with the given corners have one shifted index, and the other corner is a torsion generator
too.

## Main results

* `FurtherTheory.FloerNaturality.shiftedIndex_eq_of_first`,
  `FurtherTheory.FloerNaturality.shiftedIndex_eq_of_output`: one shifted index.
* `FurtherTheory.FloerNaturality.isTorsionGenerator_iff_of_triangle`: torsion passes.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ} {a b c : Fin d → Circle → S} {z : S}
  (hS : _root_.Surface.IsOfType S g 0 0) (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
  (hbe : ∀ k, Topology.IsEmbedding (b k)) (hce : ∀ k, Topology.IsEmbedding (c k))
  (hspan : windingSpan (range (range ∘ b)) = windingSpan (range (range ∘ c)))
  (hza : ∀ k, z ∉ range (a k)) (hzb : ∀ k, z ∉ range (b k)) (hzc : ∀ k, z ∉ range (c k))
  {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
  {y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
  (hθ : IsTorsionGenerator (range ∘ b) (range ∘ c) z θ)
  {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1}
  {μ μ' n n' : ℤ}
  (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ)
  (hμ' : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' μ')
  (hn : IsTriangleMultiplicity z ψ n) (hn' : IsTriangleMultiplicity z ψ' n')

include hS hd ha hb hc hab hbc hac hbe hce hspan hza hzb hzc hθ

include hμ hμ' hn hn' in
/-- **One shifted index** when the first corner is a torsion generator. -/
theorem shiftedIndex_eq_of_first (hx : IsTorsionGenerator (range ∘ a) (range ∘ b) z x) :
    μ - 2 * n = μ' - 2 * n' := by
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities ψ'
  choose t hta htb using fun k => exists_angle_notMem_two ha hc hb
    (Duality.crosses_symm hac) (Duality.crosses_symm hbc) k
  choose j hj using fun k => exists_hasJump_third ha hb hc hf (hta k) (htb k)
  choose j' hj' using fun k => exists_hasJump_third ha hb hc hf' (hta k) (htb k)
  obtain ⟨π, hπ⟩ := FloerTheory.TriangleEdges.exists_loop_jumps_second hS hd hb hc hbe hce θ.2 hspan
    fun k => j' k - j k
  obtain ⟨e, he⟩ := exists_isDomain π
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π
  have hmult : ∀ w, (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      IsClassMultiplicity (range ∘ b) (range ∘ c) w π (e w) := fun w h₁ h₂ =>
    (he w (fun h => h.elim (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₁ k hk)
      fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₂ k hk) _).2 rfl
  obtain rfl : ν = 2 * e z := hθ π ν (e z) hν (hmult z hzb hzc)
  obtain ⟨φ, hφ, hφm⟩ := exists_class_difference_third ha hb hc hab hbc hac x.2.1 x.2.2 x.2.1 x.2.2
    θ.2.1 θ.2.2 y.2.1 y.2.2 hμ' (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hμ)
    hf' (f := fun w => e w + f w) (fun w h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ (hmult w h₂ h₃) (hf w h₁ h₂ h₃)) fun k => by
      refine ⟨t k, j' k, hta k, htb k, ?_, hj' k⟩
      filter_upwards [hπ e he k (t k) (htb k), hj k] with η h₁ h₂
      omega
  have hu := existsUnique_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
    (c := range ∘ c) (x := x.1) (y := θ.1) (v := y.1) hza hzb hzc
  have e₁ : f z = n := (hu ψ).unique (hf z hza hzb hzc) hn
  have e₂ : f' z = n' := (hu ψ').unique (hf' z hza hzb hzc) hn'
  have := hx φ _ _ hφ (hφm z hza hzb hzc)
  rw [e₁, e₂] at this
  linarith

include hμ hμ' hn hn' in
/-- **One shifted index** when the last corner is a torsion generator. -/
theorem shiftedIndex_eq_of_output (hy : IsTorsionGenerator (range ∘ a) (range ∘ c) z y) :
    μ - 2 * n = μ' - 2 * n' := by
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities ψ'
  choose t hta htc using fun k => exists_angle_notMem_two ha hb hc
    (Duality.crosses_symm hab) hbc k
  choose j hj using fun k => exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose j' hj' using fun k => exists_hasJump_second ha hb hc hf' (hta k) (htc k)
  obtain ⟨π, hπ⟩ := FloerTheory.TriangleEdges.exists_loop_jumps_first hS hd hb hc hbe hce θ.2 hspan
    fun k => j' k - j k
  obtain ⟨e, he⟩ := exists_isDomain π
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π
  have hmult : ∀ w, (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      IsClassMultiplicity (range ∘ b) (range ∘ c) w π (e w) := fun w h₁ h₂ =>
    (he w (fun h => h.elim (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₁ k hk)
      fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₂ k hk) _).2 rfl
  obtain rfl : ν = 2 * e z := hθ π ν (e z) hν (hmult z hzb hzc)
  obtain ⟨φ, hφ, hφm⟩ := exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
    θ.2.1 θ.2.2 y.2.1 y.2.2 y.2.1 y.2.2 hμ'
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hμ)
    hf' (f := fun w => e w + f w) (fun w h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ (hmult w h₂ h₃) (hf w h₁ h₂ h₃)) fun k => by
      refine ⟨t k, j' k, hta k, htc k, ?_, hj' k⟩
      filter_upwards [hπ e he k (t k) (htc k), hj k] with η h₁ h₂
      omega
  have hu := existsUnique_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
    (c := range ∘ c) (x := x.1) (y := θ.1) (v := y.1) hza hzb hzc
  have e₁ : f z = n := (hu ψ).unique (hf z hza hzb hzc) hn
  have e₂ : f' z = n' := (hu ψ').unique (hf' z hza hzb hzc) hn'
  have := hy φ _ _ hφ (hφm z hza hzb hzc)
  rw [e₁, e₂] at this
  linarith

/-- **Torsion passes through a triangle** whose middle corner is a torsion generator of systems
with one span. -/
theorem isTorsionGenerator_iff_of_triangle
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1) :
    IsTorsionGenerator (range ∘ a) (range ∘ b) z x ↔
      IsTorsionGenerator (range ∘ a) (range ∘ c) z y := by
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
    (c := range ∘ c) hza hzb hzc ψ
  refine ⟨fun hx γ ν m hν hm => ?_, fun hy γ ν m hν hm => ?_⟩
  · have := shiftedIndex_eq_of_first hS hd ha hb hc hab hbc hac hbe hce hspan hza hzb hzc hθ hμ
      (Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hμ hν) hn
      (isTriangleMultiplicity_spliceThird hza hzb hzc hn hm) hx
    linarith
  · have := shiftedIndex_eq_of_output hS hd ha hb hc hab hbc hac hbe hce hspan hza hzb hzc hθ hμ
      (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hν hμ) hn
      (isTriangleMultiplicity_spliceFirst hza hzb hzc hm hn) hy
    linarith

end FurtherTheory.FloerNaturality

end
