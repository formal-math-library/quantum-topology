/-
Lemmas only: classes of discs pass along small triangles, and with them guards of loops.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.LoopGuard
import Canon.Lemmas.FloerTheory.Invariance.Proofs.CollapseClasses
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.SURG.Plus.PairIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds

/-!
# Classes of discs along small triangles

Let `θ` be a generator of `(b, c)` whose loops take all jumps with index zero and vanish at the
points of `Q`.  Along two triangles through `θ` of index zero that vanish at `Q`, a class of discs
between the first corners becomes one between the last corners, with the same index and the same
values at `Q`.

## Main results

* `FurtherTheory.FloerNaturality.eq_of_isDomain_zero`: a class whose domain vanishes joins a
  generator to itself.
* `FurtherTheory.FloerNaturality.exists_class_of_triangles`: the classes pass along triangles.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.HS FloerTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {Q : Set S} {x x' y y' θ : SymmetricProductSpace S d}
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)

include ha hb hab in
/-- A class of discs whose domain vanishes off the curves joins a generator to itself. -/
theorem eq_of_isDomain_zero (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hx' : x' ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x'} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    (h0 : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), f p = 0) : x = x' := by
  classical
  have h := Isotopy.LensTable.hasCorners_of_add_const (n := 0) (g := 0)
    (hf.hasCorners ha hb hab) fun p hp => by simp [h0 p hp]
  have hmem : ∀ {z : SymmetricProductSpace S d}, z ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
      ∀ p ∈ SymmetricProductSpace.points z,
        p ∈ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b) := by
    rintro _ ⟨⟨r, hr, rfl⟩, hz⟩ p hp
    rw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact ⟨mem_iUnion.2 ⟨k, hr k⟩, HS.mem_iUnion_of_mk_mem hz k⟩
  have hinj : Injective (SymmetricProductSpace.points (S := S) (d := d)) := Sym.coe_injective
  refine hinj (Multiset.ext.2 fun p => ?_)
  by_cases hp : p ∈ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b)
  · obtain ⟨Ψ, -, -, hsum⟩ := h p hp
    simp only [CornerChart.alternatingSum, Pi.zero_apply] at hsum
    omega
  · rw [Multiset.count_eq_zero.2 fun h => hp (hmem hx p h),
      Multiset.count_eq_zero.2 fun h => hp (hmem hx' p h)]

include ha hb hc hab hbc hac in
/-- **Classes of discs pass along triangles.** -/
theorem exists_class_of_triangles
    (hQ : ∀ p ∈ Q, (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hy' : y' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hfree : ∀ n : Fin d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
      (f : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ f ∧
        IsMaslovIndex (range ∘ b) (range ∘ c) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (n k))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' θ y'}
    (hψ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0)
    (hψ' : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' 0) {f f' : S → ℤ}
    (hf : IsTriangleMultiplicities a b c ψ f) (hf' : IsTriangleMultiplicities a b c ψ' f')
    (hf0 : ∀ p ∈ Q, f p = 0) (hf0' : ∀ p ∈ Q, f' p = 0)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x'} {μ : ℤ} {g : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hg : IsDomain (range ∘ a) (range ∘ b) φ g) :
    ∃ (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y') (g' : S → ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) φ' μ ∧ IsDomain (range ∘ a) (range ∘ c) φ' g' ∧
        ∀ p ∈ Q, g' p = g p := by
  have hF : IsTriangleMultiplicities a b c (spliceFirst φ ψ') (g + f') := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((hg p (mem_offCurves_of_notMem h₁ h₂) _).2 rfl) (hf' p h₁ h₂ h₃)
  obtain ⟨φ', g', hμ', hg', hQ'⟩ := exists_class_triangle_sub_source ha hb hc hab hbc hac hQ hx hθ
    hy hy' hfree hψ (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ hψ') hf hF
  exact ⟨φ', g', by simpa using hμ', hg', fun p hp => by simp [hQ' p hp, hf0 p hp, hf0' p hp]⟩

end FurtherTheory.FloerNaturality

end
