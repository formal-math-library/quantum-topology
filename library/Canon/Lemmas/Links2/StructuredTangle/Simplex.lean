import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Published2.StructuredTangle.Simplex

/-!
# Lemmas on families of tangles with a tangential structure

Structures restrict to open parts, and families are determined by their bordisms and their lifts.
-/

open HigherBord HigherTangle

open scoped ContDiff

namespace Published2.StructuredTangle

/-- The restriction of a structure on `M₀` to the part of `M₀` in an open set. -/
def NormalStructure.restrict {E H X W V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace P] {τ : StableFraming I X W V}
    {c : ℕ} {θ : C(P, RealGrassmannian c V)} {M₀ U : Set X} (S : NormalStructure τ θ M₀)
    (hU : IsOpen U) : NormalStructure τ θ (M₀ ∩ U) where
  isSubmanifold x hx := (S.isSubmanifold x hx.1).imp fun F hF =>
    (isLocalEquationAt_inter_iff hU hx.2 F).2 hF
  lift := S.lift.comp ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩
  lift_gauss x := by
    rw [StableFraming.gaussPlane, tangentSpaceAt_inter_of_isOpen hU x.2.2]
    exact S.lift_gauss ⟨x.1, x.2.1⟩

namespace Simplex

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ} {P : Type} [TopologicalSpace P]
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- Two families are equal if they have the same bordisms and the same lifts. -/
theorem ext_lift {σ τ : Simplex θ k l} (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (h' : ∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre τ.M s),
      (σ.struct s).lift ⟨v, hv⟩ = (τ.struct s).lift ⟨v, hv'⟩) : σ = τ := by
  obtain ⟨σ₀, F, hF⟩ := σ
  obtain ⟨τ₀, G, hG⟩ := τ
  obtain rfl : σ₀ = τ₀ := h
  have hFG : F = G := funext fun s => by
    have hl : (F s).lift = (G s).lift := ContinuousMap.ext fun v => h' s v.1 v.2 v.2
    cases hs : F s
    cases ht : G s
    simp only [hs, ht] at hl
    subst hl
    rfl
  subst hFG
  rfl

/-- The lift of a family may be evaluated at equal parameters. -/
theorem lift_congr (σ : Simplex θ k l) {s s' : ExtSimplex l} (h : s = s')
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre σ.M s') :
    (σ.struct s).lift ⟨v, hv⟩ = (σ.struct s').lift ⟨v, hv'⟩ := by
  subst h
  rfl

end Simplex

end Published2.StructuredTangle
