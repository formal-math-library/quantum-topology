/-
Lemmas only: the weighted counts of a model quadruple.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedAssociativity
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedCounts

/-!
# Weighted counts of a model

At paths with any generic properties the tops of a model quadruple are weighted cycles with product
zero, one triangle leads to each copy and the class sums of rectangles vanish.

## Main definitions

* `FurtherProofs.SignedTriangle.HasModelCounts`: these counts at the paths of a model.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery
open FloerTheory.TriangleLevels (signedDiscs)
open FloerTheory.SignedRectangles
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FurtherProofs.SignedTriangle

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) [Fact (1 ≤ (3 : ℝ≥0∞))]
  [Fact (1 ≤ (4 : ℝ≥0∞))]

/-- Finitely many systems of the pairs of the first family are given before the paths, and at
paths with any generic properties one of them extends to orientations of the quadruple in which,
with weights in `ZMod q`, the tops are cycles with product zero, one triangle leads to each copy
and the signs of the rectangles sum to zero over classes. -/
def HasModelCounts (θ : M.Generator 1 2) (θ' : M.Generator 2 3)
    (g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2) (m : Fin M.k) (q : ℕ) : Prop :=
  ∃ (I : Type) (_ : Finite I)
    (o₁ : I → CoherentOrientation {J : M.PathOn | (Δ.pairData 0 1 (by decide)).IsPath J}
      (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1)))
    (o₂ : I → CoherentOrientation {J : M.PathOn | (Δ.pairData 0 2 (by decide)).IsPath J}
      (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 2)))
    (o₃ : I → CoherentOrientation {J : M.PathOn | (Δ.pairData 0 3 (by decide)).IsPath J}
      (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 3))),
    ∀ U ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
    ∀ R₁ R₂ R₃ : M.PathOn → Prop, (Δ.pairData 0 1 (by decide)).HoldsForGenericPath R₁ →
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath R₂ →
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath R₃ →
      ∃ (i : I) (J : Fin 4 → Fin 4 → M.PathOn),
        (J 0 1 ∈ U ∧ J 0 2 ∈ U ∧ J 0 3 ∈ U) ∧ (R₁ (J 0 1) ∧ R₂ (J 0 2) ∧ R₃ (J 0 3)) ∧
        (∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
          (J a b)) ∧
        (∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b) ∧
          Δ.IsRegularPath 3 a b h.ne (J a b)) ∧
        ∃ (L₁ L₂ L₃ L₄ : M.FamilyOn)
          (o12 : CoherentOrientation {P : M.PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
            (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)))
          (o23 : CoherentOrientation {P : M.PathOn | (Δ.pairData 2 3 (by decide)).IsPath P}
            (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3)))
          (o13 : CoherentOrientation {P : M.PathOn | (Δ.pairData 1 3 (by decide)).IsPath P}
            (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 3)))
          (𝒦₁ 𝒦₂ 𝒦₃ 𝒦₄ : Set (EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ)
            (SymmetricProductSpace M.Surface M.d)))
          (G₁ G₄ : Set (M.Generator 0 1)) (G₂ : Set (M.Generator 0 2))
          (G₃ : Set (M.Generator 1 2))
          (o012 : TriangleOrientation (o₁ i) o12 (o₂ i) (J 0 1) (J 1 2) (J 0 2) 𝒦₁ G₁)
          (o023 : TriangleOrientation (o₂ i) o23 (o₃ i) (J 0 2) (J 2 3) (J 0 3) 𝒦₂ G₂)
          (o123 : TriangleOrientation o12 o23 o13 (J 1 2) (J 2 3) (J 1 3) 𝒦₃ G₃)
          (o013 : TriangleOrientation (o₁ i) o13 (o₃ i) (J 0 1) (J 1 3) (J 0 3) 𝒦₄ G₄)
          (ι : Type) (_ : Fintype ι) (u : ι → (ZMod q)ˣ) (P Q : ι → M.Surface),
          (Δ.IsRegularFamily 4 J 0 1 2 L₁ ∧ Δ.IsRegularFamily 4 J 0 2 3 L₂ ∧
            Δ.IsRegularFamily 4 J 1 2 3 L₃ ∧ Δ.IsRegularFamily 4 J 0 1 3 L₄) ∧
          (L₁ ∈ 𝒦₁ ∧ L₂ ∈ 𝒦₂ ∧ L₃ ∈ 𝒦₃ ∧ L₄ ∈ 𝒦₄) ∧
          ((∀ b a k, P b ∉ range (M.curve a k)) ∧ ∀ b a k, Q b ∉ range (M.curve a k)) ∧
          (∀ y k, weightedDiscs u P Q o12 (J 1 2) (M.w m) θ y k = 0) ∧
          (∀ y k, weightedDiscs u P Q o23 (J 2 3) (M.w m) θ' y k = 0) ∧
          (∀ y k, weightedTriangles u P Q o123 L₃ (M.w m) θ θ' y k = 0) ∧
          (∀ x, Nat.card (MinusTriangle.LevelTriangle (M.curve 0) (M.curve 1) (M.curve 2)
            (M.w m) L₁ x θ (g (Sum.inl x)) 0) = 1) ∧
          (∀ y, Nat.card (MinusTriangle.LevelTriangle (M.curve 0) (M.curve 2) (M.curve 3)
            (M.w m) L₂ (g (Sum.inr y)) θ' y 0) = 1) ∧
          ∀ β : ℕ, ∃ (σ : ℝ → ℝ) (T a b : ℝ) (Jr : _) (r : _) (κ : M.Generator 0 1 → ℤ)
            (κ' : M.Generator 0 1 → M.Generator 1 2 → ℤ) (μ : M.Generator 0 1 → ℤ),
            IsRegularPlumbing Δ 4 0 1 2 3 J L₁ L₂ L₃ L₄ β σ T a b Jr ∧
            ∀ x v, HasClassSumsAt J L₁ L₂ L₃ L₄ Jr m β
              (fun x y t => (o₁ i).diskSign (x := x) (y := y) (J 0 1) t.1.1 t.2.1)
              (fun x y t => o12.diskSign (x := x) (y := y) (J 1 2) t.1.1 t.2.1)
              (fun x y t => o23.diskSign (x := x) (y := y) (J 2 3) t.1.1 t.2.1)
              (fun x y t => (o₃ i).diskSign (x := x) (y := y) (J 0 3) t.1.1 t.2.1)
              (fun x y v t => o012.triangleSign (x := x) (y := y) (v := v) L₁ t.1.1 t.2.1)
              (fun x y v t => o023.triangleSign (x := x) (y := y) (v := v) L₂ t.1.1 t.2.1)
              (fun x y v t => o123.triangleSign (x := x) (y := y) (v := v) L₃ t.1.1 t.2.1)
              (fun x y v t => o013.triangleSign (x := x) (y := y) (v := v) L₄ t.1.1 t.2.1)
              r κ κ' μ x θ θ' v

end FurtherProofs.SignedTriangle

end
