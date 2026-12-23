/-
Lemmas only: the class sums of transported signs from the signs in the frames that read the ends.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.AtTops
import Canon.Lemmas.FurtherProofs.SignedTriangle.Proofs.ModelCounts

/-!
# Class sums of transported signs

A truncation has a regular plumbed family.  If in every such family four frames read the ends
at the two middle corners with signs that are products over the pieces and units of the corners,
then the transported signs have class sums (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 8.16, with signs).

## Main results

* `FurtherProofs.SignedTriangle.hasPlumbedSums_of_frameLaws`: the class sums.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation (IsSignSystem)
open FloerTheory.SignedRectangles FloerTheory.RectangleSigns
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (SignFunction IsNormalised triangleOrientationSign)

noncomputable section

namespace FurtherProofs.SignedTriangle

open _root_.FloerTheory _root_.FloerTheory.InfinityPrime

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) [Fact (1 ≤ (4 : ℝ≥0∞))]
  {F : RectangleSigns.FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0))
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3))}
  {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  (sgn : (Fin M.d → ℝ) → (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d)
  (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)
  (θ : M.Generator 1 2) (θ' : M.Generator 2 3) (m : Fin M.k)

/-- **The class sums of the transported signs** from the signs in the frames
of every regular plumbed family. -/
theorem hasPlumbedSums_of_frameLaws (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hframes : ∀ (J : Fin 4 → Fin 4 → M.PathOn),
      (∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        (J a b)) →
      (∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b)) →
      ∀ L₁ L₂ L₃ L₄ : M.FamilyOn, Δ.IsRegularFamily 4 J 0 1 2 L₁ →
      Δ.IsRegularFamily 4 J 0 2 3 L₂ → Δ.IsRegularFamily 4 J 1 2 3 L₃ →
      Δ.IsRegularFamily 4 J 0 1 3 L₄ →
      ∀ (o012 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
          (pathSystem Δ hs hins (by decide) hF.1.2.1) (pathSystem Δ hs hins (by decide) hF.1.2.2)
          (J 0 1) (J 1 2) (J 0 2) (tamedFamilies M 0 1 2) ∅)
      (o023 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.2)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.1)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
          (J 0 2) (J 2 3) (J 0 3) (tamedFamilies M 0 2 3) ∅)
      (o123 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.1)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.1) (pathSystem Δ hs hins (by decide) hF.2.2)
          (J 1 2) (J 2 3) (J 1 3) (tamedFamilies M 1 2 3) ∅)
      (o013 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
          (pathSystem Δ hs hins (by decide) hF.2.2) (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
          (J 0 1) (J 1 3) (J 0 3) (tamedFamilies M 0 1 3) ∅),
      (∀ x y v ψ K r b, o012.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.abc x.1 y.1 v.1 K r b) →
      (∀ x y v ψ K r b, o023.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.acd x.1 y.1 v.1 K r b) →
      (∀ x y v ψ K r b, o123.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.bcd x.1 y.1 v.1 K r b) →
      (∀ x y v ψ K r b, o013.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.abd x.1 y.1 v.1 K r b) →
      ∀ {n : ℕ} {e : SymmetricProductSpace M.Surface M.d → EuclideanSpace ℝ (Fin n)}
        (hemb : Topology.IsEmbedding e) (β : ℕ) (σ : ℝ → ℝ) (T a b : ℝ)
        (Jr : RectangleFields M.Surface M.d),
      IsRegularPlumbing Δ 4 0 1 2 3 J L₁ L₂ L₃ L₄ β σ T a b Jr →
      ∃ (o₀ o₁ o₂ o₃ : M.Generator 0 1 → M.Generator 1 2 → M.Generator 2 3 → M.Generator 0 3 →
          RectangleSignFunction M.Surface M.d)
        (ε₁ ε₂ ε₃ : M.Generator 0 1 → M.Generator 0 3 → ℤ)
        (η : M.Generator 0 1 → M.Generator 1 2 → M.Generator 2 3 → M.Generator 0 3 → ℤ)
        (η' : M.Generator 0 1 → M.Generator 0 3 → ℤ)
        (k₂ k₂' : M.Generator 0 1 → M.Generator 1 2 → M.Generator 0 3 → ℤ)
        (k₃ k₃' : M.Generator 0 1 → M.Generator 2 3 → M.Generator 0 3 → ℤ)
        (μ : M.Generator 0 1 → ℤ), (∀ x, IsUnit (μ x)) ∧
        ∀ x v, HasFrameLaws J L₁ L₂ L₃ L₄ Jr hemb m β θ θ'
            (fun x y t => (pathSystem Δ hs hins (by decide) hF.1.1).diskSign (x := x) (y := y)
              (J 0 1) t.1.1 t.2.1)
            (fun x y t => (pathSystem Δ hs hins (by decide) hF.1.2.1).diskSign (x := x) (y := y)
              (J 1 2) t.1.1 t.2.1)
            (fun x y t => (pathSystem Δ hs hins (by decide) hF.2.1.2.1).diskSign (x := x) (y := y)
              (J 2 3) t.1.1 t.2.1)
            (fun x y t => (pathSystem Δ hs hins (by decide) hF.2.1.2.2).diskSign (x := x) (y := y)
              (J 0 3) t.1.1 t.2.1)
            (fun x y v t => o012.triangleSign (x := x) (y := y) (v := v) L₁ t.1.1 t.2.1)
            (fun x y v t => o023.triangleSign (x := x) (y := y) (v := v) L₂ t.1.1 t.2.1)
            (fun x y v t => o123.triangleSign (x := x) (y := y) (v := v) L₃ t.1.1 t.2.1)
            (fun x y v t => o013.triangleSign (x := x) (y := y) (v := v) L₄ t.1.1 t.2.1)
            o₀ o₁ o₂ o₃ ε₁ ε₂ ε₃ η η' k₂ k₂' k₃ k₃' μ x v) :
    HasPlumbedSums Δ sgn hF hs hins θ θ' m := by
  intro J hJ hgood L₁ L₂ L₃ L₄ hL₁ hL₂ hL₃ hL₄ o012 o023 o123 o013 h012 h023 h123 h013 β
  have : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨σ, T, a, b, Jr, hPl⟩ := exists_isRegularPlumbing Δ hp hp' hadm hJ hgood h01 h12 h23 hL₁
    hL₂ hL₃ hL₄ m β
  obtain ⟨o₀, o₁, o₂, o₃, ε₁, ε₂, ε₃, η, η', k₂, k₂', k₃, k₃', μ, hμ, hlaws⟩ := hframes J hJ
    hgood L₁ L₂ L₃ L₄ hL₁ hL₂ hL₃ hL₄ o012 o023 o123 o013 h012 h023 h123 h013
    (he 0 1 (by decide)).isClosedEmbedding.isEmbedding β σ T a b Jr hPl
  exact ⟨σ, T, a, b, Jr, _, _, _, μ, hμ, hPl, fun x v => hasClassSumsAt_cornerValue
    (he 0 1 (by decide)).isClosedEmbedding.isEmbedding m hadm hJ hgood h01 h12 h23 hL₁ hL₂ hL₃
    hL₄ hPl he (hlaws x v)⟩

end FurtherProofs.SignedTriangle

end
