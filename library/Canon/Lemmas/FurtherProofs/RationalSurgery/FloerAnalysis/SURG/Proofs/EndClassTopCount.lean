/-
The triangles at the tops of a step are counted oddly.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.EndClassTriangle

/-!
# The count at the tops of a step

The regions of windows of three crossings are triangles with straight sides in disjoint charts, so
once the linearised equation of a triangle is Fredholm with the index of the class their product
is counted oddly in an admissible multi-diagram.  As its class lists the domains at the tops of a
step, the product of the tops has coefficient one at the third top.

## Main results

* `FloerAnalysis.Surgery.hasOddCountAt_topRegion`: the odd count at the windows.
-/

noncomputable section

open Set Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Topology ENNReal Real TensorProduct

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (wave)

variable {N : ℕ} {M : MultiDiagram N} {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The count at the windows**, at points dense outside the regions and off the three
families. -/
theorem hasOddCountAt_topRegion (Δ : MultiAnalyticData M) (hadm : M.IsAdmissible) {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hr : 2 < r) (hr' : r ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    {G : Fin M.d → ℝ × ℝ → M.Surface} {u q p φ₁ φ₂ ρ : Fin M.d → ℝ} {g h : Fin M.d → ℝ → ℝ}
    (W : ∀ k, IsTopWindow (G k) (M.curve i) (M.curve j) (M.curve l) k (u k) (q k) (p k) (φ₁ k)
      (φ₂ k) (ρ k) (g k) (h k))
    (hdisj : ∀ i j (z z' : ℝ × ℝ), |z.2| < 1 → |z'.2| < 1 → G i z = G j z' → i = j)
    (hpos : ∀ k, ∀ t ∈ Ioc (q k) (p k), 0 < h k t)
    {θ : M.Generator i j} {θ' : M.Generator j l} {θ'' : M.Generator i l}
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (u k)))
    (hθ' : θ'.1 = SymmetricProductSpace.mk fun k => M.curve j k (Circle.exp (p k)))
    (hθ'' : θ''.1 = SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (q k)))
    {P : Set M.Surface} (hwP : range M.w ⊆ P) (hdense : (topRegion G u q p g h)ᶜ ⊆ closure P)
    (hPX : Disjoint P (topRegion G u q p g h))
    (hoff : ∀ x ∈ P, x ∉ circleSet (M.curve i) ∧ x ∉ circleSet (M.curve j) ∧
      x ∉ circleSet (M.curve l)) :
    HasOddCountAt Δ i j l θ.1 θ'.1 θ''.1 P := by
  intro J hJ hlim L hL hLlim
  obtain ⟨Φ, Ψ, χ, σa, σb, σc, La, Lb, Lc, hR, hdR, hχ, hsrc, he, hsa, hsb, hsc, hx, hy, hv⟩ :=
    exists_topRegions (M.isCurveFamily_curve i) (M.isCurveFamily_curve j)
      (M.isCurveFamily_curve l) (M.pair i j hij).crosses (M.pair i l hil).crosses
      (M.pair j l hjl).crosses W hdisj hpos
  have sA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ M.curve i) :=
    fun z h1 h2 => ⟨_, fun k => hsa k z h1 h2, rfl⟩
  have sB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ M.curve j) :=
    fun z h1 h2 h3 => ⟨_, fun k => hsb k z h1 h2 h3, rfl⟩
  have sC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ M.curve l) :=
    fun z h1 h2 h3 => ⟨_, fun k => hsc k z h1 h2 h3, rfl⟩
  have hPK : ∀ x ∈ P, ∀ k, x ∉ Isotopy.strandRegion (G k) (u k) (q k) (p k) (g k) (h k) :=
    fun x hx k hk => disjoint_left.1 hPX hx (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨u₀, hu, huniq⟩ := setOf_smallTriangle_eq (a := range ∘ M.curve i)
    (b := range ∘ M.curve j) (c := range ∘ M.curve l) hR sA sB sC
    (hθ.trans (congrArg _ (funext hx))) (hθ'.trans (congrArg _ (funext hy)))
    (hθ''.trans (congrArg _ (funext hv))) hdR hdense (fun x hx => (hoff x hx).1)
    (fun x hx => (hoff x hx).2.1) (fun x hx => (hoff x hx).2.2) hPK
  obtain ⟨-, -, h₀, -⟩ := huniq.superset rfl
  obtain ⟨hr₁, hr₂, hr₃⟩ := MultiAnalyticData.meetsEveryRegion_smallTriangles
    (D := M) (i := i) (j := j) (l := l) hjl hR hdR
    (fun k z h1 h2 h3 => mem_iUnion.2 ⟨k, hsb k z h1 h2 h3⟩)
    (fun k z h1 h2 h3 => mem_iUnion.2 ⟨k, hsc k z h1 h2 h3⟩) hdense
  exact Δ.eventually_odd_edgeTurns (x := θ) (y := θ') (v := θ'') hij hjl hil hr hr' hfred hindex
    hR hdR hχ hsrc h₀ hu hadm hwP
    (fun x hx k => ⟨fun e => (hoff x hx).1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff x hx).2.1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff x hx).2.2 (mem_iUnion.2 ⟨k, e⟩)⟩)
    hr₁ hr₂ hr₃ huniq hJ hlim hL hLlim he

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
