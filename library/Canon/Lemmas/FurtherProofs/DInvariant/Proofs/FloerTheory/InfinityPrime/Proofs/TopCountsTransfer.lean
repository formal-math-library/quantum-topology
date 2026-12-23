import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.Proofs.OffPoints
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPentagonData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.ModelCounts

/-!
# The top counts of the surgery quadruple

The surgery quadruple and the auxiliary one have the upper families and, by the data of the five
families, their paths, families and counts in common.  With common frames at these families, top
counts of the auxiliary quadruple are top counts of the surgery one, the points of the weights
moved off the lower circles within their regions.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasTopCounts_quadruple`: the transfer.
-/

open scoped Manifold ContDiff ENNReal Topology

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerAnalysis.Orientation (IsSignSystem)

open FloerTheory.SignedRectangles

open FarFloer.ContactIndependence (TriangleOrientation)

open FarFloer.Signs (SignFunction IsNormalised FramedTriple triangleOrientationSign)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory _root_.FloerTheory.InfinityPrime

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q' : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  (h : F.IsAuxSmall Q K circ lo hi ch q' hε hε') (hε8 : ε < 1 / 8)
  (P₀ : MultiAnalyticData (auxPentagon h hS hc)) [Fact (1 ≤ (3 : ℝ≥0∞))]
  [Fact (1 ≤ (4 : ℝ≥0∞))]
  {Fa : RectangleSigns.FramedQuadruple (d := t + 1)
    (torus (range ∘ F.auxFamilies hε hε' 0)) (torus (range ∘ F.auxFamilies hε hε' 1))
    (torus (range ∘ F.auxFamilies hε hε' 2)) (torus (range ∘ F.auxFamilies hε hε' 3))}
  {Fq : RectangleSigns.FramedQuadruple (d := t + 1)
    (torus (range ∘ F.families hε hε' 0)) (torus (range ∘ F.families hε hε' 1))
    (torus (range ∘ F.families hε hε' 2)) (torus (range ∘ F.families hε hε' 3))}
  {s : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → SignFunction (t + 1)}
  (sgn : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → SignFunction (t + 1))
  (hFa : Fa.ExtendsLocally) (hFq : Fq.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)

/-- **Top counts pass to the surgery quadruple.** -/
theorem hasTopCounts_quadruple
    (hbcd : (Fq.bcd : FramedTriple (d := t + 1) (torus (range ∘ F.auxFamilies hε hε' 1))
      (torus (range ∘ F.auxFamilies hε hε' 2)) (torus (range ∘ F.auxFamilies hε hε' 3))) = Fa.bcd)
    {θ : (F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc).Generator 1 2}
    {θ' : (F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc).Generator 2 3} {q : ℕ}
    (htop : HasTopCounts (h.auxQuadrupleData hε8 P₀) sgn (F := Fa) hFa hs hins θ θ' (0 : Fin 1) q) :
    HasTopCounts (h.quadrupleData P₀) sgn (F := Fq) hFq hs hins θ θ' (0 : Fin 1) q := by
  classical
  intro U hU
  obtain ⟨J, hJ, hmem, hgood, hregp, hrest⟩ := htop U hU
  obtain ⟨⟨⟨a₁, b₁, c₁⟩, d₁, e₁⟩, ⟨⟨a₂, b₂, c₂⟩, d₂, e₂⟩, ⟨⟨a₃, b₃, c₃⟩, d₃, e₃⟩⟩ := hgood
  obtain ⟨⟨⟨f₁, g₁, i₁⟩, j₁, k₁⟩, ⟨⟨f₂, g₂, i₂⟩, j₂, k₂⟩, ⟨⟨f₃, g₃, i₃⟩, j₃, k₃⟩⟩ := hregp
  refine ⟨J, hJ, hmem, ⟨⟨⟨a₁, b₁, c₁⟩, d₁, e₁⟩, ⟨⟨a₂, b₂, c₂⟩, d₂, e₂⟩, ⟨⟨a₃, b₃, c₃⟩, d₃, e₃⟩⟩,
    ⟨⟨⟨f₁, g₁, i₁⟩, j₁, k₁⟩, ⟨⟨f₂, g₂, i₂⟩, j₂, k₂⟩, ⟨⟨f₃, g₃, i₃⟩, j₃, k₃⟩⟩,
    fun o123 ho => ?_⟩
  have key : ∀ (T : FramedTriple (d := t + 1) (torus (range ∘ F.auxFamilies hε hε' 1))
      (torus (range ∘ F.auxFamilies hε hε' 2)) (torus (range ∘ F.auxFamilies hε hε' 3)))
      (hT : T.ExtendsLocally), T = Fa.bcd →
      ∀ o : TriangleOrientation
          (pathSystem (h.auxQuadrupleData hε8 P₀) hs hins (a := 1) (b := 2) (by decide) hT.1)
          (pathSystem (h.auxQuadrupleData hε8 P₀) hs hins (a := 2) (b := 3) (by decide) hT.2.1)
          (pathSystem (h.auxQuadrupleData hε8 P₀) hs hins (a := 1) (b := 3) (by decide) hT.2.2)
          (J 1 2) (J 2 3) (J 1 3)
          (tamedFamilies (F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc) 1 2 3) ∅,
      (∀ x y v ψ K r b, o.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn T x.1 y.1 v.1 K r b) →
      ∃ (L₃ : (F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc).FamilyOn) (ι : Type)
        (_ : Fintype ι) (u : ι → (ZMod q)ˣ)
        (P Q : ι → (F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc).Surface),
        (h.auxQuadrupleData hε8 P₀).IsRegularFamily 4 J 1 2 3 L₃ ∧
        ((∀ b a k, P b ∉ range ((F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc).curve a k)) ∧
          ∀ b a k,
            Q b ∉ range ((F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc).curve a k)) ∧
        (∀ y k, weightedDiscs u P Q
          (pathSystem (h.auxQuadrupleData hε8 P₀) hs hins (a := 1) (b := 2) (by decide) hT.1)
          (J 1 2) F.base θ y k = 0) ∧
        (∀ y k, weightedDiscs u P Q
          (pathSystem (h.auxQuadrupleData hε8 P₀) hs hins (a := 2) (b := 3) (by decide) hT.2.1)
          (J 2 3) F.base θ' y k = 0) ∧
        ∀ y k, weightedTriangles u P Q o L₃ F.base θ θ' y k = 0 := by
    rintro T hT rfl
    exact hrest
  obtain ⟨L₃, ι, hι, u, P, Q₁, hreg, ⟨hP, hQ⟩, r₁, r₂, r₃⟩ := key _ hFq.bcd hbcd o123 ho
  have hoff : ∀ {p : S}, (∀ a k, p ∉ range (F.auxFamilies hε hε' a k)) →
      ∀ a, p ∉ circleSet (F.auxFamilies hε hε' a) :=
    fun hp a e => let ⟨k, hk⟩ := mem_iUnion.1 e; hp a k hk
  choose P' hP₁ hP₂ hP₃ hP₄ using fun b =>
    RectangleSigns.exists_point_off_lower h hS hc (hoff (hP b))
  choose Q' hQ₁ hQ₂ hQ₃ hQ₄ using fun b =>
    RectangleSigns.exists_point_off_lower h hS hc (hoff (hQ b))
  have hnot : ∀ {p : S}, p ∉ circleSet F.lower → (∀ a, p ∉ circleSet (F.auxFamilies hε hε' a)) →
      ∀ a k, p ∉ range (F.families hε hε' a k) := fun h₀ ha a k e => by
    fin_cases a
    exacts [h₀ (mem_iUnion.2 ⟨k, e⟩), ha 1 (mem_iUnion.2 ⟨k, e⟩), ha 2 (mem_iUnion.2 ⟨k, e⟩),
      ha 3 (mem_iUnion.2 ⟨k, e⟩)]
  have hC : ∀ (a b : Fin 4) (x y : SymmetricProductSpace S (t + 1))
      (φ : WhitneyClass (torus (range ∘ F.auxFamilies hε hε' a))
        (torus (range ∘ F.auxFamilies hε hε' b)) x y),
      multiWeight u
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
            (range ∘ F.auxFamilies hε hε' b) (P' e) φ)
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
            (range ∘ F.auxFamilies hε hε' b) (Q' e) φ) =
        multiWeight u
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
            (range ∘ F.auxFamilies hε hε' b) (P e) φ)
          (fun e => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
            (range ∘ F.auxFamilies hε hε' b) (Q₁ e) φ) := fun a b x y φ =>
    congrArg₂ (multiWeight u) (funext fun e => funext fun n => propext (hP₃ e a b x y φ n))
      (funext fun e => funext fun n => propext (hQ₃ e a b x y φ n))
  refine ⟨L₃, ι, hι, u, P', Q', hreg, ⟨fun b => hnot (hP₁ b) (hP₂ b),
    fun b => hnot (hQ₁ b) (hQ₂ b)⟩, fun y k => ?_, fun y k => ?_, fun y k => ?_⟩
  · refine Eq.trans ?_ (r₁ y k)
    exact finsum_congr fun d => congrArg (· * _) (hC 1 2 _ _ d.1.1.1)
  · refine Eq.trans ?_ (r₂ y k)
    exact finsum_congr fun d => congrArg (· * _) (hC 2 3 _ _ d.1.1.1)
  · refine Eq.trans ?_ (r₃ y k)
    exact finsum_congr fun d => congrArg (· * _) (congrArg₂ (multiWeight u)
      (funext fun e => funext fun n => propext (hP₄ e 1 2 3 _ _ _ d.1.1.1 n))
      (funext fun e => funext fun n => propext (hQ₄ e 1 2 3 _ _ _ d.1.1.1 n)))

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
