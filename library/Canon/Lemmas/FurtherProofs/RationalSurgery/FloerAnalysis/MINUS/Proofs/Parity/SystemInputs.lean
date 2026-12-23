/-
The inputs of the parity of cut systems.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.OddTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ParityZero
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.PositiveCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.RegularInputs

/-!
# Triangle models of three systems

Three cut systems that turn clockwise at their common tuple give a pushed triple, which is a
diagram of three families with one basepoint next to the first small triangle.  Regular paths and
a regular family on it with an odd count are a triangle model, as bounded energy gives bounded
charts there, so the parity of cut systems has its inputs.

## Main results

* `FloerAnalysis.MinusParity.systemInputs`: the inputs.
-/

noncomputable section

open Set Function Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusParity

open _root_.FloerAnalysis _root_.FloerAnalysis.MinusParity
open FurtherProofs.RationalSurgery

/-- **The inputs of the parity of cut systems.** -/
theorem systemInputs : SystemInputs := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  constructor
  intro F _ _ _ _ _ _ n hn o C e he hC α β γ Z hab hbc hac hpts hturn
  obtain ⟨e₁, e₂, a, b, c, θ, G, g, he₁, he₂, ha, hb, hc, hA, hB, hB₁, hC₁, hA₂, hC₂, xab, xbc,
    xac, ca, cb, cc, hempty, -, hP, z₀, z₁, z₂⟩ := exists_pushedTriple he hab hbc hac hpts hturn
  have hθ := hP.pos
  -- the basepoint is next to the first triangle
  set w₀ := G ⟨0, hn⟩ (-θ, θ)
  have hwa : w₀ ∉ ⋃ j, range (a j) := fun hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have := ((hP.mem_first _ j _).1 hj).2
    simp at this
    linarith
  have hwb : w₀ ∉ ⋃ j, range (b j) := fun hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have := ((hP.mem_second _ j _).1 hj).2
    simp at this
    linarith
  have hwc : w₀ ∉ ⋃ j, range (c j) := fun hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have := ((hP.mem_third _ j (-θ, θ) ⟨le_rfl, by dsimp only; linarith⟩).1 hj).2
    simp at this
    linarith
  have key : ∀ i j l s : Fin 3, i ≠ j → j ≠ l → i ≠ l → s = i ∨ s = j ∨ s = l := by decide
  let D : MultiDiagram 3 :=
    { two_le := by norm_num
      genus := n
      k := 1
      d := n
      d_add_one := rfl
      d_pos := hn
      Surface := C.Surface
      isOfType := hC
      curve := ![a, b, c]
      w := fun _ => w₀
      curve_isSmoothEmbedding := fun i => by fin_cases i; exacts [ha, hb, hc]
      curve_disjoint := fun i => by
        fin_cases i
        exacts [hA.isCurveFamily.disjoint, hB.isCurveFamily.disjoint, hC₁.isCurveFamily.disjoint]
      transverse := fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
        exacts [xab, xac, MOV.crosses_symm xab, xbc, MOV.crosses_symm xac, MOV.crosses_symm xbc]
      no_triple_point := fun i j l hij hjl hil k₁ k₂ k₃ =>
        eq_empty_iff_forall_notMem.2 fun q ⟨⟨h1, h2⟩, h3⟩ => by
          have hmem : ∀ s, ∃ k, q ∈ range (![a, b, c] s k) := fun s => by
            rcases key i j l s hij hjl hil with rfl | rfl | rfl
            exacts [⟨k₁, h1⟩, ⟨k₂, h2⟩, ⟨k₃, h3⟩]
          obtain ⟨p₁, q₁⟩ := hmem 0
          obtain ⟨p₂, q₂⟩ := hmem 1
          obtain ⟨p₃, q₃⟩ := hmem 2
          exact (hempty p₁ p₂ p₃).le ⟨⟨q₁, q₂⟩, q₃⟩
      w_injective := fun s t _ => Subsingleton.elim s t
      w_notMem := fun _ i => by fin_cases i; exacts [hwa, hwb, hwc]
      component := fun i p hp => by
        refine ⟨0, ?_, fun m _ => Subsingleton.elim m 0⟩
        fin_cases i
        · show w₀ ∈ connectedComponentIn (⋃ j, range (a j))ᶜ p
          rwa [ca.isPreconnected.connectedComponentIn hp]
        · show w₀ ∈ connectedComponentIn (⋃ j, range (b j))ᶜ p
          rwa [cb.isPreconnected.connectedComponentIn hp]
        · show w₀ ∈ connectedComponentIn (⋃ j, range (c j))ᶜ p
          rwa [cc.isPreconnected.connectedComponentIn hp] }
  have hP' : IsPushedTriple θ (D.curve 0) (D.curve 1) (D.curve 2) G g := hP
  have hw : range D.w ⊆ offTriangles D θ G := by
    rintro _ ⟨-, rfl⟩
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨k, q, hq, hk⟩ := mem_iUnion.1 hm
      have e' := congrArg (g k) hk
      obtain rfl : k = ⟨0, hn⟩ := by_contra fun hne =>
        disjoint_left.1 (hP.disjoint hne) ⟨q, hk⟩ (mem_range_self _)
      rw [hP.left_inv, hP.left_inv] at e'
      subst e'
      linarith [(mem_of_mem_wedge hθ hq).1.1]
    · exact hP'.notMem_familySet ⟨le_rfl, by dsimp only; linarith⟩
        (by dsimp only; linarith) (by dsimp only; linarith) (by dsimp only; linarith)
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  obtain ⟨l, w, -, hwr⟩ := Δ.marked_finite_and_off.1.fin_param
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨J, K, x, y, v, k, hJ₁, hJ₂, hJ₃, hK, hx, hy, hv, hodd⟩ :=
    exists_odd_triangles hP' hw Δ hwr
  obtain ⟨N, em, hem⟩ := Δ.exists_isStripTarget
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨met⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hin := Δ.triangleInputs_of_charts (by decide) (by decide) (by decide) h3 h3' hJ₁ hJ₂ hJ₃
    (fun T _ => Δ.hasTriangleFredholm (by decide) (by decide) (by decide) hJ₁.path hJ₂.path
      hJ₃.path h3 h3' T)
    (fun T _ => Δ.hasTriangleFredholmIndex (by decide) (by decide) (by decide) hJ₁.path hJ₂.path
      hJ₃.path h3 h3' T)
    hK rfl hwr met hem
    (Δ.hasBoundedCharts_of_isRegularFamily (0 : Fin 1) (by decide) (by decide) (by decide) h3 h3'
      hJ₁ hJ₂ hJ₃
      (fun T _ => Δ.hasTriangleFredholmIndex (by decide) (by decide) (by decide) hJ₁.path
        hJ₂.path hJ₃.path h3 h3' T) hK met hem le_rfl)
  exact ⟨C, e, e₁, e₂, a, b, c, J 0 1, J 1 2, J 0 2, K, x, y, v, l, w, k, he, he₁, he₂, hA, hB,
    hB₁, hC₁, hA₂, hC₂, xab, xbc, xac,
    .intro (D.pair 0 1 (by decide)) rfl (Δ.pairData 0 1 (by decide)) _ hJ₁.path
      hJ₁.isMinusRegular,
    .intro (D.pair 1 2 (by decide)) rfl (Δ.pairData 1 2 (by decide)) _ hJ₂.path
      hJ₂.isMinusRegular,
    .intro (D.pair 0 2 (by decide)) rfl (Δ.pairData 0 2 (by decide)) _ hJ₃.path
      hJ₃.isMinusRegular,
    hx.trans (congrArg SymmetricProductSpace.mk (funext fun i => (z₀ i).symm)),
    hy.trans (congrArg SymmetricProductSpace.mk (funext fun i => (z₁ i).symm)),
    hv.trans (congrArg SymmetricProductSpace.mk (funext fun i => (z₂ i).symm)),
    (Δ.pairData 0 1 (by decide)).squareInputs h3 h3' hJ₁.path hJ₁.isMinusRegular rfl hwr,
    (Δ.pairData 1 2 (by decide)).squareInputs h3 h3' hJ₂.path hJ₂.isMinusRegular rfl hwr,
    (Δ.pairData 0 2 (by decide)).squareInputs h3 h3' hJ₃.path hJ₃.isMinusRegular rfl hwr,
    hin, hodd⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusParity

end
