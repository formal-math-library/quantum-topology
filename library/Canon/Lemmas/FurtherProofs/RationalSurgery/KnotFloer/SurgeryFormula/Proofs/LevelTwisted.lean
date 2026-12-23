/-
The twisted side of a level: triangle, products and the degree of the sources.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelProduct
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallDegree

/-!
# The twisted side of a level

On the geometry of a surgery one width for the shift and one bound for the indices serve all
numbers of turns.  At paths of a system in some generic sets, below every level up to the turns,
families and a homotopy give the twisted triangle in the order of levels and sorts, the family of
the second map in any further generic set, and at the leading entries of the first map every
generator has the degree of its own at an index in the bound.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_twistedSide`: the twisted side.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.sub_eq_of_isRelativeGrading`: a relative grading of all
  generators of the surgery is exact.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)
  {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hγ : ℝ → ℝ}

/-- **The twisted side of a level.**  Below one width every system has, at prescribed generic paths,
the triangle at each level up to its turns and the degrees of the sources within one bound. -/
theorem exists_twistedSide [Fact (1 ≤ (3 : ℝ≥0∞))] (hM : IsBandLifts G.F M)
    (hγ : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
      (M G.F.μ) R Hγ) :
    ∃ w > 0, ∃ Kj : ℤ, ∀ (c : ℝ) (m a : ℕ) [NeZero m], -c < w →
    ∀
      (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
        G.φ G.γ (G.δ c m a))
      (Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap)))
      (wt : Gen G.F.lower G.F.core × Fin q → ZMod m),
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
    ∃ S : ∀ i j : Fin 4, i < j →
        (D.quadruple G.p (D.base_notMem G.picture G.gap)).PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (S i j h)) ∧
      ∀ J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
        (∀ i j (h : i < j),
          J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j)) →
      ∀ N : ℕ, 0 < N → N ≤ a → N + a + 1 ≤ m →
      ∀ F₂, HoldsForGenericTriangleFamily
        (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 0)
        (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 2)
        (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 3) Δ.marked
        Δ.nearDiagonal Δ.metric (J 0 2) (J 2 3) (J 0 3) F₂ →
      ∃ (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
        (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
        (A : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) → ℚ),
        F₂ (L 0 2 3) ∧
        (∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily
          (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve i)
          (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve j)
          (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve l) Δ.marked
          Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l)) ∧
        TwistedInputs N m G.F.lower (shiftedFamily G.F G.φ G.γ)
          (fractionalFamily G.F (G.δ c m a)) G.F.core (twistedPoints G.F G.p) (J 0 1) (J 0 2)
          (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr
          (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) D.secondCorner ∧
        IsTwistedTriangle {j : ℤ | j < N} (D.generators G.places G.le_half wt)
          (DiscLevels.count G.F.lower (shiftedFamily G.F G.φ G.γ) G.p (J 0 1))
          (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m a))
            (twistedPoints G.F G.p) (J 0 2)))
          (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
            (J 0 3) (ι := Fin q)) wt wt)
          (coefficientsAt (firstMap N m G.F.lower (shiftedFamily G.F G.φ G.γ)
            (fractionalFamily G.F (G.δ c m a)) (twistedPoints G.F G.p) (L 0 1 2)
            fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)))
          (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m a)) G.F.core
            (twistedPoints G.F G.p) (L 0 2 3) D.secondCorner) wt)
          (coefficientsInto (nullHomotopy N m G.F.lower (shiftedFamily G.F G.φ G.γ)
            (fractionalFamily G.F (G.δ c m a)) G.F.core (twistedPoints G.F G.p) Jr
            (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) D.secondCorner) wt)
          (tieLevel (D.generators G.places G.le_half wt) n A) ∧
        ∀ (Hδ : ℝ → ℝ), IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
            (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hδ →
          ∀ (gr : Gen G.F.lower (shiftedFamily G.F G.φ G.γ) → ℤ) x, ∃ e : ℤ, |e| ≤ Kj ∧
            DegreeAt G.F.lower (shiftedFamily G.F G.φ G.γ) (fractionalFamily G.F (G.δ c m a)) G.p
              G.F.μ (fun w => (D.firstCorner (n * w)).1)
              (fun w => cornerAngles G.F G.a₀ G.δ₀ q m a c G.φ w G.F.μ)
              (update (fun l s => M l (s, translateHeight s)) G.F.μ Hδ) q
              (fun w => (n + q * m) * (w - 1)) gr
              (D.generators G.places G.le_half wt (.inl x)).1 e (gr x) := by
  obtain ⟨w, hw, hsmall⟩ := G.exists_width
  obtain ⟨B, hB⟩ := exists_turns_bound (φ := G.φ) hM hγ G.q_pos
  refine ⟨w, hw, |n| * q + q * B, fun c m a _ hc D Δ wt => ?_⟩
  obtain ⟨A, hA, O, hO, S, hS, h⟩ := G.exists_generic_isTwistedTriangle D Δ
    Plus.hasPlusTriangleFacts wt (hsmall m a c hc D Δ wt)
  obtain ⟨O', hO', hprod⟩ := G.exists_nhds_meetsGeneric_product D Δ
  refine ⟨O ∩ O', inter_mem hO hO', S, hS, fun J hJ N hN hNa hNm F₂ hF₂ => ?_⟩
  obtain ⟨L, Jr, hF, hL, hin, hT⟩ := h J
    (fun i j hij => ⟨(hJ i j hij).1.1, (hJ i j hij).2⟩) N hN O' (fun i j hij => (hJ i j hij).1.2)
    (hprod N hN hNa hNm) F₂ hF₂
  obtain ⟨τ, hτ⟩ := hL 0 1 2 (by decide) (by decide)
  refine ⟨L, Jr, A 0 2, hF, hL, hin, hT, fun Hδ hδ gr x => ?_⟩
  refine D.exists_degreeAt_firstMap (D.base_notMem G.picture G.gap) Δ G.places G.le_half wt
    G.picture G.gap hA hτ G.isEmbedding hM hγ hδ hB hN (fun _ => rfl) hin
    (fun y => (hsmall m a c hc D Δ wt y).level_eq (by decide) (by decide) hA)
    (fun i j => D.level_firstCorner_eq G.picture G.gap G.isEmbedding hA _ _) x ?_
  rw [hT.lead_first x]
  exact one_ne_zero

/-- **A relative grading of all generators of the surgery is exact**: the slope is non-zero, so
there is no indeterminacy. -/
theorem sub_eq_of_isRelativeGrading {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (hn : n ≠ 0)
    (hz : T.IsZeroFramed)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o) {A : AnalyticData G.surgeryPair} {U₁ U₂ : Set Y} {j : G.S → Y}
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j)
    {gr : (G.surgeryDiagram A hc).Generator → ℤ}
    (hgr : ∀ S, (G.surgeryDiagram A hc).IsRelativeGrading S gr)
    (x x' : Gen G.F.lower (shiftedFamily G.F G.φ G.γ))
    (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ shiftedFamily G.F G.φ G.γ)) x.1 x'.1) (μ k : ℤ)
    (hμ : IsMaslovIndex (range ∘ G.F.lower) (range ∘ shiftedFamily G.F G.φ G.γ) φ μ)
    (hk : IsClassMultiplicity (range ∘ G.F.lower) (range ∘ shiftedFamily G.F G.φ G.γ) G.p φ k) :
    gr x - gr x' = μ - 2 * k := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h := hgr univ x (mem_univ _) x' (mem_univ _) φ μ k hμ hk
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero (hY.isRationalHomologySphere hz hn)
    (G.surgeryDiagram A hc) G.t.succ_pos univ
  unfold AnalyticDiagram.gradingIndeterminacy at h0
  erw [h0, Nat.cast_zero, Int.modEq_zero_iff] at h
  exact h

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
