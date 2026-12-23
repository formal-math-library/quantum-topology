/-
The twisted surgery triangle of a level on the geometry of a surgery.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductCycles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangleOrdered

/-!
# The triangle of a level

On the geometry of a surgery every small shift of the second row of slots gives every twisted system
its small triangles.  For every number of turns the twisted triangle then exists at generic paths
below every bound at which the products of the corners vanish.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_width`: the width.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_generic_isTwistedTriangle`: the triangles of a
  shift.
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

/-- The surface is connected. -/
theorem connectedSpace : ConnectedSpace G.S :=
  (G.first.quadruple G.p (G.first.base_notMem G.picture G.gap)).isOfType.connectedSpace

/-- The surface lies embedded in the sphere. -/
theorem isEmbedding : Topology.IsEmbedding (level G.collar ∘ G.Φ) :=
  (Continuous.isClosedEmbedding
    ((contMDiff_level G.isCollar.isLocalDiffeomorph).continuous.comp G.Φ.continuous)
    fun _ _ e => G.Φ.injective (congrArg Prod.fst (G.isCollar.injective e))).isEmbedding

/-- **One width for all levels**: every system with a shift below it has the small triangles. -/
theorem exists_width : ∃ w > 0, ∀ (m a : ℕ) [NeZero m] (c : ℝ), -c < w →
    ∀
      (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
        G.φ G.γ (G.δ c m a))
      (Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap)))
      (wt : Gen G.F.lower G.F.core × Fin q → ZMod m)
      (x : Gen G.F.lower (shiftedFamily G.F G.φ G.γ)),
      IsSmallTriangle (M := D.quadruple G.p (D.base_notMem G.picture G.gap)) Δ 0 1 2 x.1
        (D.firstCorner ((D.smallIndex G.places G.le_half x : ℕ) : ℤ)).1
        (D.generators G.places G.le_half wt (.inl x)).1 G.z := by
  have := G.connectedSpace.toPreconnectedSpace
  have D₀ := G.first
  obtain ⟨ρ, hρ, hband⟩ := D₀.first.exists_isCurveBand G.isCollar G.isTunnel
  obtain ⟨Gb, hGb⟩ := hband ρ hρ le_rfl
  obtain ⟨c₁, hc₁, h⟩ := exists_width_isSmallTriangle D₀.first G.width_pos D₀.width_le hGb
    G.places G.le_half G.picture G.gap
  exact ⟨c₁, hc₁, fun m a _ c hc D Δ wt x => h m a _ _ _ D hc Δ wt x⟩

/-- **The triangles of a shift at prescribed paths**: with small triangles, generic paths near the
complex structure have, below every bound at which the products of the corners vanish, families and
a homotopy with a twisted triangle ordered by levels and sorts, the family of the second map in
any further generic set. -/
theorem exists_generic_isTwistedTriangle [Fact (1 ≤ (3 : ℝ≥0∞))] {c : ℝ} {m a : ℕ} [NeZero m]
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
      G.φ G.γ (G.δ c m a))
    (Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap)))
    (hfacts : Plus.HasPlusTriangleFacts) (wt : Gen G.F.lower G.F.core × Fin q → ZMod m)
    (hsmall : ∀ x : Gen G.F.lower (shiftedFamily G.F G.φ G.γ),
      IsSmallTriangle (M := D.quadruple G.p (D.base_notMem G.picture G.gap)) Δ 0 1 2 x.1
        (D.firstCorner ((D.smallIndex G.places G.le_half x : ℕ) : ℤ)).1
        (D.generators G.places G.le_half wt (.inl x)).1 G.z) :
    ∃ A : ∀ i j, (D.quadruple G.p (D.base_notMem G.picture G.gap)).Generator i j → ℚ,
      (D.quadruple G.p (D.base_notMem G.picture G.gap)).IsLevelSystem G.z A ∧
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
    ∃ R : ∀ i j : Fin 4, i < j →
        (D.quadruple G.p (D.base_notMem G.picture G.gap)).PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (R i j h)) ∧
      ∀ J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
        (∀ i j (h : i < j),
          J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧ R i j h (J i j)) →
      ∀ N : ℕ, 0 < N →
      ∀ O' : Set (EndomorphismPath 𝓘(ℝ, Fin (G.t + 1) → ℂ) (SymmetricProductSpace G.S (G.t + 1))),
      (∀ i j, i < j → J i j ∈ O') →
      Plus.MeetsGeneric Δ O' 1 2 3 (by decide) (by decide) (by decide) (fun _ _ _
          (L' : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) => ∀ k v,
        ∑ i : Fin q, triangleSum (twistedValue N m) (shiftedFamily G.F G.φ G.γ)
          (fractionalFamily G.F (G.δ c m a)) G.F.core (twistedPoints G.F G.p) L'
          (D.firstCorner ((i : ℕ) : ℤ)) (D.secondCorner k) v = 0) →
      ∀ F₂, HoldsForGenericTriangleFamily
        (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 0)
        (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 2)
        (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 3) Δ.marked
        Δ.nearDiagonal Δ.metric (J 0 2) (J 2 3) (J 0 3) F₂ →
      ∃ (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
        (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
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
          (tieLevel (D.generators G.places G.le_half wt) n (A 0 2)) := by
  obtain ⟨A, hA, O, hO, R, hR, h⟩ := D.exists_generic_isTwistedTriangle G.picture G.gap
    G.isEmbedding Δ MinusParity.systemInputs hfacts G.places G.le_half wt hsmall D.secondCorner
    fun _ => rfl
  refine ⟨A, hA, O, hO, fun i j hij (J' : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) => ∀ k : Option ℕ,
    k.elim (R i j hij J') fun N =>
      (i = 1 → j = 2 → ∀ (k : Fin q) y, discSum (twistedValue N m) (shiftedFamily G.F G.φ G.γ)
        (fractionalFamily G.F (G.δ c m a)) (twistedPoints G.F G.p) J'
        (D.firstCorner ((k : ℕ) : ℤ)) y = 0) ∧
      (i = 2 → j = 3 → ∀ k y, discSum (twistedValue N m) (fractionalFamily G.F (G.δ c m a))
        G.F.core (twistedPoints G.F G.p) J' (D.secondCorner k) y = 0),
    fun i j hij => (Δ.pairData i j hij.ne).holdsForGenericPath_forall fun k => ?_,
    fun J hJ N hN => ?_⟩
  · cases k with
    | none => exact hR i j hij
    | some N =>
      by_cases e₁ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨U, hU, hd, hP⟩ := D.cycle_first_second G.picture G.gap G.le_half G.isEmbedding Δ
          MinusParity.systemInputs N
        exact ⟨U, hU, hd, fun P hP' => ⟨fun _ _ => hP P hP', fun e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨U, hU, hd, hP⟩ := D.cycle_second_core G.picture G.gap G.le_half G.isEmbedding Δ
          MinusParity.systemInputs N D.secondCorner fun _ => rfl
        exact ⟨U, hU, hd, fun P hP' => ⟨fun e => absurd e (by decide), fun _ _ => hP P hP'⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun _ =>
        ⟨fun a b => absurd ⟨a, b⟩ e₁, fun a b => absurd ⟨a, b⟩ e₂⟩
  · exact h J (fun i j hij => ⟨(hJ i j hij).1, (hJ i j hij).2.1, (hJ i j hij).2.2 none⟩) N hN
      (((hJ 1 2 (by decide)).2.2 (some N)).1 rfl rfl) (((hJ 2 3 (by decide)).2.2 (some N)).2 rfl
        rfl)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
