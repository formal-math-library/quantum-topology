/-
What is asked of the targets of the levels on the geometry of a surgery.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelNumbers
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelTarget
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelSource

/-!
# Targets of the levels

The comparison of one level needs, beside the twisted triangle, a target of its second map, reached
through the chains of steps down to the diagram without left turns and the seams there.  Here is
what the choice of that target has to give: data of the twisted quadruple that mark the basepoint
of the knot and, at generic paths near the complex structure, for the knot complex there a generic
set of families of the second map, each with a target.

## Main definitions

* `KnotFloer.SurgeryFormula.HasLevelTargets`: the targets of all levels.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ}

/-- *Targets of the levels*: one bound `W` for all levels, so that below every width and for the
numbers of every level some twisted system has data marking the basepoint of the knot and generic
paths near the complex structure at which, for the knot complex, a generic set of families of the
second map gives, in any twisted triangle, the targets of its counts in all gradings. -/
def HasLevelTargets (G : SurgeryGeometry T q n) (M : Fin (G.t + 1) → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ)
    (Hb : Fin (G.t + 1) → ℝ → ℝ) (κ : ℤ)
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι) : Prop :=
  ∃ W : ℤ, ∀ (Cb Kj W' : ℤ) (B : ℕ → ℤ) (N₁ : ℕ),
    (∀ v : Gen G.F.lower G.F.core, |G.F.coreGrading Hb v.1| ≤ Cb) →
    (∀ (N : ℕ) (c : ℝ) (m a : ℕ),
      IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η G.φ
        G.γ (G.δ c m a) → HasRadiusBound G.F (G.δ c m a) G.p N (B N)) →
    0 ≤ Cb → (∀ N, 0 ≤ B N) → W ≤ W' →
    ∀ ν : LevelNumbers q n κ Cb Kj W' B N₁, ∀ [NeZero ν.m], ∀ w > (0 : ℝ),
    ∃ (c : ℝ) (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n ν.m ν.a
        G.ε G.b c G.η G.φ G.γ (G.δ c ν.m ν.a)) (Hδ : ℝ → ℝ),
      -c < w ∧
      IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * ν.m) G.ε (G.b + c)
        (twistLevel q n ν.m ν.a G.ε (G.b + c)) (G.δ c ν.m ν.a) (M G.F.μ) R Hδ ∧
    ∃ Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap)),
      G.F.wPoint ∈ Δ.marked ∧
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
    ∃ S : ∀ i j : Fin 4, i < j →
        (D.quadruple G.p (D.base_notMem G.picture G.gap)).PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (S i j h)) ∧
      ∀ J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
        (∀ i j (h : i < j),
          J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j)) →
      ∀ (A₂ : AnalyticData G.knotPair) (C : KnotComplex (Gen G.F.lower G.F.core))
        (hC : HasFlipEquivalence C),
        A₂.marked = Δ.marked → A₂.nearDiagonal = Δ.nearDiagonal → A₂.metric = Δ.metric →
        IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint (J 0 3) C →
        HasSphereColumn C → HasSphereRow C →
        (∀ v, C.alexander v = G.F.coreGrading Hb v.1 + κ) →
      ∃ F₂, HoldsForGenericTriangleFamily
          (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 0)
          (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 2)
          (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 3) Δ.marked
          Δ.nearDiagonal Δ.metric (J 0 2) (J 2 3) (J 0 3) F₂ ∧
        ∀ (τ₀ : ℝ) (L : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
          IsTriangleFamily
            (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 0)
            (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 2)
            (range ∘ (D.quadruple G.p (D.base_notMem G.picture G.gap)).curve 3) Δ.marked
            Δ.nearDiagonal Δ.metric (J 0 2) (J 2 3) (J 0 3) τ₀ L → F₂ L →
        ∀ wt : Gen G.F.lower G.F.core × Fin q → ZMod ν.m,
          (∀ v i, wt (v, i) = ((ν.a + G.F.coreGrading Hb v.1 : ℤ) : ZMod ν.m)) →
        ∀ (L₁ L₃ L₄ : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
          TwistedInputs ν.N ν.m G.F.lower (shiftedFamily G.F G.φ G.γ)
            (fractionalFamily G.F (G.δ c ν.m ν.a)) G.F.core (twistedPoints G.F G.p) (J 0 1) (J 0 2)
            (J 0 3) (J 1 2) (J 2 3) L₁ L L₃ L₄ Jr
            (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) D.secondCorner →
        ∀ (Ω : Type) [LinearOrder Ω]
          (tie : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) → Ω),
          IsTwistedTriangle {j : ℤ | j < ν.N} (D.generators G.places G.le_half wt)
            (DiscLevels.count G.F.lower (shiftedFamily G.F G.φ G.γ) G.p (J 0 1))
            (coefficientsAt (middleDifferential ν.N ν.m G.F.lower
              (fractionalFamily G.F (G.δ c ν.m ν.a)) (twistedPoints G.F G.p) (J 0 2)))
            (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core
              (twistedPoints G.F G.p) (J 0 3) (ι := Fin q)) wt wt)
            (coefficientsAt (firstMap ν.N ν.m G.F.lower (shiftedFamily G.F G.φ G.γ)
              (fractionalFamily G.F (G.δ c ν.m ν.a)) (twistedPoints G.F G.p) L₁
              fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)))
            (coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a))
              G.F.core (twistedPoints G.F G.p) L D.secondCorner) wt)
            (coefficientsInto (nullHomotopy ν.N ν.m G.F.lower (shiftedFamily G.F G.φ G.γ)
              (fractionalFamily G.F (G.δ c ν.m ν.a)) G.F.core (twistedPoints G.F G.p) Jr
              (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) D.secondCorner) wt) tie →
        ∀ (M₂ : Gen G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a)) → ℤ)
          (Me : Gen G.F.lower G.F.core → ℤ),
          (∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
            (torus (range ∘ fractionalFamily G.F (G.δ c ν.m ν.a))) x.1 x'.1) (μ e : ℤ),
            IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c ν.m ν.a)) φ μ →
              IsClassMultiplicity (range ∘ G.F.lower)
                (range ∘ fractionalFamily G.F (G.δ c ν.m ν.a)) G.p φ e →
                  M₂ x - M₂ x' = μ - 2 * e) →
          (∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
            (torus (range ∘ G.F.core)) x.1 x'.1) (μ e : ℤ),
            IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ μ →
              IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.p φ e →
                Me x - Me x' = μ - 2 * e) →
          Nonempty (LevelTarget hC (fun l => l / (q : ℤ)) ν.N ν.n' n.natAbs ν.k n.sign ν.aw ν.lo
            ν.hi
            (coefficientsAt (middleDifferential ν.N ν.m G.F.lower
              (fractionalFamily G.F (G.δ c ν.m ν.a)) (twistedPoints G.F G.p) (J 0 2)))
            (coefficientsBetween (labelledDifferential ν.N ν.m G.F.lower G.F.core
              (twistedPoints G.F G.p) (J 0 3) (ι := Fin q)) wt wt)
            (coefficientsInto (secondMap ν.N ν.m G.F.lower (fractionalFamily G.F (G.δ c ν.m ν.a))
              G.F.core (twistedPoints G.F G.p) L D.secondCorner) wt)
            (fun x => levelLabel q (n + q * ν.m) ((n.natAbs : ℤ) * ν.aw - q * κ)
              (fractionalFamily G.F (G.δ c ν.m ν.a)) (familyLifts G.F M Hδ) x.1 + q * κ)
            (shiftedCopy ν.size_eq (q * κ)) M₂ fun u => Me u.1.1)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
