/-
The ends of the discs with a dot and no further conditions over one class.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DotPairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RigidSign

/-!
# Ends of discs with a dot

A set of discs is cut out by conditions at a fixed time, the dot, alone.  Its ends over one class
are the pairs of such a disc and a rigid one, and the pairs of a disc with a dot that stays on one
side and a disc without, which has the time as its only condition: each in either order.

## Main results

* `SeidelSmith.exists_isEndSystem_of_dots`: the ends.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt IsEndSystem IsDirectedAt)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {D : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
  {T : C(closedBall (0 : ℂ) 1, X) → ℝ} {S S' S₀ S₁ : Set C(closedBall (0 : ℂ) 1, X)}
  {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Type*} [MetricSpace E] {e : X → E}

/-- **The ends of the discs with a dot over one class** are the pairs of such a disc and a rigid
one, and the pairs of a dotted disc and one that the time isolates, each in either order. -/
theorem exists_isEndSystem_of_dots [T2Space X] [SecondCountableTopology X] [Finite ↥(Tα ∩ Tβ)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    (hP : ∀ x y φ, P x y φ → x ≠ y) (hne : ∀ w ∈ S₀ ∪ S', ∃ z z', w z ≠ w z')
    (hdisj : Disjoint S₀ S') (htr : ∀ w t, FloerAnalysis.translate t w ∈ S' ↔ w ∈ S')
    (hTt : ∀ w ∈ S', ∀ t, T (translate t w) = T w + t) (hS' : {w ∈ S' | T w = 0} = S₁)
    (hO : ∀ x y, Finite (SignedOrbits o J P x y))
    (hS : ∀ x y, Finite (SignedDiscs o J D (S ∩ S') x y))
    (hS₀ : ∀ x y, Finite (SignedDiscs o J D S₀ x y))
    (hS₁ : ∀ x y, Finite (SignedDiscs o J (fun w => ![T w]) S₁ x y))
    (hregD : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y),
      ∀ w ∈ S₀ ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
        IsRegularOfIndex p Tα Tβ J (x : X) y w k → ∃ h : MeanCondition d X k,
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) D w ∧
            h.IsRegularAt p Tα Tβ J (x : X) y w)
    (hregT : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y),
      ∀ w ∈ S₁ ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
        IsRegularOfIndex p Tα Tβ J (x : X) y w 1 → ∃ h : MeanCondition d X 1,
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (fun w => ![T w]) w ∧
            h.IsRegularAt p Tα Tβ J (x : X) y w)
    {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z}
    (hG : IsCutOut J χ D (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ w ∈ S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) D w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    -- a rigid disc that moves off
    (hlate : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsLatePair k J p P (S ∩ S') φ ψ u v → ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) D u ∧
          h.IsRegularAt p Tα Tβ J (x : X) y u ∧
          h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) D (S ∩ S') u v)
    (hearly : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsEarlyPair k J p P (S ∩ S') φ ψ u v → ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ) D v ∧
          h.IsRegularAt p Tα Tβ J (y : X) z v ∧
          h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) D (S ∩ S') u v)
    -- a disc with a dot of its own
    (hdot : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsCutPair J p k 1 S₀ S₁ φ ψ u v →
        HasPairGerms e J φ ψ D S (fun _ => (![] : Fin 0 → ℝ)) S' u v)
    (hdot' : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsCutPair J p 1 k S₁ S₀ φ ψ u v →
        HasPairGerms e J φ ψ (fun _ => (![] : Fin 0 → ℝ)) S' D S u v)
    -- compactness
    (hseq : ∀ w : ℕ → ↥(S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      ∃ j : ℕ → ℕ, StrictMono j ∧ ((∃ w', Tendsto (w ∘ j) atTop (𝓝 w')) ∨
        ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
          juxtapose φ ψ = χ ∧
          (((IsLatePair k J p P (S ∩ S') φ ψ u v ∨ IsCutPair J p k 1 S₀ S₁ φ ψ u v) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r
              (stripCurve e (w (j n)).1)) ∨
          (IsEarlyPair k J p P (S ∩ S') φ ψ u v ∨ IsCutPair J p 1 k S₁ S₀ φ ψ u v) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0
              (stripCurve e (w (j n)).1)))) :
    ∃ c : LatePairs o J P D (S ∩ S') χ ⊕ EarlyPairs o J P D (S ∩ S') χ ⊕
        CutPairs o J D S₀ (fun w => ![T w]) S₁ χ ⊕ CutPairs o J (fun w => ![T w]) S₁ D S₀ χ ⊕
        Empty → ℝ → ↥(S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      IsEndSystem c ∧
      (∀ i, ∀ t > 0, IsDirectedAt (positiveCoordinates o J χ D
        (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) (c i)
          (pairSign (dotPairSign Empty.elim) i) t) ∧
      (∀ i, ∃ v, ∀ ε > 0, ∀ᶠ t in atTop, c (.inl i) t ∈ laterDiscs e _ i.1.2.1.1.2 v ε) ∧
      (∀ i, ∃ u, ∀ ε > 0, ∀ᶠ t in atTop, c (.inr (.inl i)) t ∈
        earlierDiscs e _ u i.1.2.2.1.2 ε) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop, c (.inr (.inr (.inl i))) t ∈
        laterDiscs e _ i.1.2.1.1.2 i.1.2.2.1.2 ε) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, c (.inr (.inr (.inr (.inl i)))) t ∈
        earlierDiscs e _ i.1.2.1.1.2 i.1.2.2.1.2 ε := by
  have hD : (fun w => Fin.append (D w) (![] : Fin 0 → ℝ)) = D := funext fun w => by
    exact Fin.append_right_nil _ _ rfl
  have hT' : (fun w => Fin.append (![] : Fin 0 → ℝ) fun _ : Fin 1 => T w) = fun w => ![T w] :=
    funext fun w => (Fin.append_left_nil _ _ rfl).trans (Matrix.vec_single_eq_const _).symm
  subst hS'
  have key := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exists_isEndSystem_of_dotPairs (S := S)
    (S' := S') (S₀ := S₀) (D := D) (G := fun _ => (![] : Fin 0 → ℝ)) (T := T) (χ := χ) (P := P)
    (o := o) (ι := Empty) (σ := Empty.elim) (b := Empty.elim) (L := Empty.elim) hp hp' hα hβ hT hJ
    hF he h𝒥 hP hne hdisj (fun w t => ⟨rfl, htr w t⟩) hTt hO h1 hS₀ h2 hregD h3 h4 h5 h6 h7 h8 h9
    nofun nofun nofun h10
  rw [hD, hT'] at key
  obtain ⟨c, h1, h2, h3, h4, h5, h6, -⟩ := key hS hS₁ hregT hG hreg hlate hearly hdot hdot'
    fun w => (hseq w).imp fun j h => h.imp_right (Or.imp_right .inr)
  exact ⟨c, h1, h2, fun i => (h3 i).imp fun _ => And.right, fun i => (h4 i).imp fun _ => And.right,
    h5, h6⟩

end SeidelSmith
