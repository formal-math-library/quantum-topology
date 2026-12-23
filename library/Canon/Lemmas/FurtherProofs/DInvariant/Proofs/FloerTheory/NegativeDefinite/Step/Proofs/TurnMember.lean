import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.PushedBasepoints
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.Maps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.MiddleMember
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.LevelEndsPushed

/-!
# The middle member at every turn

In the small quadruple of a pushed frame the middle member of a structure `t`, a value `γ₀` of a
sorting with one structure of the outgoing end, is onto on `HF^∞` at the chosen basepoint.  Where
classes of one value differ by discs it is then onto at every inner basepoint, whose generators of
the two blocks carry the structures `t` and `T (k₀ + ε (i - m))` by hypothesis (Ozsváth and Szabó,
Lemma 2.19 and the proof of Theorem 9.6).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_turnMember`: the maps at every turn.
-/

open scoped Manifold ContDiff Topology

open Set Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.FlavourLevels
  FloerAnalysis.BasepointChange FloerAnalysis.Winding

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {n : ℕ} {F : TriangleFrame S n} {a : ℕ} {w : ℝ} {h : IsPush F a w}
  {ha : 0 < a} {m : ℕ} {hma : m < a} {Q K : Set S} {circ : S → Fin (n + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {hs : ∀ i (hia : i ≤ a), (h.frame ha hia).IsSmall Q K circ lo hi ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (n + 1) 0 0}
  {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hma.le).families hε hε' k))ᶜ}
  {Δ : MultiAnalyticData ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc)}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).d → ℂ)
    (SymmetricProductSpace ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Surface
      ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).d))}
  {z : Finset S}
  {g : ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Generator 0 1 ⊕
      ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Generator 0 3 ≃
    ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Generator 0 2}
  {M N : BordismB.ClosedOrientedManifold 3} {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [CompactSpace M₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}
  {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
  {A₃ B₃ : Set M₃} {ι₃ : S → M₃}

omit [CompactSpace M₃] in
/-- **The middle member at every turn.**  One structure of the outgoing end, one value of the
sorting, one turn `k₀` with `C ≤ R k₀` and one direction give, at paths with any generic
properties at all turns and with any property of generic paths and families, chain maps of the
counts of selected triangles onto on `HF^∞` at every inner basepoint.  The paths are near the
complex structure, where the top is a cycle at the chosen basepoint. -/
theorem exists_turnMember (hm₀ : 0 < m)
    (H : TriangleModel Δ (h.frame ha hma.le).coarseSystem Q K circ lo hi ch q z O
      ((hs m hma.le).topFirst hS hc) ((hs m hma.le).topSecond hS hc) g)
    (T : PlusTops Δ O ((hs m hma.le).topFirst hS hc) ((hs m hma.le).topSecond hS hc))
    (hadm : IsAdmissibleInside hs hS hc)
    (hεw : 4 * ε ≤ w) (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked)
    (hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0) ∩
        torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1) →
      ∀ z, u z = u 0)
    (hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0) ∩
        torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2) →
      ∀ z, u z = u 0)
    (hs₃ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0) ∩
        torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 3) →
      ∀ z, u z = u 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (d₀ : ∀ i ≤ a, IsComplexHeegaardDiagram M.orientation (n + 1) 1 A₀ B₀
      (fun k : Fin (n + 1 + 1 - 1) => ι₀ ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) => ι₀ ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a i)) ι₀)
    (d₁ : ∀ i ≤ a, IsComplexHeegaardDiagram N.orientation (n + 1) 1 A₁ B₁
      (fun k : Fin (n + 1 + 1 - 1) => ι₁ ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) => ι₁ ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a i)) ι₁)
    (d₃ : IsComplexHeegaardDiagram o₃ (n + 1) 1 A₃ B₃
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) => ι₃ ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 3 k)
      (fun _ => ι₃ (pushPoint F w a m)) ι₃)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (hinf : MirrorDegree.HaveInfinityTowers)
    (hd₀ : ∀ s, ∃! e, IsCorrectionTermModTwo M.orientation s e)
    (hd₁ : ∀ s, ∃! e, IsCorrectionTermModTwo N.orientation s e)
    {b : ℕ}
    (hb : (pairDiagramAt Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm (hmarked m hma.le) d₃
        hs₃).HoldsForGenericPath fun J =>
      HasPlusBound (pairDiagramAt Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm (hmarked m hma.le) d₃
        hs₃) J b)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {Γ : Type*}
    (κ : ∀ x y v : SymmetricProductSpace S (n + 1),
      TriangleClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
        (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) x y v → Γ)
    (hκ₁ : ∀ (x x' : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
        ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
      (y : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
      (v : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
      (φ : WhitneyClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)) x.1 x'.1)
      (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), κ _ _ _ (spliceFirst φ ψ) = κ _ _ _ ψ)
    (hκ₂ : ∀ (x : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
        ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
      (y y' : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
      (v : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
      (φ : WhitneyClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) y.1 y'.1)
      (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), κ _ _ _ (spliceSecond φ ψ) = κ _ _ _ ψ)
    (hκ₃ : ∀ (x : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
        ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
      (y : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
      (v' v : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
      (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
      (φ : WhitneyClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) v'.1 v.1),
      κ _ _ _ (spliceThird ψ φ) = κ _ _ _ ψ)
    {r : Γ → ℚ}
    (hr : ∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le)
          hs₀).Generator)
      (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le) (d₁ m hma.le)
          hs₁).Generator)
      (ψ : TriangleClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
        (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) x.1
            ((hs m hma.le).topFirst hS hc).1 y.1) (k : ℤ),
      IsTriangleIndex (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
          (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
          (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2) ψ 0 →
      IsTriangleMultiplicity (S := (TriangleFrame.quadruple (hs m hma.le) hS hc).Surface)
          (pushPoint (S := S) F w a m) ψ k →
      deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le) (d₁ m hma.le)
          hs₁) y -
        deg (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le)
          hs₀) x = r (κ _ _ _ ψ) + 2 * k)
    (hrfin : ∀ c : ℚ, {γ | c ≤ r γ}.Finite)
    (hrel : ∀ i (_ : 0 < i) (_ : i < a)
        (x₀ x : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
        ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
      (v₀ v : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)),
      Nonempty (WhitneyClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
        x.1 x₀.1) →
      Nonempty (WhitneyClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
        v₀.1 v.1) →
      ∀ (ψ₀ : TriangleClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) x₀.1
              ((hs m hma.le).topFirst hS hc).1 v₀.1)
        (ψ : TriangleClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
            (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
          (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) x.1
              ((hs m hma.le).topFirst hS hc).1 v.1),
        κ _ _ _ ψ = κ _ _ _ ψ₀ →
          DifferByDiscs (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
              (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
              (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)
            (pushPoint (S := S) F w a m) (pushPoint (S := S) F w a i) ψ₀ ψ)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {Tn : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier} {R : ℤ → ℚ}
    (hin : ∀ i (_ : 0 < i) (hia : i < a)
      (x : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)),
      x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked i hia.le) (d₀ i hia.le)
          hs₀).spinGenerators t ↔
        x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le)
          hs₀).spinGenerators t)
    (hout : ∀ (s' : Manifold.VectorFieldClass (𝓡 3) N.carrier) (γ : Γ),
      (∃ (x : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
          (y : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
              ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2))
          (ψ : TriangleClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
              (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
            (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) x.1
                ((hs m hma.le).topFirst hS hc).1 y.1),
        x ∈ (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le)
            hs₀).spinGenerators t ∧
          y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le)
            (d₁ m hma.le) hs₁).spinGenerators s' ∧ κ _ _ _ ψ = γ) →
      ∃ (k₀ : ℤ) (e : ℤˣ), R k₀ = r γ ∧ ∀ i (_ : 0 < i) (hia : i < a),
        (∀ y : Gen (S := S) ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
            ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2),
          y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked i hia.le)
              (d₁ i hia.le) hs₁).spinGenerators (Tn (k₀ + e * ((i : ℤ) - m))) ↔
            y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le)
              (d₁ m hma.le) hs₁).spinGenerators s') ∧
        ∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked i hia.le) (d₀ i hia.le)
              hs₀).spinGenerators t)
          (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked i hia.le)
              (d₁ i hia.le) hs₁).spinGenerators (Tn (k₀ + e * ((i : ℤ) - m))))
          (ψ : TriangleClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
              (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
            (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) x.1.1
                ((hs m hma.le).topFirst hS hc).1 y.1.1) (k : ℤ),
          κ _ _ _ ψ = γ →
          IsTriangleIndex (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
              (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
              (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)
            ψ 0 →
          IsTriangleMultiplicity (S := (TriangleFrame.quadruple (hs m hma.le) hS hc).Surface)
              (pushPoint (S := S) F w a i) ψ k →
          deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked i hia.le)
              (d₁ i hia.le) hs₁) y.1 -
            deg (pairDiagramAt Δ 1 zero_ne_one (hmarked i hia.le) (d₀ i hia.le)
              hs₀) x.1 = R (k₀ + e * ((i : ℤ) - m)) + 2 * k)
    {C : ℚ}
    (hC : ∀ s' e e', IsCorrectionTermModTwo M.orientation t e →
      IsCorrectionTermModTwo N.orientation s' e' → C + e + 2 * b ≤ e')
    {X : (Fin 4 → Fin 4 → (TriangleFrame.quadruple (hs m hma.le) hS hc).PathOn) →
      (Fin 4 → Fin 4 → Fin 4 → (TriangleFrame.quadruple (hs m hma.le) hS hc).FamilyOn) → Prop}
    (hX : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ => X J L) :
    ∃ (γ₀ : Γ) (k₀ : ℤ) (e : ℤˣ), C ≤ R k₀ ∧
      (∀ i (_ : 0 < i) (hia : i < a),
        ∀ (x : (pairDiagramAt Δ 1 zero_ne_one (hmarked i hia.le) (d₀ i hia.le)
              hs₀).spinGenerators t)
          (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked i hia.le)
              (d₁ i hia.le) hs₁).spinGenerators (Tn (k₀ + e * ((i : ℤ) - m))))
          (ψ : TriangleClass (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0))
              (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1))
            (torus (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) x.1.1
                ((hs m hma.le).topFirst hS hc).1 y.1.1) (k : ℤ),
          κ _ _ _ ψ = γ₀ →
          IsTriangleIndex (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
              (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
              (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)
            ψ 0 →
          IsTriangleMultiplicity (S := (TriangleFrame.quadruple (hs m hma.le) hS hc).Surface)
              (pushPoint (S := S) F w a i) ψ k →
          deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked i hia.le)
              (d₁ i hia.le) hs₁) y.1 -
            deg (pairDiagramAt Δ 1 zero_ne_one (hmarked i hia.le) (d₀ i hia.le)
              hs₀) x.1 = R (k₀ + e * ((i : ℤ) - m)) + 2 * k) ∧
      ∀ (P : ∀ i (hia : i ≤ a), (pairDiagramAt Δ 1 zero_ne_one (hmarked i hia) (d₀ i hia)
            hs₀).StructurePath → Prop)
        (P' : ∀ i (hia : i ≤ a), (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm
            (hmarked i hia) (d₁ i hia) hs₁).StructurePath → Prop),
      (∀ i hia, (pairDiagramAt Δ 1 zero_ne_one (hmarked i hia) (d₀ i hia)
        hs₀).HoldsForGenericPath (P i hia)) →
      (∀ i hia, (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked i hia) (d₁ i hia)
        hs₁).HoldsForGenericPath (P' i hia)) →
      ∃ (J : Fin 4 → Fin 4 → (TriangleFrame.quadruple (hs m hma.le) hS hc).PathOn)
          (L : Fin 4 → Fin 4 → Fin 4 → (TriangleFrame.quadruple (hs m hma.le) hS hc).FamilyOn),
        X J L ∧ (∀ i j, i < j → J i j ∈ O) ∧
        (∀ y (k : ℤ), DiscLevels.count ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
            ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2) (h.frame ha hma.le).base
          (J 1 2) ((hs m hma.le).topFirst hS hc) y k = 0) ∧
        (∀ i hia, P i hia (J 0 1) ∧ P' i hia (J 0 2)) ∧
        ∀ i (_ : 0 < i) (hia : i < a),
          MinusTriangle.LevelEnds ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
              ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
              ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)
            (pushPoint (S := S) F w a i) (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) ∧
          let D := pairDiagramAt Δ 1 zero_ne_one (hmarked i hia.le) (d₀ i hia.le)
            hs₀
          let D' := pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked i hia.le)
            (d₁ i hia.le) hs₁
          let t' := Tn (k₀ + e * ((i : ℤ) - m))
          let φ : D.spinGenerators t → D'.spinGenerators t' → ℤ → ZMod 2 := fun x y =>
            selectedLevelCount (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
                (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
              (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2) (pushPoint (S := S) F
                  w a i) (θ := ((hs m hma.le).topFirst
                hS hc).1)
              (fun x' v' ψ => κ x' ((hs m hma.le).topFirst hS hc).1 v' ψ = γ₀) (L 0 1 2) x.1.1
              y.1.1
          (∀ x y k, k < 0 → φ x y k = 0) ∧
          (∀ x y k, φ x y k ≠ 0 →
            deg D' y.1 - deg D x.1 = R (k₀ + e * ((i : ℤ) - m)) + 2 * k) ∧
          (∀ v, levelDifferential (spinCount D' t' (J 0 2)) Flavour.infinity.levels
              (levelMap φ Flavour.infinity.levels v) =
            levelMap φ Flavour.infinity.levels
              (levelDifferential (spinCount D t (J 0 1)) Flavour.infinity.levels v)) ∧
          ∀ v', levelDifferential (spinCount D' t' (J 0 2)) Flavour.infinity.levels v' = 0 →
            ∃ v, levelDifferential (spinCount D t (J 0 1)) Flavour.infinity.levels v = 0 ∧
              levelMap φ Flavour.infinity.levels v - v' ∈
                LinearMap.range (levelDifferential (spinCount D' t' (J 0 2))
                  Flavour.infinity.levels) := by
  classical
  -- the ends at every turn ride with the given property
  have hX₁ : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ =>
      ∀ c : Bool, cond c (X J L) (∀ i, 0 < i → i < a → MinusTriangle.LevelEnds
          ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
        ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
            ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2) (pushPoint (S := S) F w a i)
            (J 0 1) (J 1 2) (J 0 2)
        (L 0 1 2)) :=
    holdsForGenericPaths_families_forall fun c => by
      cases c
      · exact holdsForGenericPaths_levelEnds_pushPoints hs hmarked hasPlusTriangleFacts hadm
      · exact hX
  obtain ⟨s', γ₀, hle, hmem⟩ := exists_middleMember H T (hadm m hm₀ hma) hM hN
    (d₀ := d₀ m hma.le) (hs₀ := hs₀) (d₁ := d₁ m hma.le)
    (hs₁ := hs₁) (d₃ := d₃) (hs₃ := hs₃)
    hdeg hinf hd₀ hd₁ hb hcard κ hκ₁ hκ₂ hκ₃ hr hrfin t hX₁
  set D₀ := pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) (d₀ m hma.le) hs₀
    with hD₀
  set D₁ := pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le)
    (d₁ m hma.le) hs₁ with hD₁
  have hg : 0 < D₀.genus := Nat.succ_pos n
  have hg' : 0 < D₁.genus := Nat.succ_pos n
  obtain ⟨k₀, e, hR, hturn⟩ := hout s' γ₀ (by
    obtain ⟨J, L, -, -, -, -, -, -, ⟨x, y, k, hne⟩, -⟩ := hmem (fun _ => True) (fun _ => True)
      (holdsForGenericPath_imp D₀
        (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D₀ hg
          (isAdmissible hM D₀)) fun _ _ => trivial)
      (holdsForGenericPath_imp D₁
        (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D₁ hg'
          (isAdmissible hN D₁)) fun _ _ => trivial)
    obtain ⟨ψ, hsel, -, -⟩ := exists_class_of_selectedLevelCount_ne_zero hne
    exact ⟨x.1, y.1, ψ, x.2, y.2, hsel⟩)
  refine ⟨γ₀, k₀, e, ?_, fun i hi₀ hia => (hturn i hi₀ hia).2, fun P P' hP hP' => ?_⟩
  · obtain ⟨d, hd, -⟩ := hd₀ t
    obtain ⟨d', hd', -⟩ := hd₁ s'
    have h₁ := hle d d' hd hd'
    have h₂ := hC s' d d' hd hd'
    linarith
  have hle' : ∀ i : Fin (a + 1), (i : ℕ) ≤ a := fun i => Nat.lt_succ_iff.1 i.2
  obtain ⟨J, L, hXL, hJO, hp₀, hp₁, hends, hcyc, -, honto⟩ := hmem
    (fun J => P m hma.le J ∧ ∀ i ∈ (Finset.univ : Finset (Fin (a + 1))), P i (hle' i) J)
    (fun J => P' m hma.le J ∧ ∀ i ∈ (Finset.univ : Finset (Fin (a + 1))), P' i (hle' i) J)
    (holdsForGenericPath_finset D₀ (hP m hma.le) (P := fun (i : Fin (a + 1)) J => P i (hle' i) J)
      (fun i => hP i (hle' i)) Finset.univ)
    (holdsForGenericPath_finset D₁ (hP' m hma.le)
      (P := fun (i : Fin (a + 1)) J => P' i (hle' i) J) (fun i => hP' i (hle' i)) Finset.univ)
  refine ⟨J, L, hXL true, hJO, hcyc, fun i hia =>
    ⟨hp₀.2 ⟨i, Nat.lt_succ_of_le hia⟩ (Finset.mem_univ _),
      hp₁.2 ⟨i, Nat.lt_succ_of_le hia⟩ (Finset.mem_univ _)⟩, fun i hi₀ hia => ?_⟩
  have hi' := hXL false i hi₀ hia
  obtain ⟨houtc, hdegc⟩ := hturn i hi₀ hia
  refine ⟨hi', ?_⟩
  intro D D' t' φ
  have hcurve := fun k => Diag.isCurveFamily_of_isSmoothEmbedding
    ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve_isSmoothEmbedding k)
    ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve_disjoint k)
  have hx₀₁ := (hs m hma.le).crosses 0 1 (by decide)
  have hx₁₂ := (hs m hma.le).crosses 1 2 (by decide)
  have hx₀₂ := (hs m hma.le).crosses 0 2 (by decide)
  have hneg : ∀ x y k, k < 0 → φ x y k = 0 := fun x y k hk =>
    selectedLevelCount_eq_zero_of_neg (hcurve 0) (hcurve 1) (hcurve 2) hx₀₁ hx₁₂ hx₀₂ hi'
      (fun x y v ψ => κ x y v ψ = γ₀) x.1 ((hs m hma.le).topFirst hS hc) y.1 hk
  refine ⟨hneg, fun x y k hne => ?_, ?_⟩
  · obtain ⟨ψ, hsel, hμ, hk⟩ := exists_class_of_selectedLevelCount_ne_zero hne
    exact hdegc x y ψ k hsel hμ hk
  -- the member at the chosen basepoint is a chain map
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
  have : Finite D₁.Generator := AnalyticBridge.finite_generator D₁
  have : Finite (Gen ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
      ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)) :=
    AnalyticBridge.finite_generator D₀
  have : Finite (Gen ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
      ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) :=
    AnalyticBridge.finite_generator D₁
  have : Finite (Gen ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
      ((TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)) :=
    ((TriangleFrame.quadruple (hs m hma.le) hS hc).pair 1 2 (by decide)).finite_generator
  obtain ⟨Mg, ag, hMg⟩ := hdeg.lifts D₀ t hg
    (hasTorsionChernClass_of_isRationalHomologySphere M.orientation hM t)
  obtain ⟨Mg', ag', hMg'⟩ := hdeg.lifts D₁ s' hg'
    (hasTorsionChernClass_of_isRationalHomologySphere N.orientation hN s')
  have fc := (GradedTower.isGradedBy_levelCount (J 0 1) hMg.1
    (RationalGrading.gradingIndeterminacy_eq_zero hM D₀ hg _)).finite
  have fc' := (GradedTower.isGradedBy_levelCount (J 0 2) hMg'.1
    (RationalGrading.gradingIndeterminacy_eq_zero hN D₁ hg' _)).finite
  let ψ₀ : D₀.Generator → D₁.Generator → ℤ → ZMod 2 := fun x y =>
    selectedLevelCount (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 0)
      (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 1)
      (range ∘ (TriangleFrame.quadruple (hs m hma.le) hS hc).curve 2)
      (pushPoint (S := S) F w a m) (θ := ((hs m hma.le).topFirst hS hc).1)
      (fun x' v' ψ => κ x' ((hs m hma.le).topFirst hS hc).1 v' ψ = γ₀) (L 0 1 2) x.1 y.1
  have ff : ∀ x ∈ D₀.spinGenerators t, ∀ y ∈ D₁.spinGenerators s',
      {k | ψ₀ x y k ≠ 0}.Finite := fun x _ y _ =>
    Set.Subsingleton.finite fun k hk l hl => by
      obtain ⟨ψ, hsel, hμ, hk'⟩ := exists_class_of_selectedLevelCount_ne_zero hk
      obtain ⟨χ, hsel', hμ', hl'⟩ := exists_class_of_selectedLevelCount_ne_zero hl
      have e₁ := hr x y ψ k hμ hk'
      have e₂ := hr x y χ l hμ' hl'
      rw [hsel] at e₁
      rw [hsel'] at e₂
      exact_mod_cast (by linarith : (k : ℚ) = l)
  choose σ hσ hσu using fun x => SpinClass.existsUnique_mem_spinGenerators D₀ x
  choose σ' hσ' hσu' using fun x => SpinClass.existsUnique_mem_spinGenerators D₁ x
  have hcomm := levelMap_infinity_block_comm (levelCount_of_neg D₀ (J 0 1))
    (levelCount_of_neg D₁ (J 0 2)) (ψ := ψ₀) (A := D₀.spinGenerators t)
    (B := D₁.spinGenerators s')
    (fun x y k hk => selectedLevelCount_eq_zero_of_neg (hcurve 0) (hcurve 1) (hcurve 2) hx₀₁
      hx₁₂ hx₀₂ hends (fun x y v ψ => κ x y v ψ = γ₀) x ((hs m hma.le).topFirst hS hc) y hk)
    (fun x y k hk hx => eq_of_levelCount_ne_zero D₀ hx (hσ y) hk ▸ hσ y)
    (fun x y k hk hy => eq_of_levelCount_ne_zero D₁ (hσ' x) hy hk ▸ hσ' x)
    (fun x hx y hy => fc ⟨x, hx⟩ ⟨y, hy⟩) (fun x hx y hy => fc' ⟨x, hx⟩ ⟨y, hy⟩) ff
    (convolve_selectedLevelCount_comm (hcurve 0) (hcurve 1) (hcurve 2) hx₀₁ hx₁₂ hx₀₂ hends
      (fun x y v ψ => κ x y v ψ = γ₀)
      (fun x x' y v φ ψ => iff_of_eq (congrArg (· = γ₀) (hκ₁ x x' y v φ ψ)))
      (fun x y y' v φ ψ => iff_of_eq (congrArg (· = γ₀) (hκ₂ x y y' v φ ψ)))
      (fun x y v' v ψ φ => iff_of_eq (congrArg (· = γ₀) (hκ₃ x y v' v ψ φ)))
      ((hs m hma.le).topFirst hS hc) hcyc)
  have : Finite (D₀.spinGenerators t) := Subtype.finite
  have : Finite (D₁.spinGenerators s') := Subtype.finite
  exact onto_comm_at_pushPoint h ha hma.le hia.le hεw (hs m hma.le) hS hc
    ⟨A₁, B₁, ι₁, d₁ m hma.le⟩ hN hends hi'
    (fun x : D₀.spinGenerators t => x.1) (fun y : D₁.spinGenerators s' => y.1)
    (fun y y' => SpinClass.joined_of_mem_spinGenerators D₁ y.2 y'.2)
    (fun x₀ y₀ x y ψ ψ' e₀ e₁ => hrel i hi₀ hia x₀.1 x.1 y₀.1 y.1
      (SpinClass.joined_of_mem_spinGenerators D₀ x.2 x₀.2)
      (SpinClass.joined_of_mem_spinGenerators D₁ y₀.2 y.2) ψ ψ' (e₁.trans e₀.symm))
    fc fc' (fun x y => ff x.1 x.2 y.1 y.2) hcomm honto
    (Equiv.subtypeEquivRight (hin i hi₀ hia)) (Equiv.subtypeEquivRight houtc)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
