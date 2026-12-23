import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.OddScalar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedBlock
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep

/-!
# One turn with signs

At a marked basepoint of a quadruple the pairs of the lower circles with the meridian and the
middle family are diagrams of two manifolds, and systems of orientations of the pairs are systems
of these diagrams.  So where every selection of the triangles with the first top has a signed
lift, a selection that raises the degree by `r + 2 n` between two structures gives integral
coefficients of a chain map between them that reduce to its counts.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_signedCoefficients_of_selection`:
  the coefficients of one turn.
-/

open scoped Manifold ContDiff Topology

open Set Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.FlavourLevels FloerAnalysis.BasepointChange FloerAnalysis.MinusTriangle
  FloerTheory.TriangleLevels

open FloerAnalysis.Degeneration (Gen)

open AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {h : F.IsSmall Q K circ lo hi ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Δ : MultiAnalyticData (F.quadruple h hS hc)} {M N : BordismB.ClosedOrientedManifold 3}

omit [CompactSpace S] in
/-- **The signed coefficients of one turn.** -/
theorem exists_signedCoefficients_of_selection
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) {p : S} {hp : p ∈ Δ.marked}
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    {d₀ : IsComplexHeegaardDiagram M.orientation (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 1 k) (fun _ => ι₀ p) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram N.orientation (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (F.quadruple h hS hc).curve 2 k) (fun _ => ι₁ p) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 2) → ∀ z, u z = u 0}
    {θ : (F.quadruple h hS hc).Generator 1 2}
    (or : (pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀).Orientations)
    (or' : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁).Orientations)
    {Jab Jbc Jac : (F.quadruple h hS hc).PathOn} {L : (F.quadruple h hS hc).FamilyOn}
    (hends : LevelEnds ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)
      ((F.quadruple h hS hc).curve 2) p Jab Jbc Jac L)
    (hsel : HasSignedSelections (F.quadruple h hS hc) (i := 0) (j := 1) (l := 2) p θ
      (𝒥ab := {J | (Δ.pairData 0 1 (by decide)).IsPath J})
      (𝒥ac := {J | (Δ.pairData 0 2 (by decide)).IsPath J}) or or' Jab Jac L)
    (P : ∀ x y v : SymmetricProductSpace S (t + 1),
      TriangleClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) x y v → Prop)
    (hP₁ : ∀ (x x' : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1))
      (y : Gen (S := S) ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2))
      (v : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2))
      (φ : WhitneyClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1)) x.1 x'.1)
      (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), P _ _ _ (spliceFirst φ ψ) ↔ P _ _ _ ψ)
    (hP₂ : ∀ (x : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1))
      (y y' : Gen (S := S) ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2))
      (v : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2))
      (φ : WhitneyClass (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) y.1 y'.1)
      (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), P _ _ _ (spliceSecond φ ψ) ↔ P _ _ _ ψ)
    (hP₃ : ∀ (x : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1))
      (y : Gen (S := S) ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2))
      (v' v : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2))
      (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
      (φ : WhitneyClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) v'.1 v.1),
      P _ _ _ (spliceThird ψ φ) ↔ P _ _ _ ψ)
    {s : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {s' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {r : ℚ}
    (hr : ∀ (x : (pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀).spinGenerators s)
      (y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁).spinGenerators s')
      (ψ : TriangleClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) x.1.1 θ.1 y.1.1) (m : ℤ),
      P _ _ _ ψ →
      IsTriangleIndex (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2) ψ 0 →
      IsTriangleMultiplicity (S := (F.quadruple h hS hc).Surface) p ψ m →
      deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁) y.1 -
        deg (pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀) x.1 = r + 2 * m)
    : ∃ f : (pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀).spinGenerators s →
        (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁).spinGenerators s' → ℤ → ℤ,
      (∀ x y n, n < 0 → f x y n = 0) ∧
      (∀ x y n, f x y n ≠ 0 → deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁) y.1 -
        deg (pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀) x.1 = r + 2 * n) ∧
      (∀ v, levelDifferential (integralCoefficients or' Jac ((pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁).spinGenerators s'))
          Flavour.infinity.levels (levelMap f Flavour.infinity.levels v) =
        levelMap f Flavour.infinity.levels (levelDifferential
          (integralCoefficients or Jab ((pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀).spinGenerators s))
          Flavour.infinity.levels v)) ∧
      mapTwo f = fun x y => selectedLevelCount (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2)
        p (θ := θ.1) (fun x' v' ψ => P x' θ.1 v' ψ) L x.1.1 y.1.1 := by
  obtain ⟨f, hneg, hsupp, hcast, hcomm⟩ := hsel P hP₁ hP₂ hP₃
  have hoff : ∀ (i j : Fin 4), (∀ k, p ∉ range ((F.quadruple h hS hc).curve i k)) →
      (∀ k, p ∉ range ((F.quadruple h hS hc).curve j k)) →
      p ∈ offCurves (range ∘ (F.quadruple h hS hc).curve i)
        (range ∘ (F.quadruple h hS hc).curve j) := fun i j hi hj => by
    rintro (hm | hm) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exacts [hi k hk, hj k hk]
  have hd : ∀ x ∈ (pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀).spinGenerators s, ∀ y ∈ (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁).spinGenerators s', ∀ n, f x y n ≠ 0 →
      deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hp d₁ hs₁) y - deg (pairDiagramAt Δ 1 zero_ne_one hp d₀ hs₀) x = r + 2 * n := fun x hx y hy n hne => by
    obtain ⟨ψ, hψ, hμ, hn⟩ := hsupp x y n hne
    exact hr ⟨x, hx⟩ ⟨y, hy⟩ ψ n hψ hμ hn
  exact ⟨fun x y => f x.1 y.1, fun x y => hneg x.1 y.1, fun x y => hd x.1 x.2 y.1 y.2,
    comm_infinity_of_coefficients hM hN hdeg (Nat.succ_pos t) (Nat.succ_pos t) or or'
      (hoff 0 1 (fun k => (hends.off k).1) fun k => (hends.off k).2.1)
      (hoff 0 2 (fun k => (hends.off k).1) fun k => (hends.off k).2.2)
      hends.nonneg_ab hends.finite_ab hends.nonneg_ac hends.finite_ac hneg hd hcomm,
    funext fun x => funext fun y => funext fun n => hcast x.1 y.1 n⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
