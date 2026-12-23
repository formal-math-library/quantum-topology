/-
Exotic pairs of surfaces of positive genus from exotic pairs of discs.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.CommonCollar
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.StackedGenus
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Ball.SmoothObstruction

/-!
# Exotic pairs of surfaces from exotic pairs of discs

Two discs in the four-ball that are topologically isotopic rel boundary continue the same cobordism
from a knot with trivial symmetry group.  If Khovanov homology tells the two surfaces apart, they
are an exotic pair.

## Main results

* `FurtherProofs.ExoticSurfaces.exists_exotic_pair_of_stack`.
-/

open CategoryTheory BarNatan
open scoped Manifold
open AlgebraicTopology ClarkMorrisonWalker Knot Knot.LinkCobordism

noncomputable section

namespace FurtherProofs.ExoticSurfaces

variable {K J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {E : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}

/-- A surface in the ball that is bounded by a knot is connected, so its component reaches the
knot. -/
theorem exists_snd_eq_zero_of_isProperBallSurface {D : LinkCobordism J E} {g : ℕ}
    (hD : IsProperBallSurface J.toSphere D.ballSurface g) (p : D.surface) :
    ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  have := isPreconnected_iff_preconnectedSpace.1 <| HaydenSundberg.isPreconnected_surface
    (isConnected_iff_connectedSpace.2 (Surface.IsOfType.connectedSpace hD.2.2)).isPreconnected
  obtain ⟨ε, hε, hb⟩ := D.bottom'
  exact ⟨⟨(J 0 0, 0), ((hb 0 hε).1 _).2 (J.mem_carrier.2 ⟨0, 0, rfl⟩), le_rfl, zero_le_one⟩,
    PreconnectedSpace.connectedComponent_eq_univ p ▸ Set.mem_univ _, rfl⟩

/-- **An exotic pair of surfaces from an exotic pair of discs.**  Let `W` be a cobordism from a knot
`K` with trivial symmetry group to a knot `J`, of genus `g` and without a component away from `K`.
Two discs bounded by `J` that are topologically isotopic rel boundary continue `W` to surfaces of
genus `g` bounded by `K`.  If Khovanov homology tells these apart, they are topologically but not
smoothly isotopic. -/
theorem exists_exotic_pair_of_stack {g : ℕ} (hK : HasTrivialSymmetryGroup K.toSphere)
    (W : LinkCobordism K J) (hW : ∀ p : W.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0)
    (eW : eulerCharacteristic W.surface = -2 * g) {D D' : LinkCobordism J E}
    (hD : IsProperBallSurface J.toSphere D.ballSurface 0)
    (hD' : IsProperBallSurface J.toSphere D'.ballSurface 0)
    (h : TopologicallyIsotopicRelBoundary D.ballSurface D'.ballSurface)
    (hkh : ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
      (P : DiagramChoice K) (P₀ : DiagramChoice E) (m m' : Movie P.diagram P₀.diagram),
      IsPresentedBy P P₀ (W.stack D) m → IsPresentedBy P P₀ (W.stack D') m' →
        (∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
          m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
        ∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
          -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) :
    ∃ (E : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (C C' : LinkCobordism K E),
      IsProperBallSurface K.toSphere C.orientedBallSurface.1 g ∧
      IsProperBallSurface K.toSphere C'.orientedBallSurface.1 g ∧
      TopologicallyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
      ¬ SmoothlyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
      ¬ SmoothlyIsotopicInBall C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
      Nonempty (DiagramChoice K) ∧ Nonempty (DiagramChoice E) ∧
      ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
        (P : DiagramChoice K) (P₀ : DiagramChoice E),
        (∃ m, IsPresentedBy P P₀ C m) ∧ (∃ m', IsPresentedBy P P₀ C' m') ∧
        ∀ m m', IsPresentedBy P P₀ C m → IsPresentedBy P P₀ C' m' →
          (∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
            m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
          ∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
            -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  have hχ : ∀ {D : LinkCobordism J E}, IsProperBallSurface J.toSphere D.ballSurface 0 →
      IsProperBallSurface K.toSphere (W.stack D).ballSurface g := fun {D} hD =>
    isProperBallSurface_stack W D hW (exists_snd_eq_zero_of_isProperBallSurface hD) eW <|
      (eulerCharacteristic_eq_of_homeomorph D.ballSurfaceHomeomorph).trans
        (eulerCharacteristic_eq_of_isOfType hD.2.2)
  obtain ⟨P⟩ := nonempty_diagramChoice K
  obtain ⟨P₀⟩ := nonempty_diagramChoice E
  obtain ⟨m, hm⟩ := P.exists_presentingMovie P₀ (W.stack D)
  obtain ⟨m', hm'⟩ := P.exists_presentingMovie P₀ (W.stack D')
  let so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool) := fun Z =>
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨hne, hneg⟩ := hkh so P P₀ m m' hm hm'
  obtain ⟨h1, h2⟩ := HaydenSundberg.not_smoothlyIsotopic_of_homologyMap (hχ hD) so hm hm' hne hneg
  exact ⟨E, W.stack D, W.stack D', hχ hD, hχ hD', topologicallyIsotopicRelBoundary_stack W h, h1,
    h2 hK, ⟨P⟩, ⟨P₀⟩, fun so P P₀ => ⟨P.exists_presentingMovie P₀ _, P.exists_presentingMovie P₀ _,
      hkh so P P₀⟩⟩

end FurtherProofs.ExoticSurfaces

end
