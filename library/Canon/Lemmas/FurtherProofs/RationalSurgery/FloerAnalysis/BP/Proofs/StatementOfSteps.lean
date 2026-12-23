/-
The theorem on extra pairs of basepoints from the steps on moves, counts and splitting.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.FingerChartExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.ReducesPairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.SidedFingerDoubles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.SphereClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.SphereKnotDiagram

/-!
# Extra pairs of basepoints, from the steps

The induction on the pairs of basepoints, with the class of arc placed diagrams of the knot and
its reduction, needs the invariance under single moves, the connectedness of doubly pointed
diagrams by admissible moves, the counts in nice diagrams and the surface moves that split off
a pair.

## Main results

* `FloerAnalysis.BP.knotsConnected_of_moves_connect`: connectedness, for knots in the sphere.
* `FloerAnalysis.BP.countsAsNice_of_counts`: polygons count, from the step on nice diagrams.
* `FloerAnalysis.BP.exists_equivalent_tensor_vPower_of_inputs`: the theorem from these inputs.
-/

open Set Relation Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open GridConcordance _root_.HeegaardFloer

/-- The surface moves that split a pair off a diagram: after one stabilisation plain moves lead
to a free stabilisation of a diagram with one basepoint fewer. -/
def SplitsPair : Prop :=
  ∀ (D : PointedDiagram) (Z : Set D.Surface), IsFurtherPoints D Z →
    HasPointEach D.lower Z → HasPointEach D.upper Z → 2 ≤ D.k →
    ∀ (m : Fin D.k) {u v : D.Surface}, u ∈ Z → v ∈ Z → u ≠ v →
    u ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m) →
    v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m) →
    ∃ (D₁ : PointedDiagram) (Z₁ : Set D₁.Surface),
      PointedDiagram.IsStabilisation D Z D₁ Z₁ ∧
        ∃ (E : PointedDiagram) (Z' : Set E.Surface) (q : E.Surface) (χ : ℂ → E.Surface)
          (O : Set ℂ) (h : IsFreeDisc E Z' q χ O),
          q ∈ Z' ∧ IsFurtherPoints E Z' ∧ E.k + 1 = D.k ∧
            ReflTransGen PlainStep ⟨D₁, Z₁⟩ ⟨h.stabilised, newPoints χ Z' q⟩

/-- Knots in the three-sphere are null-homologous, so their admissible doubly pointed diagrams
are joined by admissible moves. -/
theorem knotsConnected_of_moves_connect
    (h : ∀ (K : Knot.Link (𝓡 3) ThreeSphere 1), K.IsNullHomologous →
      (∃ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 ∧
        D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K ∧ D.IsAdmissible) ∧
      ∀ (D D' : PointedDiagram) (z : Fin D.k → D.Surface) (z' : Fin D'.k → D'.Surface),
        D.k = 1 → D'.k = 1 → D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
          D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K →
          D.IsAdmissible → D'.IsAdmissible →
            D.AreJoinedByAdmissibleMoves (range z) D' (range z')) : KnotsConnected := by
  have : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact fun K => (h K (Diag.isNullHomologous_of_simplyConnectedSpace K)).2

/-- The polygons of a nice diagram count the discs, from the step on counts in nice diagrams. -/
theorem countsAsNice_of_counts
    (h : ∀ (D : PointedDiagram) (A : AnalyticData D),
      IsNiceDiagram (Set.univ : Set D.Surface) D.lower D.upper (Set.range D.w) →
      A.HoldsForGenericPath fun J =>
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
        (∀ f, FloerAnalysis.IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f →
            (IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 2 x.1 y.1 f) →
          (¬ (D.genus = 2 ∧ D.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
              x.1 y.1) (_ : FloerAnalysis.IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, FloerAnalysis.IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧
            (IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
            (torus (Set.range ∘ D.upper)) x.1 y.1 φ = ∅))
    (E : PointedDiagram) (hE : IsNiceForW E) (A : AnalyticData E) :
    A.HoldsForGenericPath (CountsAsNice E) := by
  obtain ⟨G, hG, hdense, hP⟩ := h E A hE
  exact ⟨G, hG, hdense, fun J hJ x y φ hfree hind =>
    ⟨fun f hf hpoly => ((hP J hJ x y φ hfree hind).1 f hf hpoly).2,
      (hP J hJ x y φ hfree hind).2⟩⟩

/-- **Adding pairs of basepoints, from the inputs.** -/
theorem exists_equivalent_tensor_vPower_of_inputs (I : MoveInputs) (hknots : KnotsConnected)
    (hcount : ∀ E : PointedDiagram, IsNiceForW E →
      ∀ A : AnalyticData E, A.HoldsForGenericPath (CountsAsNice E))
    (hsplit : SplitsPair) (hentry : DiagramsArcPlaced)
    (hside : ArcPlacedKnotSides) (K : Knot.Link (𝓡 3) ThreeSphere 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (data : AnalyticData D)
    (D' : PointedDiagram) (hk' : D'.k = 1) (z' : Fin D'.k → D'.Surface)
    (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K) (hD' : D'.IsAdmissible)
    (data' : AnalyticData D') :
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ m a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) m a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + m) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e) := by
  obtain ⟨M, L, hM, hclass⟩ := exists_isClassOfKnot hentry hside K
  exact exists_equivalent_tensor_vPower_of_steps I hknots
    (doublesNiceDiagrams_of_counts hcount) K hclass
    (reducesPairs_isArcPlaced (M := M)
      (@fun _ _ _ _ _ h hz _ _ hχ hO _ _ hlt ht ht' hin hG =>
        exists_fingerChart h hz hχ hO hlt ht ht' hin hG) hsplit L)
    D z hK data D' hk' z' hK' hD' data'

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
