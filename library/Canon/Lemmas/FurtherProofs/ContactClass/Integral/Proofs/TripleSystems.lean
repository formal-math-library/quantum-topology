/-
Lemmas only: systems of orientations with triangles along a move, and their twists.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.FloerTheory.Invariance.Differences.Proofs.MatchingFromTriangles
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedTriple

/-!
# Systems for the triangles of a move

In a triple whose last family consists of combinations of the middle one some systems of the three
pairs carry a system for all tamed triangles, the middle one being given on the paths of the data.
Twisted by any homomorphism of maps to the circle, the systems of the outer pairs still carry one
with the same middle system.

## Main definitions

* `FurtherProofs.ContactClass.HasTamedTriangles`: systems with a system for all tamed triangles.
* `FurtherProofs.ContactClass.IsTamedExtension A õ o`: a system that extends `o` to tamed paths.

## Main results

* `FurtherProofs.ContactClass.exists_hasTamedTriangles`: the first systems.
* `FurtherProofs.ContactClass.HasTamedTriangles.exists_triangleOrientation`: systems for data.
* `FurtherProofs.ContactClass.HasTamedTriangles.exists_twist`: their twists.
-/

open Set Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerAnalysis.Isotopy FloerTheory
  FloerTheory.Differences
open FarFloer.ContactIndependence (TriangleOrientation triangleFamilies)
open FarFloer.Signs (IsTamedTriangleFamily offTriple offTriple_subset restrictPaths restrictTriangle
  twistTriangle)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- The system `õ` for tamed paths has the signs of the system `o` at the paths of data. -/
def IsTamedExtension {P : PointedDiagram} (A : AnalyticData P) (õ : TamedOrientations P)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.lower)) (torus (range ∘ P.upper))) :
    Prop :=
  ∀ ⦃x y : P.Generator⦄ (φ : Cls P.lower P.upper x y)
    (J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d))
    (r : StripRep P.d (SymmetricProductSpace P.Surface P.d)) (b : StripBorder P.d),
    A.IsPath J → r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections P.d) (stripTargets P.d) (stripForms P.d) →
      õ.sign φ J r b = o.sign φ J r b

variable {D : MultiDiagram 3}

/-- Three systems of orientations of the pairs carry a system for all tamed triangles. -/
def HasTamedTriangles (oab : TamedOrientations (D.pair 0 1 (by decide)))
    (obc : TamedOrientations (D.pair 1 2 (by decide)))
    (oac : TamedOrientations (D.pair 0 2 (by decide))) : Prop :=
  ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1)) Jab →
    IsTamedPath (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2)) Jbc →
    IsTamedPath (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 2)) Jac →
    ∃ G₀, Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac
      {K | IsTamedTriangleFamily (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
        (torus (range ∘ D.curve 2)) K} G₀)

/-- **Systems for data.**  Systems with tamed triangles have a system for the triangles of data. -/
theorem HasTamedTriangles.exists_triangleOrientation {Δ : MultiAnalyticData D}
    {oab : TamedOrientations (D.pair 0 1 (by decide))}
    {obc : TamedOrientations (D.pair 1 2 (by decide))}
    {oac : TamedOrientations (D.pair 0 2 (by decide))} (h : HasTamedTriangles oab obc oac)
    {o : CoherentOrientation {J : D.PathOn | (Δ.pairData 0 1 (by decide)).IsPath J}
      (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))}
    {p : CoherentOrientation {J : D.PathOn | (Δ.pairData 1 2 (by decide)).IsPath J}
      (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))}
    {q : CoherentOrientation {J : D.PathOn | (Δ.pairData 0 2 (by decide)).IsPath J}
      (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 2))}
    (ho : IsTamedExtension (Δ.pairData 0 1 (by decide)) oab o)
    (hp : IsTamedExtension (Δ.pairData 1 2 (by decide)) obc p)
    (hq : IsTamedExtension (Δ.pairData 0 2 (by decide)) oac q)
    {Jab Jbc Jac : D.PathOn} (ha : (Δ.pairData 0 1 (by decide)).IsPath Jab)
    (hb : (Δ.pairData 1 2 (by decide)).IsPath Jbc) (hc : (Δ.pairData 0 2 (by decide)).IsPath Jac) :
    Nonempty (TriangleOrientation o p q Jab Jbc Jac (triangleFamilies (range ∘ D.curve 0)
      (range ∘ D.curve 1) (range ∘ D.curve 2) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac) ∅) := by
  have t₁ := fun P (h : (Δ.pairData 0 1 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have t₂ := fun P (h : (Δ.pairData 1 2 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have t₃ := fun P (h : (Δ.pairData 0 2 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  obtain ⟨G₀, ⟨τ⟩⟩ := h _ _ _ (t₁ _ ha) (t₂ _ hb) (t₃ _ hc)
  have hsmooth : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  exact ⟨(twistTriangle (oab' := o) (obc' := p) (oac' := q) (restrictTriangle τ t₁ t₂ t₃)
    (fun _ _ _ _ => 1) (χab := fun _ _ _ => 1) (χbc := fun _ _ _ => 1) (χac := fun _ _ _ => 1)
    (fun _ _ φ J r hJ hr b hb => by simp [← ho φ J r b hJ hr hb, restrictPaths])
    (fun _ _ φ J r hJ hr b hb => by simp [← hp φ J r b hJ hr hb, restrictPaths])
    (fun _ _ φ J r hJ hr b hb => by simp [← hq φ J r b hJ hr hb, restrictPaths])
    (by simp) (by simp) (by simp)).restrict (fun K ⟨_, hK⟩ =>
      FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve 0)
        (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) (hsmooth 0) (hsmooth 1) (hsmooth 2) hK)
    fun _ h => h.elim⟩

/-- A family of a multi-diagram is a family of circles on its pairs. -/
theorem isDiagramFamily_curve {i j : Fin 3} (h : i ≠ j) (l : Fin 3) :
    IsDiagramFamily (D.pair i j h) (D.curve l) :=
  ⟨D.curve_isSmoothEmbedding l, D.curve_disjoint l, fun m => D.w_notMem m l, D.component l⟩

/-- **The systems of a move**, the first one given, and the middle one on the paths of data. -/
theorem exists_hasTamedTriangles [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1) {Δ : MultiAnalyticData D}
    (hspan : ∀ i, ∃ n : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree
          (u.comp ⟨D.curve 2 i, (D.curve_isSmoothEmbedding 2 i).isEmbedding.continuous⟩) =
        ∑ k, n k * Circle.degree
          (u.comp ⟨D.curve 1 k, (D.curve_isSmoothEmbedding 1 k).isEmbedding.continuous⟩))
    (hjoined : ∀ y y' : D.Generator 1 2, Nonempty (WhitneyClass (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) y.1 y'.1))
    (oab : TamedOrientations (D.pair 0 1 (by decide)))
    (obc : CoherentOrientation {P : D.PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
      (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))) :
    ∃ (obc₀ : TamedOrientations (D.pair 1 2 (by decide)))
      (oac : TamedOrientations (D.pair 0 2 (by decide))), HasTamedTriangles oab obc₀ oac ∧
      ∀ P, (Δ.pairData 1 2 (by decide)).IsPath P → ∀ ⦃x y : D.Generator 1 2⦄
        (φ : Cls (D.curve 1) (D.curve 2) x y) (O), obc₀.diskSign P φ O = obc.diskSign P φ O := by
  obtain ⟨o₀, obc₀, q₀, ho, hobc, hbase⟩ := exists_baseTriple_of_data
    (D := D.pair 0 1 (by decide)) hk (isDiagramFamily_curve (by decide) 2)
    (D.transverse 1 2 (by decide)) (D.transverse 0 2 (by decide))
    (D.no_triple_point 0 1 2 (by decide) (by decide) (by decide)) hspan hjoined oab
    (A := Δ.pairData 1 2 (by decide)) obc
  refine ⟨obc₀, q₀, fun Jab Jbc Jac ha hb hc => ?_, fun P hP => hobc hP⟩
  obtain ⟨G, ⟨τ⟩⟩ := hbase Jab Jbc Jac ha hb hc
  exact ⟨G, ⟨twistTriangle τ (fun _ _ _ _ => 1) (χab := fun _ _ _ => 1) (χbc := fun _ _ _ => 1)
    (χac := fun _ _ _ => 1)
    (fun _ _ φ J r hJ hr b hb => by simpa using (ho φ J r hJ hr b hb).symm)
    (fun _ _ φ J r hJ hr b hb => by simp) (fun _ _ φ J r hJ hr b hb => by simp)
    (by simp) (by simp) (by simp)⟩⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Twists of the outer systems** carry triangles with the same middle system. -/
theorem HasTamedTriangles.exists_twist (o : Manifold.Orientation (𝓡 3) M) (hk : D.k = 1)
    {H₁ H₂ : Set M} {ι : D.Surface → M} (hι : Topology.IsEmbedding ι) (hrange : range ι = H₁ ∩ H₂)
    {g : ℕ} (e : g + D.k - 1 = D.d) {w : Fin D.k → M}
    (hD : IsPointedHeegaardDiagram g D.k H₁ H₂ (fun i => ι ∘ D.curve 0 (Fin.cast e i))
      (fun i => ι ∘ D.curve 1 (Fin.cast e i)) w)
    {oab : TamedOrientations (D.pair 0 1 (by decide))}
    {obc : TamedOrientations (D.pair 1 2 (by decide))}
    {oac : TamedOrientations (D.pair 0 2 (by decide))} (h : HasTamedTriangles oab obc oac)
    (S : Set (D.Generator 0 1)) (S' : Set (D.Generator 0 2)) (δ : C(M, Circle) →* ℤˣ) :
    ∃ (oab' : TamedOrientations (D.pair 0 1 (by decide)))
      (oac' : TamedOrientations (D.pair 0 2 (by decide))),
      HasTamedDifference ⟨D.pair 0 1 (by decide), H₁, H₂, ι, S⟩ oab oab' δ ∧
      HasTamedDifference ⟨D.pair 0 2 (by decide), H₁, H₂, ι, S'⟩ oac oac' δ ∧
      HasTamedTriangles oab' obc oac' := by
  have hcl : ∀ a i, IsClosed (range (D.curve a i)) := fun a i =>
    (isCompact_range (D.curve_isSmoothEmbedding a i).isEmbedding.continuous).isClosed
  have := hι.t2Space
  have := D.isOfType.compactSpace
  obtain ⟨G, hG, hG1, hGab, hGac, hGbc⟩ := exists_tripleSign_of_eq (a := D.curve 0)
    (b := D.curve 1) (c := D.curve 2) o hk e hι hrange hD (hcl 0) (hcl 1) (hcl 2)
    (FloerAnalysis.finite_curves_inter (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 2)
      (D.transverse 0 2 (by decide))) δ
  obtain ⟨o', q', ho, hq, hO⟩ := exists_twisted_triangleSystem (D.isCurveFamily_curve 0)
    (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) (D.transverse 0 1 (by decide))
    (D.transverse 0 2 (by decide)) G hG hG1 hGbc oab obc oac
  exact ⟨o', q', hasTamedDifference_of_sign (P := ⟨D.pair 0 1 (by decide), H₁, H₂, ι, S⟩)
      (offTriple_subset (a := range ∘ D.curve 0) (b := range ∘ D.curve 1)
        (c := range ∘ D.curve 2)).1 G hGab ho,
    hasTamedDifference_of_sign (P := ⟨D.pair 0 2 (by decide), H₁, H₂, ι, S'⟩)
      (offTriple_subset (a := range ∘ D.curve 0) (b := range ∘ D.curve 1)
        (c := range ∘ D.curve 2)).2.2 G hGac hq,
    fun Jab Jbc Jac ha hb hc => (h Jab Jbc Jac ha hb hc).imp fun G₀ h => hO _ _ _ _ _ h⟩

end FurtherProofs.ContactClass

end
