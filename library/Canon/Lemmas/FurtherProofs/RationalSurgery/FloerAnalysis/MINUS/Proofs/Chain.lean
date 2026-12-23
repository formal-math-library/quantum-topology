/-
The minus complexes of any two diagrams of isotopic knots correspond, given the single moves.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.GenusZero
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.KnotTransport
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.OneGenerator
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.RigidKnotDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.SphereKnotDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation

/-!
# From single moves to isotopic knots

A diagram with analytic data and circles is a doubly pointed diagram of its knot, and so of every
isotopic knot.  Admissible diagrams of one knot are joined by admissible moves, so the invariance
of the minus complex under one move gives that under isotopy of the knot.  A diagram without
circles is replaced by one of genus one with one generator, which has the same complex.

The invariance under a move, the genericity of good paths and the connectedness of diagrams enter
as the hypotheses `MoveInputs`.

## Main definitions

* `FloerAnalysis.MinusLaws.MoveInputs`: what is needed of moves and paths.
* `FloerAnalysis.MinusLaws.IsGoodPath`: the paths used for a diagram with analytic data.

## Main results

* `FloerAnalysis.MinusLaws.MoveInputs.holdsForGenericPath_isGoodPath`.
* `FloerAnalysis.MinusLaws.MoveInputs.isMinusComplex`.
* `FloerAnalysis.MinusLaws.MoveInputs.areMinusEquivalent`.
-/

open Set
open scoped Manifold ContDiff
open Metric (sphere)
open HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws

open _root_.FloerAnalysis _root_.FloerAnalysis.MinusLaws
open FurtherProofs.RationalSurgery

/-- `P` is a doubly pointed diagram of a knot in the three-sphere. -/
@[reducible] def IsDoublyPointedDiagramOf (P : DoublyPointed)
    (K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  P.D.IsKnotDiagramOf (Manifold.sphereOrientation 3) (fun _ => P.z) K

/-- The facts about moves, paths and diagrams of knots from which invariance follows, for a
property `Valid` of doubly pointed diagrams and a class `Good` of paths. -/
structure MoveInputs (Valid : DoublyPointed → Prop)
    (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop) : Prop where
  /-- Diagrams of knots are valid. -/
  valid : ∀ P K, IsDoublyPointedDiagramOf P K → Valid P
  /-- Moves keep validity. -/
  keep : ∀ P Q, Valid P → DoublyPointed.IsMove P Q → Valid Q
  /-- Good paths are generic. -/
  generic : ∀ P, Valid P → ∀ A : AnalyticData P.D, A.HoldsForGenericPath (Good P A)
  /-- Good paths of a diagram of a knot give minus complexes. -/
  complex : ∀ (D : SphereDiagram) (hd : 0 < D.genus + 1 - 1) (z : D.Surface) (K),
    IsDiagramOfKnot D z K →
    ∀ J, Good (DoublyPointed.ofAnalytic D hd z) (AnalyticBridge.data D hd) J →
      IsMinusComplex D z J
  /-- Good paths of a diagram of a knot with any data have gradings. -/
  gradings : ∀ P K, IsDoublyPointedDiagramOf P K → ∀ (A : AnalyticData P.D) J, Good P A J →
    ∃ M L, P.IsKnotGrading J M L
  /-- Change of data and of the path. -/
  refl : ∀ P, Valid P → ∀ A A' J J', Good P A J → Good P A' J' → P.AreCorresponding J P J'
  /-- One move. -/
  move : ∀ P Q, Valid P → Valid Q → DoublyPointed.IsMove P Q → ∀ A A' J J', Good P A J →
    Good Q A' J' → P.AreCorresponding J Q J'
  /-- Admissible diagrams of a knot are joined by admissible moves. -/
  joined : ∀ K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    K.IsNullHomologous →
    ∀ (D D' : PointedDiagram) (z : Fin D.k → D.Surface) (z' : Fin D'.k → D'.Surface),
      D.k = 1 → D'.k = 1 → D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
        D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K →
          D.IsAdmissible → D'.IsAdmissible →
            D.AreJoinedByAdmissibleMoves (Set.range z) D' (Set.range z')

/-- The good paths of a diagram with analytic data: every path in genus zero. -/
def IsGoodPath (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)
    (D : SphereDiagram) (z : D.Surface) (J : D.StructurePath) : Prop :=
  ∀ hd : 0 < D.genus + 1 - 1,
    Good (DoublyPointed.ofAnalytic D hd z) (AnalyticBridge.data D hd) J

/-- A diagram without circles of a knot gives a doubly pointed diagram of genus one of the knot
with one generator. -/
theorem exists_doublyPointed_of_genus_eq_zero {D : SphereDiagram} {z : D.Surface}
    {K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsDiagramOfKnot D z K) (hd : D.genus = 0) :
    ∃ P : DoublyPointed, IsDoublyPointedDiagramOf P K ∧ Subsingleton P.D.Generator := by
  have : ConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  suffices key : ∀ {g : ℕ} {H₁ H₂ : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {α β : Fin (g + 1 - 1) → Circle → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {w z : Fin 1 → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}, g = 0 →
      Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z K → range D.inclusion = H₁ ∩ H₂ →
      ∃ (E : PointedDiagram) (z' : Fin E.k → E.Surface), E.k = 1 ∧ E.genus = 1 ∧
        E.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K ∧ E.IsAdmissible ∧
          Subsingleton E.Generator by
    obtain ⟨E, z', hk, -, hK, -, hsub⟩ := key hd h D.isDiagram.complexStructure.range_eq
    have hm : 0 < E.k := hk ▸ one_pos
    refine ⟨⟨E, ⟨0, hm⟩, hk, z' ⟨0, hm⟩⟩, ?_, hsub⟩
    rwa [IsDoublyPointedDiagramOf, show (fun _ => z' ⟨0, hm⟩) = z' from
      funext fun i => congrArg z' (Fin.ext (by omega))]
  intro g H₁ H₂ α β w z hg hK hr
  subst hg
  have hw : w = ![w 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hz : z = ![z 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [hw, hz] at hK
  exact Grid.exists_isKnotDiagramOf_genus_one _ hK D.isDiagram.complexStructure.contMDiff
    D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.injective_mfderiv hr

namespace MoveInputs

variable {Valid : DoublyPointed → Prop}
  {Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop} (I : MoveInputs Valid Good)
  {K K₁ K₂ : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

include I

/-- The good paths of a diagram of a knot are generic. -/
theorem holdsForGenericPath_isGoodPath {D : SphereDiagram} {z : D.Surface}
    (h : IsDiagramOfKnot D z K) : D.HoldsForGenericPath (IsGoodPath Good D z) := by
  by_cases hd : 0 < D.genus + 1 - 1
  · have hv : Valid (DoublyPointed.ofAnalytic D hd z) :=
      I.valid _ K (AnalyticBridge.isKnotDiagramOf_pointed D hd h)
    obtain ⟨U, hU, hjU, G, hG, hdense, hP⟩ :=
      AnalyticBridge.holdsForGenericPath_of_data D hd (I.generic _ hv (AnalyticBridge.data D hd))
    exact ⟨U, hU, hjU, G, hG, hdense, fun J hJ _ => hP J hJ⟩
  · exact ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ, fun J _ h => absurd h hd⟩

/-- A good path of a diagram of a knot gives a minus complex. -/
theorem isMinusComplex {D : SphereDiagram} {z : D.Surface} (h : IsDiagramOfKnot D z K)
    {J : D.StructurePath} (hJ : IsGoodPath Good D z J) : IsMinusComplex D z J := by
  by_cases hd : 0 < D.genus + 1 - 1
  · exact I.complex D hd z K h J (hJ hd)
  · exact isMinusComplex_of_genus_eq_zero D (by omega) z J

/-- Diagrams of one knot have corresponding complexes for good paths. -/
theorem areCorresponding {P Q : DoublyPointed} (hP : IsDoublyPointedDiagramOf P K)
    (hQ : IsDoublyPointedDiagramOf Q K) {A : AnalyticData P.D} {A' : AnalyticData Q.D}
    {J : P.Path} {J' : Q.Path} (hJ : Good P A J) (hJ' : Good Q A' J') :
    P.AreCorresponding J Q J' := by
  have : SimplyConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hrange : ∀ R : DoublyPointed, range (fun _ : Fin R.D.k => R.z) = {R.z} := fun R =>
    have : Nonempty (Fin R.D.k) := ⟨R.m⟩
    range_const
  obtain ⟨-, hsteps⟩ := I.joined K (Diag.isNullHomologous_of_simplyConnectedSpace K) P.D Q.D _ _
    P.k_eq_one Q.k_eq_one hP hQ (Diag.isRigid_of_isKnotDiagramOf_sphere K _ _ hP).isAdmissible
    (Diag.isRigid_of_isKnotDiagramOf_sphere K _ _ hQ).isAdmissible
  rw [hrange P, hrange Q] at hsteps
  exact (DoublyPointed.areCorresponding_of_joined Valid Good I.keep
    (fun R _ => Diag.nonempty_analyticData R.D)
    (fun R hR B => Grid.exists_of_holdsForGenericPath B.toNearlySymmetricData (I.generic R hR B))
    I.refl I.move (I.valid P K hP)
    (Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hsteps)).2 A A' J J' hJ hJ'

/-- A diagram of a knot with analytic data gives a doubly pointed diagram of the knot and a good
path on it whose complex is that of the diagram. -/
theorem exists_doublyPointed {D : SphereDiagram} {z : D.Surface} (h : IsDiagramOfKnot D z K)
    {J : D.StructurePath} (hJ : IsGoodPath Good D z J) :
    ∃ (P : DoublyPointed) (A : AnalyticData P.D) (J' : P.Path),
      IsDoublyPointedDiagramOf P K ∧ Good P A J' ∧
      ∀ (Q : DoublyPointed) (J'' : Q.Path), P.AreCorresponding J' Q J'' →
        ∀ M L M'' L'', IsKnotGrading D z J M L → Q.IsKnotGrading J'' M'' L'' →
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
            (maslovPiece M) (alexanderLevel id L) (knotDifferential D J)
            (maslovPiece M'') (alexanderLevel id L'') (Q.differential J'') := by
  by_cases hd : 0 < D.genus + 1 - 1
  · refine ⟨DoublyPointed.ofAnalytic D hd z, AnalyticBridge.data D hd, J,
      AnalyticBridge.isKnotDiagramOf_pointed D hd h, hJ hd, fun Q J'' hc M L M'' L'' hM hQ => ?_⟩
    exact hc.equivalent M L M'' L'' hM hQ
  · obtain ⟨P, hP, hsub⟩ := exists_doublyPointed_of_genus_eq_zero h (by omega)
    obtain ⟨A⟩ := Diag.nonempty_analyticData P.D
    obtain ⟨J', hJ'⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
      (I.generic P (I.valid P K hP) A)
    refine ⟨P, A, J', hP, hJ', fun Q J'' hc M L M'' L'' hM hQ => ?_⟩
    obtain ⟨M', L', hM'⟩ := hc.gradings.2 ⟨M'', L'', hQ⟩
    have : Subsingleton D.Generator := by
      have key : ∀ {d : ℕ} (a b : Fin d → Set D.Surface), d = 0 →
          Subsingleton ↥(torus a ∩ torus b) := by
        rintro _ a b rfl
        obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
        exact ⟨fun x y => (hU.uniq x).trans (hU.uniq y).symm⟩
      exact key _ _ (by omega)
    exact (filteredHomotopyEquivalent_of_subsingleton hM hM').trans
      (hc.equivalent M' L' M'' L'' hM' hQ)

/-- **Invariance under isotopy of the knot, from single moves.**  Good paths of diagrams of
isotopic knots have equivalent minus complexes. -/
theorem areMinusEquivalent (hK₁ : K.IsotopicB K₁) (hK₂ : K.IsotopicB K₂) {D₁ D₂ : SphereDiagram}
    {z₁ : D₁.Surface} {z₂ : D₂.Surface} (h₁ : IsDiagramOfKnot D₁ z₁ K₁)
    (h₂ : IsDiagramOfKnot D₂ z₂ K₂) {J₁ : D₁.StructurePath} {J₂ : D₂.StructurePath}
    (hJ₁ : IsGoodPath Good D₁ z₁ J₁) (hJ₂ : IsGoodPath Good D₂ z₂ J₂) :
    AreMinusEquivalent D₁ z₁ J₁ D₂ z₂ J₂ := by
  obtain ⟨P₁, A₁, I₁, hP₁, hI₁, he₁⟩ := I.exists_doublyPointed h₁ hJ₁
  obtain ⟨P₂, A₂, I₂, hP₂, hI₂, he₂⟩ := I.exists_doublyPointed h₂ hJ₂
  have hc := I.areCorresponding (PointedDiagram.IsKnotDiagramOf.of_isotopicB hP₁
    hK₁.symm) (PointedDiagram.IsKnotDiagramOf.of_isotopicB hP₂ hK₂.symm) hI₁ hI₂
  intro M₁ L₁ M₂ L₂ hM₁ hM₂
  obtain ⟨M, L, hM⟩ := I.gradings P₂ K₂ hP₂ A₂ I₂ hI₂
  exact (he₁ P₂ I₂ hc M₁ L₁ M L hM₁ hM).trans
    (he₂ P₂ I₂ (I.refl P₂ (I.valid P₂ K₂ hP₂) A₂ A₂ I₂ I₂ hI₂ hI₂) M₂ L₂ M L hM₂ hM).symm

end MoveInputs

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws
