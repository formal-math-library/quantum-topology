/-
The 4-manifold of a closed Kirby diagram without its dots is the 2-handlebody of a framed link.
-/
import Canon.Lemmas.Kirby.DrawnSignature
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.ClosedTangle
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoEquivalence
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Equivalence
import Canon.Lemmas.QuantumInvariant.ClosedTangleLink

/-!
# The 4-manifold of a closed Kirby diagram

A closed Kirby diagram without dotted unknots draws a framed link in the 3-sphere.  Its relative
2-handlebodies have the 2-handlebody of this framed link as their total space, up to a point of the
boundary, and the linking matrix of the framed link has the signature of the diagram.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isTwoHandlebody_of_kirbyTangle_eq`: the 2-handlebody.
-/

open CategoryTheory MonoidalCategory Kirby StatementNotions StatementNotions.KirbyReading Set
open CategoryTheory.PROB (Word Presented)
open FurtherNotions.KirbyHandles TangleB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyHandles.Undotted

/-- A diagram without its dots is the diagram of a word in crossings, minima and maxima. -/
theorem exists_diagram_eq_eraseDots {a b : ℕ} (D : KirbyDiagram a b) :
    ∃ f : Word Turn a b, diagram f = eraseDots D := by
  have hcomp {a b c : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram b c}
      (hD : ∃ f : Word Turn a b, diagram f = D) (hE : ∃ f : Word Turn b c, diagram f = E) :
      ∃ f : Word Turn a c, diagram f = D.comp E := by
    obtain ⟨f, rfl⟩ := hD
    obtain ⟨g, rfl⟩ := hE
    exact ⟨f.comp g, rfl⟩
  have htensor {a b c d : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram c d}
      (hD : ∃ f : Word Turn a b, diagram f = D) (hE : ∃ f : Word Turn c d, diagram f = E) :
      ∃ f : Word Turn (a + c) (b + d), diagram f = D.tensor E := by
    obtain ⟨f, rfl⟩ := hD
    obtain ⟨g, rfl⟩ := hE
    exact ⟨f.tensor g, rfl⟩
  have hs {a b : ℕ} (h : a = b) : ∃ f : Word Turn a b, diagram f = KirbyDiagram.strands h :=
    ⟨.cast h, diagram_cast h⟩
  induction D with
  | id a => exact ⟨.id a, rfl⟩
  | comp f g hf hg => exact hcomp hf hg
  | tensor f g hf hg => exact htensor hf hg
  | crossing a b => exact ⟨.braid a b, rfl⟩
  | crossingInv a b => exact ⟨.braidInv a b, rfl⟩
  | cup => exact ⟨.op .cup, rfl⟩
  | cap => exact ⟨.op .cap, rfl⟩
  | ring n =>
    exact hcomp (hcomp (hcomp (hcomp (hs _) (htensor ⟨.op .cup, rfl⟩ ⟨.id n, rfl⟩)) (hs _))
      (hcomp (htensor ⟨.id 1, rfl⟩ (hcomp ⟨.braid 1 n, rfl⟩ ⟨.braid n 1, rfl⟩)) (hs _)))
        (hcomp (htensor ⟨.op .cap, rfl⟩ ⟨.id n, rfl⟩) (hs _))

end FurtherNotions.KirbyHandles.Undotted

namespace FurtherNotions.RelativeHandlebody

/-- **The 4-manifold of a closed Kirby diagram without its dots** is the 2-handlebody of a framed
link, without a point of the boundary.  The linking matrix of this framed link has the signature of
the diagram. -/
theorem exists_isTwoHandlebody_of_kirbyTangle_eq {D : KirbyDiagram 0 0} {V : Handlebody 0 0}
    (hV : kirbyTangle V = KirbyTangleCat.homMk (eraseDots D)) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → V.region.Body} {f : V.region.Body → X}
    {k : Fin n → ℂ × UnknotZeroTrace.Disc → X} (hX : V.IsTotalSpace o T f k) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 4) Y)
      (_ : IsManifold (𝓡∂ 4) 1 Y) (oY : Manifold.Orientation (𝓡∂ 4) Y) (g : X → Y) (y : Y),
      IsTwoHandlebody L Y oY ∧
      D.signature =
        (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia : ℤ) -
          (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ) ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Function.Injective g ∧ range g = {y}ᶜ ∧
      (𝓡∂ 4).IsBoundaryPoint y ∧ o.Preserves oY g := by
  obtain ⟨w, hw⟩ := Undotted.exists_diagram_eq_eraseDots D
  obtain ⟨u, v, F, hF⟩ := exists_drawsBetween (Undotted.diagram w)
  have hT : Undotted.DrawsClass (Presented.homMk w : Undotted.bundle 0 ⟶ Undotted.bundle 0) F :=
    ⟨w, rfl, hF⟩
  obtain rfl := List.eq_nil_of_length_eq_zero hT.length_eq.1
  obtain rfl := List.eq_nil_of_length_eq_zero hT.length_eq.2
  obtain ⟨m, -, S, hS, -, -⟩ := QuantumInvariant.exists_closedClass_link F
  -- the standard form of the diagram
  let x : NormalForm (2 * 0) (2 * 0) := ⟨[], Presented.homMk w⟩
  obtain ⟨W, Z, _, _, _, _, _, oZ, T', f', k', Y, _, _, _, oY, L, g, y, hW, hZ, hY, hL, hfr, hg,
    hgi, hgr, hy, hgo⟩ := exists_isTwoHandlebody_of_closed S x.legNumber
  have hxW : x.Realises W := ⟨_, _, S, hT.draws hS, hW⟩
  have hVW : V.TwoEquivalent W := (isKirbyValue_kirbyTangle.eq_iff V W).1 <| by
    rw [kirbyTangle_eq_of_realises hxW, hV, ← hw]
    exact ((Category.id_comp (x.toHom ≫ 𝟙 _)).trans ((Category.comp_id x.toHom).trans
      (Category.id_comp (Undotted.toKirby.map x.hom)))).symm
  obtain ⟨Φ, hΦ⟩ := hVW.exists_diffeomorph hX hZ
  refine ⟨m, L, Y, inferInstance, inferInstance, inferInstance, oY, g ∘ Φ, y, hY, ?_, ?_,
    hgi.comp Φ.injective, ?_, hy, ?_⟩
  · rw [hw] at hF
    exact (KirbyDiagram.signature_fill_eraseDots D .hole).symm.trans (hF.signature_eq hS hL hfr)
  · exact fun x => (Φ.isLocalDiffeomorph x).comp _ _ (hg _)
  · exact (Φ.surjective.range_comp g).trans hgr
  · exact fun x => (hgo (Φ x)).comp (hΦ x) ((hg _).mdifferentiableAt (by simp))
      (Φ.mdifferentiable (by simp) _)

end FurtherNotions.RelativeHandlebody

end
