/-
Twin maps of twin families of links with a carried pair of crossings.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Placed
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingRedrawn

/-!
# Twin maps along a carried pair

Two links with one shadow whose heights differ in order exactly at a pair of double points are
drawn by a diagram and by the diagram switched at the pair.  Along twin families the maps of the
two movies are built from the same pieces: isotopies of the plane, and passages of one crossing of
the pair, the moving one, through a triangle in a disc, switched a positive third move.

## Main definitions

* `FurtherProofs.LasagnaBraid.IsPlacedTriangle`: switched inside, the sides of a standard move.
* `FurtherProofs.LasagnaBraid.IsPairCarried`: the twin maps.
* `FurtherProofs.LasagnaBraid.IsTwinAt`: twin links with a pair.
* `FurtherProofs.LasagnaBraid.CarriesDots`: maps that carry the dot of each component.
* `FurtherProofs.LasagnaBraid.IsTwinPiece`: pieces of twin families with twin maps.
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot
open FloerLinks FloerLinks.Sweep FloerLinks.ThirdMove
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3

variable (N : ℕ)

/-- Inside the disc `U` the diagrams, switched at some of their crossings there, are the two sides
of a standard positive third move. -/
def IsPlacedTriangle (U : Set (ℝ × ℝ)) (m : ℕ) (D D' : DrawnDiagram) : Prop :=
  ∃ (A : OrientedAffine) (l : Bool) (Q : Finset (Fin D.numCrossings))
    (Q' : Finset (Fin D'.numCrossings)),
    U = A.map '' disc ∧ (∀ c ∈ Q, m ≤ (c : ℕ)) ∧ (∀ c ∈ Q', m ≤ (c : ℕ)) ∧
      SameInside (A.diagram (side l)) (switchAt D Q) U 0 m ∧
      SameInside (A.diagram (side (!l))) (switchAt D' Q') U 0 m

/-- **Twin maps of a carried pair.**  The second diagram of each side is switched at the moving
crossing `x` and the waiting one `y`.  The maps come from isotopies of the plane that carry both
crossings, and from tangle maps of power zero over a disc that holds `x` and two more crossings,
switched a placed triangle, with `y` outside; `x` is first on one side and last on the other, the
crossings keep their signs and the two others have one sign; such maps are unique up to
homotopy. -/
inductive IsPairCarried : ∀ (D D' : DrawnDiagram) (x y : Fin D.numCrossings)
    (x' y' : Fin D'.numCrossings), GradedChainMap N D D' 0 →
    GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0 → Prop
  | isotopy {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
      {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {x y : Fin D.numCrossings}
      {F : GradedChainMap N D D' 0}
      {F' : GradedChainMap N (switchAt D {x, y}) (switchAt D' {σ x, σ y}) 0} :
      IsTracingMap ψ σ F →
      IsTracingMap (D := switchAt D {x, y}) (D' := switchAt D' {σ x, σ y}) ψ σ F' →
      IsPairCarried D D' x y (σ x) (σ y) F F'
  | passage {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {x y : Fin D.numCrossings}
      {x' y' : Fin D'.numCrossings} {F : GradedChainMap N D D' 0}
      {F' : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0} :
      TangleMaps.IsTangleMap U m F → TangleMaps.IsTangleMap U m F' →
      LocalMaps.IsPowerNormal 0 F → LocalMaps.IsPowerNormal 0 F' →
      (∀ G : GradedChainMap N D D' 0, TangleMaps.IsTangleMap U m G →
        LocalMaps.IsPowerNormal 0 G → FoamKom.IsHomotopic G F) →
      (∀ G : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0,
        TangleMaps.IsTangleMap U m G → LocalMaps.IsPowerNormal 0 G →
          FoamKom.IsHomotopic G F') →
      IsPlacedTriangle U m D D' → (y : ℕ) < m → (y' : ℕ) = y → m ≤ (x : ℕ) → m ≤ (x' : ℕ) →
      ((x : ℕ) = m ∧ (x' : ℕ) = m + 2 ∨ (x : ℕ) = m + 2 ∧ (x' : ℕ) = m) →
      (∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
        (c : ℕ) + c' = 2 * m + 2 → D.crossingSign c = D'.crossingSign c') →
      (∀ c₁ c₂ : Fin D.numCrossings, m ≤ (c₁ : ℕ) → m ≤ (c₂ : ℕ) → c₁ ≠ x → c₂ ≠ x →
        D.crossingSign c₁ = D.crossingSign c₂) →
      IsPairCarried D D' x y x' y' F F'
  | comp {D D' D'' : DrawnDiagram} {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings}
      {x'' y'' : Fin D''.numCrossings} {F : GradedChainMap N D D' 0}
      {F' : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
      {G : GradedChainMap N D' D'' 0}
      {G' : GradedChainMap N (switchAt D' {x', y'}) (switchAt D'' {x'', y''}) 0}
      {H : GradedChainMap N D D'' 0}
      {H' : GradedChainMap N (switchAt D {x, y}) (switchAt D'' {x'', y''}) 0} :
      IsPairCarried D D' x y x' y' F F' → IsPairCarried D' D'' x' y' x'' y'' G G' →
      FoamKom.IsHomotopic (FoamKom.compose F G) H →
      FoamKom.IsHomotopic (FoamKom.compose F' G') H' →
      IsPairCarried D D'' x y x'' y'' H H'

variable {n : ℕ} {L L' K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- `K` has the shadow of `L`, and of two points of `L` over one the lower is the higher in `K`
exactly at the double points of `M`, the moving and the waiting one. -/
structure IsTwinAt (L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (M : Fin 2 → Fin n × ℝ) :
    Prop where
  /-- The links have one shadow. -/
  shadow : ∀ i s, planeProj (K i s) = planeProj (L i s)
  /-- The marked points are double points. -/
  double : ∀ e, IsDouble L (L (M e).1 (M e).2)
  /-- They lie over different points. -/
  ne : planeProj (L (M 0).1 (M 0).2) ≠ planeProj (L (M 1).1 (M 1).2)
  /-- The orders differ there only. -/
  reversed : ∀ i s j t, planeProj (L i s) = planeProj (L j t) → L i s 2 < L j t 2 →
    (K j t 2 < K i s 2 ↔ ∃ e, planeProj (L i s) = planeProj (L (M e).1 (M e).2))

/-- The crossings `x` and `y` of the drawing lie over the marks, and switched at them it draws the
twin. -/
def IsTwinDrawing (a : SameLink.Drawing L) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (M : Fin 2 → Fin n × ℝ) (x y : Fin a.diagram.numCrossings) : Prop :=
  (∀ p, Placement.IsCrossPoint a.diagram x p → a.chart p = planeProj (L (M 0).1 (M 0).2)) ∧
    (∀ p, Placement.IsCrossPoint a.diagram y p → a.chart p = planeProj (L (M 1).1 (M 1).2)) ∧
    Draws (switchAt a.diagram {x, y}) K a.chart

/-- The map carries the dot of a piece on a component to that of a piece on the same component,
with no mark. -/
def CarriesDots (a : SameLink.Drawing L) (b : SameLink.Drawing L') {d : ℤ}
    (F : GradedChainMap N a.diagram b.diagram d) : Prop :=
  ∀ (i : Fin n) (θ : ℝ) (q : a.diagram.Piece),
    IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q (planeProj (L i θ)) →
      ∃ (θ' : ℝ) (q' : b.diagram.Piece),
        IsPiecePlace b (Fin.elim0 : Fin 0 → Fin b.diagram.numCrossings) q'
            (planeProj (L' i θ')) ∧
          IsCarried F (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) Fin.elim0
            (fun _ : Unit => q) fun _ => q'

variable (k : Type) [CommRing k] in
/-- Between all twin drawings at its ends a piece of twin families has twin maps, of power zero,
that carry the dots and are the maps of the two movies. -/
def IsTwinPiece (f : Link.Isotopy L L') (g : Link.Isotopy K K') (M M' : Fin 2 → Fin n × ℝ) :
    Prop :=
  ∀ (a : SameLink.Drawing L) (b : SameLink.Drawing L') (x y : Fin a.diagram.numCrossings)
    (x' y' : Fin b.diagram.numCrossings) (ha : IsTwinDrawing a K M x y)
    (hb : IsTwinDrawing b K' M' x' y'),
    ∃ (F : GradedChainMap N a.diagram b.diagram 0)
      (G : GradedChainMap N (switchAt a.diagram {x, y}) (switchAt b.diagram {x', y'}) 0),
      IsPairCarried N a.diagram b.diagram x y x' y' F G ∧
      LocalMaps.IsPowerNormal 0 F ∧ LocalMaps.IsPowerNormal 0 G ∧
      CarriesDots N a b F ∧
      CarriesDots N (switchedDrawing a {x, y} ha.2.2) (switchedDrawing b {x', y'} hb.2.2) G ∧
      (∀ S : LinkCobordism L L', S.IsTrackOf f →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism K K', S.IsTrackOf g →
        IsMovieMap N k (switchedDrawing a {x, y} ha.2.2).toDrawnLink
          (switchedDrawing b {x', y'} hb.2.2).toDrawnLink S (G.homologyMap k)

end FurtherProofs.LasagnaBraid

end
