/-
The data of twin births and deaths of a parallel pair.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.MoveTwin
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin
import Canon.Lemmas.FloerLinks.Sweep.LocalStep

/-!
# Twin births and deaths

At the birth of a parallel pair of two families with one shadow, one drawing without the pair and
one drawing with it, switched at the pair for the second family, carry the maps of one second
move; at a death the roles are exchanged.  The waiting crossing is fed by the two components: on
the side from which they come to it, each of its ends has the pigment of a piece on its component
in the drawing without the pair.

## Main definitions

* `KhovanovStudies.LasagnaBraid.IsFedEnd`: the ends of the waiting crossing are fed.
* `KhovanovStudies.LasagnaBraid.IsBirthData`, `IsDeathData`: the maps of a birth and of a death.
* `KhovanovStudies.LasagnaBraid.IsTwinBirth`, `IsTwinDeath`: drawings with such maps of two movies.

This file contains helper definitions only.
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot
open FloerLinks FloerLinks.Sweep FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N n : ℕ} {L L' R R' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

variable (N) in
/-- **The ends of the crossing `y` are fed**: for each of its segments, the one over on the
component `hi`, the other on `lo`, a piece on that component has in related colourings the pigment
of the piece by which the segment comes to `y`, if `forth`, and of that by which it leaves it
otherwise. -/
def IsFedEnd (a : SameLink.Drawing L) (D : DrawnDiagram) (y : Fin D.numCrossings)
    (related : Coloured N a.diagram → Coloured N D → Prop) (hi lo : Fin n) (forth : Bool) :
    Prop :=
  ∀ l : Bool, ∃ (θ : ℝ) (o : a.diagram.Piece),
    IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) o
        (planeProj (L (if D.strand (y, l) = D.overEdge y then hi else lo) θ)) ∧
      ∀ u w, related u w →
        pigments u o = pigments w (bif forth then D.entryPiece (y, l) else D.exitPiece (y, l))

variable (N) in
/-- **The maps of a birth**: `b` has the crossings `x` and `y` more than `a`, both maps are those of
the second move in `U`, twins both ways at the pair, the ends of `y` are fed from `a` and the two
links drawn by `a` have one shadow. -/
structure IsBirthData (a : SameLink.Drawing L) (ha : Draws a.diagram R a.chart)
    (b : SameLink.Drawing L') (x y : Fin b.diagram.numCrossings)
    (hb : Draws (switchAt b.diagram {x, y}) R' b.chart) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N a.diagram b.diagram 0)
    (G : GradedChainMap N a.diagram (switchAt b.diagram {x, y}) 0) (hi lo : Fin n) (forth : Bool) :
    Prop where
  numCrossings : b.diagram.numCrossings = a.diagram.numCrossings + 2
  le_fst : a.diagram.numCrossings ≤ (x : ℕ)
  le_snd : a.diagram.numCrossings ≤ (y : ℕ)
  ne : x ≠ y
  isReidemeisterMap : IsReidemeisterMap U F
  isReidemeisterMap' : IsReidemeisterMap U G
  isTangleMap : TangleMaps.IsTangleMap U a.diagram.numCrossings F
  isTangleMap' : TangleMaps.IsTangleMap U a.diagram.numCrossings G
  isPowerNormal : LocalMaps.IsPowerNormal 0 F
  isPowerNormal' : LocalMaps.IsPowerNormal 0 G
  carriesDots : CarriesDots N a b F
  carriesDots' : CarriesDots N
    (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing R)
    (switchedDrawing b {x, y} hb) G
  fed : IsFedEnd N a b.diagram y (fun u w => componentEntries F u w ≠ 0) hi lo forth
  shadow : ∀ i θ, planeProj (R i θ) = planeProj (L i θ)
  twins : ∃ (F' : GradedChainMap N b.diagram a.diagram 0)
    (G' : GradedChainMap N (switchAt b.diagram {x, y}) a.diagram 0), IsTwinMove x y F F' G G'

variable (N) in
/-- **The maps of a death**: `a` has the crossings `x` and `y` more than `b`, both maps are those of
the second move in `U`, twins both ways at the pair, the ends of `y` feed `b` and the two links
drawn by `b` have one shadow. -/
structure IsDeathData (a : SameLink.Drawing L) (x y : Fin a.diagram.numCrossings)
    (ha : Draws (switchAt a.diagram {x, y}) R a.chart) (b : SameLink.Drawing L')
    (hb : Draws b.diagram R' b.chart) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N a.diagram b.diagram 0)
    (G : GradedChainMap N (switchAt a.diagram {x, y}) b.diagram 0) (hi lo : Fin n) (forth : Bool) :
    Prop where
  numCrossings : a.diagram.numCrossings = b.diagram.numCrossings + 2
  le_fst : b.diagram.numCrossings ≤ (x : ℕ)
  le_snd : b.diagram.numCrossings ≤ (y : ℕ)
  ne : x ≠ y
  isReidemeisterMap : IsReidemeisterMap U F
  isReidemeisterMap' : IsReidemeisterMap U G
  isTangleMap : TangleMaps.IsTangleMap U b.diagram.numCrossings F
  isTangleMap' : TangleMaps.IsTangleMap U b.diagram.numCrossings G
  isPowerNormal : LocalMaps.IsPowerNormal 0 F
  isPowerNormal' : LocalMaps.IsPowerNormal 0 G
  carriesDots : CarriesDots N a b F
  carriesDots' : CarriesDots N (switchedDrawing a {x, y} ha)
    (⟨b.diagram, b.chart, b.uncoloured, b.apart, hb⟩ : SameLink.Drawing R') G
  fed : IsFedEnd N b a.diagram y (fun v w => componentEntries F w v ≠ 0) hi lo forth
  shadow : ∀ i θ, planeProj (R' i θ) = planeProj (L' i θ)
  twins : ∃ (F' : GradedChainMap N b.diagram a.diagram 0)
    (G' : GradedChainMap N b.diagram (switchAt a.diagram {x, y}) 0), IsTwinMove x y F' F G' G

variable (k : Type) [CommRing k]

variable (N) in
/-- **A twin birth**: drawings with the maps of a birth, which are the maps of the two movies. -/
def IsTwinBirth (f : Link.Isotopy L L') (g : Link.Isotopy R R') (M : Fin 2 → Fin n × ℝ)
    (hi lo : Fin n) (forth : Bool) : Prop :=
  ∃ (a : SameLink.Drawing L) (ha : Draws a.diagram R a.chart) (b : SameLink.Drawing L')
    (x y : Fin b.diagram.numCrossings) (hb : IsTwinDrawing b R' M x y) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N a.diagram b.diagram 0)
    (G : GradedChainMap N a.diagram (switchAt b.diagram {x, y}) 0),
    IsBirthData N a ha b x y hb.2.2 U F G hi lo forth ∧
      (∀ S : LinkCobordism L L', S.IsTrackOf f →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism R R', S.IsTrackOf g →
        IsMovieMap N k
          (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing R).toDrawnLink
          (switchedDrawing b {x, y} hb.2.2).toDrawnLink S (G.homologyMap k)

variable (N) in
/-- **A twin death**: drawings with the maps of a death, which are the maps of the two movies. -/
def IsTwinDeath (f : Link.Isotopy L L') (g : Link.Isotopy R R') (M : Fin 2 → Fin n × ℝ)
    (hi lo : Fin n) (forth : Bool) : Prop :=
  ∃ (a : SameLink.Drawing L) (x y : Fin a.diagram.numCrossings) (ha : IsTwinDrawing a R M x y)
    (b : SameLink.Drawing L') (hb : Draws b.diagram R' b.chart) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N a.diagram b.diagram 0)
    (G : GradedChainMap N (switchAt a.diagram {x, y}) b.diagram 0),
    IsDeathData N a x y ha.2.2 b hb U F G hi lo forth ∧
      (∀ S : LinkCobordism L L', S.IsTrackOf f →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) ∧
      ∀ S : LinkCobordism R R', S.IsTrackOf g →
        IsMovieMap N k (switchedDrawing a {x, y} ha.2.2).toDrawnLink
          (⟨b.diagram, b.chart, b.uncoloured, b.apart, hb⟩ : SameLink.Drawing R').toDrawnLink S
          (G.homologyMap k)

variable (N) in
/-- **A common piece**: between all drawings of both ends that draw both families the two movies
have one map. -/
def IsCommonPiece (f : Link.Isotopy L L') (g : Link.Isotopy R R') : Prop :=
  ∀ (a : SameLink.Drawing L) (b : SameLink.Drawing L') (ha : Draws a.diagram R a.chart)
    (hb : Draws b.diagram R' b.chart), ∃ φ : KhR N k a.diagram →ₗ[k] KhR N k b.diagram,
    (∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S φ) ∧
    ∀ S : LinkCobordism R R', S.IsTrackOf g →
      IsMovieMap N k
        (⟨a.diagram, a.chart, a.uncoloured, a.apart, ha⟩ : SameLink.Drawing R).toDrawnLink
        (⟨b.diagram, b.chart, b.uncoloured, b.apart, hb⟩ : SameLink.Drawing R').toDrawnLink S φ

variable (N) in
/-- **A window round a birth**: a twin birth and a twin piece, together the two isotopies. -/
def IsBirthWindow (f : Link.Isotopy L L') (g : Link.Isotopy R R') (M : Fin 2 → Fin n × ℝ)
    (hi lo : Fin n) (forth : Bool) : Prop :=
  ∃ (L₁ R₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (M₁ : Fin 2 → Fin n × ℝ)
    (f₁ : Link.Isotopy L L₁) (g₁ : Link.Isotopy R R₁) (f₂ : Link.Isotopy L₁ L')
    (g₂ : Link.Isotopy R₁ R'),
    IsTwinBirth N k f₁ g₁ M₁ hi lo forth ∧ IsTwinPiece N k f₂ g₂ M₁ M ∧
      (f₁.trans f₂).IsIsotopic f ∧ (g₁.trans g₂).IsIsotopic g

variable (N) in
/-- **A window round a death**: a twin death and a common piece, together the two isotopies. -/
def IsDeathWindow (f : Link.Isotopy L L') (g : Link.Isotopy R R') (M : Fin 2 → Fin n × ℝ)
    (hi lo : Fin n) (forth : Bool) : Prop :=
  ∃ (L₁ R₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f₁ : Link.Isotopy L L₁) (g₁ : Link.Isotopy R R₁) (f₂ : Link.Isotopy L₁ L')
    (g₂ : Link.Isotopy R₁ R'),
    IsTwinDeath N k f₁ g₁ M hi lo forth ∧ IsCommonPiece N k f₂ g₂ ∧
      (f₁.trans f₂).IsIsotopic f ∧ (g₁.trans g₂).IsIsotopic g

end KhovanovStudies.LasagnaBraid

end
