import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.FurtherTheorems.AnnularNets.Cylinder

/-!
# String nets on the annulus

The annulus is the part of the cylinder between the heights `0` and `1`. A net on it has legs at
given coloured points of the two circles, which run downwards and are prolonged beyond the annulus.
Two combinations of nets are the same up to the null combinations of the discs inside the annulus.

## Main definitions

* `FurtherTheorems.AnnularNets.CirclePoints`: coloured points of the circle off its base point.
* `FurtherTheorems.AnnularNets.Net`: the nets with given legs.
* `FurtherTheorems.AnnularNets.NetHom`, `NetHom.mk`: the space of nets up to local relations.
* `FurtherTheorems.AnnularNets.IsStack`: one net on top of another.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

/-- Finitely many points of the circle off its base point, counterclockwise from there, each with
a colour. -/
@[ext]
structure CirclePoints (C : Type u) where
  /-- The points, as numbers between `0` and `1`, with their colours. -/
  points : List (ℝ × C)
  /-- They are listed in their order. -/
  pairwise : points.Pairwise fun x y => x.1 < y.1
  /-- They are not the base point. -/
  mem : ∀ x ∈ points, x.1 ∈ Ioo (0 : ℝ) 1

/-- The colours of the points in their order. -/
def CirclePoints.colours {C : Type u} (V : CirclePoints C) : List C :=
  V.points.map Prod.snd

/-- The height of a point of the cylinder. -/
def height (x : Cylinder) : ℝ :=
  x.2

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph on the cylinder of the straight segments from `a` to `b` with the colour `X` in this
direction, for `(a, b, X)` in the list. The ends of a segment are vertices with the colour zero. -/
noncomputable abbrev segments (L : List (ℂ × ℂ × C)) : GraphData C Cylinder where
  numVertices := L.length + L.length
  numEdges := L.length
  vertex := Fin.addCases (fun i => proj L[i].1) fun i => proj L[i].2.1
  edge i t := proj (AffineMap.lineMap L[i].1 L[i].2.1 t)
  source := Fin.castAdd _
  target := Fin.natAdd _
  colour i := L[i].2.2
  halfEdges := Fin.addCases (fun i => [(i, true)]) fun i => [(i, false)]
  vertexColour _ := 0

/-- The legs of the nets from `V` to `W`, vertical segments downwards: at the points of `V` from
the height `2` to the height `3 / 4`, at those of `W` from the height `1 / 4` to the height
`-1`. -/
noncomputable def legs (V W : CirclePoints C) : GraphData C Cylinder :=
  segments (V.points.map (fun x => (⟨x.1, 2⟩, ⟨x.1, 3 / 4⟩, x.2)) ++
    W.points.map fun x => (⟨x.1, 1 / 4⟩, ⟨x.1, -1⟩, x.2))

/-- A net on the annulus from `V` to `W`: a coloured graph on the cylinder which outside a compact
part of the open annulus consists of the legs. -/
structure Net (V W : CirclePoints C) extends ColouredGraph C orientation (univ : Set Cylinder) where
  /-- Near the circles at the heights `0` and `1` and beyond them there are only the legs. -/
  agree : ∃ ε > (0 : ℝ), toGraphData.AgreeOutside (legs V W) {x | height x ∈ Icc ε (1 - ε)}

section

variable (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C] {V W : CirclePoints C}

/-- A null combination of nets: they agree outside a disc in the open annulus, and their values in
this disc, with the coefficients, have the sum zero. -/
def IsNullNet (c : Net V W →₀ k) : Prop :=
  ∃ (n : ℕ) (a : Fin n → k) (G : Fin n → Net V W) (L : List (Leg C)) (h : ℂ → Cylinder)
    (y : Fin n → (𝟙_ C ⟶ legsObj L)),
    IsEmbeddedDisc orientation {x | height x ∈ Ioo 0 1} h ∧
    (∀ i, HasValue (G i).toGraphData h unitSquare L (y i)) ∧
    (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) ∧
    ∑ i, a i • y i = 0 ∧ c = ∑ i, Finsupp.single (G i) (a i)

variable (V W) in
/-- The space of nets on the annulus from `V` to `W`: the formal combinations modulo the null
combinations of the discs in the open annulus. -/
abbrev NetHom : Type max w v u :=
  (Net V W →₀ k) ⧸ Submodule.span k {c : Net V W →₀ k | IsNullNet k c}

/-- The class of a net. -/
noncomputable def NetHom.mk (G : Net V W) : NetHom k V W :=
  Submodule.Quotient.mk (Finsupp.single G 1)

end

/-- The cylinder squeezed upwards: the annulus goes to its upper half, what is above it stays. -/
noncomputable def up (x : Cylinder) : Cylinder :=
  (x.1, max (height x) ((height x + 1) / 2))

/-- The cylinder squeezed downwards: the annulus goes to its lower half, what is below it stays. -/
noncomputable def down (x : Cylinder) : Cylinder :=
  (x.1, min (height x) (height x / 2))

variable {V₁ V₂ V₃ : CirclePoints C}

/-- The net `G` is `G₁` on top of `G₂`: above a height less than `1 / 2` it is `G₁` squeezed
upwards, below a height greater than `1 / 2` it is `G₂` squeezed downwards. -/
def IsStack (G₁ : Net V₁ V₂) (G₂ : Net V₂ V₃) (G : Net V₁ V₃) : Prop :=
  ∃ ε > (0 : ℝ), G.AgreeOutside (mapData up G₁.toGraphData) {x | height x ≤ 1 / 2 - ε} ∧
    G.AgreeOutside (mapData down G₂.toGraphData) {x | 1 / 2 + ε ≤ height x}

end FurtherTheorems.AnnularNets
