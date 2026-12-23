/-
Coloured G-graphs as cobordisms between coloured surfaces.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface

/-!
# Coloured cobordisms

A coloured cobordism between coloured surfaces is a coloured `G`-graph with identifications of its
ends with the surfaces.  Coloured cobordisms are composed by gluing.

## Main definitions

* `FurtherTheorems.GraphHQFT.LabelledSurface.EndIso`: identifications of a coloured surface with an end
  of a coloured graph.
* `FurtherTheorems.GraphHQFT.GraphCobordism`: cobordisms with coloured graphs between coloured
  surfaces.
* `GraphCobordism.IsCylinder`, `IsComposite`, `IsUnion`: the identities, composites and disjoint
  unions.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- An **identification** of the coloured surface `M` with an end of the `G`-graph `P` with the
colouring `u`: with the surface `B`, by the inclusion `i` and with the map `f` to `X` off its marked
points.

It is an orientation preserving diffeomorphism that carries the base points, the map to `X` and the
marked points with their tiles to those of the end.  A point of sign `+` is the end `true`, at which
an arc starts, on an outgoing surface, and the end `false` on an incoming one.  The colour of the
track in `P` that is given by the chosen track of a marked point is isomorphic to its colour. -/
structure LabelledSurface.EndIso (M : LabelledSurface S φ) {P : GGraph X x} (u : Colouring S φ P)
    (B : XManifold.{0} PUnit.{1} PUnit.unit 2) (i : B.M → P.space.W)
    (f : {m // i m ∉ P.graph.support} → X) (outgoing : Bool) extends
    toIso : M.bare.XHomeomorph B where
  /-- The end of an arc at a marked point. -/
  tip : Fin M.marks ≃ P.graph.TipIn (range i)
  tip_snd : ∀ a, (tip a).1.2 = (M.sign a == outgoing)
  tile_eq : ∀ a, ∀ q ∈ unitTile, i (toDiffeomorph (M.tile a q)) =
    P.graph.arc (tip a).1.1 (q.1, level (tip a).1.2, q.2)
  map_eq : ∀ (m : M.Off) h, f ⟨toDiffeomorph m.1, h⟩ = M.charMap.1 m
  /-- The isomorphism of the colours of a marked point. -/
  colourIso {a} {r} {p : P.Point} (γ : P.TipTrack p r)
    (h : Carries (i ∘ toDiffeomorph) (M.track a).2 γ) : u.colour γ.track ≅ M.colour a

/-- A **coloured cobordism** from the coloured surface `M` to the coloured surface `N`: a coloured
`G`-graph in a compact oriented 3-manifold whose boundary is identified with the union of `-M` and
`N`, as coloured surfaces. -/
structure GraphCobordism (M N : LabelledSurface S φ) extends ExactGraph S φ where
  /-- The incoming surface. -/
  source : M.EndIso colouring toXGraph.bare.xBase₀ space.incl₀ charMap₀ false
  /-- The outgoing surface. -/
  target : N.EndIso colouring toXGraph.bare.xBase₁ space.incl₁ charMap₁ true

/-- The identification `E` of an end of `P` with the surface `M` extends to the identification `E'`
of an end of `Q` with the surface `L`, along the maps `e` of the surfaces and `j` of the manifolds
and the isomorphism `Φ` of the colours. -/
def LabelledSurface.EndIso.Extends {M L : LabelledSurface S φ} {P Q : GGraph X x}
    {u : Colouring S φ P} {v : Colouring S φ Q} {B B' : XManifold.{0} PUnit.{1} PUnit.unit 2}
    {i : B.M → P.space.W} {i' : B'.M → Q.space.W} {f : {m // i m ∉ P.graph.support} → X}
    {f' : {m // i' m ∉ Q.graph.support} → X} {o : Bool} (E : M.EndIso u B i f o)
    (E' : L.EndIso v B' i' f' o) (e : M.M → L.M) {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} {F : GGraph.IsPart g h j arc coupon}
    (Φ : F.ColouringIso u v) : Prop :=
  (∀ m, j (i (E.toDiffeomorph m)) = i' (E'.toDiffeomorph (e m))) ∧
  ∀ {a b} (_ : e (M.tile a (1 / 2, 0)) = L.tile b (1 / 2, 0)) (hc : L.colour b = M.colour a)
    {p r} (γ : P.TipTrack p r) (hγ : Carries _ (M.track a).2 γ) {p' r'} (γ' : Q.TipTrack p' r')
    (hγ' : Carries _ (L.track b).2 γ') (hr : r'.1 = arc r.1)
    (h₁ : GGraph.DiffersBy φ h g γ'.track γ.track 1), E'.colourIso γ' hγ' =
      Φ.iso γ'.track γ.track hr 1 h₁ ≪≫ S.action.unitIso.app _ ≪≫ E.colourIso γ hγ ≪≫
        eqToIso hc.symm

/-- The coupon `c` of `Q`, with one arc on its base `top`, is inserted in the arc `r.1` of `P` by
the map `j`, as far as its heights are in `T`: the arc with its box, which meets this base in its
end `r.2`, runs on straight in the coupon. -/
def IsInserted {P Q : GGraph X x} (j : P.space.W → Q.space.W) (r : Fin P.graph.arcs × Bool)
    (c : Fin Q.graph.coupons) (top : Bool) (T : Set ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (joint 1 0 r.2 top s t 0).2.1 ∈ T → ∀ z ∈ Icc (-1 : ℝ) 1,
    ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon c (joint 1 0 r.2 top s t z) = j (P.graph.arc r.1 (s, t', z))

namespace GraphCobordism

variable {M N L M' N' L' : LabelledSurface S φ}

/-- The coloured cobordism `W` is the **cylinder** over the coloured surface `M`, the identity of
`M`: the manifold is `M × [0, 1]`, the graph has no coupons and consists of the arcs `a × [0, 1]`
for the marked points `a`, run downwards if the sign is `+` and upwards otherwise, and the map to
`X` and the colours are those of `M`. -/
def IsCylinder (W : GraphCobordism M M) : Prop :=
  ∃ (F : M.bare.Cylinder W.bare) (g : W.mapClass.Rep),
    (∀ m, F.base₀.toDiffeomorph m = W.source.toDiffeomorph m) ∧
    (∀ m, F.base₁.toDiffeomorph m = W.target.toDiffeomorph m) ∧
    W.graph.coupons = 0 ∧
    (∀ r, ∃ a, ∀ q ∈ unitTile, ∀ t : Icc (0 : ℝ) 1, W.graph.arc r (q.1, t, q.2) =
      F.toDiffeomorph (M.tile a q, bif M.sign a then t else σ t)) ∧
    (∀ (m : M.Off) t h, g.1.1 ⟨F.toDiffeomorph (m.1, t), h⟩ = M.charMap.1 m) ∧
    ∀ {a r e} {p : W.Point} (γ : W.TipTrack p (r, e)) (hγ : Carries _ (M.track a).2 γ)
      {p' : W.Point} (γ' : W.TipTrack p' (r, !e)) (hγ' : Carries _ (M.track a).2 γ')
      (β : W.Detour p p') (hβ : β.trans γ'.track = γ.track) (h₁ : GGraph.elem φ β = 1),
      W.source.colourIso γ hγ = W.colouring.iso β γ'.track γ.track hβ 1 h₁ ≪≫
        S.action.unitIso.app _ ≪≫ W.target.colourIso γ' hγ'

/-- The coloured cobordism `W` is a **composite** of `W₀` and `W₁`: the coloured graphs are glued
along the coloured surface `N`, which gives the isomorphisms of the colours at its marked points.
The arcs that meet in a marked point run on straight in the coupon that is inserted there.  The ends
of `W` are those that remain. -/
def IsComposite (W₀ : GraphCobordism M N) (W₁ : GraphCobordism N L) (W : GraphCobordism M L) :
    Prop :=
  ∃ (f : _)
    (F : ExactGraph.Gluing W₀.toExactGraph W₁.toExactGraph W.toExactGraph f),
    (∀ m, f.toDiffeomorph (W₀.target.toDiffeomorph m) = W₁.source.toDiffeomorph m) ∧
    (∀ b, ∃ t, IsInserted F.j₀ b.1 (F.join b) false (Icc 0 t) ∧
      IsInserted F.j₁ (F.mark b).1 (F.join b) true (Icc t 1)) ∧
    (∀ {a b} {p₀ : W₀.Point} (γ₀ : W₀.TipTrack p₀ b.1) (h₀ : Carries _ (N.track a).2 γ₀)
      {p₁ : W₁.Point} (γ₁ : W₁.TipTrack p₁ (F.mark b).1) (h₁ : Carries _ (N.track a).2 γ₁)
      (h : GGraph.Carries f γ₀ γ₁), F.markIso b γ₀ γ₁ h =
        W₀.target.colourIso γ₀ h₀ ≪≫ (W₁.source.colourIso γ₁ h₁).symm) ∧
    W₀.source.Extends W.source id F.colouringIso₀ ∧ W₁.target.Extends W.target id F.colouringIso₁

/-- The coloured cobordism `W` is the **disjoint union** of `W₀` and `W₁`, with the disjoint unions
`D` and `D'` of their incoming and of their outgoing surfaces. -/
def IsUnion (W₀ : GraphCobordism M M') (W₁ : GraphCobordism N N') (W : GraphCobordism L L')
    (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L') : Prop :=
  ∃ U : ExactGraph.DisjointUnion W₀.toExactGraph W₁.toExactGraph W.toExactGraph,
    W₀.source.Extends W.source D.i U.colouringIso₀ ∧
    W₁.source.Extends W.source D.j U.colouringIso₁ ∧
    W₀.target.Extends W.target D'.i U.colouringIso₀ ∧
    W₁.target.Extends W.target D'.j U.colouringIso₁

end GraphCobordism

end FurtherTheorems.GraphHQFT
