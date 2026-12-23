/-
States on circles in the plane, continued along planar surfaces.
-/
import Canon.HigherCat.HoCat
import Canon.HigherFusion.GappedBoundary.CircleValue.FillingHom
import Canon.HigherFusion.GappedBoundary.CircleValue.Surfaces
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Planar surfaces with states

A planar surface runs from the circles round some discs up to the bounding circle. For a strict
field theory a state on the circles can be continued along it.

The discs may have several colours. States in two colours can be multiplied when a line separates
the discs of the two colours. The line tells which colour comes first: the one at larger `t₀` for a
line `t₀ = const`, and the one at smaller `x` for a line `x = const`.

## Main definitions

* `AdditionalLemmas.Discs.IsStrict s a`: the map `s` to a homotopy pullback has constant paths.
* `AdditionalLemmas.Discs.Filled f m a k`: chains of `a` bordisms in `m` colours with states below them.
* `AdditionalLemmas.Discs.Continuation f r`: surfaces with a state below them that gives the state `r` on
  the bounding circle.
* `AdditionalLemmas.Discs.IsPair v c₁ c₂ c`: states in two colours, continued colour by colour and as a
  whole.
* `AdditionalLemmas.Discs.IsIsotopic c c'`, `AdditionalLemmas.Discs.IsRaised U c c'`: two continuations that
  differ by a motion of the surface, or by a lower part of it.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open scoped Prod

noncomputable section

namespace AdditionalLemmas.Discs

/-- The map `s` to a homotopy pullback is strict over `a`: it consists of the cells of `a`, of cells
with the same image, and of constant paths between the images. -/
def IsStrict.{u} {W X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (s : W ⟶ hoPullback f g)
    (a : W ⟶ X) : Prop :=
  ∃ (b : W ⟶ Y) (h : a ≫ f = b ≫ g), s = hoPullback.lift h

/-- The bounding circle, as a closed curve over `⟨1⟩`. -/
def circle : (Bord 1 0).Obj :=
  curve (R := PBordFrGamma 3 3) (m := (1 : ℕ)) boundingCircle

/-! ### States -/

/-- The chains of `k` arrows in a space `X` with one direction: for `k = 0` its objects. -/
abbrev Chain (X : NUpleSimplicialSpace.{0} 1) (k : ℕ) : Type :=
  (X.obj (op fun _ => ⦋k⦌)) _⦋0⦌

/-- The vertex `i` of a chain of arrows. -/
def Chain.vertex {X : NUpleSimplicialSpace.{0} 1} {k : ℕ} (i : Fin (k + 1)) (x : Chain X k) :
    X.Obj :=
  (X.map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ i)).app _ x

/-- The ends of an arrow. -/
theorem Chain.edge_end {X : NUpleSimplicialSpace.{0} 1} (x : Chain X 1) (i : Fin 2) :
    (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
      ((X.map (Quiver.Hom.op (Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0))).app _ x) =
        X.objZero (x.vertex i) := by
  have e : (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0)) ≫ (Fin.cases (𝟙 ⦋1⦌) (fun i => i.elim0) :
        (consFunctor 0).obj (⦋1⦌, zeroIndex 0) ⟶ fun _ => ⦋1⦌) =
      toZero _ ≫ fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
    funext j
    obtain rfl := Fin.fin_one_eq_zero j
    rfl
  have e' := congrArg (fun t => (X.map t.op).app (op ⦋0⦌) x) e
  rw [op_comp, op_comp, X.map_comp, X.map_comp] at e'
  exact e'

/-- The class of an arrow, a morphism of the homotopy category. -/
def Chain.hom {X : NUpleSimplicialSpace.{0} 1} (x : Chain X 1) :
    hoCat.mk (x.vertex 0) ⟶ hoCat.mk (x.vertex 1) :=
  hoCat.homMk (mapSpace.point X.zeroSlice _ (x.edge_end 0) (x.edge_end 1))

/-- The class of an arrow is that of the edge that it gives. -/
theorem Chain.hom_eq {X : NUpleSimplicialSpace.{0} 1} (x : Chain X 1) :
    x.hom = hoCat.homOfEdge _ (x.edge_end 0) (x.edge_end 1) :=
  rfl

/-- The value of a chain under a map. -/
def Chain.map {X Y : NUpleSimplicialSpace.{0} 1} (p : X ⟶ Y) {k : ℕ} (x : Chain X k) : Chain Y k :=
  (p.app _).app _ x

/-- The vertices of the value of a chain. -/
theorem Chain.vertex_map {X Y : NUpleSimplicialSpace.{0} 1} (p : X ⟶ Y) {k : ℕ} (x : Chain X k)
    (i : Fin (k + 1)) : (x.map p).vertex i = objMap p (x.vertex i) :=
  (congrArg (fun t => t.app (op ⦋0⦌) x)
    (p.naturality (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ i))).symm

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : PBordFrGamma 3 3 ⟶ R)

/-- Chains of `a` bordisms in `m` colours with a state at the lower end, and for `k = 1` a
3-morphism from one such state to another. -/
abbrev Filled (m a k : ℕ) : Type _ :=
  Σ s : (Bord m a).Obj, Chain (Fill f s) k

variable {f} {k : ℕ}

/-- The bordisms. -/
abbrev Filled.bordism {m a : ℕ} (u : Filled f m a k) : (Bord m a).Obj :=
  u.1

/-- The states, with the bordisms above them. -/
abbrev Filled.cell {m a : ℕ} (u : Filled f m a k) : Chain (Fill f u.bordism) k :=
  u.2

/-- The vertex `i` of a chain of 3-morphisms. -/
def Filled.vertex {m a : ℕ} (i : Fin (k + 1)) (u : Filled f m a k) : Filled f m a 0 :=
  ⟨u.bordism, u.cell.vertex i⟩

/-- The faces that are used for chains of bordisms keep the first vertex. -/
theorem const_comp_δ_succ {a : ℕ} (i : Fin (a + 2)) :
    SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0 ≫ SimplexCategory.δ i.succ =
      SimplexCategory.const ⦋0⦌ ⦋a + 1 + 1⦌ 0 :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.succ_succAbove_zero i))

variable (f) in
/-- The maps of chains commute with the field theory. -/
theorem objMap_gridsMap_gridsHom {m m' : SegalGamma} {a b : ℕ} (γ : m ⟶ m') (β : ⦋b⦌ ⟶ ⦋a⦌)
    (z : ((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) :
    objMap (gridsMap γ (𝟙 _) β) (objMap ((gridsHom f).app _) z) =
      objMap ((gridsHom f).app _) (objMap (gridsMap γ (𝟙 _) β) z) :=
  (congrArg (fun t => objMap t z)
    ((gridsHom f).naturality (γ ×ₘ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op ×ₘ β.op))).symm

/-- Forget the vertex `i` of a chain of bordisms. For `i = 0` the first bordism becomes part of the
state, and for the last `i` the last bordism is left out. -/
def Filled.face {m a : ℕ} (i : Fin (a + 2)) (u : Filled f m (a + 1) k) : Filled f m a k :=
  ⟨objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) u.bordism, u.cell.map (Fillings.map (𝟙 _)
    (const_comp_δ_succ i) (SimplexCategory.δ_comp_δ i.zero_le) (objMap_gridsMap_gridsHom f _ _ _))⟩

/-- Give every colour `i` the new name `γ i`, or forget it for `γ i = 0`. -/
def Filled.fold {m m' a : ℕ} (γ : Fin m → Fin (m' + 1)) (u : Filled f m a k) : Filled f m' a k :=
  ⟨objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) u.bordism, u.cell.map
    (Fillings.map (SegalGamma.ofFun γ) (β := 𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (objMap_gridsMap_gridsHom f _ _ _))⟩

/-- The faces of the vertices. -/
theorem Filled.vertex_face {m a : ℕ} (i : Fin (a + 2)) (u : Filled f m (a + 1) k)
    (j : Fin (k + 1)) : (u.face i).vertex j = (u.vertex j).face i :=
  congrArg (Sigma.mk _) (u.cell.vertex_map _ j)

/-- The vertices under a change of colours. -/
theorem Filled.vertex_fold {m m' a : ℕ} (γ : Fin m → Fin (m' + 1)) (u : Filled f m a k)
    (j : Fin (k + 1)) : (u.fold γ).vertex j = (u.vertex j).fold γ :=
  congrArg (Sigma.mk _) (u.cell.vertex_map _ j)

variable (f) in
/-- A planar surface with a state on the circles at its lower end, which gives the state `r` on the
bounding circle. -/
abbrev Continuation (r : Chain (Fill f circle) k) : Type _ :=
  Σ Z : SurfaceFamily 0, {T : Chain (Fill f Z.bordism) k //
    ((gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (1 : Fin 3))).app _).app _ T.1 = r.1}

/-- The surface. -/
abbrev Continuation.surface {r : Chain (Fill f circle) k} (c : Continuation f r) :
    SurfaceFamily 0 :=
  c.1

/-- The state, with the surface above it. -/
abbrev Continuation.cell {r : Chain (Fill f circle) k} (c : Continuation f r) :
    Chain (Fill f c.surface.bordism) k :=
  c.2.1

/-- The chain of one surface with a state below it. -/
def Continuation.chain {r : Chain (Fill f circle) k} (c : Continuation f r) : Filled f 1 1 k :=
  ⟨c.surface.bordism, c.cell⟩

/-- The vertices of the states below a surface give the vertices of the states above it. -/
theorem Continuation.cell_vertex {r : Chain (Fill f circle) k} (i : Fin (k + 1))
    (c : Continuation f r) : ((gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (1 : Fin 3))).app _).app _
      (c.cell.vertex i).1 = (r.vertex i).1 := by
  let φ : (op fun _ => ⦋k⦌ : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ op fun _ => ⦋0⦌ :=
    Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ i
  let p : (grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋2⦌) ⟶ (grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌) :=
    gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (1 : Fin 3))
  exact (congrArg (fun t => t.app (op ⦋0⦌) c.cell.1) (p.naturality φ)).trans
    (congrArg ((((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌)).map φ).app (op ⦋0⦌)) c.2.2)

/-- The vertex `i` of a chain of 3-morphisms. -/
def Continuation.vertex {r : Chain (Fill f circle) k} (i : Fin (k + 1)) (c : Continuation f r) :
    Continuation f (k := 0) (r.vertex i) :=
  ⟨c.surface, c.cell.vertex i, c.cell_vertex i⟩

/-! ### Pairs of states -/

/-- The points of the discs in `D`, with a margin round their circles. -/
def region (D : Set ((ℝ × ℝ) × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | ∃ d ∈ D, discHeight d q < 9 / 8}

/-- A line `t₀ = const` runs between the discs of `D` and those of `D'`, with those of `D` on the
side of larger `t₀`. -/
def IsAbove (D D' : Set ((ℝ × ℝ) × ℝ × ℝ)) : Prop :=
  ∃ c c' : ℝ, c < c' ∧ (∀ q ∈ region D, c' ≤ q.2) ∧ ∀ q ∈ region D', q.2 ≤ c

/-- A line `x = const` runs between the discs of `D` and those of `D'`, with those of `D` on the
side of smaller `x`. -/
def IsLeftOf (D D' : Set ((ℝ × ℝ) × ℝ × ℝ)) : Prop :=
  ∃ c c' : ℝ, c < c' ∧ (∀ q ∈ region D, q.1 ≤ c) ∧ ∀ q ∈ region D', c' ≤ q.1

/-- The states in two colours `v` are continued to the bounding circle by `c₁` in the first colour,
by `c₂` in the second one and by `c` as a whole, and the discs of the first colour come first. -/
structure IsPair {r₁ r₂ r : Chain (Fill f circle) k} (v : Filled f 2 0 k) (c₁ : Continuation f r₁)
    (c₂ : Continuation f r₂) (c : Continuation f r) : Prop where
  first : c₁.chain.face 1 = v.fold ![1, 0]
  second : c₂.chain.face 1 = v.fold ![0, 1]
  union : c.chain.face 1 = v.fold ![1, 1]
  order : IsAbove c₁.surface.discs c₂.surface.discs ∨ IsLeftOf c₁.surface.discs c₂.surface.discs

/-- The ends of a 3-morphism between pairs are pairs. -/
theorem IsPair.vertex {r₁ r₂ r : Chain (Fill f circle) k} {v : Filled f 2 0 k}
    {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c : Continuation f r}
    (h : IsPair v c₁ c₂ c) (i : Fin (k + 1)) :
    IsPair (v.vertex i) (c₁.vertex i) (c₂.vertex i) (c.vertex i) := by
  have key {r : Chain (Fill f circle) k} {c : Continuation f r} {γ : Fin 2 → Fin 2}
      (h : c.chain.face 1 = v.fold γ) : (c.vertex i).chain.face 1 = (v.vertex i).fold γ := by
    rw [← Filled.vertex_fold, ← h, Filled.vertex_face]
    rfl
  exact ⟨key h.first, key h.second, key h.union, h.order⟩

/-- The surface `Z` is the vertex `i` of the path `P` of surfaces. -/
def IsVertex (Z : SurfaceFamily 0) (P : SurfaceFamily 1) (i : Fin 2) : Prop :=
  Z.discs = P.discs ∧ Z.level = P.level ∧ Z.height 0 = P.height i

/-- The surfaces of `c` and `c'` have the same circles and are joined by the straight path, and over
this path the states move from `c` to `c'`, with those on the circles and on the bounding circle
fixed. -/
def IsIsotopic {r : Chain (Fill f circle) 0} (c c' : Continuation f r) : Prop :=
  ∃ (P : SurfaceFamily 1) (t : SSet.Edge c.cell.1 c'.cell.1),
    IsVertex c.surface P 0 ∧ IsVertex c'.surface P 1 ∧
      ((gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (0 : Fin 3))).app _).app _ t.edge =
        (((gridsHom f).app _).app _).app _ P.bordism ∧
      ∀ i : Fin 2,
        ((gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i.succ)).app _).app _ t.edge ∈
          SSet.degenerate _ 1 ∧
        ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ t.edge ∈
          (unitCells R _ _).obj _

/-- The surface of `c` consists of that of `U` and, above it, that of `c'`, and the state of `c'` is
that of `c` together with `U`. -/
def IsRaised (U : Filled f 1 1 0) {r : Chain (Fill f circle) 0} (c c' : Continuation f r) : Prop :=
  ∃ K : Filled f 1 2 0, K.face 2 = U ∧ K.face 1 = c.chain ∧ K.face 0 = c'.chain

end AdditionalLemmas.Discs

end
