/-
Closed cells with constant paths: the closed cell on a cell whose faces are the images of the
faces of a cell of the source.
-/
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete

/-!
# Closed cells with constant paths

A point of the closed cells `relLooping k u` of a map `u : U ⟶ X` of (n+k)-uple simplicial
spaces is a cell of `X` with cells of `U` on its faces and paths from the faces to their
images. When the faces of a cell `p` of `X` in the first `k` directions *are* the faces of the
image of a cell `e` of `U`, no path has to be chosen: `p`, with the faces of `e` and constant
paths, is a closed cell, `relLooping.ofParallel k u K p e _`, and the cell under it is `p`.
The construction is natural for commuting squares.

Two cells have the same faces in the first `k` directions (`HaveSameFaces`) when every
structure map that is constant at one of these places sends them to the same vertex; this
amounts to having the same source and the same target in each of the `k` directions
(`haveSameFaces_succ_iff`).

The vertices of a homotopy fibre product with a constant path are `hoPullback.vertex`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-! ### Vertices of a homotopy fibre product with a constant path -/

section Vertex

variable {W X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The vertex of the homotopy fibre product of `f` and `g` given by a vertex `x` of `X` and a
vertex `y` of `Y` with the same image in `Z`: the triple of `x`, `y` and the constant path at
that image. -/
noncomputable def hoPullback.vertex (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) : (hoPullback f g) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := (SSet.const x : Δ[0] ⟶ X)) (b := SSet.const y)
    (by rw [SSet.const_comp, SSet.const_comp, h]))

/-- The vertex with a constant path depends only on its two vertices. -/
theorem hoPullback.vertex_congr {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌}
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) (hx : x = x') (hy : y = y') :
    hoPullback.vertex x y h = hoPullback.vertex x' y' (by rw [← hx, ← hy, h]) := by
  subst hx hy
  rfl

/-- The `X`-component of the vertex of `x` and `y` with a constant path is `x`. -/
theorem hoPullback.fst_app_vertex (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) :
    (hoPullback.fst f g).app (op ⦋0⦌) (hoPullback.vertex x y h) = x := by
  unfold hoPullback.vertex
  rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst, SSet.yonedaEquiv_const]

/-- The `Y`-component of the vertex of `x` and `y` with a constant path is `y`. -/
theorem hoPullback.snd_app_vertex (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) :
    (hoPullback.snd f g).app (op ⦋0⦌) (hoPullback.vertex x y h) = y := by
  unfold hoPullback.vertex
  rw [← SSet.yonedaEquiv_comp, hoPullback.lift_snd, SSet.yonedaEquiv_const]

/-- The comparison map of a commuting square sends a vertex `v` to the vertex of its two images
with a constant path. -/
theorem hoPullback.lift_app_eq_vertex {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g)
    (v : W _⦋0⦌) {x : X _⦋0⦌} {y : Y _⦋0⦌} (hx : a.app (op ⦋0⦌) v = x)
    (hy : b.app (op ⦋0⦌) v = y) (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) :
    (hoPullback.lift w).app (op ⦋0⦌) v = hoPullback.vertex x y h := by
  subst hx hy
  unfold hoPullback.vertex
  have e := SSet.yonedaEquiv_comp (SSet.const v : Δ[0] ⟶ W) (hoPullback.lift w)
  rw [SSet.yonedaEquiv_const] at e
  rw [← e, hoPullback.comp_lift]
  exact congrArg _ (hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _))

/-- The map of homotopy fibre products induced by a map of cospans sends the vertex of `x` and
`y` with a constant path to the vertex of their images with a constant path. -/
theorem hoPullback.map_app_vertex {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (α : X ⟶ X') (β : Y ⟶ Y')
    (γ : Z ⟶ Z') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) {x' : X' _⦋0⦌} {y' : Y' _⦋0⦌}
    (hx : α.app (op ⦋0⦌) x = x') (hy : β.app (op ⦋0⦌) y = y')
    (h' : f'.app (op ⦋0⦌) x' = g'.app (op ⦋0⦌) y') :
    (hoPullback.map α β γ hf hg).app (op ⦋0⦌) (hoPullback.vertex x y h) =
      hoPullback.vertex x' y' h' := by
  subst hx hy
  unfold hoPullback.vertex
  rw [← SSet.yonedaEquiv_comp, hoPullback.lift_map]
  exact congrArg _ (hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _))

end Vertex

section Levelwise

variable {J : Type*} [Category J] {W F G H F' G' H' : J ⥤ SSet.{u}} {f : F ⟶ H} {g : G ⟶ H}

/-- A structure map of a levelwise homotopy fibre product sends the vertex of `x` and `y` with
a constant path to the vertex of their images with a constant path. -/
theorem hoPullbackFunctor.map_app_vertex {j j' : J} (φ : j ⟶ j') (x : (F.obj j) _⦋0⦌)
    (y : (G.obj j) _⦋0⦌) (h : (f.app j).app (op ⦋0⦌) x = (g.app j).app (op ⦋0⦌) y)
    {x' : (F.obj j') _⦋0⦌} {y' : (G.obj j') _⦋0⦌} (hx : (F.map φ).app (op ⦋0⦌) x = x')
    (hy : (G.map φ).app (op ⦋0⦌) y = y')
    (h' : (f.app j').app (op ⦋0⦌) x' = (g.app j').app (op ⦋0⦌) y') :
    ((hoPullbackFunctor f g).map φ).app (op ⦋0⦌) (hoPullback.vertex x y h) =
      hoPullback.vertex x' y' h' :=
  hoPullback.map_app_vertex (F.map φ) (G.map φ) (H.map φ) (f.naturality φ).symm
    (g.naturality φ).symm x y h hx hy h'

/-- The map of levelwise homotopy fibre products induced by a map of cospans of diagrams sends
the vertex of `x` and `y` with a constant path to the vertex of their images with a constant
path. -/
theorem hoPullbackFunctor.map_app_app_vertex {f' : F' ⟶ H'} {g' : G' ⟶ H'} (a : F ⟶ F')
    (b : G ⟶ G') (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') (j : J)
    (x : (F.obj j) _⦋0⦌) (y : (G.obj j) _⦋0⦌)
    (h : (f.app j).app (op ⦋0⦌) x = (g.app j).app (op ⦋0⦌) y) {x' : (F'.obj j) _⦋0⦌}
    {y' : (G'.obj j) _⦋0⦌} (hx : (a.app j).app (op ⦋0⦌) x = x')
    (hy : (b.app j).app (op ⦋0⦌) y = y')
    (h' : (f'.app j).app (op ⦋0⦌) x' = (g'.app j).app (op ⦋0⦌) y') :
    ((hoPullbackFunctor.map a b c h₁ h₂).app j).app (op ⦋0⦌) (hoPullback.vertex x y h) =
      hoPullback.vertex x' y' h' :=
  hoPullback.map_app_vertex (a.app j) (b.app j) (c.app j) (congrArg (fun t => t.app j) h₁)
    (congrArg (fun t => t.app j) h₂) x y h hx hy h'

/-- The comparison map of a commuting square of diagrams sends a vertex `v` of a level to the
vertex of its two images with a constant path. -/
theorem hoPullbackFunctor.lift_app_app_eq_vertex {a : W ⟶ F} {b : W ⟶ G} (w : a ≫ f = b ≫ g)
    (j : J) (v : (W.obj j) _⦋0⦌) {x : (F.obj j) _⦋0⦌} {y : (G.obj j) _⦋0⦌}
    (hx : (a.app j).app (op ⦋0⦌) v = x) (hy : (b.app j).app (op ⦋0⦌) v = y)
    (h : (f.app j).app (op ⦋0⦌) x = (g.app j).app (op ⦋0⦌) y) :
    ((hoPullbackFunctor.lift w).app j).app (op ⦋0⦌) v = hoPullback.vertex x y h :=
  hoPullback.lift_app_eq_vertex (a := a.app j) (b := b.app j) (congrArg (fun t => t.app j) w) v
    hx hy h

end Levelwise

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-! ### Cells with the same faces -/

/-- Two cells `p`, `q` of multi-index `(1, …, 1, K)` of an (n+k)-uple simplicial space `X`,
with `k` entries `1`, have the same faces in the first `k` directions: every structure map of
`X` into their level that is constant at one of the first `k` places sends `p` and `q` to the
same vertex. Such a structure map factors through the source map or the target map of that
direction. -/
def HaveSameFaces (k : ℕ) (X : NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (p q : (X.obj (op (loopIndex k K))) _⦋0⦌) : Prop :=
  ∀ (L : Fin (n + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (n + k)),
    (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
      (X.map φ.op).app (op ⦋0⦌) p = (X.map φ.op).app (op ⦋0⦌) q

/-- A map of (n+k)-uple simplicial spaces carries cells with the same faces in the first `k`
directions to cells with the same faces. -/
theorem HaveSameFaces.map {k : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + k)} (b : X ⟶ X')
    {K : Fin n → SimplexCategory} {p q : (X.obj (op (loopIndex k K))) _⦋0⦌}
    (h : HaveSameFaces k X K p q) :
    HaveSameFaces k X' K ((b.app (op (loopIndex k K))).app (op ⦋0⦌) p)
      ((b.app (op (loopIndex k K))).app (op ⦋0⦌) q) := by
  intro L φ i hi hφ
  have e : ∀ t, (X'.map φ.op).app (op ⦋0⦌) ((b.app (op (loopIndex k K))).app (op ⦋0⦌) t) =
      (b.app (op L)).app (op ⦋0⦌) ((X.map φ.op).app (op ⦋0⦌) t) := fun t =>
    congrArg (fun s => s.app (op ⦋0⦌) t) (b.naturality φ.op).symm
  rw [e, e, h L φ i hi hφ]

section Step

variable {k : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k + 1)} {K : Fin n → SimplexCategory}

/-- Cells with the same faces in the first `k + 1` directions have the same source and the same
target in the first direction. -/
theorem HaveSameFaces.ends_app_eq {p q : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌}
    (h : HaveSameFaces (k + 1) X K p q) :
    (X.ends.app (op (loopIndex k K))).app (op ⦋0⦌) p =
      (X.ends.app (op (loopIndex k K))).app (op ⦋0⦌) q := by
  have key : ∀ j : Fin 2,
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K))).app
          (op ⦋0⦌) p =
        ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K))).app
          (op ⦋0⦌) q := fun j =>
    h _ ((consFunctor (n + k)).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (loopIndex k K)) :
        ((⦋0⦌, loopIndex k K) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
          (⦋1⦌, loopIndex k K))) 0 (Nat.succ_pos k) (fun _ _ => rfl)
  exact Prod.ext (key 0) (key 1)

/-- Two cells have the same faces in the first `k + 1` directions exactly when they have the
same source and the same target in the first direction and, as cells of the (n+k)-uple
simplicial space of arrows `X_{1, •}`, the same faces in the first `k` directions: `2 (k + 1)`
equations between faces. -/
theorem haveSameFaces_succ_iff {p q : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌} :
    HaveSameFaces (k + 1) X K p q ↔
      (X.ends.app (op (loopIndex k K))).app (op ⦋0⦌) p =
          (X.ends.app (op (loopIndex k K))).app (op ⦋0⦌) q ∧
        HaveSameFaces k (X.curry _⦋1⦌) K p q := by
  refine ⟨fun h => ⟨h.ends_app_eq, fun L φ i hi hφ => ?_⟩, fun h L φ i hi hφ => ?_⟩
  · exact h _ ((consFunctor (n + k)).map
      ((𝟙 ⦋1⦌, φ) : ((⦋1⦌, L) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
        (⦋1⦌, loopIndex k K))) i.succ (Nat.succ_lt_succ hi) hφ
  · have key : ∀ (L' : Fin (n + k + 1) → SimplexCategory)
        (d : L' ⟶ loopIndex (k + 1) K) (ψ : L ⟶ L'), φ = ψ ≫ d →
        (X.map d.op).app (op ⦋0⦌) p = (X.map d.op).app (op ⦋0⦌) q →
        (X.map φ.op).app (op ⦋0⦌) p = (X.map φ.op).app (op ⦋0⦌) q := by
      rintro L' d ψ rfl hd
      have e : ∀ t, (X.map (ψ ≫ d).op).app (op ⦋0⦌) t =
          (X.map ψ.op).app (op ⦋0⦌) ((X.map d.op).app (op ⦋0⦌) t) := fun t =>
        congrArg (fun s => s.app (op ⦋0⦌) t) (X.map_comp d.op ψ.op)
      rw [e, e, hd]
    induction i using Fin.cases with
    | zero =>
      have hc : ∀ c : Fin 2,
          (X.map ((consFunctor (n + k)).map
            ((SimplexCategory.const ⦋0⦌ ⦋1⦌ c, 𝟙 (loopIndex k K)) :
              ((⦋0⦌, loopIndex k K) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
                (⦋1⦌, loopIndex k K))).op).app (op ⦋0⦌) p =
          (X.map ((consFunctor (n + k)).map
            ((SimplexCategory.const ⦋0⦌ ⦋1⦌ c, 𝟙 (loopIndex k K)) :
              ((⦋0⦌, loopIndex k K) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
                (⦋1⦌, loopIndex k K))).op).app (op ⦋0⦌) q :=
        Fin.forall_fin_two.2 ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1⟩
      refine key _ _ (fun a => Fin.cases
        (motive := fun a => L a ⟶ (consFunctor (n + k)).obj (⦋0⦌, loopIndex k K) a)
        ((L 0).const ⦋0⦌ 0) (fun j => φ j.succ) a) ?_ (hc ((φ 0).toOrderHom 0))
      funext a
      induction a using Fin.cases with
      | zero =>
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
        exact hφ x 0
      | succ j => exact (Category.comp_id _).symm
    | succ j =>
      refine key _ ((consFunctor (n + k)).map
        ((𝟙 ⦋1⦌, fun a => φ a.succ) :
          ((⦋1⦌, restIndex L) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
            (⦋1⦌, loopIndex k K)))
        (fun a => Fin.cases
          (motive := fun a => L a ⟶ (consFunctor (n + k)).obj (⦋1⦌, restIndex L) a)
          (φ 0) (fun j => 𝟙 (L j.succ)) a) ?_
        (h.2 _ (fun a => φ a.succ) j (Nat.lt_of_succ_lt_succ hi) hφ)
      funext a
      induction a using Fin.cases with
      | zero => exact (Category.comp_id _).symm
      | succ j => exact (Category.id_comp _).symm

/-- If a cell `p` of `X` has the faces of the image of a cell `e` of `U` in the first `k + 1`
directions, its source and target in the first direction are the images of those of `e`. -/
theorem HaveSameFaces.ends_app_eq_tensorHom (u : U ⟶ X)
    {p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌} {e : (U.obj (op (loopIndex (k + 1) K))) _⦋0⦌}
    (h : HaveSameFaces (k + 1) X K p ((u.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e)) :
    (X.ends.app (op (loopIndex k K))).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op (loopIndex k K))).app
        (op ⦋0⦌) ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e) :=
  h.ends_app_eq.trans
    (congrArg (fun t => (t.app (op (loopIndex k K))).app (op ⦋0⦌) e) (ends_comp_tensorHom u)).symm

/-- The arrows of `U`, as arrows of `X` with both ends in `U`, on vertices: an arrow `e` goes
to the vertex of its image and its pair of ends, with a constant path. -/
theorem relUnit_app_app (u : U ⟶ X) (L : Fin (n + k) → SimplexCategory)
    (e : ((U.curry _⦋1⦌).obj (op L)) _⦋0⦌) :
    ((relUnit u).app (op L)).app (op ⦋0⦌) e =
      hoPullback.vertex ((((curryMap u).app (op ⦋1⦌)).app (op L)).app (op ⦋0⦌) e)
        ((U.ends.app (op L)).app (op ⦋0⦌) e)
        (congrArg (fun t => (t.app (op L)).app (op ⦋0⦌) e) (ends_comp_tensorHom u).symm) :=
  hoPullbackFunctor.lift_app_app_eq_vertex _ (op L) e rfl rfl _

/-- If a cell `p` of `X` has the faces of the image of a cell `e` of `U` in the first `k + 1`
directions, then the arrow `p` with the ends of `e` and constant paths, an arrow of `X` with
both ends in `U`, has the faces of the image of `e` in the next `k` directions. -/
theorem HaveSameFaces.relHom (u : U ⟶ X) {p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌}
    {e : (U.obj (op (loopIndex (k + 1) K))) _⦋0⦌}
    (h : HaveSameFaces (k + 1) X K p ((u.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e)) :
    HaveSameFaces k (relHom u) K
      (hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)
        (h.ends_app_eq_tensorHom u))
      (((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌) e) := by
  intro L φ i hi hφ
  have h₁ := h _ ((consFunctor (n + k)).map
      ((𝟙 ⦋1⦌, φ) : ((⦋1⦌, L) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
        (⦋1⦌, loopIndex k K))) i.succ (Nat.succ_lt_succ hi) hφ
  have h₂ : (X.ends.app (op L)).app (op ⦋0⦌)
      (((X.curry _⦋1⦌).map φ.op).app (op ⦋0⦌) p) =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌)
        (((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map φ.op).app (op ⦋0⦌)
          ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)) :=
    ((congrArg (fun t => t.app (op ⦋0⦌) p) (X.ends.naturality φ.op)).trans
      (congrArg (((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map φ.op).app (op ⦋0⦌))
        (h.ends_app_eq_tensorHom u))).trans
      (congrArg (fun t => t.app (op ⦋0⦌) ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e))
        (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality φ.op)).symm
  exact (hoPullbackFunctor.map_app_vertex φ.op _ _ _ rfl rfl h₂).trans
    ((hoPullbackFunctor.map_app_vertex φ.op _ _ _ h₁.symm rfl h₂).symm.trans
      (congrArg (((NUpleSimplicialSpace.relHom u).map φ.op).app (op ⦋0⦌))
        (relUnit_app_app u (loopIndex k K) e)).symm)

end Step

/-! ### The closed cell on a cell with the faces of a cell of the source -/

/-- The closed cell, relative to a map `u : U ⟶ X` of (n+k)-uple simplicial spaces, on a cell
`p` of `X` of multi-index `(1, …, 1, K)` that has, in the first `k` directions, the faces of
the image of a cell `e` of `U`: the cell `p`, with the faces of `e` on its faces and constant
paths. For `k = 0` it is `p`; for `k + 1`, the arrow `p` with the ends of `e` and constant paths
is an arrow of `X` with both ends in `U` that has the faces of the image of the arrow `e` in
the next `k` directions, and one continues with it. -/
noncomputable def relLooping.ofParallel :
    (k : ℕ) → {n : ℕ} → {U X : NUpleSimplicialSpace.{u} (n + k)} → (u : U ⟶ X) →
      (K : Fin n → SimplexCategory) → (p : (X.obj (op (loopIndex k K))) _⦋0⦌) →
      (e : (U.obj (op (loopIndex k K))) _⦋0⦌) →
      HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e) →
      ((relLooping k u).obj (op K)) _⦋0⦌
  | 0, _, _, _, _, _, p, _, _ => p
  | k + 1, _, U, _, u, K, p, e, h =>
      relLooping.ofParallel k (relUnit u) K
        (hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)
          (h.ends_app_eq_tensorHom u)) e (h.relHom u)

/-- The cell under the closed cell on `p` is `p`. -/
theorem relLooping.toCell_ofParallel :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex k K))) _⦋0⦌)
      (e : (U.obj (op (loopIndex k K))) _⦋0⦌)
      (h : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e)),
      (relLooping.toCell k u K).app (op ⦋0⦌) (relLooping.ofParallel k u K p e h) = p
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, u, K, _, e, h =>
      (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌))
        (relLooping.toCell_ofParallel k (relUnit u) K _ e (h.relHom u))).trans
        (hoPullback.fst_app_vertex _ _ _)

/-- The closed cell on `p` depends only on `p` and on the cell `e` of the source. -/
theorem relLooping.ofParallel_congr (k : ℕ) {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) {p p' : (X.obj (op (loopIndex k K))) _⦋0⦌}
    {e e' : (U.obj (op (loopIndex k K))) _⦋0⦌}
    (h : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e)) (hp : p = p')
    (he : e = e') :
    relLooping.ofParallel k u K p e h =
      relLooping.ofParallel k u K p' e' (by rw [← hp, ← he]; exact h) := by
  subst hp he
  rfl

/-- The map of closed cells induced by a commuting square `u ≫ b = a ≫ u'` sends the closed
cell on `p`, with the faces of the image of `e`, to the closed cell on the image of `p` under
`b`, with the faces of the image of the image of `e` under `a`. -/
theorem relLoopingMap_app_ofParallel :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X}
      {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (w : u ≫ b = a ≫ u')
      (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex k K))) _⦋0⦌)
      (e : (U.obj (op (loopIndex k K))) _⦋0⦌)
      (h : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e))
      (h' : HaveSameFaces k X' K ((b.app (op (loopIndex k K))).app (op ⦋0⦌) p)
        ((u'.app (op (loopIndex k K))).app (op ⦋0⦌)
          ((a.app (op (loopIndex k K))).app (op ⦋0⦌) e))),
      ((relLoopingMap k a b w).app (op K)).app (op ⦋0⦌) (relLooping.ofParallel k u K p e h) =
        relLooping.ofParallel k u' K ((b.app (op (loopIndex k K))).app (op ⦋0⦌) p)
          ((a.app (op (loopIndex k K))).app (op ⦋0⦌) e) h'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, _, U', _, u, u', a, b, w, K, p, e, h, h' => by
      have h₁ : ((relHomMap a b w).app (op (loopIndex k K))).app (op ⦋0⦌)
          (((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌) e) =
          ((relUnit u').app (op (loopIndex k K))).app (op ⦋0⦌)
            ((a.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e) :=
        congrArg (fun t => (t.app (op (loopIndex k K))).app (op ⦋0⦌) e)
          (relUnit_comp_relHomMap a b w)
      have h₂ : ((relHomMap a b w).app (op (loopIndex k K))).app (op ⦋0⦌)
          (hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)
            (h.ends_app_eq_tensorHom u)) =
          hoPullback.vertex ((b.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) p)
            ((U'.ends.app (op (loopIndex k K))).app (op ⦋0⦌)
              ((a.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e))
            (h'.ends_app_eq_tensorHom u') :=
        hoPullbackFunctor.map_app_app_vertex _ _ _ _ _ _ _ _ _ rfl
          (congrArg (fun t => (t.app (op (loopIndex k K))).app (op ⦋0⦌) e)
            (ends_comp_tensorHom a)) _
      have h₃ : HaveSameFaces k (relHom u') K
          (((relHomMap a b w).app (op (loopIndex k K))).app (op ⦋0⦌)
            (hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)
              (h.ends_app_eq_tensorHom u)))
          (((relUnit u').app (op (loopIndex k K))).app (op ⦋0⦌)
            ((a.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e)) := by
        rw [← h₁]
        exact (h.relHom u).map (relHomMap a b w)
      exact (relLoopingMap_app_ofParallel k ((curryMap a).app (op ⦋1⦌))
        (relHomMap a b w) (relUnit_comp_relHomMap a b w) K _ e (h.relHom u) h₃).trans
        (relLooping.ofParallel_congr k (relUnit u') K h₃ h₂ rfl)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

/-! ### Closed cells of a functor out of Segal's category -/

variable {n : ℕ}

/-- The closed cell of dimension `k` of a functor `A` out of Segal's category `Γ` on a cell `p`
of `A⟨1⟩` of multi-index `(1, …, 1, K)` that has, in the first `k` directions, the faces of the
image of a cell `e` of `A⟨0⟩`: the cell `p`, with the faces of `e` on its faces and constant
paths. -/
noncomputable def closedCells.ofParallel (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : HaveSameFaces k (A.obj (1 : ℕ)) K p
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e)) :
    ((closedCells k A).obj (op K)) _⦋0⦌ :=
  relLooping.ofParallel k (A.map (SegalGamma.unitHom (1 : ℕ))) K p e h

/-- The cell of `A⟨1⟩` under the closed cell on `p` is `p`. -/
theorem closedCells.toCell_ofParallel (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : HaveSameFaces k (A.obj (1 : ℕ)) K p
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e)) :
    (closedCells.toCell k A K).app (op ⦋0⦌) (closedCells.ofParallel k A K p e h) = p :=
  relLooping.toCell_ofParallel k _ K p e h

/-- A map `α` of functors out of `Γ` sends the closed cell on `p`, with the faces of the image
of `e`, to the closed cell on the image of `p`, with the faces of the image of the image of
`e`. -/
theorem closedCellsMap_app_ofParallel (k : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A')
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : HaveSameFaces k (A.obj (1 : ℕ)) K p
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e))
    (h' : HaveSameFaces k (A'.obj (1 : ℕ)) K
      (((α.app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) p)
      (((A'.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
        (((α.app (0 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) e))) :
    ((closedCellsMap k α).app (op K)).app (op ⦋0⦌) (closedCells.ofParallel k A K p e h) =
      closedCells.ofParallel k A' K (((α.app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) p)
        (((α.app (0 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) e) h' :=
  relLoopingMap_app_ofParallel k _ _ _ K p e h h'

end HigherCat
