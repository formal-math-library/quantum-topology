import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Closed cells in one more direction as the arrows of a category

The closed cells of dimension `k` of a functor `A` out of Segal's category `Γ` to
`(n + k)`-uple simplicial spaces form an `n`-uple simplicial space.  A cell of `A⟨1⟩` with unit
faces in its first `k` directions gives a point of it, and this is natural in the last `n`
directions.  For `n = 1` these points are the objects and the arrows of the homotopy category of
the closed cells, and a cell of multi-index `(1, …, 1, 2)` composes the classes of its faces.  For
the bordism categories this is the category of closed `k`-manifolds and of `(k + 1)`-dimensional
bordisms between them.

## Main definitions and results

* `FurtherNotions.ClosedCells.map_ofCell`: the point given by a cell with unit faces is natural.
* `FurtherNotions.ClosedCells.cell`, `FurtherNotions.ClosedCells.obj`: the points and the objects given
  by closed cells, for `n = 1`.
* `FurtherNotions.ClosedCells.hom`, `FurtherNotions.ClosedCells.hom_comp`, `FurtherNotions.ClosedCells.hom_id`:
  the classes of the closed cells of multi-index `(1, …, 1, 1)`, their composites and the
  identities.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat NUpleSimplicialSpace

namespace FurtherNotions.ClosedCells

section Naturality

variable {n k : ℕ}

/-- Two cells with the same faces in the first `k` directions have images with the same faces
there under every map in the last directions. -/
theorem haveSameFaces_map {X : NUpleSimplicialSpace.{w} (n + k)} {K K' : Fin n → SimplexCategory}
    (ψ : K ⟶ K') {p q : (X.obj (op (loopIndex k K'))) _⦋0⦌} (h : HaveSameFaces k X K' p q) :
    HaveSameFaces k X K ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
      ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) q) := fun L φ i hi hφ => by
  have e := fun t => congrArg (fun s => s.app (op ⦋0⦌) t) (X.map_comp (loopIndexMap k ψ).op φ.op)
  exact (e p).symm.trans ((h L _ i hi fun a b =>
    congrArg (loopIndexMap k ψ i).toOrderHom (hφ a b)).trans (e q))

/-- A structure map of the space of arrows with both ends in the source of a map `u` sends the
vertex of an arrow and two objects, with constant paths, to the vertex of their images. -/
theorem relHom_map_vertex {m : ℕ} {U X : NUpleSimplicialSpace.{w} (m + 1)} (u : U ⟶ X)
    {L L' : Fin m → SimplexCategory} (φ : L ⟶ L') (p : ((X.curry _⦋1⦌).obj (op L')) _⦋0⦌)
    (y : ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj (op L')) _⦋0⦌)
    (h : (X.ends.app (op L')).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L')).app (op ⦋0⦌) y)
    {p' : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌}
    {y' : ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj (op L)) _⦋0⦌}
    (hp : ((X.curry _⦋1⦌).map φ.op).app (op ⦋0⦌) p = p')
    (hy : ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map φ.op).app (op ⦋0⦌) y = y')
    (h' : (X.ends.app (op L)).app (op ⦋0⦌) p' =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌) y') :
    ((relHom u).map φ.op).app (op ⦋0⦌) (hoPullback.vertex p y h) = hoPullback.vertex p' y' h' :=
  hoPullbackFunctor.map_app_vertex φ.op p y h hp hy h'

/-- The closed cell on a cell `p` of the target and a cell `e` of the source of a map `u` with the
same faces, with constant paths, is natural in the last directions. -/
theorem map_ofParallel : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k)} (u : U ⟶ X)
    {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K') (p : (X.obj (op (loopIndex k K'))) _⦋0⦌)
    (e : (U.obj (op (loopIndex k K'))) _⦋0⦌)
    (h : HaveSameFaces k X K' p ((u.app (op (loopIndex k K'))).app (op ⦋0⦌) e))
    (h' : HaveSameFaces k X K ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
      ((u.app (op (loopIndex k K))).app (op ⦋0⦌)
        ((U.map (loopIndexMap k ψ).op).app (op ⦋0⦌) e))),
    ((relLooping k u).map ψ.op).app (op ⦋0⦌) (relLooping.ofParallel k u K' p e h) =
      relLooping.ofParallel k u K ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
        ((U.map (loopIndexMap k ψ).op).app (op ⦋0⦌) e) h'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, X, u, K, K', ψ, p, e, h, h' => by
    have hv := relHom_map_vertex u (loopIndexMap k ψ) p
      ((U.ends.app (op (loopIndex k K'))).app (op ⦋0⦌) e) (h.ends_app_eq_tensorHom u) rfl
      (congrArg (fun t => t.app (op ⦋0⦌) e) (U.ends.naturality (loopIndexMap k ψ).op)).symm
      (h'.ends_app_eq_tensorHom u)
    have h₁ := congrArg (fun t => t.app (op ⦋0⦌) e) ((relUnit u).naturality (loopIndexMap k ψ).op)
    have h₂ := (haveSameFaces_map ψ (h.relHom u)).trans fun L φ i _ _ =>
      congrArg (((relHom u).map φ.op).app (op ⦋0⦌)) h₁.symm
    exact (map_ofParallel k (relUnit u) ψ _ e (h.relHom u) h₂).trans
      (relLooping.ofParallel_congr k (relUnit u) K h₂ hv rfl)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k)} {K K' : Fin n → SimplexCategory}

/-- The image of a cell with unit faces under a map in the last directions has unit faces. -/
theorem hasUnitFaces_map (ψ : K ⟶ K') {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K'))) _⦋0⦌}
    (h : closedCells.HasUnitFaces k A K' p) :
    closedCells.HasUnitFaces k A K
      (((A.obj (1 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌) p) := by
  refine closedCells.hasUnitFaces_of_haveSameFaces k A K _
    (((A.obj (0 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌)
      (closedCells.unitCell A (loopIndex k K') p)) ((haveSameFaces_map ψ h).trans
    fun L φ i _ _ => congrArg (((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)) ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) (closedCells.unitCell A (loopIndex k K') p))
    ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality (loopIndexMap k ψ).op).symm

/-- The closed cell on a cell with unit faces is natural in the last directions. -/
theorem map_ofCell (ψ : K ⟶ K') (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K'))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k A K' p) :
    ((closedCells k A).map ψ.op).app (op ⦋0⦌) (closedCells.ofCell k A K' p h) =
      closedCells.ofCell k A K (((A.obj (1 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
        (hasUnitFaces_map ψ h) := by
  have h' : HaveSameFaces k (A.obj (1 : ℕ)) K _ _ := hasUnitFaces_map ψ h
  rw [closedCells.unitCell_map] at h'
  rw [closedCells.ofCell_eq_ofParallel]
  exact (map_ofParallel k _ ψ p _ h h').trans (closedCells.ofParallel_eq_ofCell k A K _ _ h')

end Naturality

section Arrows

/-- The multi-index `(1, …, 1, K)` with `k` entries `1`. -/
def index (k : ℕ) (K : SimplexCategory) : Fin (1 + k) → SimplexCategory :=
  loopIndex k ((consFunctor 0).obj (K, zeroIndex 0))

/-- The map of multi-indices `(1, …, 1, K)` given by a map in the last direction. -/
def indexMap (k : ℕ) {K K' : SimplexCategory} (f : K ⟶ K') : index k K ⟶ index k K' :=
  loopIndexMap k ((consFunctor 0).map
    ((f, 𝟙 (zeroIndex 0)) : ((K, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
      (K', zeroIndex 0)))

variable (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k))

/-- The cells of multi-index `(1, …, 1, K)` of `A⟨1⟩` with unit faces in the first `k`
directions: the closed ones. -/
def IsClosed {K : SimplexCategory} (q : ((A.obj (1 : ℕ)).obj (op (index k K))) _⦋0⦌) : Prop :=
  closedCells.HasUnitFaces k A ((consFunctor 0).obj (K, zeroIndex 0)) q

/-- The closed cells of dimension `k`, as a simplicial space in the one direction left. -/
noncomputable abbrev space : SimplicialObject SSet.{w} :=
  (closedCells k (n := 1) A).zeroSlice

variable {k A}

/-- The point of the closed cells of dimension `k` given by a closed cell of multi-index
`(1, …, 1, K)`. -/
noncomputable def cell {K : SimplexCategory}
    {q : ((A.obj (1 : ℕ)).obj (op (index k K))) _⦋0⦌} (h : IsClosed k A q) :
    ((space k A).obj (op K)) _⦋0⦌ :=
  closedCells.ofCell k (n := 1) A ((consFunctor 0).obj (K, zeroIndex 0)) q h

/-- The image of a closed cell under a map in the last direction is closed. -/
theorem IsClosed.map {K K' : SimplexCategory} (f : K ⟶ K')
    {q : ((A.obj (1 : ℕ)).obj (op (index k K'))) _⦋0⦌} (h : IsClosed k A q) :
    IsClosed k A (((A.obj (1 : ℕ)).map (indexMap k f).op).app (op ⦋0⦌) q) :=
  hasUnitFaces_map _ h

/-- The point given by a closed cell is natural in the last direction. -/
theorem map_cell {K K' : SimplexCategory} (f : K ⟶ K')
    {q : ((A.obj (1 : ℕ)).obj (op (index k K'))) _⦋0⦌} (h : IsClosed k A q) :
    ((space k A).map f.op).app (op ⦋0⦌) (cell h) = cell (h.map f) :=
  map_ofCell _ q h

/-- Equal closed cells give equal points. -/
theorem cell_congr {K : SimplexCategory} {q q' : ((A.obj (1 : ℕ)).obj (op (index k K))) _⦋0⦌}
    (h : IsClosed k A q) (h' : IsClosed k A q') (e : q = q') : cell h = cell h' := by
  subst e
  rfl

/-- The object of the closed cells of dimension `k` given by a cell of multi-index `(1, …, 1, 0)`
with unit faces in the first `k` directions. -/
noncomputable def obj {q : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (h : closedCells.HasUnitFaces k A (zeroIndex 1) q) : (closedCells k (n := 1) A).Obj :=
  closedCells.ofCell k (n := 1) A (zeroIndex 1) q h

/-- The object given by a cell of multi-index `(1, …, 1, 0)`, as a point of level `0`, is the
point given by that cell. -/
theorem objZero_obj {q : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (h : closedCells.HasUnitFaces k A (zeroIndex 1) q) :
    (closedCells k (n := 1) A).objZero (obj h) =
      cell (K := ⦋0⦌) (hasUnitFaces_map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) h) :=
  map_ofCell _ q h

/-- The morphism between the objects `x` and `y` of the homotopy category of the closed cells of
dimension `k` given by a closed cell of multi-index `(1, …, 1, 1)` from `x` to `y`. -/
noncomputable def hom {x y : (closedCells k (n := 1) A).Obj}
    {q : ((A.obj (1 : ℕ)).obj (op (index k ⦋1⦌))) _⦋0⦌} (h : IsClosed k A q)
    (hs : edgeSource (space k A) (cell h) = (closedCells k (n := 1) A).objZero x)
    (ht : edgeTarget (space k A) (cell h) = (closedCells k (n := 1) A).objZero y) :
    hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homOfEdge (cell h) hs ht

/-- Equal closed cells give equal morphisms. -/
theorem hom_congr {x y : (closedCells k (n := 1) A).Obj}
    {q q' : ((A.obj (1 : ℕ)).obj (op (index k ⦋1⦌))) _⦋0⦌} (h : IsClosed k A q)
    (h' : IsClosed k A q') (e : q = q')
    (hs : edgeSource (space k A) (cell h) = (closedCells k (n := 1) A).objZero x)
    (ht : edgeTarget (space k A) (cell h) = (closedCells k (n := 1) A).objZero y)
    (hs' : edgeSource (space k A) (cell h') = (closedCells k (n := 1) A).objZero x)
    (ht' : edgeTarget (space k A) (cell h') = (closedCells k (n := 1) A).objZero y) :
    hom h hs ht = hom h' hs' ht' :=
  hoCat.homOfEdge_congr _ (cell_congr h h' e) hs ht hs' ht'

/-- A closed cell of multi-index `(1, …, 1, 2)` composes its faces. -/
theorem hom_comp {t : ((A.obj (1 : ℕ)).obj (op (index k ⦋2⦌))) _⦋0⦌} (h : IsClosed k A t)
    {x y z : (closedCells k (n := 1) A).Obj}
    (hx : triangleVertex (space k A) (cell h) 0 = (closedCells k (n := 1) A).objZero x)
    (hy : triangleVertex (space k A) (cell h) 1 = (closedCells k (n := 1) A).objZero y)
    (hz : triangleVertex (space k A) (cell h) 2 = (closedCells k (n := 1) A).objZero z)
    (hs₂ : edgeSource (space k A) (cell (h.map (SimplexCategory.δ 2))) = _)
    (ht₂ : edgeTarget (space k A) (cell (h.map (SimplexCategory.δ 2))) = _)
    (hs₀ : edgeSource (space k A) (cell (h.map (SimplexCategory.δ 0))) = _)
    (ht₀ : edgeTarget (space k A) (cell (h.map (SimplexCategory.δ 0))) = _)
    (hs₁ : edgeSource (space k A) (cell (h.map (SimplexCategory.δ 1))) = _)
    (ht₁ : edgeTarget (space k A) (cell (h.map (SimplexCategory.δ 1))) = _) :
    hom (x := x) (y := y) (h.map (SimplexCategory.δ 2)) hs₂ ht₂ ≫
        hom (x := y) (y := z) (h.map (SimplexCategory.δ 0)) hs₀ ht₀ =
      hom (x := x) (y := z) (h.map (SimplexCategory.δ 1)) hs₁ ht₁ := by
  have key := hoCat.homOfEdge_comp_of_triangle (closedCells k (n := 1) A) (cell h) hx hy hz
  exact ((congrArg₂ (· ≫ ·)
    (hoCat.homOfEdge_congr _ (map_cell (SimplexCategory.δ 2) h).symm _ _ _ _)
    (hoCat.homOfEdge_congr _ (map_cell (SimplexCategory.δ 0) h).symm _ _ _ _)).trans
    key).trans (hoCat.homOfEdge_congr _ (map_cell (SimplexCategory.δ 1) h) _ _ _ _)

/-- The degenerate closed cell of multi-index `(1, …, 1, 1)` on a closed cell of multi-index
`(1, …, 1, 0)` gives the identity. -/
theorem hom_id {x : (closedCells k (n := 1) A).Obj}
    {q : ((A.obj (1 : ℕ)).obj (op (index k ⦋0⦌))) _⦋0⦌} (h : IsClosed k A q)
    (hs : edgeSource (space k A) (cell (h.map (SimplexCategory.σ 0))) =
      (closedCells k (n := 1) A).objZero x)
    (ht : edgeTarget (space k A) (cell (h.map (SimplexCategory.σ 0))) =
      (closedCells k (n := 1) A).objZero x) :
    hom (h.map (SimplexCategory.σ 0)) hs ht = 𝟙 (hoCat.mk x) := by
  have e : ((space k A).σ 0).app (op ⦋0⦌) (cell h) = cell (h.map (SimplexCategory.σ 0)) :=
    map_cell (SimplexCategory.σ 0) h
  exact (hoCat.homOfEdge_congr _ e.symm _ _ (e ▸ hs) (e ▸ ht)).trans
    (hoCat.homOfEdge_σ (closedCells k (n := 1) A) x (cell h) _ _)

end Arrows

end FurtherNotions.ClosedCells
