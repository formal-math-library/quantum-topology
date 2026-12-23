/-
Closed cells on the nose: cells whose faces are those of the cell of the unit part under them.
-/
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherCat.ClosedCellsStrict

/-!
# Cells with unit faces

For a functor `A` from Segal's category `Γ` to multisimplicial spaces, the morphisms
`⟨0⟩ ⟶ ⟨1⟩ ⟶ ⟨0⟩` of `Γ` make the unit part `A⟨0⟩` a retract of `A⟨1⟩`. Every cell `p` of
`A⟨1⟩` has a cell of the unit part under it, `closedCells.unitCell A K p`, its image under
`A⟨1⟩ ⟶ A⟨0⟩`. The cell `p`, of multi-index `(1, …, 1, K)` with `k` entries `1`, has unit faces
(`closedCells.HasUnitFaces`) when its faces in the first `k` directions are those of the image
of that cell: it is then closed on the nose, as a closed manifold is a bordism from the empty
manifold to itself, and `closedCells.ofCell k A K p _` is the closed cell on it, with constant
paths. No choice enters: a cell with the faces of the image of any cell of the unit part has
unit faces, and the closed cell does not depend on that cell
(`closedCells.ofParallel_eq_ofCell`). Maps of functors preserve all of this
(`closedCellsMap_app_ofCell`).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- Cells with the same faces have the same faces in the other order. -/
theorem HaveSameFaces.symm {k : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    {K : Fin n → SimplexCategory} {p q : (X.obj (op (loopIndex k K))) _⦋0⦌}
    (h : HaveSameFaces k X K p q) : HaveSameFaces k X K q p :=
  fun L φ i hi hφ => (h L φ i hi hφ).symm

/-- Having the same faces is transitive. -/
theorem HaveSameFaces.trans {k : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    {K : Fin n → SimplexCategory} {p q r : (X.obj (op (loopIndex k K))) _⦋0⦌}
    (h : HaveSameFaces k X K p q) (h' : HaveSameFaces k X K q r) : HaveSameFaces k X K p r :=
  fun L φ i hi hφ => (h L φ i hi hφ).trans (h' L φ i hi hφ)

/-- If the levels of `X` with an entry `⦋0⦌` at one of the first `k` places have at most one
vertex, any two cells of multi-index `(1, …, 1, K)` have the same faces in the first `k`
directions: a structure map that is constant at such a place factors through such a level. -/
theorem haveSameFaces_of_subsingleton {k : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    {K : Fin n → SimplexCategory}
    (hX : ∀ i : Fin (n + k), (i : ℕ) < k →
      Subsingleton ((X.obj (op (CubeBoundary.zeroAt (loopIndex k K) i))) _⦋0⦌))
    (p q : (X.obj (op (loopIndex k K))) _⦋0⦌) : HaveSameFaces k X K p q := by
  intro L φ i hi hφ
  have hδ : ((φ i).toOrderHom 0 : ℕ) ≤ ((loopIndex k K) i).len :=
    Nat.lt_succ_iff.mp ((φ i).toOrderHom 0).isLt
  have e := CubeBoundary.collapseHom_comp_faceHom φ i _ hδ
    fun t => congrArg Fin.val (hφ t 0)
  have e' : X.map φ.op = X.map (CubeBoundary.faceHom (loopIndex k K) i _ hδ).op ≫
      X.map (CubeBoundary.collapseHom φ i).op := by
    rw [← X.map_comp, ← op_comp, e]
  have key : ∀ t : (X.obj (op (loopIndex k K))) _⦋0⦌, (X.map φ.op).app (op ⦋0⦌) t =
      (X.map (CubeBoundary.collapseHom φ i).op).app (op ⦋0⦌)
        ((X.map (CubeBoundary.faceHom (loopIndex k K) i _ hδ).op).app (op ⦋0⦌) t) := fun t =>
    congrArg (fun s => s.app (op ⦋0⦌) t) e'
  rw [key p, key q]
  exact congrArg _ ((hX i hi).elim _ _)

/-- The closed cell on `p` depends on the cell `e` of the source only through the faces of
`e`: two cells of the source with the same faces give the same closed cell. -/
theorem relLooping.ofParallel_eq_of_haveSameFaces :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex k K))) _⦋0⦌)
      (e e' : (U.obj (op (loopIndex k K))) _⦋0⦌)
      (h : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e))
      (h' : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e'))
      (_ : HaveSameFaces k U K e e'),
      relLooping.ofParallel k u K p e h = relLooping.ofParallel k u K p e' h'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, _, u, K, p, e, e', h, h', he => by
      obtain ⟨he₁, he₂⟩ := haveSameFaces_succ_iff.mp he
      have hv : hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)
          (h.ends_app_eq_tensorHom u) =
          hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e')
            (h'.ends_app_eq_tensorHom u) :=
        hoPullback.vertex_congr _ rfl he₁
      have h₁ : HaveSameFaces k (relHom u) K
          (hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e')
            (h'.ends_app_eq_tensorHom u))
          (((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌) e) :=
        Eq.mp (congrArg (fun t => HaveSameFaces k (relHom u) K t
          (((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌) e)) hv) (h.relHom u)
      exact (relLooping.ofParallel_congr k (relUnit u) K (h.relHom u) hv rfl).trans
        (relLooping.ofParallel_eq_of_haveSameFaces k (relUnit u) K _ e e' h₁ (h'.relHom u) he₂)

/-! ### The closed cell on a cell, by iteration -/

/-- A map of (n+k)-uple simplicial spaces with a cell of its target of multi-index
`(1, …, 1, K)`, with `k` entries `1`, that has, in the first `k` directions, the faces of the
image of a cell of its source: the map, the two cells and the proof. -/
def Parallel (k : ℕ) (K : Fin n → SimplexCategory) : Type (u + 1) :=
  Σ f : Arrow (NUpleSimplicialSpace.{u} (n + k)),
    {q : (f.right.obj (op (loopIndex k K))) _⦋0⦌ × (f.left.obj (op (loopIndex k K))) _⦋0⦌ //
      HaveSameFaces k f.right K q.1 ((f.hom.app (op (loopIndex k K))).app (op ⦋0⦌) q.2)}

/-- One step of the iteration: the arrow `p` of the target, with the ends of the arrow `e` of
the source and constant paths, is an arrow with both ends in the source, and it has the faces
of the image of `e` in the next `k` directions. -/
noncomputable def Parallel.step {k : ℕ} {K : Fin n → SimplexCategory}
    (d : Parallel.{u} (k + 1) K) : Parallel.{u} k K :=
  ⟨Arrow.mk (relUnit d.1.hom),
    ⟨(hoPullback.vertex d.2.1.1 ((d.1.left.ends.app (op (loopIndex k K))).app (op ⦋0⦌) d.2.1.2)
      (d.2.2.ends_app_eq_tensorHom d.1.hom), d.2.1.2), d.2.2.relHom d.1.hom⟩⟩

/-- The closed cell on a cell `p` with the faces of the image of a cell `e` of the source: the
cell `p`, with the faces of `e` on its faces and constant paths. For `k = 0` it is `p`; for
`k + 1` it is the closed cell of the next step. -/
noncomputable def Parallel.cell (k : ℕ) {K : Fin n → SimplexCategory} :
    (d : Parallel.{u} k K) → (((relLoopingFunctor k).obj d.1).obj (op K)) _⦋0⦌ :=
  k.rec (motive := fun k => ∀ d : Parallel.{u} k K,
      (((relLoopingFunctor k).obj d.1).obj (op K)) _⦋0⦌)
    (fun d => d.2.1.1) (fun _ ih d => ih d.step)

/-- The closed cell of the iteration is the closed cell `relLooping.ofParallel`. -/
theorem Parallel.cell_mk :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex k K))) _⦋0⦌)
      (e : (U.obj (op (loopIndex k K))) _⦋0⦌)
      (h : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e)),
      Parallel.cell k (K := K) ⟨Arrow.mk u, ⟨(p, e), h⟩⟩ = relLooping.ofParallel k u K p e h
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, _, u, K, p, e, h =>
      Parallel.cell_mk k (relUnit u) K
        (hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)
          (h.ends_app_eq_tensorHom u)) e (h.relHom u)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

/-- The unique morphism from `⟨m⟩` to `⟨0⟩` in Segal's category `Γ`. -/
def SegalGamma.zeroHom (m : SegalGamma) : @Quiver.Hom SegalGamma _ m (0 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun _ => 0
      map_point := rfl }

/-- The morphism `⟨0⟩ ⟶ ⟨m⟩ ⟶ ⟨0⟩` of `Γ` is the identity. -/
theorem SegalGamma.unitHom_comp_zeroHom (m : SegalGamma) :
    SegalGamma.unitHom m ≫ SegalGamma.zeroHom m = 𝟙 _ :=
  SegalGamma.hom_zero_ext _ _

variable {n : ℕ}

/-- The cell of the unit part `A⟨0⟩` under a cell `p` of `A⟨1⟩`: its image under the map
`A⟨1⟩ ⟶ A⟨0⟩` of the morphism `⟨1⟩ ⟶ ⟨0⟩` of `Γ`. -/
def closedCells.unitCell (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ((A.obj (0 : ℕ)).obj (op K)) _⦋0⦌ :=
  ((A.map (SegalGamma.zeroHom (1 : ℕ))).app (op K)).app (op ⦋0⦌) p

/-- The cell of the unit part under the image of a cell `e` of the unit part is `e`. -/
theorem closedCells.unitCell_unit (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (K : Fin n → SimplexCategory) (e : ((A.obj (0 : ℕ)).obj (op K)) _⦋0⦌) :
    closedCells.unitCell A K
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op K)).app (op ⦋0⦌) e) = e := by
  have h : A.map (SegalGamma.unitHom (1 : ℕ)) ≫ A.map (SegalGamma.zeroHom (1 : ℕ)) = 𝟙 _ := by
    rw [← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
  exact congrArg (fun t => (t.app (op K)).app (op ⦋0⦌) e) h

/-- The cell of the unit part under a cell is natural for the structure maps. -/
theorem closedCells.unitCell_map (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {K L : Fin n → SimplexCategory} (φ : L ⟶ K) (p : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    closedCells.unitCell A L (((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p) =
      ((A.obj (0 : ℕ)).map φ.op).app (op ⦋0⦌) (closedCells.unitCell A K p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p) ((A.map (SegalGamma.zeroHom (1 : ℕ))).naturality φ.op)

/-- A map of functors out of `Γ` carries the cell of the unit part under a cell to the cell of
the unit part under its image. -/
theorem closedCells.unitCell_app {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (α : A ⟶ A')
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    closedCells.unitCell A' K (((α.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) p) =
      ((α.app (0 : ℕ)).app (op K)).app (op ⦋0⦌) (closedCells.unitCell A K p) :=
  congrArg (fun t => (t.app (op K)).app (op ⦋0⦌) p) (α.naturality (SegalGamma.zeroHom (1 : ℕ))).symm

/-- If a cell `p` of `A⟨1⟩` has, in the first `k` directions, the faces of the image of a cell
`e` of the unit part `A⟨0⟩`, then `e` has the faces of the cell of the unit part under `p`. -/
theorem closedCells.haveSameFaces_unitCell (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : HaveSameFaces k (A.obj (1 : ℕ)) K p
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e)) :
    HaveSameFaces k (A.obj (0 : ℕ)) K e (closedCells.unitCell A (loopIndex k K) p) := by
  intro L φ i hi hφ
  have h₁ := h L φ i hi hφ
  have h₂ : ((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e) =
      ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op L)).app (op ⦋0⦌)
        (((A.obj (0 : ℕ)).map φ.op).app (op ⦋0⦌) e) :=
    congrArg (fun t => t.app (op ⦋0⦌) e)
      ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality φ.op).symm
  exact ((closedCells.unitCell_unit A L _).symm.trans
    (congrArg (closedCells.unitCell A L) (h₂.symm.trans h₁.symm))).trans
    (closedCells.unitCell_map A φ p)

/-- A cell `p` of `A⟨1⟩` of multi-index `(1, …, 1, K)`, with `k` entries `1`, has unit faces: in
the first `k` directions it has the faces of the image of the cell of the unit part under it.
Such a cell is closed on the nose, as a closed manifold is a bordism from the empty manifold
to itself. -/
def closedCells.HasUnitFaces (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌) : Prop :=
  HaveSameFaces k (A.obj (1 : ℕ)) K p
    (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
      (closedCells.unitCell A (loopIndex k K) p))

/-- A cell with the faces of the image of some cell of the unit part has unit faces. -/
theorem closedCells.hasUnitFaces_of_haveSameFaces (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : HaveSameFaces k (A.obj (1 : ℕ)) K p
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e)) :
    closedCells.HasUnitFaces k A K p :=
  h.trans ((closedCells.haveSameFaces_unitCell k A K p e h).map
    (A.map (SegalGamma.unitHom (1 : ℕ))))

/-- The closed cell of dimension `k` on a cell `p` of `A⟨1⟩` with unit faces: the cell `p`, with
the faces of the cell of the unit part under it on its faces and constant paths. -/
noncomputable def closedCells.ofCell (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k A K p) : ((closedCells k A).obj (op K)) _⦋0⦌ :=
  Parallel.cell k ⟨Arrow.mk (A.map (SegalGamma.unitHom (1 : ℕ))),
    ⟨(p, closedCells.unitCell A (loopIndex k K) p), h⟩⟩

/-- The closed cell on a cell `p` with unit faces is the closed cell on `p` with the faces of
the cell of the unit part under it and constant paths. -/
theorem closedCells.ofCell_eq_ofParallel (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k A K p) :
    closedCells.ofCell k A K p h =
      closedCells.ofParallel k A K p (closedCells.unitCell A (loopIndex k K) p) h :=
  Parallel.cell_mk k _ K p _ h

/-- The cell of `A⟨1⟩` under the closed cell on `p` is `p`. -/
theorem closedCells.toCell_ofCell (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k A K p) :
    (closedCells.toCell k A K).app (op ⦋0⦌) (closedCells.ofCell k A K p h) = p :=
  (congrArg _ (closedCells.ofCell_eq_ofParallel k A K p h)).trans
    (closedCells.toCell_ofParallel k A K p _ h)

/-- The closed cell on `p` with the faces of a cell `e` of the unit part and constant paths is
the closed cell on `p`: it does not depend on the cell of the unit part with these faces. -/
theorem closedCells.ofParallel_eq_ofCell (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : HaveSameFaces k (A.obj (1 : ℕ)) K p
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e)) :
    closedCells.ofParallel k A K p e h =
      closedCells.ofCell k A K p (closedCells.hasUnitFaces_of_haveSameFaces k A K p e h) :=
  (relLooping.ofParallel_eq_of_haveSameFaces k _ K p e _ h _
    (closedCells.haveSameFaces_unitCell k A K p e h)).trans
    (closedCells.ofCell_eq_ofParallel k A K p _).symm

/-- A map of functors out of `Γ` carries cells with unit faces to cells with unit faces. -/
theorem closedCells.HasUnitFaces.app {k : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (α : A ⟶ A') {K : Fin n → SimplexCategory}
    {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌} (h : closedCells.HasUnitFaces k A K p) :
    closedCells.HasUnitFaces k A' K (((α.app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) p) := by
  have h₁ := HaveSameFaces.map (α.app (1 : ℕ)) h
  have h₂ : ((α.app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌)
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
        (closedCells.unitCell A (loopIndex k K) p)) =
      ((A'.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
        (closedCells.unitCell A' (loopIndex k K)
          (((α.app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) p)) := by
    rw [closedCells.unitCell_app α]
    exact congrArg (fun t => (t.app (op (loopIndex k K))).app (op ⦋0⦌)
      (closedCells.unitCell A (loopIndex k K) p)) (α.naturality (SegalGamma.unitHom (1 : ℕ)))
  unfold closedCells.HasUnitFaces
  rw [← h₂]
  exact h₁

/-- A map `α` of functors out of `Γ` sends the closed cell on a cell `p` with unit faces to the
closed cell on the image of `p`. -/
theorem closedCellsMap_app_ofCell (k : ℕ) {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (α : A ⟶ A') (K : Fin n → SimplexCategory)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌) (h : closedCells.HasUnitFaces k A K p) :
    ((closedCellsMap k α).app (op K)).app (op ⦋0⦌) (closedCells.ofCell k A K p h) =
      closedCells.ofCell k A' K (((α.app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) p)
        (h.app α) := by
  have h' : HaveSameFaces k (A'.obj (1 : ℕ)) K
      (((α.app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) p)
      (((A'.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
        (((α.app (0 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌)
          (closedCells.unitCell A (loopIndex k K) p))) := by
    have := h.app α
    unfold closedCells.HasUnitFaces at this
    rwa [closedCells.unitCell_app α] at this
  exact ((congrArg _ (closedCells.ofCell_eq_ofParallel k A K p h)).trans
    (closedCellsMap_app_ofParallel k α K p _ h h')).trans
    (closedCells.ofParallel_eq_ofCell k A' K _ _ h')

/-! ### The iterated bar construction -/

namespace barGamma

variable (k : ℕ) (M : Type u) [AddCommMonoid M]

/-- In the `k`-fold bar construction of a commutative monoid every cell of the shape
`(1, …, 1)` has unit faces: its faces lie in levels with an entry `⦋0⦌`, which are points. -/
theorem hasUnitFaces
    (p : ((((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
      (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) :
    closedCells.HasUnitFaces k ((barGamma (0 + k)).obj (AddCommMonCat.of M)) (zeroIndex 0) p :=
  haveSameFaces_of_subsingleton (fun i _ => ⟨fun c c' =>
    cell_eq_of_len_eq_zero (i := i) (by rw [CubeBoundary.zeroAt_len, if_pos rfl]) c c'⟩) _ _

/-- A closed cell of the `k`-fold bar construction of a commutative monoid is the closed cell
on the cell under it. -/
theorem ofCell_toCell
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj) :
    closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M)) (zeroIndex 0)
        ((closedCells.toCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
          (zeroIndex 0)).app (op ⦋0⦌) c) (hasUnitFaces k M _) = c :=
  (closedCells_toCell_app_bijective k M).1 (closedCells.toCell_ofCell k _ (zeroIndex 0) _ _)

end barGamma

end HigherCat
