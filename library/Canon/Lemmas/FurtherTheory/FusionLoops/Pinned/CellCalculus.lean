import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HoPoint
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Mathlib.Data.ZMod.Defs

/-!
# Horizontal composition of globular cells

* `IsPinned`: the rows are Segal spaces, the row of objects is thin, and 2-cells over a triangle or
  a tetrahedron correspond to the pairs of cells over its first edge and its last face.
* `levelMap_edge_vertex`: the vertices of a simplex, as the ends of its edges.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

/-- The points of the level `(a, 0)` of a bisimplicial space. -/
abbrev levelPoint (W : SimplicialObject (SimplicialObject SSet.{u})) (a : ℕ) : Type u :=
  ((W _⦋a⦌) _⦋0⦌) _⦋0⦌

/-- The image of a point of the level `(a, 0)` under an operator of the first direction. -/
abbrev levelMap {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (x : levelPoint W a) : levelPoint W c :=
  ((W.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The rows are Segal spaces, the row of objects is thin, and 2-cells over a triangle or a
tetrahedron correspond to the pairs of cells over its first edge and its last face. -/
structure IsPinned (W : SimplicialObject (SimplicialObject SSet.{u})) : Prop where
  segal : ∀ a : ℕ, IsSegalSpace (W _⦋a⦌)
  thin : ∀ x y : levelPoint W 0, Subsingleton (SSet.π₀ (mapSpace (W _⦋0⦌) x y))
  bijective_two : ∀ s t : levelPoint W 2, Function.Bijective fun c =>
    (SSet.mapπ₀ (mapSpace.map (W.δ (2 : Fin 3)) s t) c,
      SSet.mapπ₀ (mapSpace.map (W.δ (0 : Fin 3)) s t) c)
  bijective_three : ∀ s t : levelPoint W 3, Function.Bijective fun c =>
    (SSet.mapπ₀ (mapSpace.map (W.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op) s t) c,
      SSet.mapπ₀ (mapSpace.map (W.δ (0 : Fin 4)) s t) c)

namespace IsPinned

variable (hW : IsPinned W) {a c : ℕ}

/-- The 2-cells between two points of the level `(a, 0)`. -/
abbrev Cell (hW : IsPinned W) {a : ℕ} (x y : levelPoint W a) : Type u :=
  (⟨x⟩ : HoPoint (hW.segal a)) ⟶ ⟨y⟩

/-- The image of a cell under an operator, between given names of the images of its ends. -/
noncomputable def face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y) : hW.Cell x' y' := by
  subst hx hy
  exact (HoPoint.map (W.map θ.op)).map f

/-- The arrow of the image of a cell is the image of its arrow. -/
theorem arrow_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y) :
    HoPoint.arrow (hW.face θ hx hy f) = (HoPoint.arrow f).map (W.map θ.op) := by
  subst hx hy
  rfl

/-- Images of composites are composites of images. -/
theorem face_comp (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y z : levelPoint W a} {x' y' z' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (hz : levelMap θ z = z')
    (f : hW.Cell x y) (g : hW.Cell y z) :
    hW.face θ hx hz (f ≫ g) = hW.face θ hx hy f ≫ hW.face θ hy hz g := by
  subst hx hy hz
  exact (HoPoint.map (W.map θ.op)).map_comp f g

/-- Images of identities are identities. -/
theorem face_id (θ : ⦋c⦌ ⟶ ⦋a⦌) {x : levelPoint W a} {x' : levelPoint W c}
    (hx : levelMap θ x = x') : hW.face θ hx hx (𝟙 _) = 𝟙 _ := by
  subst hx
  exact (HoPoint.map (W.map θ.op)).map_id _

/-- Images of invertible cells are invertible. -/
theorem isIso_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y) [IsIso f] :
    IsIso (hW.face θ hx hy f) :=
  ⟨hW.face θ hy hx (inv f), by rw [← hW.face_comp, IsIso.hom_inv_id, hW.face_id],
    by rw [← hW.face_comp, IsIso.inv_hom_id, hW.face_id]⟩

/-- Images along two operators that agree with those along two others agree. -/
theorem face_face_eq {d d' : ℕ} (θ : ⦋d⦌ ⟶ ⦋a⦌) (φ : ⦋c⦌ ⟶ ⦋d⦌) (θ' : ⦋d'⦌ ⟶ ⦋a⦌)
    (φ' : ⦋c⦌ ⟶ ⦋d'⦌) (e : φ ≫ θ = φ' ≫ θ') {x y : levelPoint W a} {x₁ y₁ : levelPoint W d}
    {x₁' y₁' : levelPoint W d'} {x₂ y₂ : levelPoint W c} (h₁ : levelMap θ x = x₁)
    (k₁ : levelMap θ y = y₁) (h₂ : levelMap φ x₁ = x₂) (k₂ : levelMap φ y₁ = y₂)
    (h₁' : levelMap θ' x = x₁') (k₁' : levelMap θ' y = y₁') (h₂' : levelMap φ' x₁' = x₂)
    (k₂' : levelMap φ' y₁' = y₂) (f : hW.Cell x y) :
    hW.face φ h₂ k₂ (hW.face θ h₁ k₁ f) = hW.face φ' h₂' k₂' (hW.face θ' h₁' k₁' f) := by
  apply HoPoint.arrow_injective
  rw [arrow_face, arrow_face, arrow_face, arrow_face, HoArrow.map_map, HoArrow.map_map,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e]

/-- Cells between objects are unique. -/
theorem cell_zero_eq {x y : levelPoint W 0} (f g : hW.Cell x y) : f = g :=
  (hW.thin x y).elim f g

/-- A cell over a triangle is determined by its two short sides, which are arbitrary. -/
theorem existsUnique_two {s t : levelPoint W 2} {x y x' y' : levelPoint W 1}
    (hx : levelMap (SimplexCategory.δ (2 : Fin 3)) s = x)
    (hy : levelMap (SimplexCategory.δ (0 : Fin 3)) s = y)
    (hx' : levelMap (SimplexCategory.δ (2 : Fin 3)) t = x')
    (hy' : levelMap (SimplexCategory.δ (0 : Fin 3)) t = y') (α : hW.Cell x x')
    (β : hW.Cell y y') :
    ∃! w : hW.Cell s t, hW.face _ hx hx' w = α ∧ hW.face _ hy hy' w = β := by
  subst hx hy hx' hy'
  obtain ⟨w, hw, huniq⟩ := (hW.bijective_two s t).existsUnique (α, β)
  exact ⟨w, ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩,
    fun w' h => huniq w' (Prod.ext h.1 h.2)⟩

/-- A cell over a tetrahedron with given first side and last face. -/
theorem exists_three {s t : levelPoint W 3} {x x' : levelPoint W 1} {y y' : levelPoint W 2}
    (hx : levelMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) s = x)
    (hy : levelMap (SimplexCategory.δ (0 : Fin 4)) s = y)
    (hx' : levelMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) t = x')
    (hy' : levelMap (SimplexCategory.δ (0 : Fin 4)) t = y') (α : hW.Cell x x')
    (β : hW.Cell y y') :
    ∃ w : hW.Cell s t, hW.face _ hx hx' w = α ∧ hW.face _ hy hy' w = β := by
  subst hx hy hx' hy'
  obtain ⟨w, hw⟩ := (hW.bijective_three s t).2 (α, β)
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

/-- Images along two operators compose to the image along their composite. -/
theorem levelMap_levelMap {a c d : ℕ} {θ : ⦋d⦌ ⟶ ⦋a⦌} {φ : ⦋c⦌ ⟶ ⦋d⦌} {ψ : ⦋c⦌ ⟶ ⦋a⦌}
    (e : φ ≫ θ = ψ) (x : levelPoint W a) : levelMap φ (levelMap θ x) = levelMap ψ x := by
  subst e
  exact map_op_map_op θ φ x

section Simplex

variable {N : ℕ} {ω : levelPoint W N}

/-- The first side of a triangle of a simplex. -/
theorem levelMap_δ_two (ω : levelPoint W N) (i j k : Fin (N + 1)) :
    levelMap (SimplexCategory.δ (2 : Fin 3)) (triangleOf W ω i j k) = edgeOf W ω i j :=
  δ_two_triangleOf ω i j k

/-- The second side of a triangle of a simplex. -/
theorem levelMap_δ_zero (ω : levelPoint W N) {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    levelMap (SimplexCategory.δ (0 : Fin 3)) (triangleOf W ω i j k) = edgeOf W ω j k :=
  δ_zero_triangleOf ω hij hjk

/-- The long side of a triangle of a simplex. -/
theorem levelMap_δ_one (ω : levelPoint W N) {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    levelMap (SimplexCategory.δ (1 : Fin 3)) (triangleOf W ω i j k) = edgeOf W ω i k := by
  have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k)
      le_sup_left le_sup_left = SimplexCategory.mkOfLe i (i ⊔ k) le_sup_left := by
    ext q
    fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hij, sup_of_le_right hjk, sup_of_le_right (hij.trans hjk)]
  unfold triangleOf edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

variable {i j k l i' j' k' l' : Fin (N + 1)}

variable {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
  {α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')}
  {β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')}

/-- The tetrahedron on four vertices of a simplex. -/
def tetrahedronMap (i j k l : Fin (N + 1)) : ⦋3⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom ⟨![i, i ⊔ j, i ⊔ j ⊔ k, i ⊔ j ⊔ k ⊔ l], by
    rw [Fin.monotone_iff_le_succ]
    intro q
    fin_cases q
    · exact le_sup_left
    · exact le_sup_left
    · exact le_sup_left⟩

end Simplex

end IsPinned

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.IsPinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)
  {ω : levelPoint W 4}

/-- The vertices of a simplex, as the ends of its edges. -/
theorem levelMap_edge_vertex {N : ℕ} (ω : levelPoint W N) {i j : Fin (N + 1)} (hij : i ≤ j) :
    levelMap (SimplexCategory.δ (1 : Fin 2)) (edgeOf W ω i j) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω ∧
      levelMap (SimplexCategory.δ (0 : Fin 2)) (edgeOf W ω i j) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ j) ω := by
  constructor
  · refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q
    rfl
  · refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q
    exact congrArg Fin.val (sup_of_le_right hij)

end HigherCat.Bridge.IsPinned

end FurtherTheory.FusionLoops
