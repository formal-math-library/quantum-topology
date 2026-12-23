/-
Regions moved by a simplicial group whose simplices have supports.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Carriers
import Mathlib.Algebra.Order.Group.End

/-!
# Regions moved by a simplicial group with supports

Let the vertices of a simplicial group `G` act on a preorder of regions and on the values of a
functor `L` on regions, and assume that the simplices of `G` have supports, so that a vertex acts
trivially on the value at `b` if it is joined to `1` by an edge supported in `b`.  Then a simplex
carries `a` into `b` if its first vertex does and if it is constant outside `b`.

## Main definitions

* `FurtherProofs.BlobAction.Coefficients.Action`: actions of a group on a functor on a preorder.
* `FurtherProofs.BlobAction.RegionAction`: actions of the vertices, with supports.
* `FurtherProofs.BlobAction.RegionAction.carriers`: the simplices that carry regions.
-/

open CategoryTheory Opposite Simplicial

universe u v w

noncomputable section

namespace FurtherProofs.BlobAction

/-- An action of a group on the values of a functor on a preorder, for a given action `move` on the
preorder. -/
structure Coefficients.Action {k : Type u} [CommRing k] {K : Type v} [Preorder K] {Γ : Type*}
    [Group Γ] (move : Γ →* (K ≃o K)) (L : Coefficients.{u, v, w} k K) where
  /-- The map of the values given by an element of the group that moves `a` below `b`. -/
  push : ∀ (i : ℕ) {g : Γ} {a b : K}, move g a ≤ b → (L.X i a →ₗ[k] L.X i b)
  push_one : ∀ (i : ℕ) {a b : K} (h : move 1 a ≤ b) (h' : a ≤ b) (x : L.X i a),
    push i h x = L.res i h' x
  push_push : ∀ (i : ℕ) {g g' : Γ} {a b c : K} (h : move g a ≤ b) (h' : move g' b ≤ c)
    (h'' : move (g' * g) a ≤ c) (x : L.X i a), push i h' (push i h x) = push i h'' x
  d_push : ∀ (i : ℕ) {g : Γ} {a b : K} (h : move g a ≤ b) (x : L.X (i + 1) a),
    L.d i b (push (i + 1) h x) = push i h (L.d i a x)

namespace Coefficients.Action

variable {k : Type u} [CommRing k] {K : Type v} [Preorder K] {L : Coefficients.{u, v, w} k K}
  {Γ : Type*} [Group Γ] {move : Γ →* (K ≃o K)}

theorem move_one_le {a b : K} : move 1 a ≤ b ↔ a ≤ b := by
  rw [map_one]
  rfl

theorem move_mul_le {g g' : Γ} {a b c : K} (h : move g a ≤ b) (h' : move g' b ≤ c) :
    move (g' * g) a ≤ c := by
  rw [map_mul]
  exact ((move g').monotone h).trans h'

variable (A : L.Action move)

theorem push_congr (i : ℕ) {g g' : Γ} (e : g = g') {a b : K} (h : move g a ≤ b)
    (h' : move g' a ≤ b) (x : L.X i a) : A.push i h x = A.push i h' x := by
  subst e
  rfl

theorem res_push (i : ℕ) {g : Γ} {a b c : K} (h : move g a ≤ b) (h' : b ≤ c) (x : L.X i a) :
    L.res i h' (A.push i h x) = A.push i (h.trans h') x := by
  have h₁ := (move_one_le (move := move)).2 h'
  rw [← A.push_one i h₁, A.push_push i h h₁ (move_mul_le h h₁)]
  exact A.push_congr i (one_mul g) _ _ x

theorem push_res (i : ℕ) {g : Γ} {a b c : K} (h : a ≤ b) (h' : move g b ≤ c) (x : L.X i a) :
    A.push i h' (L.res i h x) = A.push i (((move g).monotone h).trans h') x := by
  have h₁ := (move_one_le (move := move)).2 h
  rw [← A.push_one i h₁, A.push_push i h₁ h' (move_mul_le h₁ h')]
  exact A.push_congr i (mul_one g) _ _ x

/-- The map of the functor given by an element of the group. -/
def hom (g : Γ) : CoefficientsHom L L (move g : K →o K) where
  app i a := A.push i (le_refl (move g a))
  res_app i _ _ h x := (A.res_push i _ _ x).trans (A.push_res i h _ x).symm
  d_app i _ x := A.d_push i _ x

end Coefficients.Action

section Vertices

variable {G : SimplicialObject GrpCat.{v}}

/-- A vertex of a simplex. -/
def vertex {n : SimplexCategoryᵒᵖ} (j : Fin (n.unop.len + 1)) : G.obj n →* G _⦋0⦌ :=
  (G.map (SimplexCategory.const ⦋0⦌ n.unop j).op).hom

/-- The degenerate simplex on a vertex. -/
def constant (n : SimplexCategoryᵒᵖ) : G _⦋0⦌ →* G.obj n :=
  (G.map (SimplexCategory.const n.unop ⦋0⦌ 0).op).hom

theorem map_map_apply {l m n : SimplexCategoryᵒᵖ} (θ : l ⟶ m) (θ' : m ⟶ n) (g : G.obj l) :
    G.map θ' (G.map θ g) = G.map (θ ≫ θ') g := by
  rw [G.map_comp]
  rfl

theorem vertex_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (j : Fin (n.unop.len + 1)) (g : G.obj m) :
    vertex j (G.map θ g) = vertex (θ.unop.toOrderHom j) g :=
  map_map_apply θ _ g

theorem map_constant {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (g : G _⦋0⦌) :
    G.map θ (constant m g) = constant n g := by
  refine (map_map_apply _ θ g).trans ?_
  exact congrArg (fun θ : n.unop ⟶ ⦋0⦌ => G.map θ.op g) (SimplexCategory.eq_const_to_zero _)

theorem vertex_constant {n : SimplexCategoryᵒᵖ} (j : Fin (n.unop.len + 1)) (g : G _⦋0⦌) :
    vertex j (constant n g) = g := by
  refine (map_constant _ g).trans ?_
  show G.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op g = g
  rw [SimplexCategory.const_eq_id, op_id, G.map_id]
  rfl

end Vertices

/-- An action of the vertices of a simplicial group on a functor on regions, together with the
supports of the simplices. -/
structure RegionAction {k : Type u} [CommRing k] {G : SimplicialObject GrpCat.{v}} {K : Type v}
    [Preorder K] (move : G _⦋0⦌ →* (K ≃o K)) (L : Coefficients.{u, v, w} k K) extends
    L.Action move where
  /-- The simplices supported in a region. -/
  supp : ∀ n : SimplexCategoryᵒᵖ, K → Subgroup (G.obj n)
  map_mem_supp : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) {b : K} {g : G.obj m},
    g ∈ supp m b → G.map θ g ∈ supp n b
  conj_mem_supp : ∀ {n : SimplexCategoryᵒᵖ} {h : G _⦋0⦌} {a b : K} {g : G.obj n}, move h a ≤ b →
    g ∈ supp n a → constant n h * g * (constant n h)⁻¹ ∈ supp n b
  /-- A vertex joined to `1` inside a region maps the region into itself. -/
  move_le_of_mem_supp : ∀ {b : K} {e : G _⦋1⦌}, e ∈ supp (op ⦋1⦌) b →
    vertex (n := op ⦋1⦌) 0 e = 1 → move (vertex (n := op ⦋1⦌) 1 e) b ≤ b
  /-- A vertex joined to `1` inside a region acts trivially on the value at the region. -/
  push_of_mem_supp : ∀ (i : ℕ) {b : K} {e : G _⦋1⦌}, e ∈ supp (op ⦋1⦌) b →
    vertex (n := op ⦋1⦌) 0 e = 1 → ∀ (h : move (vertex (n := op ⦋1⦌) 1 e) b ≤ b) (x : L.X i b),
      push i h x = x

namespace RegionAction

open Coefficients.Action

variable {k : Type u} [CommRing k] {G : SimplicialObject GrpCat.{v}} {K : Type v} [Preorder K]
  {L : Coefficients.{u, v, w} k K} {move : G _⦋0⦌ →* (K ≃o K)} (R : RegionAction move L)

/-- All vertices of a simplex supported in a region act trivially there if the first one is `1`. -/
theorem vertex_trivial {n : SimplexCategoryᵒᵖ} {g : G.obj n} {b : K} (hg : g ∈ R.supp n b)
    (h0 : vertex 0 g = 1) (j : Fin (n.unop.len + 1)) :
    ∃ h : move (vertex j g) b ≤ b, ∀ i x, R.push i h x = x := by
  let θ : n ⟶ op ⦋1⦌ := (SimplexCategory.mkOfLe (n := n.unop.len) 0 j (Fin.zero_le j)).op
  have e₀ : vertex (n := op ⦋1⦌) 0 (G.map θ g) = 1 := (vertex_map θ 0 g).trans h0
  have e₁ : vertex (n := op ⦋1⦌) 1 (G.map θ g) = vertex j g := vertex_map θ 1 g
  have h := R.move_le_of_mem_supp (R.map_mem_supp θ hg) e₀
  exact ⟨e₁ ▸ h, fun i x => (R.push_congr i e₁.symm _ h x).trans
    (R.push_of_mem_supp i (R.map_mem_supp θ hg) e₀ h x)⟩

/-- A simplex carries `a` into `b` if its first vertex does and if it is constant outside `b`. -/
def Carries {n : SimplexCategoryᵒᵖ} (g : G.obj n) (a b : K) : Prop :=
  move (vertex 0 g) a ≤ b ∧ g * (constant n (vertex 0 g))⁻¹ ∈ R.supp n b

/-- All vertices of a simplex that carries `a` into `b` do so in the same way. -/
theorem Carries.vertex {n : SimplexCategoryᵒᵖ} {g : G.obj n} {a b : K} (h : R.Carries g a b)
    (j : Fin (n.unop.len + 1)) : ∃ h' : move (vertex j g) a ≤ b,
      ∀ i x, R.push i h' x = R.push i h.1 x := by
  obtain ⟨h₁, h₂⟩ := R.vertex_trivial h.2 (by rw [map_mul, map_inv, vertex_constant,
    mul_inv_cancel]) j
  have e : BlobAction.vertex j (g * (constant n (BlobAction.vertex 0 g))⁻¹) *
      BlobAction.vertex 0 g = BlobAction.vertex j g := by
    rw [map_mul, map_inv, vertex_constant, inv_mul_cancel_right]
  have h₃ := move_mul_le h.1 h₁
  exact ⟨e ▸ h₃, fun i x => (R.push_congr i e.symm _ h₃ x).trans
    ((R.push_push i h.1 h₁ h₃ x).symm.trans (h₂ i _))⟩

/-- The simplices that carry regions, with their action on the values of the functor. -/
def carriers : Carriers.{u, v, w} k G K where
  Carries := R.Carries
  carries_one n a := by
    refine ⟨?_, ?_⟩
    · rw [map_one]
      exact move_one_le.2 le_rfl
    · rw [map_one, map_one, inv_one, mul_one]
      exact one_mem _
  carries_mul {n g h a b c} hg hh := by
    refine ⟨?_, ?_⟩
    · rw [map_mul]
      exact move_mul_le hg.1 hh.1
    · have := mul_mem hh.2 (R.conj_mem_supp hh.1 hg.2)
      rw [mul_assoc, mul_assoc, inv_mul_cancel_left] at this
      rwa [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc g]
  carries_map {m n} θ {g a b} h := by
    refine ⟨?_, ?_⟩
    · rw [vertex_map]
      exact (h.vertex R _).1
    · have h₁ := R.map_mem_supp θ h.2
      have h₂ : constant n (BlobAction.vertex (θ.unop.toOrderHom 0)
          (g * (constant m (BlobAction.vertex 0 g))⁻¹)) ∈ R.supp n b :=
        R.map_mem_supp _ (R.map_mem_supp _ h.2)
      have := mul_mem h₁ (inv_mem h₂)
      rwa [map_mul, map_inv, map_constant, map_mul, map_inv, vertex_constant, map_mul, map_inv,
        mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, ← vertex_map] at this
  X := L.X
  d := L.d
  d_d := L.d_d
  push i _ _ _ _ h := R.push i h.1
  push_one i n a h x := (R.push_congr i (map_one _) _ (move_one_le.2 le_rfl) x).trans
    ((R.push_one i _ le_rfl x).trans (L.res_self i _ x))
  push_mul i n g g' a b c h h' x := (R.push_push i h.1 h'.1 (move_mul_le h.1 h'.1) x).trans
    (R.push_congr i (map_mul _ g' g).symm _ _ x)
  push_map i m n θ g a b h x := (R.push_congr i (vertex_map θ 0 g) _ (h.vertex R _).1 x).trans
    ((h.vertex R _).2 i x)
  d_push i n g a b h x := R.d_push i h.1 x

end RegionAction

end FurtherProofs.BlobAction

end
