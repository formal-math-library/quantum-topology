/-
The strict model of a functor on regions is equivalent to its homotopy colimit.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Prism
import Canon.Lemmas.FurtherProofs.BlobAction.RegionAction

/-!
# The strict model and the homotopy colimit

Let the vertices of a simplicial group `G` act on a functor `L` on a preorder of regions, with
supports.  The homotopy colimit of `L` is equivalent to the part of the strict model over the
vertices of `G`, and the vertices act on both in the same way up to homotopy.

## Main definitions

* `FurtherProofs.BlobAction.Coefficients.Action.hocolim`: the action on the homotopy colimit.

## Main results

* `FurtherProofs.BlobAction.RegionAction.exists_homotopyEquiv_rest`.
-/

open CategoryTheory Opposite Simplicial

universe u v w

noncomputable section

namespace FurtherProofs.BlobAction

variable {k : Type u} [CommRing k] {K : Type v} [Preorder K] {L : Coefficients.{u, v, w} k K}
  {U : Set K} {t : K}

/-- An element of the group acts on the homotopy colimit over an invariant set. -/
def Coefficients.Action.hocolim {Γ : Type*} [Group Γ] {move : Γ →* (K ≃o K)} (A : L.Action move)
    (hU : ∀ g, ∀ a ∈ U, move g a ∈ U) (ht : ∀ a, a ≤ t) (g : Γ) :
    L.hocolim U t ⟶ L.hocolim U t :=
  (A.hom g).hocolim (hU g) (ht _)

namespace RegionAction

open Coefficients.Action

variable {G : SimplicialObject GrpCat.{v}} {move : G _⦋0⦌ →* (K ≃o K)} (R : RegionAction move L)

theorem carries_of_le (n : SimplexCategoryᵒᵖ) {a b : K} (h : a ≤ b) :
    R.carriers.Carries (1 : G.obj n) a b := by
  refine ⟨?_, ?_⟩
  · rw [map_one]
    exact move_one_le.2 h
  · rw [map_one, map_one, inv_one, mul_one]
    exact one_mem _

/-- The regions at rest. -/
def rest (n : SimplexCategoryᵒᵖ) : K →o R.carriers.Place n where
  toFun a := ⟨1, a⟩
  monotone' a b h := by
    rw [Carriers.le_def, inv_one, one_mul]
    exact R.carries_of_le n h

/-- The regions at rest, with the identity on the values of the functor. -/
def restHom (n : SimplexCategoryᵒᵖ) :
    CoefficientsHom L (R.carriers.coefficients n) (R.rest n) where
  app i a := (LinearMap.id : L.X i a →ₗ[k] L.X i a)
  res_app i a b h x := by
    refine (R.push_congr i ?_ _ (move_one_le.2 h) x).trans (R.push_one i _ h x)
    show vertex 0 ((1 : G.obj n)⁻¹ * 1) = 1
    rw [inv_one, one_mul, map_one]
  d_app i a x := rfl

/-- The place to which the first vertex moves a region. -/
def place (n : SimplexCategoryᵒᵖ) : R.carriers.Place n →o K where
  toFun p := move (vertex 0 p.simplex) p.region
  monotone' p q h := by
    have h₁ := (move (vertex 0 q.simplex)).monotone (R.carriers.le_def.1 h).1
    rw [map_mul, map_inv, map_mul, map_inv] at h₁
    simpa using h₁

/-- The place to which the first vertex moves a region, with its action on the values of the
functor. -/
def placeHom (n : SimplexCategoryᵒᵖ) :
    CoefficientsHom (R.carriers.coefficients n) L (R.place n) where
  app i p := R.push i (le_refl (move (vertex 0 p.simplex) p.region))
  res_app i p q h x := by
    have h₁ := R.carriers.le_def.1 h
    refine (R.res_push i _ _ x).trans (.trans ?_ (R.push_push i h₁.1 le_rfl
      (move_mul_le h₁.1 le_rfl) x).symm)
    exact R.push_congr i (by rw [← map_mul, mul_inv_cancel_left]) _ _ x
  d_app i p x := R.d_push i _ x

theorem vertex_self (g : G _⦋0⦌) : vertex (n := op ⦋0⦌) 0 g = g := by
  show G.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op g = g
  rw [SimplexCategory.const_eq_id, op_id, G.map_id]
  rfl

theorem carries_move (g : G _⦋0⦌) (a : K) :
    R.carriers.Carries (n := op ⦋0⦌) g a (move g a) := by
  refine ⟨(congrArg (move · a) (vertex_self g)).le, ?_⟩
  rw [vertex_self, show constant (op ⦋0⦌) g = g from vertex_self g, mul_inv_cancel]
  exact one_mem _

theorem le_rest_place (p : R.carriers.Place (op ⦋0⦌)) : p ≤ R.rest _ (R.place _ p) := by
  have h := R.carries_move p.simplex p.region
  rw [congrArg (move · p.region) (vertex_self p.simplex).symm] at h
  rw [Carriers.le_def, show (R.rest _ (R.place _ p)).simplex⁻¹ * p.simplex = p.simplex from
    (congrArg (· * p.simplex) inv_one).trans (one_mul _)]
  exact h

variable (U) in
theorem rest_mem (n : SimplexCategoryᵒᵖ) : ∀ a ∈ U, R.rest n a ∈ R.carriers.places U n :=
  fun _ h => h

section Equivalence

variable (hU : ∀ g, ∀ a ∈ U, move g a ∈ U) (ht : ∀ a, a ≤ t)

include hU in
theorem place_mem (n : SimplexCategoryᵒᵖ) : ∀ p ∈ R.carriers.places U n, R.place n p ∈ U :=
  fun _ h => hU _ _ h

variable (U t) in
/-- The homotopy colimit over the regions at rest. -/
def restMap (n : SimplexCategoryᵒᵖ) : L.hocolim U t ⟶ R.carriers.modelObj U t n :=
  (R.restHom n).hocolim (R.rest_mem U n) le_rfl

include hU ht in
/-- The homotopy colimit over the regions is equivalent to the one over the places to which they are
moved by the vertices. -/
theorem exists_homotopyEquiv_rest :
    ∃ e : HomotopyEquiv (L.hocolim U t) (R.carriers.modelObj U t (op ⦋0⦌)),
      e.hom = R.restMap U t (op ⦋0⦌) := by
  have e (a : K) : a ≤ R.place (op ⦋0⦌) (R.rest _ a) := by
    show a ≤ move (vertex 0 (1 : G _⦋0⦌)) a
    rw [map_one, map_one]
    exact le_rfl
  have h₁ := (R.restHom (op ⦋0⦌)).homotopy_id_comp (R.placeHom _) (R.rest_mem U _)
    (R.place_mem hU _) e (fun i a x =>
      (R.push_one i (move_one_le.2 (e a)) (e a) x).symm.trans
        (R.push_congr i (map_one _).symm _ _ x)) (V₁ := R.carriers.top t _) le_rfl (ht _)
  have h₂ := (R.placeHom (op ⦋0⦌)).homotopy_id_comp (R.restHom _) (R.place_mem hU _)
    (R.rest_mem U _) R.le_rest_place (fun i p x => R.push_congr i
      (congrArg (vertex 0) (show (1 : G _⦋0⦌)⁻¹ * p.simplex = p.simplex by rw [inv_one, one_mul]))
        _ _ x) (V := R.carriers.top t _) (ht _) le_rfl
  exact ⟨⟨R.restMap U t _, (R.placeHom _).hocolim (R.place_mem hU _) (ht _), h₁.some.symm,
    h₂.some.symm⟩, rfl⟩

variable (hs : ∀ n, R.supp n t = ⊤)

include ht hs in
theorem carries_top {n : SimplexCategoryᵒᵖ} (g : G.obj n) (a : K) : R.carriers.Carries g a t :=
  ⟨ht _, hs n ▸ Subgroup.mem_top _⟩

/-- The vertices act in the same way on both homotopy colimits. -/
theorem homotopy_restMap_mul (g : G _⦋0⦌) :
    Nonempty (Homotopy (R.restMap U t (op ⦋0⦌) ≫ R.carriers.modelMul U (R.carries_top ht hs) g)
      (R.hocolim hU ht g ≫ R.restMap U t (op ⦋0⦌))) := by
  have e : (1 : G _⦋0⦌)⁻¹ * (g * 1) = g := by rw [inv_one, one_mul, mul_one]
  have h (a : K) : R.carriers.mulPlace (n := op ⦋0⦌) g (R.rest _ a) ≤ R.rest _ (move g a) :=
    (congrArg (R.carriers.Carries (n := op ⦋0⦌) · a (move g a)) e).mpr (R.carries_move g a)
  exact (R.restHom (op ⦋0⦌)).homotopy_comp_of_le (R.carriers.mulHom g) (R.hom g) (R.restHom _)
    (R.rest_mem U _) (R.carriers.mulPlace_mem U g) (hU g) (R.rest_mem U _) h
    (fun i a x => R.push_congr i ((congrArg (vertex 0) e).trans (vertex_self g)) _ _ x)
    le_rfl (R.carriers.le_top (R.carries_top ht hs) _) (ht _) le_rfl

end Equivalence

end RegionAction

end FurtherProofs.BlobAction
