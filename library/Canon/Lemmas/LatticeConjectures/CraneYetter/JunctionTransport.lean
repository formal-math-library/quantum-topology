/-
Sums over the summands of isomorphic objects.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.SideProduct
import Canon.Lemmas.LatticeConjectures.Modular.Rigid
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VertexFamily

/-!
# Junctions along isomorphisms of bundles

The contraction of inclusions against projections over the summands of one label does not change
along an isomorphism of objects, so neither does a sum over junctions when the bundle is replaced
by an isomorphic one; at many faces the bundles can be replaced at once.

## Main results

* `LatticeConjectures.sum_component_transport`: one face.
* `LatticeConjectures.sum_prod_component_transport`: finitely many faces.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A projection after a morphism is the sum over the projections weighted by the column of the
morphism. -/
theorem comp_coordinate_eq_sum {X Y : T.Obj} {b : M} (h : Y ⟶ X) (x : X.carrier b) :
    h ≫ coordinate x = ∑ y : Y.carrier b, h b y x • coordinate y := by
  have e := congrArg adjointHom (hom_eq_sum_component (component x ≫ adjointHom h))
  rw [adjointHom_comp, adjointHom_adjointHom, adjointHom_component, adjointHom_sum] at e
  rw [e]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [adjointHom_smul, adjointHom_component, component_comp_apply]
  exact congrArg (· • coordinate y) (star_star _)

/-- An isomorphism keeps the contraction of the inclusions and the projections at one label. -/
theorem sum_component_transport {X Y : T.Obj} (e : X ≅ Y) {b : M}
    (f : (simpleObj T b ⟶ Y) →ₗ[ℂ] ℂ) (g : (Y ⟶ simpleObj T b) →ₗ[ℂ] ℂ) :
    ∑ x : X.carrier b, f (component x ≫ e.hom) * g (e.inv ≫ coordinate x) =
      ∑ y : Y.carrier b, f (component y) * g (coordinate y) := by
  classical
  have h1 : ∀ y z, ∑ x, e.inv b z x * e.hom b x y = if z = y then 1 else 0 := fun y z => by
    have h := congrFun (congrFun (congrFun e.inv_hom_id b) z) y
    rw [Obj.comp_apply, Matrix.mul_apply] at h
    rw [h]
    exact Matrix.one_apply
  have h2 : ∀ x, f (component x ≫ e.hom) = ∑ y, e.hom b x y * f (component y) := fun x => by
    rw [hom_eq_sum_component (component x ≫ e.hom), map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul, component_comp_apply, smul_eq_mul]
  simp only [h2, comp_coordinate_eq_sum, map_sum, map_smul, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single y]
  · calc ∑ x, e.hom b x y * f (component y) * (e.inv b y x * g (coordinate y))
        = (∑ x, e.inv b y x * e.hom b x y) * (f (component y) * g (coordinate y)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by rw [h1, if_pos rfl, one_mul]
  · intro z _ hz
    calc ∑ x, e.hom b x z * f (component z) * (e.inv b y x * g (coordinate y))
        = (∑ x, e.inv b y x * e.hom b x z) * (f (component z) * g (coordinate y)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [h1, if_neg (Ne.symm hz), zero_mul]
  · simp

/-- **Bundles replaced at all faces at once.** If at each face one factor reads the inclusion
linearly, another the projection linearly, and no further factor reads the face, the sum over the
summands at all faces of the product of the factors does not change along isomorphisms. -/
theorem sum_prod_component_transport {Q : Type*} [Fintype Q] [DecidableEq Q] {A : Type*}
    [Fintype A] {X Y : Q → T.Obj} (e : ∀ t, X t ≅ Y t) (b : Q → M)
    (Φ : A → (∀ t, (simpleObj T (b t) ⟶ Y t) × (Y t ⟶ simpleObj T (b t))) → ℂ)
    (src tgt : Q → A) (hne : ∀ t, src t ≠ tgt t)
    (hsrc : ∀ t p, ∃ f : (simpleObj T (b t) ⟶ Y t) →ₗ[ℂ] ℂ,
      ∀ q, Φ (src t) (Function.update p t q) = f q.1)
    (htgt : ∀ t p, ∃ g : (Y t ⟶ simpleObj T (b t)) →ₗ[ℂ] ℂ,
      ∀ q, Φ (tgt t) (Function.update p t q) = g q.2)
    (hoff : ∀ t a p q, a ≠ src t → a ≠ tgt t → Φ a (Function.update p t q) = Φ a p) :
    ∑ x : ∀ t, (X t).carrier (b t),
        ∏ a, Φ a (fun t => (component (x t) ≫ (e t).hom, (e t).inv ≫ coordinate (x t))) =
      ∑ y : ∀ t, (Y t).carrier (b t), ∏ a, Φ a (fun t => (component (y t), coordinate (y t))) := by
  have h := sum_prod_mul_prod_eq_of_contraction Φ src tgt hne hsrc htgt hoff
    (fun t (_ : (X t).carrier (b t)) => (1 : ℂ))
    (fun t x => (component x ≫ (e t).hom, (e t).inv ≫ coordinate x))
    (fun t (_ : (Y t).carrier (b t)) => (1 : ℂ)) (fun t y => (component y, coordinate y))
    (fun t f g => by
      simp only [one_mul]
      exact sum_component_transport (e t) f g)
  simpa using h

end LatticeConjectures
