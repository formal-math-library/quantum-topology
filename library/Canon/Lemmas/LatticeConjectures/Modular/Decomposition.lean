import Canon.Lemmas.FusionTheory.Adjoint

/-!
# Objects of a fusion theory as sums of simple objects

A basis element `x` of an object `X` at the label `a` is a morphism `component x` from the simple
object of `a` into `X`, with adjoint `coordinate x`. These morphisms exhibit `X` as the orthogonal
sum of simple objects, so morphisms are determined by their restrictions to the components.

## Main results

* `LatticeConjectures.sum_coordinate_comp_component`: the resolution of the identity.
* `LatticeConjectures.hom_ext_component`, `LatticeConjectures.hom_ext_coordinate`.
* `LatticeConjectures.eq_scalar_smul_id`: endomorphisms of simple objects are scalars.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The inclusion of the simple summand of a basis element. -/
noncomputable def component {X : T.Obj} {a : M} (x : X.carrier a) : simpleObj T a ⟶ X :=
  ofRow a (basisRow x)

/-- The projection onto the simple summand of a basis element. -/
noncomputable def coordinate {X : T.Obj} {a : M} (x : X.carrier a) : X ⟶ simpleObj T a :=
  adjointHom (component x)

/-- The adjoint of an inclusion of a summand is its projection. -/
theorem adjointHom_component {X : T.Obj} {a : M} (x : X.carrier a) :
    adjointHom (component x) = coordinate x :=
  rfl

/-- The adjoint of a projection onto a summand is its inclusion. -/
theorem adjointHom_coordinate {X : T.Obj} {a : M} (x : X.carrier a) :
    adjointHom (coordinate x) = component x :=
  adjointHom_adjointHom _

/-- A composite after the inclusion of a summand is a row of the second morphism. -/
theorem component_comp_apply {X Y : T.Obj} {a : M} (x : X.carrier a) (g : X ⟶ Y)
    (j : Y.carrier a) : (component x ≫ g) a (gen T a) j = g a x j := by
  refine Matrix.mul_apply.trans ((Finset.sum_eq_single x (fun k _ hk => ?_) (by simp)).trans ?_)
  · exact mul_eq_zero_of_left ((ofRow_apply a _ k).trans (if_neg hk)) _
  · exact (congrArg (· * _) ((ofRow_apply a _ x).trans (if_pos rfl))).trans (one_mul _)

/-- A morphism is determined by its restrictions to the summands. -/
theorem hom_ext_component {X Y : T.Obj} {f g : X ⟶ Y}
    (h : ∀ (a : M) (x : X.carrier a), component x ≫ f = component x ≫ g) : f = g := by
  ext a x j
  rw [← component_comp_apply x f j, h a x, component_comp_apply]

/-- A morphism is determined by its projections to the summands. -/
theorem hom_ext_coordinate {X Y : T.Obj} {f g : X ⟶ Y}
    (h : ∀ (a : M) (y : Y.carrier a), f ≫ coordinate y = g ≫ coordinate y) : f = g := by
  have := hom_ext_component (f := adjointHom f) (g := adjointHom g) fun a y => by
    simpa [adjointHom_comp, adjointHom_coordinate] using congrArg adjointHom (h a y)
  simpa using congrArg adjointHom this

/-- The summands of one label are orthonormal. -/
theorem component_comp_coordinate {X : T.Obj} {a : M} (x y : X.carrier a) :
    component x ≫ coordinate y = (if x = y then (1 : ℂ) else 0) • 𝟙 (simpleObj T a) := by
  refine simpleObj_hom_ext fun j => ?_
  obtain rfl : j = gen T a := rfl
  rw [component_comp_apply]
  refine (congrArg star (ofRow_apply a (basisRow y) x)).trans ?_
  simp [basisRow]

/-- The summands of different labels are orthogonal. -/
theorem component_comp_coordinate_of_ne {X : T.Obj} {a b : M} (h : a ≠ b) (x : X.carrier a)
    (y : X.carrier b) : component x ≫ coordinate y = 0 :=
  hom_simpleObj_eq_zero h _

/-- An inclusion followed by the projection onto the same summand is the identity. -/
@[simp] theorem component_comp_coordinate_self {X : T.Obj} {a : M} (x : X.carrier a) :
    component x ≫ coordinate x = 𝟙 (simpleObj T a) := by
  simp [component_comp_coordinate]

/-- The projections onto the summands followed by their inclusions sum to the identity. -/
theorem sum_coordinate_comp_component (X : T.Obj) :
    ∑ a : M, ∑ x : X.carrier a, coordinate x ≫ component x = 𝟙 X := by
  refine hom_ext_component fun b y => ?_
  simp only [Preadditive.comp_sum, Category.comp_id]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single y]
  · simp [← Category.assoc]
  · intro x _ hx
    simp [← Category.assoc, component_comp_coordinate, Ne.symm hx]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Category.assoc, component_comp_coordinate_of_ne (Ne.symm ha), Limits.zero_comp]
  · simp

/-- An endomorphism of a simple object is its only entry times the identity. -/
theorem eq_scalar_smul_id {a : M} (f : simpleObj T a ⟶ simpleObj T a) :
    f = f a (gen T a) (gen T a) • 𝟙 (simpleObj T a) := by
  refine simpleObj_hom_ext fun j => ?_
  obtain rfl : j = gen T a := rfl
  simp

end LatticeConjectures
