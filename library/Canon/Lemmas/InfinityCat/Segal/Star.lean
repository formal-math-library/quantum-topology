import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# The star with finitely many rays

The nerve of the category with one object mapping to `n` further objects is `n` intervals glued
at their source.  So a map out of its product with a simplicial set is a family of homotopies
with a common start.

## Main definitions and results

* `InfinityCat.Star n`, `InfinityCat.Star.ray n i`, `InfinityCat.Star.level n`.
* `InfinityCat.Star.desc`: the map given by homotopies with a common start.
* `InfinityCat.Star.hom_ext`: a map out of the product is determined by its rays and centre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The star with `n` rays: `n` copies of `Δ[1]` glued at their source. -/
abbrev Star (n : ℕ) : SSet.{u} :=
  nerve (WidePushoutShape (ULift.{u} (Fin n)))

namespace Star

variable {n : ℕ}

/-- The centre of the star. -/
def centre (n : ℕ) : (Star.{u} n) _⦋0⦌ :=
  nerveEquiv.symm none

/-- The end of a ray of the star. -/
def leaf (i : Fin n) : (Star.{u} n) _⦋0⦌ :=
  nerveEquiv.symm (some ⟨i⟩)

/-- A ray of the star, as a functor. -/
def rayFunctor (i : Fin n) {m : ℕ} (t : Fin (m + 1) →o Fin 2) :
    ComposableArrows (WidePushoutShape (ULift.{u} (Fin n))) m where
  obj k := if t k = 0 then none else some ⟨i⟩
  map {a b} f :=
    if h : t a = t b then eqToHom (by rw [h]) else
      eqToHom (if_pos (by
        have := t.monotone (leOfHom f)
        omega)) ≫ WidePushoutShape.Hom.init ⟨i⟩ ≫ eqToHom (if_neg (by
          have := t.monotone (leOfHom f)
          omega)).symm
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A ray of the star. -/
noncomputable def ray (i : Fin n) : (Δ[1] : SSet.{u}) ⟶ Star.{u} n where
  app _ := ↾fun t => rayFunctor i (stdSimplex.asOrderHom t)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- Simplices of the star are determined by their vertices. -/
theorem simplex_ext {d : SimplexCategoryᵒᵖ} {x y : (Star.{u} n).obj d}
    (h : ∀ k, (x : ComposableArrows _ _).obj k = (y : ComposableArrows _ _).obj k) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- A ray starts at the centre. -/
theorem ray_app_zero (i : Fin n) :
    (ray.{u} i).app _ (stdSimplex.obj₀Equiv.symm 0) = centre n :=
  simplex_ext fun _ => rfl

/-- A ray ends at its leaf. -/
theorem ray_app_one (i : Fin n) :
    (ray.{u} i).app _ (stdSimplex.obj₀Equiv.symm 1) = leaf i :=
  simplex_ext fun _ => rfl

/-- A vertex of a simplex of the star. -/
abbrev vertexAt {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d) (k : Fin (d.unop.len + 1)) :
    WidePushoutShape (ULift.{u} (Fin n)) :=
  (x : ComposableArrows _ _).obj k

/-- Only identities leave a leaf. -/
theorem eq_some_of_hom {j : ULift.{u} (Fin n)} {o : WidePushoutShape (ULift.{u} (Fin n))}
    (f : @Quiver.Hom (WidePushoutShape (ULift.{u} (Fin n))) _ (some j) o) : o = some j := by
  cases f
  rfl

/-- A vertex before the centre is the centre. -/
theorem vertexAt_eq_none {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d)
    {a b : Fin (d.unop.len + 1)} (hab : a ≤ b) (hb : vertexAt x b = none) :
    vertexAt x a = none := by
  have f : vertexAt x a ⟶ vertexAt x b := (x : ComposableArrows _ _).map (homOfLE hab)
  revert f
  rcases vertexAt x a with _ | j
  · exact fun _ => rfl
  · intro f
    exact absurd ((eq_some_of_hom f).symm.trans hb) (by simp)

/-- The distance from the centre. -/
noncomputable def level (n : ℕ) : Star.{u} n ⟶ Δ[1] where
  app d := ↾fun x => stdSimplex.objMk
    ⟨fun k => Option.elim (vertexAt x k) (0 : Fin 2) fun _ => 1, fun a b hab => by
      dsimp only
      rcases hb : vertexAt x b with _ | j
      · rw [vertexAt_eq_none x hab hb]
      · exact (Fin.le_last _ : _ ≤ (1 : Fin 2))⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A simplex whose last vertex is the centre is constant. -/
theorem eq_const_of_last {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d)
    (h : vertexAt x (Fin.last _) = none) :
    x = (SSet.const (centre n) : Star.{u} n ⟶ _).app d x :=
  simplex_ext fun k => vertexAt_eq_none x (Fin.le_last k) h

/-- A simplex whose last vertex is a leaf lies on that ray. -/
theorem eq_ray_of_last {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d) {i : Fin n}
    (h : vertexAt x (Fin.last _) = some ⟨i⟩) :
    x = (ray i).app d ((level n).app d x) := by
  refine simplex_ext fun k => ?_
  change vertexAt x k =
    if Option.elim (vertexAt x k) (0 : Fin 2) (fun _ => 1) = 0 then none else some ⟨i⟩
  have f : vertexAt x k ⟶ vertexAt x (Fin.last _) :=
    (x : ComposableArrows _ _).map (homOfLE (Fin.le_last k))
  revert f
  rcases vertexAt x k with _ | j
  · exact fun _ => (if_pos rfl).symm
  · intro f
    exact ((eq_some_of_hom f).symm.trans h).trans (if_neg (by simp)).symm

variable {T X : SSet.{u}}

/-- Two maps out of the product with the star agree if they agree at the centre and on each
ray. -/
theorem hom_ext {φ ψ : Star.{u} n ⊗ T ⟶ X}
    (h₀ : lift (SSet.const (centre n)) (𝟙 T) ≫ φ = lift (SSet.const (centre n)) (𝟙 T) ≫ ψ)
    (h : ∀ i, lift (snd T Δ[1] ≫ ray i) (fst _ _) ≫ φ =
      lift (snd T Δ[1] ≫ ray i) (fst _ _) ≫ ψ) : φ = ψ := by
  ext d ⟨x, t⟩
  rcases hx : vertexAt x (Fin.last d.unop.len) with _ | ⟨⟨i⟩⟩
  · rw [eq_const_of_last x hx]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) t
  · rw [eq_ray_of_last x hx]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) d)
      ((t, (level n).app d x) : (T ⊗ Δ[1]).obj d)

variable (h₀ : T ⟶ X) (h : Fin n → (T ⊗ Δ[1] ⟶ X)) (hh : ∀ i, ι₀ ≫ h i = h₀)

/-- The value of the glued map at a simplex, chosen by its last vertex. -/
noncomputable def descValue {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d) (t : T.obj d) :
    X.obj d :=
  Option.elim (vertexAt x (Fin.last d.unop.len)) (h₀.app d t)
    fun i => (h i.down).app d ((t, (level n).app d x) : (T ⊗ Δ[1]).obj d)

include hh in
/-- The chosen value does not depend on which ray is chosen. -/
theorem descValue_eq {d : SimplexCategoryᵒᵖ} (x : (Star.{u} n).obj d) (t : T.obj d) (i : Fin n)
    (hx : vertexAt x (Fin.last d.unop.len) = none ∨
      vertexAt x (Fin.last d.unop.len) = some ⟨i⟩) :
    descValue h₀ h x t = (h i).app d (t, (level n).app d x) := by
  rcases hx with hx | hx
  · rw [descValue, hx, Option.elim_none, ← hh i]
    refine congrArg (fun w => (h i).app d w) (Prod.ext rfl (stdSimplex.ext _ _ fun k => ?_))
    change 0 = Option.elim (vertexAt x k) (0 : Fin 2) fun _ => 1
    rw [vertexAt_eq_none x (Fin.le_last k) hx]
    rfl
  · rw [descValue, hx, Option.elim_some]

include hh in
/-- The map out of the product with the star given by homotopies with a common start. -/
noncomputable def desc : Star.{u} n ⊗ T ⟶ X where
  app d := ↾fun p => descValue h₀ h p.1 p.2
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    change descValue h₀ h ((Star.{u} n).map θ x) (T.map θ t) = X.map θ (descValue h₀ h x t)
    rcases hx : vertexAt x (Fin.last d.unop.len) with _ | ⟨⟨i⟩⟩
    · have hθ : vertexAt ((Star.{u} n).map θ x) (Fin.last d'.unop.len) = none := by
        rw [eq_const_of_last x hx]
        rfl
      rw [descValue, descValue, hx, hθ, Option.elim_none, Option.elim_none,
        ← NatTrans.naturality_apply h₀]
    · have hθ : vertexAt ((Star.{u} n).map θ x) (Fin.last d'.unop.len) = none ∨
          vertexAt ((Star.{u} n).map θ x) (Fin.last d'.unop.len) = some ⟨i⟩ := by
        rw [eq_ray_of_last x hx]
        exact (ite_eq_or_eq _ _ _).imp id id
      rw [descValue_eq h₀ h hh _ _ i hθ, descValue_eq h₀ h hh x t i (Or.inr hx)]
      refine Eq.trans ?_ (NatTrans.naturality_apply (h i) θ _)
      exact congrArg (fun w => (h i).app d' (T.map θ t, w))
        (NatTrans.naturality_apply (level n) θ x)

/-- The glued map at the centre. -/
theorem centre_desc : lift (SSet.const (centre n)) (𝟙 T) ≫ desc h₀ h hh = h₀ := by
  ext d t
  rfl

/-- The glued map on a ray. -/
theorem ray_desc (i : Fin n) :
    lift (snd T Δ[1] ≫ ray i) (fst _ _) ≫ desc h₀ h hh = h i := by
  ext d ⟨t, l⟩
  refine (descValue_eq h₀ h hh _ t i ?_).trans (congrArg (fun w => (h i).app d (t, w)) ?_)
  · exact ite_eq_or_eq _ _ _
  · refine stdSimplex.ext _ _ fun k => ?_
    change Option.elim (if stdSimplex.asOrderHom l k = 0 then none else
      some (⟨i⟩ : ULift.{u} (Fin n))) (0 : Fin 2) (fun _ => 1) = stdSimplex.asOrderHom l k
    by_cases hk : stdSimplex.asOrderHom l k = 0
    · rw [if_pos hk, hk]
      rfl
    · rw [if_neg hk, Option.elim_some]
      exact ((Fin.eq_one_of_ne_zero _) hk).symm

end Star

end InfinityCat
