import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Arrows of the constant simplicial space on the nerve of a group

The nerve of a group `G` is a simplicial set with one vertex whose edges are the elements of
`G`. In the constant simplicial space on it, a point of the space of arrows from the vertex to
itself is the vertex together with two loops `e₁` and `e₂`, the paths from the source and from
the target of the arrow to the vertex. This file shows that the path components of this space of
arrows correspond to the elements of `G`, the component of a point being given by `e₂ e₁⁻¹`.

An edge between two such points is an edge `a` of the nerve with two squares in the nerve, and
each square says that the loop of its start is the product of the loop of its end with `a`; so
`e₂ e₁⁻¹` is constant along edges. Conversely the point with loops `e₁`, `e₂` is joined to the
point with loops `1`, `e₂ e₁⁻¹` by the edge `e₁` with a degenerate square and the square obtained
from the triangle with sides `e₁`, `e₂ e₁⁻¹` and `e₂`.

## Main results

* `HigherCat.GroupNerve.arrowClass_bijective`: the bijection from the path components of the
  homotopy fibre of the diagonal of the nerve of `G` to `G`.
* `HigherCat.GroupNerve.nonempty_equiv_π₀_mapSpace`: the same for the space of arrows of the
  constant simplicial space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The identity `1`-simplex of `Δ[1]`. -/
abbrev intervalEdge : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])

/-- The end of the identity edge of `Δ[1]` is the vertex `1`. -/
theorem intervalEdge_δ_zero :
    (Δ[1] : SSet.{u}).δ 0 intervalEdge = SSet.stdSimplex.obj₀Equiv.symm 1 := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, Category.comp_id,
    SSet.yonedaEquiv_const]

/-- The start of the identity edge of `Δ[1]` is the vertex `0`. -/
theorem intervalEdge_δ_one :
    (Δ[1] : SSet.{u}).δ 1 intervalEdge = SSet.stdSimplex.obj₀Equiv.symm 0 := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, Category.comp_id,
    SSet.yonedaEquiv_const]

/-- The monotone map from the square `[1] × [1]` to `[2]` that sends `(0, 0)` to `0`, `(0, 1)`
to `1` and the other two points to `2`. -/
def squareToTriangleFun (s t : Fin 2) : Fin 3 :=
  if s = 0 then t.castSucc else 2

/-- The map from the square to `[2]` is monotone in both variables. -/
theorem squareToTriangleFun_mono : ∀ s s' t t' : Fin 2, s ≤ s' → t ≤ t' →
    squareToTriangleFun s t ≤ squareToTriangleFun s' t' := by
  decide

/-- The map from the square `Δ[1] ⊗ Δ[1]` to the triangle `Δ[2]` that collapses the side
`s = 1`. -/
def squareToTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => squareToTriangleFun ((SSet.stdSimplex.objEquiv x.1).toOrderHom i)
      ((SSet.stdSimplex.objEquiv x.2).toOrderHom i),
      fun _ _ h => squareToTriangleFun_mono _ _ _ _
        ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- The side `t = 0` of the square goes to the edge from `0` to `2` of the triangle. -/
theorem lift_id_const_zero_squareToTriangle :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
      squareToTriangle = SSet.stdSimplex.δ 1 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((squareToTriangleFun (x i) 0 : Fin 3) : ℕ) = ((Fin.succAbove 1 (x i) : Fin 3) : ℕ)
  generalize x i = s
  revert s
  decide

/-- The side `t = 1` of the square goes to the edge from `1` to `2` of the triangle. -/
theorem lift_id_const_one_squareToTriangle :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      squareToTriangle = SSet.stdSimplex.δ 0 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((squareToTriangleFun (x i) 1 : Fin 3) : ℕ) = ((Fin.succAbove 0 (x i) : Fin 3) : ℕ)
  generalize x i = s
  revert s
  decide

/-- The side `s = 0` of the square goes to the edge from `0` to `1` of the triangle. -/
theorem lift_const_zero_id_squareToTriangle :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      squareToTriangle = SSet.stdSimplex.δ 2 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((squareToTriangleFun 0 (x i) : Fin 3) : ℕ) = ((Fin.succAbove 2 (x i) : Fin 3) : ℕ)
  generalize x i = s
  revert s
  decide

/-- The side `s = 1` of the square goes to the vertex `2` of the triangle. -/
theorem lift_const_one_id_squareToTriangle :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      squareToTriangle = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((squareToTriangleFun 1 (x i) : Fin 3) : ℕ) = ((2 : Fin 3) : ℕ)
  generalize x i = s
  revert s
  decide

namespace GroupNerve

section Elt

variable {G : Type u} [Monoid G]

/-- The element of the monoid `G` carried by an edge of the nerve of `G`. -/
def elt (e : (nerve (SingleObj G)) _⦋1⦌) : G :=
  ComposableArrows.hom (n := 1) e

/-- The edge of the nerve given by `g` carries the element `g`. -/
theorem elt_mk₁ (g : G) :
    elt (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g) = g := by
  simp [elt]

/-- In a triangle of the nerve of `G` with edges `e₀₁`, `e₁₂` and `e₀₂`, the element carried by
`e₀₂` is the product of the element of `e₁₂` and the element of `e₀₁`. -/
theorem elt_δ_one (τ : (nerve (SingleObj G)) _⦋2⦌) :
    elt ((nerve (SingleObj G)).δ 1 τ) =
      elt ((nerve (SingleObj G)).δ 0 τ) * elt ((nerve (SingleObj G)).δ 2 τ) :=
  ComposableArrows.map'_comp τ 0 1 2

/-- A degenerate edge of the nerve of `G` carries the element `1`. -/
theorem elt_σ_zero (v : (nerve (SingleObj G)) _⦋0⦌) :
    elt ((nerve (SingleObj G)).σ 0 v) = 1 :=
  v.map_id _

variable {Y : SSet.{u}} (U : (Δ[1] : SSet.{u}) ⊗ Y ⟶ nerve (SingleObj G))

/-- For a map `U` from the cylinder `Δ[1] ⊗ Y` to the nerve of `G`, the element of `G` carried
by the path over a vertex `v` of `Y`: the image under `U` of the edge of the cylinder over
`v`. -/
def pathElt (v : Y _⦋0⦌) : G :=
  elt (U.app (op ⦋1⦌) (intervalEdge, Y.σ 0 v))

/-- For a map `U` from the cylinder `Δ[1] ⊗ Y` to the nerve of `G` and an edge `α` of `Y`, the
square over `α` commutes in `G`: the two triangles of the square have the same diagonal. -/
theorem pathElt_mul (α : Y _⦋1⦌) :
    elt (U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 intervalEdge), α)) *
        pathElt U (Y.δ 1 α) =
      pathElt U (Y.δ 0 α) *
        elt (U.app (op ⦋1⦌)
          ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 intervalEdge), α)) := by
  have n : ∀ (i : Fin 3) (x : ((Δ[1] : SSet.{u}) ⊗ Y) _⦋2⦌),
      (nerve (SingleObj G)).δ i (U.app (op ⦋2⦌) x) =
        U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ i x.1, Y.δ i x.2) :=
    fun i x => (U.naturality_apply (SimplexCategory.δ i).op x).symm
  have key : ∀ x : ((Δ[1] : SSet.{u}) ⊗ Y) _⦋2⦌,
      elt (U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ 1 x.1, Y.δ 1 x.2)) =
        elt (U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ 0 x.1, Y.δ 0 x.2)) *
          elt (U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ 2 x.1, Y.δ 2 x.2)) := fun x =>
    (congrArg elt (n 1 x)).symm.trans ((elt_δ_one (U.app (op ⦋2⦌) x)).trans
      (congrArg₂ (· * ·) (congrArg elt (n 0 x)) (congrArg elt (n 2 x))))
  have h₁ := key ((Δ[1] : SSet.{u}).σ 1 intervalEdge, Y.σ 0 α)
  have h₂ := key ((Δ[1] : SSet.{u}).σ 0 intervalEdge, Y.σ 1 α)
  dsimp only at h₁ h₂
  have a₁ : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 1 intervalEdge) =
      (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 intervalEdge) :=
    SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl intervalEdge
  have a₂ : Y.δ 2 (Y.σ 0 α) = Y.σ 0 (Y.δ 1 α) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) α
  have a₃ : Y.δ 0 (Y.σ 1 α) = Y.σ 0 (Y.δ 0 α) :=
    SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl α
  have a₄ : (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 intervalEdge) =
      (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 intervalEdge) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) intervalEdge
  rw [SSet.δ_comp_σ_self'_apply (by rfl), SSet.δ_comp_σ_succ'_apply (by rfl), a₁,
    SSet.δ_comp_σ_self'_apply (by rfl), SSet.δ_comp_σ_succ'_apply (by rfl), a₂] at h₁
  rw [SSet.δ_comp_σ_succ'_apply (by rfl), SSet.δ_comp_σ_self'_apply (by rfl),
    SSet.δ_comp_σ_self'_apply (by rfl), a₃, a₄, SSet.δ_comp_σ_succ'_apply (by rfl)] at h₂
  exact h₁.symm.trans h₂

/-- A map to the nerve of `G` that factors through a point carries every edge to `1`. -/
theorem elt_app_of_factors {K : SSet.{u}} (t : K ⟶ Δ[0]) (c : Δ[0] ⟶ nerve (SingleObj G))
    (α : K _⦋1⦌) : elt ((t ≫ c).app (op ⦋1⦌) α) = 1 := by
  have h₁ : SSet.yonedaEquiv.symm α ≫ t = SSet.stdSimplex.σ 0 ≫ 𝟙 Δ[0] :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have e : SSet.yonedaEquiv.symm α ≫ t ≫ c = SSet.stdSimplex.σ 0 ≫ c := by
    rw [← Category.assoc, h₁, Category.assoc, Category.id_comp]
  have h₂ : (t ≫ c).app (op ⦋1⦌) α = (nerve (SingleObj G)).σ 0 (SSet.yonedaEquiv c) := by
    rw [← SSet.stdSimplex.yonedaEquiv_σ_comp, ← e, SSet.yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply]
  rw [h₂, elt_σ_zero]

/-- Along an edge `α` of `Y` the elements carried by the paths over its two ends differ by the
elements carried by the images of `α` in the two ends of the cylinder. -/
theorem pathElt_mul_incl (α : Y _⦋1⦌) :
    elt ((pathSpace.incl Y 1 ≫ U).app (op ⦋1⦌) α) * pathElt U (Y.δ 1 α) =
      pathElt U (Y.δ 0 α) * elt ((pathSpace.incl Y 0 ≫ U).app (op ⦋1⦌) α) := by
  have h := pathElt_mul U α
  rw [intervalEdge_δ_zero, intervalEdge_δ_one] at h
  exact h

end Elt

section MapSpace

variable (G : Type u) [Group G]

variable {G} {A Y : SSet.{u}} (f : A ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))
  (g : Y ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))

/-- The first components of the paths of the points of a homotopy fibre product over the
product of the nerve of `G` with itself, as a map from the cylinder. -/
noncomputable def pathFst : (Δ[1] : SSet.{u}) ⊗ hoPullback f g ⟶ nerve (SingleObj G) :=
  MonoidalClosed.uncurry
    (hoPullback.path f g ≫ (ihom Δ[1]).map (fst (nerve (SingleObj G)) (nerve (SingleObj G))))

/-- The second components of the paths of the points of a homotopy fibre product over the
product of the nerve of `G` with itself, as a map from the cylinder. -/
noncomputable def pathSnd : (Δ[1] : SSet.{u}) ⊗ hoPullback f g ⟶ nerve (SingleObj G) :=
  MonoidalClosed.uncurry
    (hoPullback.path f g ≫ (ihom Δ[1]).map (snd (nerve (SingleObj G)) (nerve (SingleObj G))))

/-- The first components of the paths start at the first components of the images under
`f`. -/
theorem incl_zero_pathFst :
    pathSpace.incl (hoPullback f g) 0 ≫ pathFst f g = hoPullback.fst f g ≫ f ≫ fst _ _ := by
  rw [pathFst, ← pathSpace.comp_ev, Category.assoc, pathSpace.map_ev,
    ← hoPullback.condition₀_assoc]

/-- The first components of the paths end at the first components of the images under `g`. -/
theorem incl_one_pathFst :
    pathSpace.incl (hoPullback f g) 1 ≫ pathFst f g = hoPullback.snd f g ≫ g ≫ fst _ _ := by
  rw [pathFst, ← pathSpace.comp_ev, Category.assoc, pathSpace.map_ev,
    ← hoPullback.condition₁_assoc]

/-- The second components of the paths start at the second components of the images under
`f`. -/
theorem incl_zero_pathSnd :
    pathSpace.incl (hoPullback f g) 0 ≫ pathSnd f g = hoPullback.fst f g ≫ f ≫ snd _ _ := by
  rw [pathSnd, ← pathSpace.comp_ev, Category.assoc, pathSpace.map_ev,
    ← hoPullback.condition₀_assoc]

/-- The second components of the paths end at the second components of the images under
`g`. -/
theorem incl_one_pathSnd :
    pathSpace.incl (hoPullback f g) 1 ≫ pathSnd f g = hoPullback.snd f g ≫ g ≫ snd _ _ := by
  rw [pathSnd, ← pathSpace.comp_ev, Category.assoc, pathSpace.map_ev,
    ← hoPullback.condition₁_assoc]

/-- The diagonal of the nerve of `G`. -/
noncomputable abbrev diag : nerve (SingleObj G) ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G) :=
  lift (𝟙 _) (𝟙 _)

variable (c : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))

/-- The element of `G` carried by a point of the homotopy fibre of the diagonal of the nerve of
`G`: a point is the vertex with two loops `e₁`, `e₂`, and the element is `e₂ e₁⁻¹`. -/
noncomputable def arrowElt (v : (hoPullback (diag (G := G)) c) _⦋0⦌) : G :=
  pathElt (pathSnd diag c) v * (pathElt (pathFst diag c) v)⁻¹

/-- The two ends of an edge of the homotopy fibre of the diagonal carry the same element. -/
theorem arrowElt_δ (α : (hoPullback (diag (G := G)) c) _⦋1⦌) :
    arrowElt c ((hoPullback (diag (G := G)) c).δ 1 α) =
      arrowElt c ((hoPullback (diag (G := G)) c).δ 0 α) := by
  have h₁ := pathElt_mul_incl (pathFst diag c) α
  have h₂ := pathElt_mul_incl (pathSnd diag c) α
  rw [incl_one_pathFst, elt_app_of_factors, one_mul, incl_zero_pathFst, lift_fst,
    Category.comp_id] at h₁
  rw [incl_one_pathSnd, elt_app_of_factors, one_mul, incl_zero_pathSnd, lift_snd,
    Category.comp_id] at h₂
  rw [arrowElt, arrowElt, h₁, h₂, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- The element of `G` carried by a path component of the homotopy fibre of the diagonal. -/
noncomputable def arrowClass : SSet.π₀ (hoPullback (diag (G := G)) c) → G :=
  SSet.π₀.lift (arrowElt c) fun _ _ e =>
    (congrArg (arrowElt c) e.src_eq).symm.trans
      ((arrowElt_δ c e.edge).trans (congrArg (arrowElt c) e.tgt_eq))

/-- The element carried by the path over the vertex given by a map `φ : Δ[0] ⟶ Y`. -/
theorem pathElt_yonedaEquiv {Y : SSet.{u}} (U : (Δ[1] : SSet.{u}) ⊗ Y ⟶ nerve (SingleObj G))
    (φ : (Δ[0] : SSet.{u}) ⟶ Y) :
    pathElt U (SSet.yonedaEquiv φ) =
      elt (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.stdSimplex.σ 0) ≫ (Δ[1] ◁ φ) ≫ U)) := by
  rw [pathElt, ← SSet.stdSimplex.yonedaEquiv_σ_comp]
  rfl

/-- The elements carried by the two components of the path of the point of the homotopy fibre
product given by a map `a`, a map `b` and the path along `γ`. -/
theorem pathElt_mk_ofHom {A Y : SSet.{u}} (f : A ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))
    (g : Y ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))
    (a : (Δ[0] : SSet.{u}) ⟶ A) (b : (Δ[0] : SSet.{u}) ⟶ Y)
    (γ : Δ[1] ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))
    (h₀ : a ≫ f = pathSpace.ofHom γ ≫ pathSpace.ev _ 0)
    (h₁ : b ≫ g = pathSpace.ofHom γ ≫ pathSpace.ev _ 1) :
    pathElt (pathFst f g) (SSet.yonedaEquiv (hoPullback.mk a b (pathSpace.ofHom γ) h₀ h₁)) =
        elt (SSet.yonedaEquiv (γ ≫ fst _ _)) ∧
      pathElt (pathSnd f g) (SSet.yonedaEquiv (hoPullback.mk a b (pathSpace.ofHom γ) h₀ h₁)) =
        elt (SSet.yonedaEquiv (γ ≫ snd _ _)) := by
  constructor
  · rw [pathElt_yonedaEquiv, pathFst, ← MonoidalClosed.uncurry_natural_left,
      hoPullback.mk_path_assoc, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right,
      MonoidalClosed.uncurry_curry, Category.assoc, lift_fst_assoc, Category.id_comp]
  · rw [pathElt_yonedaEquiv, pathSnd, ← MonoidalClosed.uncurry_natural_left,
      hoPullback.mk_path_assoc, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right,
      MonoidalClosed.uncurry_curry, Category.assoc, lift_fst_assoc, Category.id_comp]

/-- The nerve of a group has exactly one vertex. -/
instance subsingleton_obj_zero : Subsingleton ((nerve (SingleObj G)) _⦋0⦌) :=
  (nerveEquiv (C := SingleObj G)).subsingleton

/-- All maps from a point to the product of the nerve of `G` with itself are equal. -/
theorem hom_point_tensor_ext
    (p q : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G)) : p = q := by
  have h : ∀ r s : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G), r = s := fun r s =>
    SSet.yonedaEquiv.injective (Subsingleton.elim _ _)
  exact CartesianMonoidalCategory.hom_ext _ _ (h _ _) (h _ _)

/-- The point of the homotopy fibre of the diagonal of the nerve of `G` given by the vertex,
the constant loop and the loop `g`. -/
noncomputable def loopPoint (g : G) : (hoPullback (diag (G := G)) c) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)))
    (𝟙 Δ[0])
    (pathSpace.ofHom (lift (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)))
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star G)
        (X₁ := SingleObj.star G) g))))
    (hom_point_tensor_ext _ _) (hom_point_tensor_ext _ _))

/-- The point given by the loop `g` carries the element `g`. -/
theorem arrowElt_loopPoint (g : G) : arrowElt c (loopPoint c g) = g := by
  obtain ⟨h₁, h₂⟩ := pathElt_mk_ofHom diag c
    (SSet.const (ComposableArrows.mk₀ (SingleObj.star G))) (𝟙 Δ[0])
    (lift (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)))
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star G)
        (X₁ := SingleObj.star G) g)))
    (hom_point_tensor_ext _ _) (hom_point_tensor_ext _ _)
  have e : elt (SSet.yonedaEquiv
      (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)) :
        (Δ[1] : SSet.{u}) ⟶ nerve (SingleObj G))) = 1 :=
    elt_app_of_factors (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (SSet.const (ComposableArrows.mk₀ (SingleObj.star G))) intervalEdge
  have e' : elt (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g) :
        (Δ[1] : SSet.{u}) ⟶ nerve (SingleObj G))) = g :=
    (congrArg elt (Equiv.apply_symm_apply _ _)).trans (elt_mk₁ g)
  rw [arrowElt, loopPoint, h₁, h₂, lift_fst, lift_snd, e, e', inv_one, mul_one]

/-- Every element of `G` is carried by a path component of the homotopy fibre. -/
theorem arrowClass_surjective : Function.Surjective (arrowClass (G := G) c) := fun g =>
  ⟨SSet.π₀.mk (loopPoint c g), arrowElt_loopPoint c g⟩

/-- All maps from a point to the nerve of `G` are equal. -/
theorem hom_point_ext (p q : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G)) : p = q :=
  SSet.yonedaEquiv.injective (Subsingleton.elim _ _)

/-- Every map from the interval to the nerve of `G` is the map of the edge of the element it
carries. -/
theorem hom_interval_eq (ρ : (Δ[1] : SSet.{u}) ⟶ nerve (SingleObj G)) :
    ρ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star G)
      (X₁ := SingleObj.star G) (elt (SSet.yonedaEquiv ρ))) := by
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  exact ComposableArrows.ext₁ rfl rfl (by simp [elt])

/-- A point of the homotopy fibre of the diagonal of the nerve of `G` with loops `e₁` and `e₂`
lies in the path component of the point with the constant loop and the loop `e₂ e₁⁻¹`. -/
theorem π₀_mk_mk_ofHom (a : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G)) (b : (Δ[0] : SSet.{u}) ⟶ Δ[0])
    (γ : Δ[1] ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G))
    (h₀ : a ≫ diag = pathSpace.ofHom γ ≫ pathSpace.ev _ 0)
    (h₁ : b ≫ c = pathSpace.ofHom γ ≫ pathSpace.ev _ 1) :
    SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.mk a b (pathSpace.ofHom γ) h₀ h₁)) =
      SSet.π₀.mk (loopPoint c (elt (SSet.yonedaEquiv (γ ≫ snd _ _)) *
        (elt (SSet.yonedaEquiv (γ ≫ fst _ _)))⁻¹)) := by
  set g₁ : G := elt (SSet.yonedaEquiv (γ ≫ fst _ _)) with hg₁
  set g₂ : G := elt (SSet.yonedaEquiv (γ ≫ snd _ _)) with hg₂
  let τ : (Δ[2] : SSet.{u}) ⟶ nerve (SingleObj G) := SSet.yonedaEquiv.symm
    (ComposableArrows.mk₂ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
      (X₂ := SingleObj.star G) g₁ (g₂ * g₁⁻¹))
  have T₂ : SSet.stdSimplex.δ 2 ≫ τ = γ ≫ fst _ _ :=
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg _ (nerve.δ₂_mk₂_eq _ _)).trans (hom_interval_eq (γ ≫ fst _ _)).symm)
  have T₁ : SSet.stdSimplex.δ 1 ≫ τ = γ ≫ snd _ _ :=
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg _ ((nerve.δ₁_mk₂_eq _ _).trans
        (congrArg _ (inv_mul_cancel_right g₂ g₁)))).trans
        (hom_interval_eq (γ ≫ snd _ _)).symm)
  have T₀ : SSet.stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (g₂ * g₁⁻¹)) :=
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ (nerve.δ₀_mk₂_eq _ _))
  let S : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ nerve (SingleObj G) ⊗ nerve (SingleObj G) :=
    lift (intervalMax ≫ γ ≫ fst _ _) (squareToTriangle ≫ τ)
  have hS₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ S =
      (γ ≫ fst _ _) ≫ diag := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, reassoc_of% lift_const_zero_id_intervalMax, Category.assoc,
        lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, reassoc_of% lift_const_zero_id_squareToTriangle, T₂,
        Category.assoc, lift_snd, Category.comp_id]
  have hS₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ S =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ c := by
    have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ S =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫
          lift (intervalVertex 1 ≫ γ ≫ fst _ _)
            ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ τ) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, reassoc_of% lift_const_one_id_intervalMax, Category.assoc,
          lift_fst, ← Category.assoc (SSet.stdSimplex.isTerminalObj₀.from Δ[1]),
          SSet.comp_const]
      · rw [Category.assoc, lift_snd, reassoc_of% lift_const_one_id_squareToTriangle,
          Category.assoc, lift_snd, ← Category.assoc (SSet.stdSimplex.isTerminalObj₀.from Δ[1]),
          SSet.comp_const]
    rw [e]
    exact congrArg _ (hom_point_tensor_ext _ _)
  have hE₀ : (γ ≫ fst _ _) ≫ diag = MonoidalClosed.curry S ≫ pathSpace.ev _ 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, hS₀]
  have hE₁ : SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ c =
      MonoidalClosed.curry S ≫ pathSpace.ev _ 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, hS₁]
  let E : (Δ[1] : SSet.{u}) ⟶ hoPullback (diag (G := G)) c :=
    hoPullback.mk (γ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry S) hE₀ hE₁
  have src : intervalVertex 0 ≫ E = hoPullback.mk a b (pathSpace.ofHom γ) h₀ h₁ := by
    refine hoPullback.hom_ext (hom_point_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, hoPullback.mk_path, hoPullback.mk_path,
      ← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
      Category.assoc]
    congr 2
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, reassoc_of% lift_id_const_zero_intervalMax]
    · rw [Category.assoc, lift_snd, reassoc_of% lift_id_const_zero_squareToTriangle, T₁]
  have tgt : intervalVertex 1 ≫ E =
      hoPullback.mk (SSet.const (ComposableArrows.mk₀ (SingleObj.star G))) (𝟙 Δ[0])
        (pathSpace.ofHom (lift (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)))
          (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star G)
            (X₁ := SingleObj.star G) (g₂ * g₁⁻¹)))))
        (hom_point_tensor_ext _ _) (hom_point_tensor_ext _ _) := by
    refine hoPullback.hom_ext (hom_point_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, hoPullback.mk_path, hoPullback.mk_path,
      ← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
      Category.assoc]
    congr 2
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, reassoc_of% lift_id_const_one_intervalMax, lift_fst,
        SSet.const_comp]
      exact congrArg _ (Subsingleton.elim _ _)
    · rw [Category.assoc, lift_snd, reassoc_of% lift_id_const_one_squareToTriangle, T₀, lift_snd]
  have e₁ : (hoPullback (diag (G := G)) c).δ 1 (SSet.yonedaEquiv E) =
      SSet.yonedaEquiv (hoPullback.mk a b (pathSpace.ofHom γ) h₀ h₁) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
    exact congrArg _ src
  have e₀ : (hoPullback (diag (G := G)) c).δ 0 (SSet.yonedaEquiv E) =
      loopPoint c (g₂ * g₁⁻¹) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
    exact congrArg _ tgt
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv E) e₁ e₀)

/-- The path component of a point of the homotopy fibre of the diagonal of the nerve of `G` is
determined by the element it carries. -/
theorem π₀_mk_eq_mk_loopPoint (v : (hoPullback (diag (G := G)) c) _⦋0⦌) :
    SSet.π₀.mk v = SSet.π₀.mk (loopPoint c (arrowElt c v)) := by
  obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective v
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (φ ≫ hoPullback.path diag c)
  have h₀ : (φ ≫ hoPullback.fst diag c) ≫ diag = pathSpace.ofHom γ ≫ pathSpace.ev _ 0 := by
    rw [hγ, Category.assoc, hoPullback.condition₀, Category.assoc]
  have h₁ : (φ ≫ hoPullback.snd diag c) ≫ c = pathSpace.ofHom γ ≫ pathSpace.ev _ 1 := by
    rw [hγ, Category.assoc, hoPullback.condition₁, Category.assoc]
  have hφ : φ = hoPullback.mk (φ ≫ hoPullback.fst diag c) (φ ≫ hoPullback.snd diag c)
      (pathSpace.ofHom γ) h₀ h₁ :=
    hoPullback.hom_ext (by simp) (by simp) (by simp [hγ])
  obtain ⟨p₁, p₂⟩ := pathElt_mk_ofHom diag c _ _ γ h₀ h₁
  have hΦ : arrowElt c (SSet.yonedaEquiv φ) = elt (SSet.yonedaEquiv (γ ≫ snd _ _)) *
      (elt (SSet.yonedaEquiv (γ ≫ fst _ _)))⁻¹ := by
    rw [arrowElt, ← p₁, ← p₂, ← hφ]
  rw [hΦ]
  exact (congrArg (fun ψ => SSet.π₀.mk (SSet.yonedaEquiv ψ)) hφ).trans
    (π₀_mk_mk_ofHom c _ _ γ h₀ h₁)

/-- The path components of the homotopy fibre of the diagonal of the nerve of `G` correspond to
the elements of `G`. -/
theorem arrowClass_bijective : Function.Bijective (arrowClass (G := G) c) := by
  refine ⟨fun u u' h => ?_, arrowClass_surjective c⟩
  induction u with | _ v => ?_
  induction u' with | _ v' => ?_
  have h' : arrowElt c v = arrowElt c v' := h
  rw [π₀_mk_eq_mk_loopPoint c v, π₀_mk_eq_mk_loopPoint c v', h']

/-- In the constant simplicial space on the nerve of a group `G`, the classes of arrows from
the vertex to itself correspond to the elements of `G`. -/
theorem nonempty_equiv_π₀_mapSpace (G : Type u) [Group G] :
    Nonempty (SSet.π₀ (mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj (nerve (SingleObj G)))
      (ComposableArrows.mk₀ (SingleObj.star G)) (ComposableArrows.mk₀ (SingleObj.star G))) ≃
        G) :=
  ⟨Equiv.ofBijective
    (arrowClass (lift (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)))
      (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)))))
    (arrowClass_bijective _)⟩

/-- The nerve of a group has exactly one path component. -/
theorem subsingleton_π₀ (G : Type u) [Group G] :
    Subsingleton (SSet.π₀ (nerve (SingleObj G))) :=
  ⟨fun u v => by
    induction u with | _ x => ?_
    induction v with | _ y => ?_
    exact congrArg _ (Subsingleton.elim x y)⟩

end MapSpace

end GroupNerve

end HigherCat
