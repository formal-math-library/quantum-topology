/-
Blanchet's skein category with coupons as the category of ribbon graphs in the cube.
-/
import Canon.Homfly.CouponSkein
import Canon.Lemmas.FurtherNotions.CouponGraphs.Space

/-!
# Blanchet's skein category and ribbon graphs in the cube

Consider the framed oriented ribbon graphs in the cube whose coupons have `N` ribbons at one side,
all directed into the coupon or all directed out of it, and none at the other side.  They span the
morphisms of Blanchet's skein category `Homfly.CouponSkeinCategory`.  Graphs that can be deformed
into each other have the same class, stacks are composites and juxtapositions are tensor products.
A linear combination of graphs is zero exactly when it lies in the tensor ideal of the skein
relations.

## Main definitions and results

* `Homfly.CouponSkeinCategory.CubeGraph`: the ribbon graphs in the cube.
* `Homfly.CouponSkeinCategory.cubeGraphMorphism_eq_iff`,
  `Homfly.CouponSkeinCategory.cubeGraphMorphism_surjective`: the framed tangles with coupons are
  these graphs up to deformation.
* `Homfly.CouponSkeinCategory.cubeGraphClass`: the class of a combination of graphs;
  `Homfly.CouponSkeinCategory.cubeGraphClass_surjective` and
  `Homfly.CouponSkeinCategory.cubeGraphClass_eq_zero_iff`.
* `Homfly.CouponSkeinCategory.cubeGraphClass_single_crossing`,
  `Homfly.CouponSkeinCategory.cubeGraphClass_single_twist`: crossings are the braiding, full turns
  the twist.
-/

open CategoryTheory MonoidalCategory TangleB FurtherNotions.CouponGraphs RibbonDiagramB RibbonGraphB

universe w

noncomputable section

namespace Homfly.CouponSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} {X Y Z X' Y' : FreeMonoidalCategory (Plain Bool × Bool)}

variable (k N) in
/-- The framed oriented ribbon graphs in the cube with the rows of ends `X` at the bottom and `Y` at
the top.  Every coupon has `N` upward ribbons at its lower side and none at its upper side, or none
at its lower side and `N` upward ribbons at its upper side. -/
abbrev CubeGraph (X Y : FreeMonoidalCategory (Plain Bool × Bool)) :=
  {G : Diagram (boundary X) (boundary Y) // HasKinds (couponSource k N) (couponTarget k N) G}

/-- A ribbon graph in the cube as a framed tangle with coupons. -/
def cubeGraphMorphism (G : CubeGraph k N X Y) :
    (rowSigns (couponSource k N) (couponTarget k N) X : CouponTangle k N) ⟶ rowSigns _ _ Y :=
  (existsUnique_isGraphOf G.2).exists.choose

theorem isGraphOf_cubeGraphMorphism (G : CubeGraph k N X Y) :
    IsGraphOf (couponSource k N) (couponTarget k N) G.1 (cubeGraphMorphism G) :=
  (existsUnique_isGraphOf G.2).exists.choose_spec

theorem cubeGraphMorphism_eq {G : CubeGraph k N X Y} {f} (hf : IsGraphOf _ _ G.1 f) :
    cubeGraphMorphism G = f :=
  ((isGraphOf_cubeGraphMorphism G).isDeformableTo_iff hf).1 (.refl _)

/-- Two ribbon graphs in the cube are the same framed tangle with coupons exactly when one can be
deformed into the other. -/
theorem cubeGraphMorphism_eq_iff (F G : CubeGraph k N X Y) :
    cubeGraphMorphism F = cubeGraphMorphism G ↔ F.1.IsDeformableTo G.1 :=
  ((isGraphOf_cubeGraphMorphism F).isDeformableTo_iff (isGraphOf_cubeGraphMorphism G)).symm

/-- Every framed tangle with coupons is a ribbon graph in the cube. -/
theorem cubeGraphMorphism_surjective :
    Function.Surjective (cubeGraphMorphism : CubeGraph k N X Y → _) := fun f =>
  have ⟨G, hG, hf⟩ := exists_isGraphOf f
  ⟨⟨G, hG⟩, cubeGraphMorphism_eq hf⟩

variable (x s : kˣ)

/-- A row of ends as an object of the skein category with coupons. -/
def rowObj (X : FreeMonoidalCategory (Plain Bool × Bool)) : CouponSkeinCategory k N x s :=
  (couponSkeinIdeal k N x s).quotientFunctor.obj
    ⟨rowSigns (couponSource k N) (couponTarget k N) X⟩

/-- Every object is the one of a row of ends. -/
theorem rowObj_rowOf (u : List Bool) :
    rowObj x s (rowOf Plain.ribbon u) = obj (k := k) (N := N) x s u :=
  congrArg (fun A => (couponSkeinIdeal k N x s).quotientFunctor.obj
    ⟨TensorCat.WithCoupons.inclusion.obj (TensorCat.WithCoupons.ends A)⟩)
    (signs_rowOf (K := Multiset Bool) Plain.ribbon u)

/-- The class of a linear combination of ribbon graphs in the cube in the skein category with
coupons. -/
def cubeGraphClass : (CubeGraph k N X Y →₀ k) →ₗ[k] (rowObj (N := N) x s X ⟶ rowObj x s Y) :=
  (couponSkeinIdeal k N x s).quotientFunctor.mapLinearMap k ∘ₗ
    (Finsupp.lmapDomain k k cubeGraphMorphism)

/-- The class of one ribbon graph. -/
theorem cubeGraphClass_single (G : CubeGraph k N X Y) :
    cubeGraphClass x s (.single G 1) =
      (couponSkeinIdeal k N x s).quotientFunctor.map (FreeLinear.single (cubeGraphMorphism G)) :=
  congrArg (couponSkeinIdeal k N x s).quotientFunctor.map Finsupp.mapDomain_single

/-- The classes of the ribbon graphs span the morphisms. -/
theorem cubeGraphClass_surjective :
    Function.Surjective (cubeGraphClass (N := N) (X := X) (Y := Y) x s) :=
  ((couponSkeinIdeal k N x s).quotientFunctor_map_surjective _ _).comp
    (Finsupp.mapDomain_surjective cubeGraphMorphism_surjective)

/-- A linear combination of ribbon graphs is zero exactly when it lies in the tensor ideal of the
skein relations. -/
theorem cubeGraphClass_eq_zero_iff (c : CubeGraph k N X Y →₀ k) :
    cubeGraphClass x s c = 0 ↔
      c.mapDomain cubeGraphMorphism ∈ (couponSkeinIdeal k N x s).hom ⟨_⟩ ⟨_⟩ :=
  (couponSkeinIdeal k N x s).quotientFunctor_map_eq_zero_iff _

/-- Ribbon graphs that can be deformed into each other have the same class. -/
theorem cubeGraphClass_single_eq {F G : CubeGraph k N X Y} (h : F.1.IsDeformableTo G.1) :
    cubeGraphClass x s (.single F 1) = cubeGraphClass x s (.single G 1) := by
  rw [cubeGraphClass_single, cubeGraphClass_single, (cubeGraphMorphism_eq_iff F G).2 h]

/-- The class of a stack is the composite, the lower graph first. -/
theorem cubeGraphClass_single_stack {F : CubeGraph k N X Y} {G : CubeGraph k N Y Z}
    {S : CubeGraph k N X Z} (hS : F.1.IsStack G.1 S.1) :
    cubeGraphClass x s (.single S 1) =
      cubeGraphClass x s (.single F 1) ≫ cubeGraphClass x s (.single G 1) := by
  have h : cubeGraphMorphism S = cubeGraphMorphism F ≫ cubeGraphMorphism G := cubeGraphMorphism_eq
    ((isGraphOf_cubeGraphMorphism F).comp (isGraphOf_cubeGraphMorphism G) hS)
  let Q := (couponSkeinIdeal k N x s).quotientFunctor
  let O (X) : FreeLinear k (CouponTangle k N) := ⟨rowSigns _ _ X⟩
  let F' : O X ⟶ O Y := FreeLinear.single (cubeGraphMorphism F)
  let G' : O Y ⟶ O Z := FreeLinear.single (cubeGraphMorphism G)
  have e : (FreeLinear.single (cubeGraphMorphism S) : O X ⟶ O Z) = F' ≫ G' :=
    (congrArg FreeLinear.single h).trans (FreeLinear.single_comp_single _ _).symm
  exact (cubeGraphClass_single x s S).trans ((congrArg Q.map e).trans ((Q.map_comp F' G').trans
    (congrArg₂ (· ≫ ·) (cubeGraphClass_single x s F) (cubeGraphClass_single x s G)).symm))

/-- The class of a juxtaposition is the tensor product, the left graph first. -/
theorem cubeGraphClass_single_tensor {F : CubeGraph k N X Y} {G : CubeGraph k N X' Y'}
    {S : CubeGraph k N (X.tensor X') (Y.tensor Y')} (hS : F.1.IsTensor G.1 S.1) :
    cubeGraphClass x s (.single S 1) =
      cubeGraphClass x s (.single F 1) ⊗ₘ cubeGraphClass x s (.single G 1) := by
  have h : cubeGraphMorphism S = cubeGraphMorphism F ⊗ₘ cubeGraphMorphism G := cubeGraphMorphism_eq
    ((isGraphOf_cubeGraphMorphism F).tensor (isGraphOf_cubeGraphMorphism G) hS)
  let Q := (couponSkeinIdeal k N x s).quotientFunctor
  let O (X) : FreeLinear k (CouponTangle k N) := ⟨rowSigns _ _ X⟩
  let F' : O X ⟶ O Y := FreeLinear.single (cubeGraphMorphism F)
  let G' : O X' ⟶ O Y' := FreeLinear.single (cubeGraphMorphism G)
  have e : (FreeLinear.single (cubeGraphMorphism S) : O X ⊗ O X' ⟶ O Y ⊗ O Y') = F' ⊗ₘ G' := by
    refine (congrArg FreeLinear.single (h.trans (tensorHom_def _ _))).trans
      ((FreeLinear.single_comp_single _ _).symm.trans ?_)
    exact congrArg₂ (· ≫ ·) (FreeLinear.single_whiskerRight _ _).symm
      (FreeLinear.whiskerLeft_single _ _).symm
  exact (cubeGraphClass_single x s S).trans ((congrArg Q.map e).trans
    (((couponSkeinIdeal k N x s).quotientFunctor_map_tensorHom F' G').trans
      (congrArg₂ (· ⊗ₘ ·) (cubeGraphClass_single x s F) (cubeGraphClass_single x s G)).symm))

/-- **The class of a crossing is the braiding.**  The ribbons of the row `X` cross in front of those
of the row `Y`. -/
theorem cubeGraphClass_single_crossing {F : CubeGraph k N (X.tensor Y) (Y.tensor X)}
    (hF : F.1.figure = (boundary X).braidFigure (boundary Y)) :
    cubeGraphClass x s (.single F 1) =
      (β_ (rowObj x s X : CouponSkeinCategory k N x s) (rowObj x s Y)).hom :=
  (cubeGraphClass_single x s F).trans (congrArg
    (fun f => (couponSkeinIdeal k N x s).quotientFunctor.map (FreeLinear.single f))
    (cubeGraphMorphism_eq (isGraphOf_crossing hF)))

/-- **The class of a full turn is the twist.** -/
theorem cubeGraphClass_single_twist {F : CubeGraph k N X X}
    (hF : F.1.figure = (boundary X).tubeFigure Block.fullTurn) :
    cubeGraphClass x s (.single F 1) =
      (twist x s).hom.app (rowObj x s X : CouponSkeinCategory k N x s) :=
  (cubeGraphClass_single x s F).trans (congrArg
    (fun f => (couponSkeinIdeal k N x s).quotientFunctor.map (FreeLinear.single f))
    (cubeGraphMorphism_eq (isGraphOf_twist hF)))

end Homfly.CouponSkeinCategory

end
