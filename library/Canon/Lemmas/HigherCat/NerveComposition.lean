import Canon.Lemmas.HigherCat.DiscreteHom
import Mathlib.CategoryTheory.SingleObj

/-!
# Composition in the nerve of a category as a map of spaces of arrows

The nerve of a category `C`, viewed as a 1-uple simplicial space with discrete levels, has
spaces of arrows whose objects are the morphisms of `C`. This file gives the composition of `C`
as a map from the product of two spaces of arrows to a third, and shows that the two short
edges of a composition witness, followed by this map, give its long edge.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.homMkZero`: a map of 0-uple simplicial spaces from its
  component in the only level.
* `HigherCat.discreteSpace.nerveComp x y z`: composition in the nerve of a category.
* `HigherCat.discreteSpace.nerveHomEquiv_nerveComp`: its value on a pair of arrows.
* `HigherCat.discreteSpace.lift_compFirst_compSecond_comp_nerveComp`: it sends the two short
  edges of a composition witness to its long edge.
* `HigherCat.discreteSpace.exists_nerveHomEquiv_objMap_fst_ne`,
  `HigherCat.discreteSpace.exists_nerveHomEquiv_objMap_const_ne`: in the nerve of the
  multiplicative monoid of natural numbers, the first projection and the constant map at the
  identity arrow do not compute composition.
* `HigherCat.bijective_nerve_singleObj_from_app_zero`,
  `HigherCat.not_injective_nerve_singleObj_from_app_one`: the map from that nerve to the point
  is bijective on vertices and not injective on edges.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-! ### Simplicial spaces without directions -/

/-- Every multi-index of length `0` is the zero multi-index. -/
theorem eq_op_zeroIndex_zero (j : (Fin 0 → SimplexCategory)ᵒᵖ) : j = op (zeroIndex 0) :=
  Opposite.unop_injective (funext fun i => i.elim0)

/-- Any two morphisms between multi-indices of length `0` are equal. -/
theorem hom_fin_zero_ext {j j' : (Fin 0 → SimplexCategory)ᵒᵖ} (φ ψ : j ⟶ j') : φ = ψ :=
  Quiver.Hom.unop_inj (funext fun i => i.elim0)

namespace NUpleSimplicialSpace

variable {F G : NUpleSimplicialSpace.{u} 0}

/-- Two maps of 0-uple simplicial spaces that agree in the level of the zero multi-index are
equal. -/
theorem hom_ext_zero {α β : F ⟶ G}
    (h : α.app (op (zeroIndex 0)) = β.app (op (zeroIndex 0))) : α = β := by
  ext j : 2
  obtain rfl := eq_op_zeroIndex_zero j
  exact h

/-- The map of 0-uple simplicial spaces with a given component in the only level. -/
def homMkZero (α : F.obj (op (zeroIndex 0)) ⟶ G.obj (op (zeroIndex 0))) : F ⟶ G where
  app j := eqToHom (congrArg F.obj (eq_op_zeroIndex_zero j)) ≫ α ≫
    eqToHom (congrArg G.obj (eq_op_zeroIndex_zero j).symm)
  naturality j j' φ := by
    obtain rfl := eq_op_zeroIndex_zero j
    obtain rfl := eq_op_zeroIndex_zero j'
    obtain rfl : φ = 𝟙 _ := hom_fin_zero_ext _ _
    simp

/-- The component of `homMkZero α` in the only level is `α`. -/
theorem homMkZero_app (α : F.obj (op (zeroIndex 0)) ⟶ G.obj (op (zeroIndex 0))) :
    (homMkZero α).app (op (zeroIndex 0)) = α := by
  simp [homMkZero]

/-- The constant map at the degenerate composition witness on an object `x`, followed by the map
sending a composition witness to its composite arrow, is the constant map at the identity arrow
of `x`. -/
theorem homMkZero_const_idComp_comp_compComposite (X : NUpleSimplicialSpace.{u} 1) (x : X.Obj) :
    (homMkZero (SSet.const (X.idComp x)) : F ⟶ X.compSpace x x x) ≫ X.compComposite x x x =
      homMkZero (SSet.const (X.idHom x)) := by
  apply hom_ext_zero
  rw [NatTrans.comp_app, homMkZero_app, homMkZero_app, SSet.const_comp]
  exact congrArg SSet.const (X.compComposite_idComp x)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

namespace discreteSpace

/-! ### Composition in the nerve of a category -/

section Nerve

variable {C : Type u} [Category.{v} C] (x y z : C)

/-- The morphism of `C` given by a path component of the space of arrows from `x` to `y` of the
nerve of `C`. -/
noncomputable def nerveClassHom :
    SSet.π₀ (((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x)
      (nerveEquiv.symm y)).obj (op (zeroIndex 0))) → (x ⟶ y) :=
  SSet.π₀.lift (nerveHomEquiv x y) (fun f g e => (nerve_π₀_mk_eq_iff f g).1 (SSet.π₀.sound e))

/-- Composition of the category `C`, as a map from the product of two spaces of arrows of its
nerve to the discrete simplicial set on the edges of the nerve from `x` to `z`: a pair of arrows
goes to the edge of the composite of the two morphisms. -/
noncomputable def nerveCompFibre :
    ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).obj
        (op (zeroIndex 0)) ⊗
      ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z)).obj
        (op (zeroIndex 0)) ⟶
    discrete.obj (discreteFibre (endsMap (nerve C))
      (endsPoint (nerve C) (nerveEquiv.symm x) (nerveEquiv.symm z))) :=
  discreteHomEquiv.symm fun c => edgeEquivFibre (nerve C) _ _
    (nerve.edgeMk (nerveClassHom x y (SSet.mapπ₀ (fst _ _) c) ≫
      nerveClassHom y z (SSet.mapπ₀ (snd _ _) c)))

/-- The value of `nerveCompFibre` on a pair of arrows is the edge of the composite of their
morphisms. -/
theorem nerveCompFibre_app
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z)).Obj) :
    (nerveCompFibre x y z).app (op ⦋0⦌) (f, g) = edgeEquivFibre (nerve C) _ _
      (nerve.edgeMk (nerveHomEquiv x y f ≫ nerveHomEquiv y z g)) :=
  (discreteHomEquiv_symm_app _ _).trans rfl

/-- Composition in the nerve of a category `C`, viewed as a 1-uple simplicial space with
discrete levels: the map from the product of the spaces of arrows from `x` to `y` and from `y`
to `z` to the space of arrows from `x` to `z` that sends a pair of arrows to the arrow of the
composite of their morphisms. -/
noncomputable def nerveComp :
    (discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y) ⊗
      (discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z) ⟶
    (discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm z) :=
  homMkZero (nerveCompFibre x y z ≫ (discreteFibreIso (hasConstantPaths₂ _ _)
    (endsMap (nerve C)) (endsPoint (nerve C) (nerveEquiv.symm x) (nerveEquiv.symm z))).inv)

/-- The composition map of the nerve sends a pair of arrows to the arrow of the composite of
their morphisms, the first arrow being applied first. -/
theorem nerveHomEquiv_nerveComp
    (f : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm y) (nerveEquiv.symm z)).Obj) :
    nerveHomEquiv x z (objMap (nerveComp x y z) (f, g)) =
      nerveHomEquiv x y f ≫ nerveHomEquiv y z g := by
  have h : objMap (nerveComp x y z) (f, g) = (homObjEquiv (nerve C) _ _).symm
      (nerve.edgeMk (nerveHomEquiv x y f ≫ nerveHomEquiv y z g)) := by
    unfold objMap nerveComp
    rw [homMkZero_app]
    change (discreteFibreIso _ _ _).inv.app (op ⦋0⦌)
      ((nerveCompFibre x y z).app (op ⦋0⦌) (f, g)) = _
    rw [nerveCompFibre_app]
    rfl
  rw [h]
  exact (congrArg nerve.homEquiv (Equiv.apply_symm_apply (homObjEquiv (nerve C) _ _) _)).trans
    (nerve.homEquiv_edgeMk _)

/-- In the nerve of a category, the map sending a composition witness to its two short edges,
followed by the composition map, is the map sending a composition witness to its long edge. -/
theorem lift_compFirst_compSecond_comp_nerveComp :
    lift ((discreteSpace.obj (nerve C)).compFirst (nerveEquiv.symm x) (nerveEquiv.symm y)
        (nerveEquiv.symm z))
      ((discreteSpace.obj (nerve C)).compSecond (nerveEquiv.symm x) (nerveEquiv.symm y)
        (nerveEquiv.symm z)) ≫ nerveComp x y z =
    (discreteSpace.obj (nerve C)).compComposite (nerveEquiv.symm x) (nerveEquiv.symm y)
      (nerveEquiv.symm z) := by
  apply hom_ext_zero
  rw [NatTrans.comp_app]
  unfold nerveComp
  rw [homMkZero_app]
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
  apply discrete_hom_ext
  intro t
  apply Subtype.ext
  change ((nerveCompFibre x y z).app (op ⦋0⦌)
    (objMap ((discreteSpace.obj (nerve C)).compFirst _ _ _) t,
      objMap ((discreteSpace.obj (nerve C)).compSecond _ _ _) t)).val = _
  rw [nerveCompFibre_app]
  have h := (nerve_exists_comp_iff (objMap ((discreteSpace.obj (nerve C)).compFirst _ _ _) t)
    (objMap ((discreteSpace.obj (nerve C)).compSecond _ _ _) t)
    (objMap ((discreteSpace.obj (nerve C)).compComposite _ _ _) t)).1 ⟨t, rfl, rfl, rfl⟩
  rw [h]
  have h' := congrArg SSet.Edge.edge (homObjEquiv_eq_edgeMk
    (objMap ((discreteSpace.obj (nerve C)).compComposite (nerveEquiv.symm x) (nerveEquiv.symm y)
      (nerveEquiv.symm z)) t))
  exact h'.symm.trans (discreteFibre.vertexEquiv_val (hasConstantPaths₂ _ _) (endsMap (nerve C))
    (endsPoint (nerve C) (nerveEquiv.symm x) (nerveEquiv.symm z)) _).symm

end Nerve

/-- In the nerve of the multiplicative monoid of natural numbers, the first projection of the
product of the space of arrows with itself does not compute composition: it sends the pair of
`1` and `2` to `1`, while their composite is `2`. -/
theorem exists_nerveHomEquiv_objMap_fst_ne :
    ∃ f g : ((discreteSpace.obj (nerve (SingleObj ℕ))).homSpace
        (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ))).Obj,
      nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ) (objMap (fst _ _) (f, g)) ≠
        nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ) f ≫
          nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ) g := by
  refine ⟨(nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (1 : ℕ),
    (nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (2 : ℕ), ?_⟩
  change nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)
    ((nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (1 : ℕ)) ≠ _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact fun h => absurd (show (1 : ℕ) = 2 * 1 from h) (by decide)

/-- In the nerve of the multiplicative monoid of natural numbers, the constant map at the
identity arrow does not compute composition: it sends the pair of `1` and `2` to `1`, while
their composite is `2`. -/
theorem exists_nerveHomEquiv_objMap_const_ne :
    ∃ f g : ((discreteSpace.obj (nerve (SingleObj ℕ))).homSpace
        (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ))).Obj,
      nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)
          (objMap (homMkZero (SSet.const ((discreteSpace.obj (nerve (SingleObj ℕ))).idHom
            (nerveEquiv.symm (SingleObj.star ℕ)))) :
            (discreteSpace.obj (nerve (SingleObj ℕ))).homSpace (nerveEquiv.symm (SingleObj.star ℕ))
                (nerveEquiv.symm (SingleObj.star ℕ)) ⊗
              (discreteSpace.obj (nerve (SingleObj ℕ))).homSpace
                (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ)) ⟶
            (discreteSpace.obj (nerve (SingleObj ℕ))).homSpace (nerveEquiv.symm (SingleObj.star ℕ))
              (nerveEquiv.symm (SingleObj.star ℕ))) (f, g)) ≠
        nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ) f ≫
          nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ) g := by
  refine ⟨(nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (1 : ℕ),
    (nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (2 : ℕ), ?_⟩
  unfold objMap
  rw [homMkZero_app]
  intro h
  have key := congrArg (nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ))
    (const_app_vertex ((discreteSpace.obj (nerve (SingleObj ℕ))).idHom
      (nerveEquiv.symm (SingleObj.star ℕ)))
      (K := ((discreteSpace.obj (nerve (SingleObj ℕ))).homSpace
          (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ))).obj
            (op (zeroIndex 0)) ⊗
        ((discreteSpace.obj (nerve (SingleObj ℕ))).homSpace
          (nerveEquiv.symm (SingleObj.star ℕ)) (nerveEquiv.symm (SingleObj.star ℕ))).obj
            (op (zeroIndex 0)))
      ((nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (1 : ℕ),
        (nerveHomEquiv (SingleObj.star ℕ) (SingleObj.star ℕ)).symm (2 : ℕ)))
  have h' := key.symm.trans h
  rw [nerveHomEquiv_idHom, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact absurd (show (1 : ℕ) = 2 * 1 from h') (by decide)

end discreteSpace

/-! ### The map from the nerve of a monoid to the point -/

/-- The map from the nerve of the multiplicative monoid of natural numbers to the point is
bijective on vertices: each of the two simplicial sets has one vertex. -/
theorem bijective_nerve_singleObj_from_app_zero :
    Function.Bijective
      ((SSet.stdSimplex.isTerminalObj₀.from (nerve (SingleObj ℕ))).app (op ⦋0⦌)) := by
  have h₁ : Subsingleton ((nerve (SingleObj ℕ)) _⦋0⦌) := nerveEquiv.subsingleton
  have h₂ : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
    ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨nerveEquiv.symm (SingleObj.star ℕ), Subsingleton.elim _ _⟩⟩

/-- The map from the nerve of the multiplicative monoid of natural numbers to the point is not
injective on edges: the edges of the numbers `1` and `2` have the same image. -/
theorem not_injective_nerve_singleObj_from_app_one :
    ¬ Function.Injective
      ((SSet.stdSimplex.isTerminalObj₀.from (nerve (SingleObj ℕ))).app (op ⦋1⦌)) := fun h => by
  have h₂ : Subsingleton ((Δ[0] : SSet.{0}) _⦋1⦌) :=
    ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have e : (ComposableArrows.mk₁ (show SingleObj.star ℕ ⟶ SingleObj.star ℕ from (1 : ℕ)) :
      (nerve (SingleObj ℕ)) _⦋1⦌) =
      ComposableArrows.mk₁ (show SingleObj.star ℕ ⟶ SingleObj.star ℕ from (2 : ℕ)) :=
    h (Subsingleton.elim _ _)
  have key := congrArg (fun F : ComposableArrows (SingleObj ℕ) 1 => (F.hom : ℕ)) e
  exact absurd key (by decide)

end HigherCat
