import Canon.HigherCat.ArrowSpace

/-!
# The space of arrows of an extension

The extension of an n-uple simplicial space `Z` is constant in a new last direction.  Its
space of arrows between two objects, which are objects of `Z`, is the extension of the space
of arrows of `Z`: the homotopy fibres are taken level by level, and forgetting the last entry
of a multi-index commutes with putting a simplex in front of it.

## Main results

* `HigherCat.consFunctor_comp_initFunctor`: forgetting the last entry commutes with putting a
  simplex in front.
* `HigherCat.NUpleSimplicialSpace.homSpace_extension`: the space of arrows of an extension is
  the extension of the space of arrows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- Forgetting the last entry of a multi-index commutes with putting a simplex in front. -/
theorem consFunctor_comp_initFunctor (n : ℕ) :
    consFunctor (n + 1) ⋙ initFunctor (n + 1) =
      (𝟭 SimplexCategory).prod (initFunctor n) ⋙ consFunctor n := by
  refine Functor.pi_ext _ _ fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl

section Levelwise

variable {K K' : Type*} [Category K] [Category K']

/-- Restricting a levelwise homotopy fibre product along a functor gives the levelwise
homotopy fibre product of maps that agree with the restricted ones in every level. -/
theorem comp_hoPullbackFunctor_of_heq (G : K' ⥤ K) {F₁ F₂ H : K ⥤ SSet.{u}} (f : F₁ ⟶ H)
    (g : F₂ ⟶ H) {H' : K' ⥤ SSet.{u}} (hH : G ⋙ H = H') (f' : G ⋙ F₁ ⟶ H')
    (g' : G ⋙ F₂ ⟶ H') (hf : ∀ k, HEq (f.app (G.obj k)) (f'.app k))
    (hg : ∀ k, HEq (g.app (G.obj k)) (g'.app k)) :
    G ⋙ hoPullbackFunctor f g = hoPullbackFunctor f' g' := by
  subst hH
  obtain rfl : Functor.whiskerLeft G f = f' := NatTrans.ext (funext fun k => eq_of_heq (hf k))
  obtain rfl : Functor.whiskerLeft G g = g' := NatTrans.ext (funext fun k => eq_of_heq (hg k))
  rfl

/-- The components of the map into a product of diagrams given by two maps, restricted along
a functor, are the components of the map given by the two restricted maps. -/
theorem lift_app_comp (G : K' ⥤ K) {F A B : K ⥤ SSet.{u}} (a : F ⟶ A) (b : F ⟶ B) (k : K') :
    (lift a b).app (G.obj k) =
      (lift (Functor.whiskerLeft G a) (Functor.whiskerLeft G b)).app k := by
  refine CartesianMonoidalCategory.hom_ext (C := SSet.{u}) _ _ ?_ ?_
  · exact (congrArg (fun t => t.app (G.obj k)) (lift_fst a b)).trans
      (congrArg (fun t => t.app k)
        (lift_fst (Functor.whiskerLeft G a) (Functor.whiskerLeft G b))).symm
  · exact (congrArg (fun t => t.app (G.obj k)) (lift_snd a b)).trans
      (congrArg (fun t => t.app k)
        (lift_snd (Functor.whiskerLeft G a) (Functor.whiskerLeft G b))).symm

end Levelwise

section Arrows

variable {J J' L : Type} [Category.{0} J] [Category.{0} J'] [Category.{0} L]

/-- The diagram of arrows with respect to a functor `c` that takes the place of the functor
putting a simplex in front of a multi-index: the levelwise homotopy fibre, over two families
of points, of the source and target maps from the levels at `[1]` to those at `[0]`. -/
noncomputable def arrowsOf (c : SimplexCategory × J ⥤ L) (X : Lᵒᵖ ⥤ SSet.{u})
    (px py : (Functor.const Jᵒᵖ).obj Δ[0] ⟶
      (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ c.op ⋙ X)).obj (op ⦋0⦌)) :
    Jᵒᵖ ⥤ SSet.{u} :=
  hoPullbackFunctor
    (lift ((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ c.op ⋙ X)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ c.op ⋙ X)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift px py)

/-- The diagram of arrows does not change when the functor `c` is replaced by an equal one
and the points by points that agree in every level. -/
theorem arrowsOf_congr {c₁ c₂ : SimplexCategory × J ⥤ L} (h : c₁ = c₂) (X : Lᵒᵖ ⥤ SSet.{u})
    {px₁ py₁ : (Functor.const Jᵒᵖ).obj Δ[0] ⟶
      (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ c₁.op ⋙ X)).obj (op ⦋0⦌)}
    {px₂ py₂ : (Functor.const Jᵒᵖ).obj Δ[0] ⟶
      (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ c₂.op ⋙ X)).obj (op ⦋0⦌)}
    (hx : ∀ k, HEq (px₁.app k) (px₂.app k)) (hy : ∀ k, HEq (py₁.app k) (py₂.app k)) :
    arrowsOf c₁ X px₁ py₁ = arrowsOf c₂ X px₂ py₂ := by
  subst h
  obtain rfl : px₁ = px₂ := NatTrans.ext (funext fun k => eq_of_heq (hx k))
  obtain rfl : py₁ = py₂ := NatTrans.ext (funext fun k => eq_of_heq (hy k))
  rfl

/-- Restricting the diagram of arrows along a functor `G` gives the diagram of arrows with
respect to the functor `c` precomposed with `G`. -/
theorem comp_arrowsOf (G : J' ⥤ J) (c : SimplexCategory × J ⥤ L) (X : Lᵒᵖ ⥤ SSet.{u})
    (px py : (Functor.const Jᵒᵖ).obj Δ[0] ⟶
      (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ c.op ⋙ X)).obj (op ⦋0⦌)) :
    G.op ⋙ arrowsOf c X px py =
      arrowsOf ((𝟭 SimplexCategory).prod G ⋙ c) X (Functor.whiskerLeft G.op px)
        (Functor.whiskerLeft G.op py) := by
  have key : ∀ a : Fin 2, Functor.whiskerLeft G.op
      ((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ c.op ⋙ X)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ a).op) =
      (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
        ((𝟭 SimplexCategory).prod G ⋙ c).op ⋙ X)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ a).op := by
    intro a
    refine NatTrans.ext (funext fun k => ?_)
    show X.map (c.map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ a, 𝟙 (G.obj k.unop)) :
        ((⦋0⦌, G.obj k.unop) : SimplexCategory × J) ⟶ (⦋1⦌, G.obj k.unop))).op =
      X.map (c.map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ a, G.map (𝟙 k.unop)) :
        ((⦋0⦌, G.obj k.unop) : SimplexCategory × J) ⟶ (⦋1⦌, G.obj k.unop))).op
    rw [G.map_id]
  refine comp_hoPullbackFunctor_of_heq G.op _ _ rfl _ _ (fun k => heq_of_eq ?_)
    (fun k => heq_of_eq ?_)
  · refine (lift_app_comp G.op _ _ k).trans ?_
    rw [key 0, key 1]
  · exact lift_app_comp G.op px py k

end Arrows

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The degenerate images of an object in two equal multi-indices agree. -/
theorem heq_const_map_of_eq (Z : NUpleSimplicialSpace.{u} n) (x : Z.Obj)
    {A₁ A₂ : Fin n → SimplexCategory} (h : A₁ = A₂) (f₁ : A₁ ⟶ zeroIndex n)
    (f₂ : A₂ ⟶ zeroIndex n) :
    HEq (SSet.const ((Z.map f₁.op).app (op ⦋0⦌) x) : Δ[0] ⟶ Z.obj (op A₁))
      (SSet.const ((Z.map f₂.op).app (op ⦋0⦌) x) : Δ[0] ⟶ Z.obj (op A₂)) := by
  subst h
  rw [hom_zeroIndex_ext f₁ f₂]

/-- The space of arrows between two objects of the extension of an (n+1)-uple simplicial
space `Z` is the extension of the space of arrows of `Z` between them. -/
theorem homSpace_extension (Z : NUpleSimplicialSpace.{u} (n + 1)) (x y : Z.Obj) :
    Z.extension.homSpace (x : Z.extension.Obj) (y : Z.extension.Obj) =
      (Z.homSpace x y).extension := by
  refine (arrowsOf_congr (consFunctor_comp_initFunctor n) Z (fun k => ?_) fun k => ?_).trans
    (comp_arrowsOf (initFunctor n) (consFunctor n) Z (Z.objPoint x) (Z.objPoint y)).symm
  · exact heq_const_map_of_eq Z x (congrArg (fun F => F.obj (⦋0⦌, k.unop))
      (consFunctor_comp_initFunctor n)) _ _
  · exact heq_const_map_of_eq Z y (congrArg (fun F => F.obj (⦋0⦌, k.unop))
      (consFunctor_comp_initFunctor n)) _ _

end NUpleSimplicialSpace

end HigherCat
