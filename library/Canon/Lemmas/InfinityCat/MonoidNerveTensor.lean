import Canon.Lemmas.InfinityCat.MonoidNerve
import Canon.Lemmas.InfinityCat.ElementsProduct

/-!
# The multiplication of a monoid as a tensor product

The monoidal infinity-category of a monoid `M` with only identity morphisms is the nerve of the
category of elements of the bar construction of `M`, over the nerve of the opposite of the
simplex category. Its underlying infinity-category is the set `M`; the functor of the map
`[1] → [2]` with image `{0, 2}` is the multiplication, and the functor of `[1] → [0]` picks the
unit.

## Main definitions and results

* `InfinityCat.MonoidNerve.proj M`: the monoidal infinity-category of `M`, and
  `InfinityCat.MonoidNerve.isDeltaMonoidal_proj`: it is one.
* `InfinityCat.MonoidNerve.element M x`, `InfinityCat.MonoidNerve.object M m`: the element of an
  object of the underlying infinity-category and the object of an element.
* `InfinityCat.MonoidNerve.mulMap M`: the map of two variables given by the multiplication.
* `InfinityCat.MonoidNerve.exists_inverse_iff`: a map `T` of two variables is `G ≫ D`, up to
  natural equivalence, for `D` a functor of the edge of `[1] → [2]` with image `{0, 2}` and
  `G` an inverse of the Segal map, exactly when `T` multiplies the elements.
* `InfinityCat.MonoidNerve.exists_edge_iff`: an object receives an edge from a value of a functor
  of the edge of `[1] → [0]` exactly when its element is `1`.
-/

namespace InfinityCat

namespace MonoidNerve

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

/-- The morphism from `[b]` to `[a]` of the opposite of `Δ¹` given by a map `f : [a] ⟶ [b]` of
the simplex category. -/
def opHom {a b : SimplexCategory} (f : a ⟶ b) :
    op (DeltaN.of.{u} fun _ : Fin 1 => b) ⟶ op (DeltaN.of fun _ : Fin 1 => a) :=
  Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => a) ⟶ DeltaN.of fun _ => b from fun _ => f)

variable (M : Type u) [Monoid M]

/-- The monoidal infinity-category of the monoid `M` with only identity morphisms: the nerve of
the category of elements of the bar construction of `M`, over the nerve of the opposite of the
simplex category. -/
abbrev proj : nerve (barFunctor.{u} M).Elements ⟶ NDelta.{u} 1 :=
  nerveMap (CategoryOfElements.π (barFunctor M))

/-- The nerve of the category of elements of the bar construction of a monoid `M`, over the
nerve of the opposite of the simplex category, is a monoidal infinity-category. -/
theorem isDeltaMonoidal_proj : IsDeltaMonoidal 1 (proj M) := by
  refine ⟨isCoCartesianFibration_nerveMap_π (barFunctor M), fun I => ?_⟩
  have hiso := isIso_pi_lift_fibreElementsMap (barFunctor M)
    (fun c => (DeltaN.cellHom.{u} I c).op) (barFunctor_segal M I)
  exact ⟨fun c => fibreElementsMap (barFunctor M) (DeltaN.cellHom I c).op,
    fun c => isAssociatedFunctor_fibreElementsMap (barFunctor M) (DeltaN.cellHom I c).op,
    @isEquivalence_of_isIso _ _ _ hiso
      (@quasicategory_fibre _ _ _ (isCoCartesianFibration_nerveMap_π (barFunctor M)).1 _)⟩

/-- The element of `M` attached to an object of the underlying infinity-category of the
monoidal infinity-category of `M`. -/
def element (x : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌) : M :=
  (show Fin 1 → M from
    fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌) x) 0

/-- The object of the underlying infinity-category of the monoidal infinity-category of `M`
attached to an element of `M`. -/
def object (m : M) : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌ :=
  (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm
    (show (barFunctor.{u} M).obj (op (DeltaN.corolla 1)) from fun _ : Fin 1 => m)

/-- The element of the object of `m` is `m`. -/
theorem element_object (m : M) : element M (object M m) = m :=
  congrFun (Equiv.apply_symm_apply
    (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌))
    (show (barFunctor.{u} M).obj (op (DeltaN.corolla 1)) from fun _ : Fin 1 => m)) (0 : Fin 1)

/-- The element attached by the identification of the fibre to a simplex of the fibre over
`[1]` that is attached to a family `a` is the entry of `a`. -/
theorem element_symm (a : (barFunctor.{u} M).obj (op (DeltaN.corolla 1))) :
    element M ((fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm a) =
      (show Fin 1 → M from a) 0 :=
  congrFun (Equiv.apply_symm_apply
    (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)) a) (0 : Fin 1)

/-- An object is the object of its element. -/
theorem object_element (x : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌) :
    object M (element M x) = x := by
  refine Eq.trans (congrArg
    (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm ?_)
    (Equiv.symm_apply_apply
      (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)) x)
  funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hj
  rfl

/-- Objects with the same element are equal. -/
theorem element_injective : Function.Injective (element M) := fun x y h => by
  rw [← object_element M x, ← object_element M y, h]

/-- The simplex of the fibre over `[1]` attached to a family `a` is the object of the entry of
`a`. -/
theorem symm_eq_object (a : (barFunctor.{u} M).obj (op (DeltaN.corolla 1))) :
    (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm a =
      object M ((show Fin 1 → M from a) 0) :=
  element_injective M ((element_symm M a).trans (element_object M _).symm)

/-- The map from the product of two copies of the underlying infinity-category of the monoidal
infinity-category of `M` to it given by the multiplication of `M`. -/
def mulMap : (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗ (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶
    (deltaUnderlying 1 (proj M) : SSet.{u}) :=
  fibreElementsFunMap₂ (barFunctor M) fun a a' =>
    (show (barFunctor.{u} M).obj (op (DeltaN.corolla 1)) from
      fun _ : Fin 1 => (show Fin 1 → M from a) 0 * (show Fin 1 → M from a') 0)

/-- The map given by the multiplication sends the objects of `m` and `m'` to the object of
`m * m'`. -/
theorem mulMap_app_object (m m' : M) :
    (mulMap M).app (op ⦋0⦌) (object M m, object M m') = object M (m * m') :=
  fibreElementsFunMap₂_app_symm (barFunctor M) _ _ _ _

/-- The map given by the multiplication multiplies the elements of two objects. -/
theorem element_mulMap (x y : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌) :
    element M ((mulMap M).app (op ⦋0⦌) (x, y)) = element M x * element M y := by
  have h := congrArg (element M) (mulMap_app_object M (element M x) (element M y))
  rw [object_element, object_element, element_object] at h
  exact h

variable {M}

/-- In the bar construction the map `[1] → [2]` with image `{0, 2}` induces the multiplication
of `M`, in the order of the entries. -/
theorem barFunctor_map_opHom_δ_one (z : Fin 2 → M) (j : Fin 1) :
    (barFunctor M).map (opHom.{u} (SimplexCategory.δ (1 : Fin 3))) z j = z 0 * z 1 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h0 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) = 0 :=
    rfl
  have h1 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) = 2 := rfl
  change segProd z ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)))
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1))) = _
  rw [h0, h1]
  simp [segProd, List.range']

/-- In the bar construction the map `[1] → [0]` induces the unit of `M`. -/
theorem barFunctor_map_opHom_σ_zero (z : Fin 0 → M) (j : Fin 1) :
    (barFunctor M).map (opHom.{u} (SimplexCategory.σ (0 : Fin 1))) z j = 1 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h0 : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) = 0 :=
    rfl
  have h1 : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) = 0 := rfl
  change segProd z ((SimplexCategory.σ (0 : Fin 1)).toOrderHom (Fin.castSucc (0 : Fin 1)))
    ((SimplexCategory.σ (0 : Fin 1)).toOrderHom (Fin.succ (0 : Fin 1))) = _
  rw [h0, h1]
  exact segProd_self z 0

variable (M) in
/-- The simplex of the fibre over `[1]` attached to the image of a pair `z` of elements of `M`
under the map of the bar construction induced by a cell of `[2]` is the object of the entry
of `z` at that cell. -/
theorem symm_map_cellHom (c : Fin 2) (z : Fin 2 → M) :
    (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm
      ((barFunctor M).map (DeltaN.cellHom.{u} (fun _ => ⦋2⦌) fun _ => c).op z) = object M (z c) :=
  (symm_eq_object M _).trans
    (congrArg (object M) (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => c) z 0))

variable (M) in
/-- The simplex of the fibre over `[1]` attached to the image of a pair `z` of elements of `M`
under the map of the bar construction induced by the map `[1] → [2]` with image `{0, 2}` is
the object of the product of the two entries of `z`. -/
theorem symm_map_opHom_δ_one (z : Fin 2 → M) :
    (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm
      ((barFunctor M).map (opHom.{u} (SimplexCategory.δ (1 : Fin 3))) z) = object M (z 0 * z 1) :=
  (symm_eq_object M _).trans (congrArg (object M) (barFunctor_map_opHom_δ_one z 0))

/-- The two cells of `[2]` identify the pairs of elements of `M`, the value of the bar
construction at `[2]`, with the pairs of values at `[1]`. -/
theorem bijective_cells :
    Function.Bijective fun z : (barFunctor.{u} M).obj (op (DeltaN.of fun _ => ⦋2⦌)) =>
      ((barFunctor M).map (DeltaN.cellHom.{u} (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)).op z,
        (barFunctor M).map (DeltaN.cellHom.{u} (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)).op z) := by
  constructor
  · intro z z' h
    have h0 := (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (0 : Fin 2)) z 0).symm.trans
      ((congrFun (congrArg Prod.fst h) (0 : Fin 1)).trans
        (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (0 : Fin 2)) z' 0))
    have h1 := (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (1 : Fin 2)) z 0).symm.trans
      ((congrFun (congrArg Prod.snd h) (0 : Fin 1)).trans
        (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (1 : Fin 2)) z' 0))
    have key : ∀ i : Fin 2, (show Fin 2 → M from z) i = (show Fin 2 → M from z') i := by
      intro i
      fin_cases i
      · exact h0
      · exact h1
    exact funext key
  · rintro ⟨a, a'⟩
    refine ⟨(![(show Fin 1 → M from a) 0, (show Fin 1 → M from a') 0] : Fin 2 → M),
      Prod.ext ?_ ?_⟩
    · funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst hj
      exact barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (0 : Fin 2)) _ 0
    · funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst hj
      exact barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (1 : Fin 2)) _ 0

variable (M)

/-- For the monoidal infinity-category of a monoid `M`, a map `T` of two variables of the
underlying infinity-category is naturally equivalent to `G ≫ D`, for a functor `D` associated
to the edge of the map `[1] → [2]` with image `{0, 2}` and an inverse `G` of the product of
functors associated to the edges of the two cells of `[2]`, exactly when `T` multiplies the
elements of `M` attached to two objects, in their order. -/
theorem exists_inverse_iff
    (T : (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗ (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶
      (deltaUnderlying 1 (proj M) : SSet.{u})) :
    (∃ (F₀ F₁ D : (fibre (proj M) (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶
          (deltaUnderlying 1 (proj M) : SSet.{u}))
        (G : (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗ (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶
          (fibre (proj M) (NDelta.pt fun _ => ⦋2⦌) : SSet.{u})),
        IsAssociatedFunctor (proj M) (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀ ∧
          IsAssociatedFunctor (proj M) (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁ ∧
          IsAssociatedFunctor (proj M) (nerve.edgeMk (opHom.{u} (SimplexCategory.δ (1 : Fin 3))))
            D ∧
          AreNaturallyEquivalent (𝟙 _) (lift F₀ F₁ ≫ G) ∧
          AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _) ∧ AreNaturallyEquivalent (G ≫ D) T) ↔
      ∀ x y : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌,
        element M (T.app (op ⦋0⦌) (x, y)) = element M x * element M y := by
  constructor
  · rintro ⟨F₀, F₁, D, G, h₀, h₁, hD, hG, -, hT⟩ x y
    have key := app_pair_of_areNaturallyEquivalent_elements (barFunctor M) h₀ h₁ hD hG hT
      (![element M x, element M y] : Fin 2 → M)
    have e₀ : (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm
        ((barFunctor M).map (DeltaN.cellHom.{u} (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)).op
          (![element M x, element M y] : Fin 2 → M)) = x :=
      (symm_eq_object M _).trans ((congrArg (object M)
        (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (0 : Fin 2))
          (![element M x, element M y] : Fin 2 → M) 0)).trans (object_element M x))
    have e₁ : (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm
        ((barFunctor M).map (DeltaN.cellHom.{u} (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)).op
          (![element M x, element M y] : Fin 2 → M)) = y :=
      (symm_eq_object M _).trans ((congrArg (object M)
        (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (1 : Fin 2))
          (![element M x, element M y] : Fin 2 → M) 0)).trans (object_element M y))
    have key' := congrArg (element M) ((congrArg₂ (fun a b => T.app (op ⦋0⦌) (a, b))
      e₀.symm e₁.symm).trans key)
    exact key'.trans ((element_symm M _).trans
      (barFunctor_map_opHom_δ_one (![element M x, element M y] : Fin 2 → M) 0))
  · intro h
    refine exists_inverse_elements_of_bijective (barFunctor M) bijective_cells fun z => ?_
    apply element_injective M
    refine (h _ _).trans ?_
    refine Eq.trans ?_ ((barFunctor_map_opHom_δ_one (show Fin 2 → M from z) 0).symm.trans
      (element_symm M _).symm)
    exact congrArg₂ (· * ·)
      ((element_symm M _).trans
        (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (0 : Fin 2)) z 0))
      ((element_symm M _).trans
        (barFunctor_map_cellHom.{u} (fun _ => ⦋2⦌) (fun _ => (1 : Fin 2)) z 0))

/-- For the monoidal infinity-category of a monoid `M`, an object `x` of the underlying
infinity-category is the target of an invertible edge from a value of a functor associated to
the edge of the map `[1] → [0]` exactly when its element is the unit of `M`. -/
theorem exists_edge_iff (x : (deltaUnderlying 1 (proj M) : SSet.{u}) _⦋0⦌) :
    (∃ (U : (fibre (proj M) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
          (deltaUnderlying 1 (proj M) : SSet.{u}))
        (y : (fibre (proj M) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) (e : Edge (U.app _ y) x),
        IsAssociatedFunctor (proj M) (nerve.edgeMk (opHom.{u} (SimplexCategory.σ (0 : Fin 1))))
          U ∧ IsInvertibleEdge e) ↔ element M x = 1 := by
  constructor
  · rintro ⟨U, y, e, hU, -⟩
    exact (congrFun (app_eq_of_isAssociatedFunctor_of_edge (barFunctor M) hU y e) (0 : Fin 1)).trans
      (barFunctor_map_opHom_σ_zero _ 0)
  · intro h
    have hx : (fibreElementsMap (barFunctor M) (opHom.{u} (SimplexCategory.σ (0 : Fin 1)))).app _
        ((fibreElementsEquiv (barFunctor M) (op (DeltaN.of fun _ => ⦋0⦌)) (op ⦋0⦌)).symm
          (show (barFunctor.{u} M).obj (op (DeltaN.of fun _ => ⦋0⦌)) from
            fun i : Fin 0 => i.elim0)) = x := by
      refine (fibreElementsMap_app_symm (barFunctor M) _ _ _).trans ?_
      apply element_injective M
      refine (element_symm M _).trans ?_
      exact (barFunctor_map_opHom_σ_zero _ 0).trans h.symm
    subst hx
    exact ⟨fibreElementsMap (barFunctor M) (opHom.{u} (SimplexCategory.σ (0 : Fin 1))), _,
      Edge.id _, isAssociatedFunctor_fibreElementsMap (barFunctor M) _, isInvertibleEdge_id _⟩

end MonoidNerve

end InfinityCat
