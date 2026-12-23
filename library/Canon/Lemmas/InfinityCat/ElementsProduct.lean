import Canon.Lemmas.InfinityCat.ElementsTensor

/-!
# Maps of two variables between fibres of the nerve of a category of elements

The fibres of the nerve of the category of elements of a functor `F` to sets over the nerve of
its base are sets of objects with no maps but identities. A map from the product of two fibres
to a fibre is therefore a function of two variables, and natural equivalences between such maps
are equalities. For three morphisms `r₀ r₁ d : b ⟶ c` of the base this determines the maps
`T` from the product of two copies of the fibre over `c` to the fibre over `c` which are
naturally equivalent to `G ≫ D`, for `D` a functor associated to the edge of `d` and `G` an
inverse of the product of functors associated to the edges of `r₀` and `r₁`.

## Main results

* `InfinityCat.fibreElementsFunMap₂`: the map of two variables given by a function.
* `InfinityCat.app_pair_of_areNaturallyEquivalent_elements`: such a `T` sends the pair of
  vertices attached to `F.map r₀ z` and `F.map r₁ z` to the vertex attached to `F.map d z`.
* `InfinityCat.exists_inverse_elements_of_bijective`: conversely, if `z ↦ (F.map r₀ z,
  F.map r₁ z)` is bijective, a map `T` with these values is of this form.
* `InfinityCat.app_eq_of_isAssociatedFunctor_of_edge`: a vertex joined by an edge to a value of
  a functor associated to the edge of `s` is attached to a value of `F.map s`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B : Type u} [Category.{0} B] (F : B ⥤ Type u)

/-- The map from the product of the fibres over `b₁` and `b₂` of the nerve of the category of
elements to the fibre over `b₃` given by a function `φ` of two variables: on the elements
attached to the simplices, it is `φ`. -/
def fibreElementsFunMap₂ {b₁ b₂ b₃ : B} (φ : F.obj b₁ → F.obj b₂ → F.obj b₃) :
    (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₁) : SSet.{u}) ⊗
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₂) : SSet.{u}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₃) : SSet.{u}) where
  app Δ := ↾fun xy => (fibreElementsEquiv F b₃ Δ).symm
    (φ (fibreElementsEquiv F b₁ Δ xy.1) (fibreElementsEquiv F b₂ Δ xy.2))
  naturality Δ Δ' ψ := by
    ext ⟨x, y⟩
    change (fibreElementsEquiv F b₃ Δ').symm
        (φ (fibreElementsEquiv F b₁ Δ' _) (fibreElementsEquiv F b₂ Δ' _)) =
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₃) : SSet.{u}).map ψ
        ((fibreElementsEquiv F b₃ Δ).symm
          (φ (fibreElementsEquiv F b₁ Δ x) (fibreElementsEquiv F b₂ Δ y)))
    exact (congrArg₂ (fun a a' => (fibreElementsEquiv F b₃ Δ').symm (φ a a'))
      (fibreElementsEquiv_map F b₁ ψ x) (fibreElementsEquiv_map F b₂ ψ y)).trans
        (map_fibreElementsEquiv_symm F b₃ ψ _).symm

/-- The map of two variables given by a function `φ` sends the pair of simplices attached to
`a₁` and `a₂` to the simplex attached to `φ a₁ a₂`. -/
theorem fibreElementsFunMap₂_app_symm {b₁ b₂ b₃ : B} (φ : F.obj b₁ → F.obj b₂ → F.obj b₃)
    (Δ : SimplexCategoryᵒᵖ) (a₁ : F.obj b₁) (a₂ : F.obj b₂) :
    (fibreElementsFunMap₂ F φ).app Δ
        (((fibreElementsEquiv F b₁ Δ).symm a₁, (fibreElementsEquiv F b₂ Δ).symm a₂) :
          ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₁) : SSet.{u}) ⊗
            (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₂) : SSet.{u})).obj Δ) =
      (fibreElementsEquiv F b₃ Δ).symm (φ a₁ a₂) :=
  congrArg₂ (fun a a' => (fibreElementsEquiv F b₃ Δ).symm (φ a a'))
    (Equiv.apply_symm_apply _ a₁) (Equiv.apply_symm_apply _ a₂)

variable {b c : B}

/-- Let `F₀`, `F₁` and `D` be functors associated to the edges of three morphisms `r₀`, `r₁`
and `d` from `b` to `c`, for the nerve of the category of elements of `F`, let `G` be a map
from the product of two copies of the fibre over `c` to the fibre over `b` with the identity
naturally equivalent to `(F₀, F₁) ≫ G`, and let `T` be naturally equivalent to `G ≫ D`. Then
`T` sends the pair of vertices attached to `F.map r₀ z` and `F.map r₁ z` to the vertex attached
to `F.map d z`, for every element `z` of `F.obj b`. -/
theorem app_pair_of_areNaturallyEquivalent_elements {r₀ r₁ d : b ⟶ c}
    {F₀ F₁ D : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})}
    {G : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u})}
    {T : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})}
    (h₀ : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk r₀) F₀)
    (h₁ : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk r₁) F₁)
    (hD : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk d) D)
    (hG : AreNaturallyEquivalent (𝟙 _) (lift F₀ F₁ ≫ G))
    (hT : AreNaturallyEquivalent (G ≫ D) T) (z : F.obj b) :
    T.app (op ⦋0⦌)
        (((fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₀ z),
          (fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₁ z)) :
          ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
            (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})) _⦋0⦌) =
      (fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map d z) := by
  obtain rfl := h₀.eq_fibreElementsMap F
  obtain rfl := h₁.eq_fibreElementsMap F
  obtain rfl := hD.eq_fibreElementsMap F
  have e₁ := hG.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π F b)
    ((fibreElementsEquiv F b (op ⦋0⦌)).symm z)
  have e₂ := hT.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π F c)
    (((fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₀ z),
      (fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₁ z)) :
      ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})) _⦋0⦌)
  have e₃ : (lift (fibreElementsMap F r₀) (fibreElementsMap F r₁)).app (op ⦋0⦌)
      ((fibreElementsEquiv F b (op ⦋0⦌)).symm z) =
        ((fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₀ z),
          (fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₁ z)) :=
    Prod.ext (fibreElementsMap_app_symm F r₀ _ z) (fibreElementsMap_app_symm F r₁ _ z)
  refine e₂.symm.trans ?_
  change (fibreElementsMap F d).app _ (G.app _ _) = _
  rw [← e₃]
  refine (congrArg ((fibreElementsMap F d).app _) e₁.symm).trans ?_
  exact fibreElementsMap_app_symm F d _ z

/-- Let `r₀`, `r₁` and `d` be morphisms from `b` to `c` such that the maps `F.map r₀` and
`F.map r₁` identify `F.obj b` with the product of two copies of `F.obj c`, and let `T` be a map
from the product of two copies of the fibre over `c`, for the nerve of the category of elements
of `F`, to that fibre, which sends the pair of vertices attached to `F.map r₀ z` and
`F.map r₁ z` to the vertex attached to `F.map d z`. Then `T = G ≫ D` for a functor `D`
associated to the edge of `d` and an inverse `G` of the product `(F₀, F₁)` of functors
associated to the edges of `r₀` and `r₁`. -/
theorem exists_inverse_elements_of_bijective {r₀ r₁ d : b ⟶ c}
    (hr : Function.Bijective fun z : F.obj b => (F.map r₀ z, F.map r₁ z))
    {T : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})}
    (hT : ∀ z : F.obj b, T.app (op ⦋0⦌)
        (((fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₀ z),
          (fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₁ z)) :
          ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
            (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})) _⦋0⦌) =
      (fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map d z)) :
    ∃ (F₀ F₁ D : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}) ⟶
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}))
      (G : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
          (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⟶
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u})),
      IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk r₀) F₀ ∧
        IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk r₁) F₁ ∧
        IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk d) D ∧
        AreNaturallyEquivalent (𝟙 _) (lift F₀ F₁ ≫ G) ∧
        AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _) ∧ AreNaturallyEquivalent (G ≫ D) T := by
  let e := Equiv.ofBijective _ hr
  have he₀ : ∀ a a' : F.obj c, F.map r₀ (e.symm (a, a')) = a := fun a a' =>
    congrArg Prod.fst (e.apply_symm_apply (a, a'))
  have he₁ : ∀ a a' : F.obj c, F.map r₁ (e.symm (a, a')) = a' := fun a a' =>
    congrArg Prod.snd (e.apply_symm_apply (a, a'))
  have hG₀ : ∀ w : ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) ⊗
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})) _⦋0⦌,
      (lift (fibreElementsMap F r₀) (fibreElementsMap F r₁)).app (op ⦋0⦌)
        ((fibreElementsFunMap₂ F fun a a' => e.symm (a, a')).app (op ⦋0⦌) w) = w := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv F c (op ⦋0⦌)).symm.surjective x
    obtain ⟨a', rfl⟩ := (fibreElementsEquiv F c (op ⦋0⦌)).symm.surjective y
    rw [fibreElementsFunMap₂_app_symm]
    exact Prod.ext ((fibreElementsMap_app_symm F r₀ _ _).trans (congrArg _ (he₀ a a')))
      ((fibreElementsMap_app_symm F r₁ _ _).trans (congrArg _ (he₁ a a')))
  refine ⟨fibreElementsMap F r₀, fibreElementsMap F r₁, fibreElementsMap F d,
    fibreElementsFunMap₂ F fun a a' => e.symm (a, a'),
    isAssociatedFunctor_fibreElementsMap F r₀, isAssociatedFunctor_fibreElementsMap F r₁,
    isAssociatedFunctor_fibreElementsMap F d, ?_, ?_, ?_⟩
  · have h : lift (fibreElementsMap F r₀) (fibreElementsMap F r₁) ≫
        fibreElementsFunMap₂ F (fun a a' => e.symm (a, a')) = 𝟙 _ := by
      refine fibreElements_hom_ext_of_app_zero F fun x => ?_
      obtain ⟨z, rfl⟩ := (fibreElementsEquiv F b (op ⦋0⦌)).symm.surjective x
      have e₃ : (lift (fibreElementsMap F r₀) (fibreElementsMap F r₁)).app (op ⦋0⦌)
          ((fibreElementsEquiv F b (op ⦋0⦌)).symm z) =
            ((fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₀ z),
              (fibreElementsEquiv F c (op ⦋0⦌)).symm (F.map r₁ z)) :=
        Prod.ext (fibreElementsMap_app_symm F r₀ _ z) (fibreElementsMap_app_symm F r₁ _ z)
      change (fibreElementsFunMap₂ F fun a a' => e.symm (a, a')).app _
        ((lift (fibreElementsMap F r₀) (fibreElementsMap F r₁)).app _ _) = _
      rw [e₃, fibreElementsFunMap₂_app_symm]
      exact congrArg _ (e.symm_apply_apply z)
    rw [h]
    exact areNaturallyEquivalent_refl _
  · have h : fibreElementsFunMap₂ F (fun a a' => e.symm (a, a')) ≫
        lift (fibreElementsMap F r₀) (fibreElementsMap F r₁) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · refine fibreElements_hom_ext_of_app_zero F fun w => ?_
        exact congrArg Prod.fst (hG₀ w)
      · refine fibreElements_hom_ext_of_app_zero F fun w => ?_
        exact congrArg Prod.snd (hG₀ w)
    rw [h]
    exact areNaturallyEquivalent_refl _
  · have h : fibreElementsFunMap₂ F (fun a a' => e.symm (a, a')) ≫ fibreElementsMap F d = T := by
      refine fibreElements_hom_ext_of_app_zero F fun w => ?_
      obtain ⟨x, y⟩ := w
      obtain ⟨a, rfl⟩ := (fibreElementsEquiv F c (op ⦋0⦌)).symm.surjective x
      obtain ⟨a', rfl⟩ := (fibreElementsEquiv F c (op ⦋0⦌)).symm.surjective y
      have hz := hT (e.symm (a, a'))
      rw [he₀, he₁] at hz
      refine Eq.trans ?_ hz.symm
      change (fibreElementsMap F d).app _
        ((fibreElementsFunMap₂ F fun a a' => e.symm (a, a')).app _ _) = _
      rw [fibreElementsFunMap₂_app_symm]
      exact fibreElementsMap_app_symm F d _ _
    rw [h]
    exact areNaturallyEquivalent_refl _

/-- A vertex `x` of the fibre over `c` of the nerve of the category of elements that is the
target of an edge of the fibre from a value `U y` of a functor `U` associated to the edge of
`s : b ⟶ c` is attached to the image under `F.map s` of the element attached to `y`. -/
theorem app_eq_of_isAssociatedFunctor_of_edge {s : b ⟶ c}
    {U : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u})}
    (hU : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk s) U)
    (y : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌)
    {x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌}
    (e : Edge (U.app _ y) x) :
    fibreElementsEquiv F c (op ⦋0⦌) x = F.map s (fibreElementsEquiv F b (op ⦋0⦌) y) := by
  obtain rfl := hU.eq_fibreElementsMap F
  have hx : (fibreElementsMap F s).app _ y = x :=
    e.src_eq.symm.trans ((δ_one_eq_δ_zero_fibre_nerveMap_π F c e.edge).trans e.tgt_eq)
  rw [← hx]
  exact fibreElementsEquiv_fibreElementsMap F s _ y

end InfinityCat
