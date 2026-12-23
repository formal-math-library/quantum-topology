/-
The nerve of the category of elements of a functor to types is a coCartesian fibration over
the nerve of the base.
-/
import Mathlib.CategoryTheory.Elements
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# The nerve of a category of elements

For a functor `F : B ⥤ Type u` the projection `π` from its category of elements to `B`
induces a map of nerves against which all left horns and all inner horns can be lifted: every
edge of the nerve of the category of elements is coCartesian, and the map is a coCartesian
fibration. A simplex of the nerve of the category of elements is determined by its image in
the nerve of `B` and by its initial vertex.

The fibre of this map over an object `b` is discrete: its simplices in every dimension are the
elements of `F.obj b`. A morphism `f : b ⟶ b'` induces the map `F.map f` between the fibres,
and this map is a functor associated to the edge of `f`.

## Main results

* `InfinityCat.liftElements`: the chain of the category of elements over a chain of `B`
  starting at a given element.
* `InfinityCat.elements_simplex_ext`: simplices are determined by their image and their
  initial vertex.
* `InfinityCat.exists_lift_horn_nerveMap_π`: lifting of left and inner horns.
* `InfinityCat.isCoCartesianFibration_nerveMap_π`: the map of nerves is a coCartesian
  fibration.
* `InfinityCat.fibreElementsEquiv`: the simplices of the fibre over `b` are the elements of
  `F.obj b`.
* `InfinityCat.isAssociatedFunctor_fibreElementsMap`: the map of fibres induced by `F.map f` is
  associated to the edge of `f`.
* `InfinityCat.isIso_pi_lift_fibreElementsMap`: if the maps `F.map (f i)` identify `F.obj b`
  with a product, the induced maps identify the fibre over `b` with the product of the fibres.
* `InfinityCat.isCoCartesianEdge_nerveMap_mk₁_iff`: for any functor `P : E ⥤ B`, the edge of a
  morphism of `E` is coCartesian for the map of nerves exactly when the morphism is coCartesian
  over `B` in the sense of ordinary category theory.
* `InfinityCat.eq_of_areNaturallyEquivalent_nerve`: naturally equivalent maps into the nerve of
  a thin category in which isomorphic objects are equal are equal.
* `InfinityCat.IsAssociatedFunctor.eq_fibreElementsMap`: the map of fibres induced by
  `F.map f` is the only functor associated to the edge of `f`.
* `InfinityCat.bijective_of_isEquivalence_pi_lift`: if functors associated to the edges of
  morphisms `f i` identify the fibre over `b` with the product of the fibres up to equivalence,
  the maps `F.map (f i)` identify `F.obj b` with a product.
* `InfinityCat.fibreElementsFunMap`: the map between two fibres given by a function between
  the sets of elements; `InfinityCat.eq_fibreElementsFunMap`: every map between two fibres
  is of this form.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {B : Type u} [Category.{v} B] (F : B ⥤ Type u)

/-- The chain of morphisms of the category of elements of `F` that lies over the chain `τ` of
morphisms of the base and starts at the element `a` over the first object of `τ`: its object
over `τ.obj i` is the image of `a` under the morphism of `τ` from the first object. -/
def liftElements {d : ℕ} (τ : ComposableArrows B d) (a : F.obj (τ.obj 0)) :
    ComposableArrows F.Elements d where
  obj i := ⟨τ.obj i, F.map (τ.map (homOfLE (Fin.zero_le i))) a⟩
  map {i j} f := ⟨τ.map f, by
    rw [← Functor.map_comp_apply, ← τ.map_comp]
    rfl⟩
  map_id i := Subtype.ext (τ.map_id i)
  map_comp f g := Subtype.ext (τ.map_comp f g)

/-- The lifted chain lies over the given chain of the base. -/
theorem liftElements_comp_π {d : ℕ} (τ : ComposableArrows B d) (a : F.obj (τ.obj 0)) :
    liftElements F τ a ⋙ CategoryOfElements.π F = τ :=
  rfl

/-- The underlying morphism of the base of an identification morphism in the category of
elements. -/
theorem elements_eqToHom_val {x y : F.Elements} (h : x = y) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

/-- A chain of morphisms of the category of elements is the lift of its image in the base
starting at its first object. -/
theorem eq_liftElements {d : ℕ} (s : ComposableArrows F.Elements d) :
    s = liftElements F (s ⋙ CategoryOfElements.π F) (s.obj 0).2 := by
  have hobj : ∀ i, s.obj i =
      (liftElements F (s ⋙ CategoryOfElements.π F) (s.obj 0).2).obj i := fun i =>
    congrArg (Sigma.mk (s.obj i).1) (s.map (homOfLE (Fin.zero_le i))).2.symm
  refine ComposableArrows.ext hobj (fun i hi => ?_)
  apply CategoryOfElements.ext
  have e₁ := elements_eqToHom_val F (hobj ⟨i, by omega⟩)
  have e₂ := elements_eqToHom_val F (hobj ⟨i + 1, by omega⟩).symm
  have e₃ : (s.map' i (i + 1)).val = 𝟙 _ ≫ (s.map' i (i + 1)).val ≫ 𝟙 _ := by simp
  exact e₃.trans (congrArg₂ (fun a b => a ≫ (s.map' i (i + 1)).val ≫ b) e₁ e₂).symm

/-- The lift of a chain of the base depends only on the chain and on the element it starts
at. -/
theorem liftElements_congr {d : ℕ} {τ τ' : ComposableArrows B d} (hτ : τ = τ')
    {a : F.obj (τ.obj 0)} {a' : F.obj (τ'.obj 0)}
    (ha : (⟨τ.obj 0, a⟩ : F.Elements) = ⟨τ'.obj 0, a'⟩) :
    liftElements F τ a = liftElements F τ' a' := by
  subst hτ
  obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj ha).2
  rfl

/-- A simplex of the nerve of the category of elements is determined by its image in the nerve
of the base and its initial vertex. -/
theorem elements_simplex_ext {d : ℕ} (s t : ComposableArrows F.Elements d)
    (h : s ⋙ CategoryOfElements.π F = t ⋙ CategoryOfElements.π F) (h0 : s.obj 0 = t.obj 0) :
    s = t := by
  rw [eq_liftElements F s, eq_liftElements F t]
  exact liftElements_congr F h h0

/-- Every morphism of the category of elements is coCartesian over the base: a morphism from
its source whose image factors through its image factors through it, uniquely over the given
factorisation. -/
theorem elements_isCoCartesian {x y : F.Elements} (f : x ⟶ y) ⦃z : F.Elements⦄ (g : x ⟶ z)
    (w : (CategoryOfElements.π F).obj y ⟶ (CategoryOfElements.π F).obj z)
    (hw : (CategoryOfElements.π F).map f ≫ w = (CategoryOfElements.π F).map g) :
    ∃! h : y ⟶ z, (CategoryOfElements.π F).map h = w ∧ f ≫ h = g := by
  have e₁ : F.map (f.val ≫ w) x.2 = F.map w (F.map f.val x.2) :=
    Functor.map_comp_apply F f.val w x.2
  have e₂ : F.map (f.val ≫ w) x.2 = z.2 :=
    (congrArg (fun φ => F.map φ x.2) (show f.val ≫ w = g.val from hw)).trans g.2
  have hz : F.map w y.2 = z.2 :=
    (congrArg (fun a => F.map w a) f.2.symm).trans (e₁.symm.trans e₂)
  refine ⟨⟨w, hz⟩, ⟨rfl, CategoryOfElements.ext F _ _ hw⟩, ?_⟩
  rintro h ⟨rfl, -⟩
  rfl

/-- Left horns and inner horns of the nerve of the category of elements lift against the map
to the nerve of the base. -/
theorem exists_lift_horn_nerveMap_π {n : ℕ} (i : Fin (n + 3)) (hi : i < Fin.last (n + 2))
    (σ₀ : (Λ[n + 2, i] : SSet.{max u v}) ⟶ nerve F.Elements) (τ : Δ[n + 2] ⟶ nerve B)
    (h : σ₀ ≫ nerveMap (CategoryOfElements.π F) = Λ[n + 2, i].ι ≫ τ) :
    ∃ σ : Δ[n + 2] ⟶ nerve F.Elements,
      Λ[n + 2, i].ι ≫ σ = σ₀ ∧ σ ≫ nerveMap (CategoryOfElements.π F) = τ := by
  by_cases h0 : i = 0
  · subst h0
    have H : ({0, 0, 1} : Finset (Fin (n + 3))).card ≤ n + 2 := by
      refine (Finset.card_le_two (a := (0 : Fin (n + 3))) (b := 1)).trans' ?_ |>.trans (by omega)
      simp
    obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective
      (σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) H))
    exact exists_lift_horn_zero_of_isCoCartesian (CategoryOfElements.π F) f
      (elements_isCoCartesian F f) n σ₀ τ h H hf
  · have := (innerFibration_nerveMap (CategoryOfElements.π F)).mem _
      (innerHornInclusions.intro i (Fin.pos_of_ne_zero h0) hi)
    have sq : CommSq σ₀ Λ[n + 2, i].ι (nerveMap (CategoryOfElements.π F)) τ := ⟨h⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Every edge of the nerve of the category of elements is coCartesian over the nerve of the
base. -/
theorem isCoCartesianEdge_nerveMap_π (e : (nerve F.Elements) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (CategoryOfElements.π F)) e :=
  fun _ σ₀ τ hτ _ => exists_lift_horn_nerveMap_π F 0 (Fin.last_pos) σ₀ τ hτ

/-- The map from the nerve of the category of elements to the nerve of the base is an inner
fibration. -/
instance innerFibration_nerveMap_π : InnerFibration (nerveMap (CategoryOfElements.π F)) :=
  innerFibration_nerveMap _

/-- The map from the nerve of the category of elements of a functor to the nerve of the base
is a coCartesian fibration. -/
theorem isCoCartesianFibration_nerveMap_π :
    IsCoCartesianFibration (nerveMap (CategoryOfElements.π F)) := by
  refine ⟨inferInstance, fun x f hxf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨⟨c', a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = c' := congrArg (fun s : ComposableArrows B 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (⟨w, rfl⟩ : F.elementsMk c a ⟶ F.elementsMk b (F.map w a)),
    ComposableArrows.ext₀ rfl, ?_, isCoCartesianEdge_nerveMap_π F _⟩
  rw [nerveMap_app_mk₁]
  rfl

/-! ### The fibres of the nerve of a category of elements -/

/-- The degenerate simplices at a vertex of the category of elements over `b` lie in the fibre
over `b`. -/
theorem const_mem_fibre_nerveMap_π (b : B) (a : F.obj b) (Δ : SimplexCategoryᵒᵖ) :
    (nerve F.Elements).map (Δ.unop.const ⦋0⦌ 0).op (nerveEquiv.symm (F.elementsMk b a)) ∈
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b)).obj Δ :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨Δ.unop.const ⦋0⦌ 0, rfl⟩

/-- The objects of a simplex of the fibre over `b` lie over `b`. -/
theorem obj_fst_of_mem_fibre_nerveMap_π (b : B) {Δ : SimplexCategoryᵒᵖ}
    {x : (nerve F.Elements).obj Δ}
    (hx : x ∈ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b)).obj Δ)
    (i : Fin (Δ.unop.len + 1)) : (x.obj i).1 = b := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  exact (congrArg (fun s : ComposableArrows B Δ.unop.len => s.obj i) hφ).symm

/-- The simplices of the fibre over `b` of the nerve of the category of elements are the
elements of `F.obj b`: a simplex of the fibre is the degenerate simplex at a unique vertex. -/
def fibreElementsEquiv (b : B) (Δ : SimplexCategoryᵒᵖ) :
    ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).obj Δ) ≃
      F.obj b where
  toFun x := F.map (eqToHom (obj_fst_of_mem_fibre_nerveMap_π F b x.2 0)) (x.1.obj 0).2
  invFun a := ⟨_, const_mem_fibre_nerveMap_π F b a Δ⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    obtain rfl := Subsingleton.elim φ (Δ.unop.const ⦋0⦌ 0)
    refine elements_simplex_ext F _ x hφ ?_
    have h0 := obj_fst_of_mem_fibre_nerveMap_π F b hx 0
    change (⟨b, F.map (eqToHom h0) (x.obj 0).2⟩ : F.Elements) = x.obj 0
    generalize x.obj 0 = e at h0
    obtain ⟨c, a⟩ := e
    subst h0
    simp
  right_inv a := by
    change F.map (𝟙 b) a = a
    simp

/-- The simplex of the fibre over `b` attached to the element `a` is the degenerate simplex at
the vertex `⟨b, a⟩` of the nerve of the category of elements. -/
theorem fibreElementsEquiv_symm_val (b : B) (Δ : SimplexCategoryᵒᵖ) (a : F.obj b) :
    ((fibreElementsEquiv F b Δ).symm a).1 =
      (nerve F.Elements).map (Δ.unop.const ⦋0⦌ 0).op (nerveEquiv.symm (F.elementsMk b a)) :=
  rfl

/-- The vertex of the fibre over `b` attached to the element `a` is the vertex `⟨b, a⟩` of the
nerve of the category of elements. -/
theorem fibreElementsEquiv_symm_zero_val (b : B) (a : F.obj b) :
    ((fibreElementsEquiv F b (op ⦋0⦌)).symm a).1 = nerveEquiv.symm (F.elementsMk b a) :=
  ComposableArrows.ext₀ rfl

/-- The identification of the simplices of the fibre over `b` with the elements of `F.obj b` is
compatible with the simplicial operators. -/
theorem map_fibreElementsEquiv_symm (b : B) {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ')
    (a : F.obj b) :
    (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).map φ
      ((fibreElementsEquiv F b Δ).symm a) = (fibreElementsEquiv F b Δ').symm a := by
  apply Subtype.ext
  have hφ : (Δ.unop.const ⦋0⦌ 0).op ≫ φ = (Δ'.unop.const ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  have key : ∀ v : (nerve F.Elements) _⦋0⦌, (nerve F.Elements).map φ
      ((nerve F.Elements).map (Δ.unop.const ⦋0⦌ 0).op v) =
        (nerve F.Elements).map (Δ'.unop.const ⦋0⦌ 0).op v := by
    intro v
    rw [← hφ, Functor.map_comp_apply]
  exact key _

/-- The element of `F.obj b` attached to a simplex of the fibre over `b` does not change under
simplicial operators. -/
theorem fibreElementsEquiv_map (b : B) {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ')
    (x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).obj Δ) :
    fibreElementsEquiv F b Δ'
      ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).map φ x) =
      fibreElementsEquiv F b Δ x := by
  obtain ⟨a, rfl⟩ := (fibreElementsEquiv F b Δ).symm.surjective x
  rw [map_fibreElementsEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The map between the fibres of the nerve of the category of elements over `b` and over `b'`
induced by a morphism `f : b ⟶ b'`: on the elements attached to the simplices, it is
`F.map f`. -/
def fibreElementsMap {b b' : B} (f : b ⟶ b') :
    (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v}) where
  app Δ := ↾fun x => (fibreElementsEquiv F b' Δ).symm (F.map f (fibreElementsEquiv F b Δ x))
  naturality Δ Δ' φ := by
    ext x
    change (fibreElementsEquiv F b' Δ').symm (F.map f (fibreElementsEquiv F b Δ' _)) =
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v}).map φ
        ((fibreElementsEquiv F b' Δ).symm (F.map f (fibreElementsEquiv F b Δ x)))
    exact (congrArg (fun a => (fibreElementsEquiv F b' Δ').symm (F.map f a))
      (fibreElementsEquiv_map F b φ x)).trans (map_fibreElementsEquiv_symm F b' φ _).symm

/-- The element attached to the image of a simplex under the map of fibres induced by `f` is
the image under `F.map f` of the element attached to the simplex. -/
theorem fibreElementsEquiv_fibreElementsMap {b b' : B} (f : b ⟶ b') (Δ : SimplexCategoryᵒᵖ)
    (x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).obj Δ) :
    fibreElementsEquiv F b' Δ ((fibreElementsMap F f).app Δ x) =
      F.map f (fibreElementsEquiv F b Δ x) :=
  Equiv.apply_symm_apply _ _

/-- The map of fibres induced by `f` sends the simplex attached to the element `a` to the
simplex attached to its image under `F.map f`. -/
theorem fibreElementsMap_app_symm {b b' : B} (f : b ⟶ b') (Δ : SimplexCategoryᵒᵖ) (a : F.obj b) :
    (fibreElementsMap F f).app Δ ((fibreElementsEquiv F b Δ).symm a) =
      (fibreElementsEquiv F b' Δ).symm (F.map f a) :=
  congrArg (fun a => (fibreElementsEquiv F b' Δ).symm (F.map f a)) (Equiv.apply_symm_apply _ a)

/-- The map out of the product of the fibre over `b` with a simplicial set `Z` given by a
family of maps out of `Z` indexed by the elements of `F.obj b`: on the simplices of the fibre
attached to the element `a` it is the map of index `a`. -/
def fibreElementsDesc (b : B) {Z Y : SSet.{max u v}} (g : F.obj b → (Z ⟶ Y)) :
    (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⊗ Z ⟶ Y where
  app Δ := ↾fun xz => (g (fibreElementsEquiv F b Δ xz.1)).app Δ xz.2
  naturality Δ Δ' φ := by
    ext ⟨x, z⟩
    change (g (fibreElementsEquiv F b Δ' _)).app Δ' (Z.map φ z) =
      Y.map φ ((g (fibreElementsEquiv F b Δ x)).app Δ z)
    exact (congrArg (fun a => (g a).app Δ' (Z.map φ z)) (fibreElementsEquiv_map F b φ x)).trans
      (NatTrans.naturality_apply (g (fibreElementsEquiv F b Δ x)) φ z)

/-- The value of the map given by a family of maps on a pair whose first component is the
simplex of the fibre attached to the element `a`. -/
theorem fibreElementsDesc_app (b : B) {Z Y : SSet.{max u v}} (g : F.obj b → (Z ⟶ Y))
    (Δ : SimplexCategoryᵒᵖ) (a : F.obj b) (z : Z.obj Δ) :
    (fibreElementsDesc F b g).app Δ ((fibreElementsEquiv F b Δ).symm a, z) = (g a).app Δ z := by
  change (g (fibreElementsEquiv F b Δ _)).app Δ z = _
  rw [Equiv.apply_symm_apply]

/-- The map given by a family of maps, restricted to the copy of the fibre at a vertex `v` of
`Z`, sends the simplex attached to `a` to the degenerate simplex at the image of `v` under the
map of index `a`. -/
theorem lift_const_fibreElementsDesc_app (b : B) {Z Y : SSet.{max u v}} (g : F.obj b → (Z ⟶ Y))
    (z : Z _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : F.obj b) :
    (lift (𝟙 _) (const z) ≫ fibreElementsDesc F b g).app Δ ((fibreElementsEquiv F b Δ).symm a) =
      Y.map (Δ.unop.const ⦋0⦌ 0).op ((g a).app _ z) :=
  (fibreElementsDesc_app F b g Δ a _).trans (NatTrans.naturality_apply (g a) _ z)

/-- For a morphism `f : b ⟶ b'` of the base, the map between the fibres of the nerve of the
category of elements induced by `F.map f` is a functor associated to the edge of `f`: the
morphisms `⟨f, rfl⟩` from `⟨b, a⟩` to `⟨b', F.map f a⟩` are the components of a coCartesian
transformation over that edge. -/
theorem isAssociatedFunctor_fibreElementsMap {b b' : B} (f : b ⟶ b') :
    IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f)
      (fibreElementsMap F f) := by
  have hg : ∀ a : F.obj b, SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (⟨f, rfl⟩ : F.elementsMk b a ⟶ F.elementsMk b' (F.map f a))) ≫
        nerveMap (CategoryOfElements.π F) = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) :=
    fun a => (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ _ _))
  refine ⟨fibreElementsDesc F b fun a => SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (⟨f, rfl⟩ : F.elementsMk b a ⟶ F.elementsMk b' (F.map f a))),
    ⟨?_, fun k => isCoCartesianEdge_nerveMap_π F _⟩, ?_, ?_⟩
  · ext Δ ⟨x, t⟩
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv F b Δ).symm.surjective x
    change (nerveMap (CategoryOfElements.π F)).app Δ
      ((fibreElementsDesc F b _).app Δ (_, t)) =
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)).app Δ t
    rw [fibreElementsDesc_app]
    exact congrArg (fun ψ : (Δ[1] : SSet.{max u v}) ⟶ nerve B => ψ.app Δ t) (hg a)
  · ext Δ x
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv F b Δ).symm.surjective x
    refine (lift_const_fibreElementsDesc_app F b _ _ Δ a).trans ?_
    exact congrArg (fun s : (nerve F.Elements) _⦋0⦌ =>
      (nerve F.Elements).map (Δ.unop.const ⦋0⦌ 0).op s) (ComposableArrows.ext₀ rfl)
  · ext Δ x
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv F b Δ).symm.surjective x
    refine (lift_const_fibreElementsDesc_app F b _ _ Δ a).trans ?_
    change _ = ((fibreElementsEquiv F b' Δ).symm (F.map f (fibreElementsEquiv F b Δ _))).1
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun s : (nerve F.Elements) _⦋0⦌ =>
      (nerve F.Elements).map (Δ.unop.const ⦋0⦌ 0).op s) (ComposableArrows.ext₀ rfl)

/-- Two simplices of a product of simplicial sets with the same projections are equal. -/
theorem pi_obj_ext {I : Type*} (L : I → SSet.{u}) [HasProduct L] {Δ : SimplexCategoryᵒᵖ}
    (y y' : (∏ᶜ L).obj Δ) (h : ∀ i, (Pi.π L i).app Δ y = (Pi.π L i).app Δ y') : y = y' := by
  induction Δ using Opposite.rec with
  | _ n =>
    apply SSet.yonedaEquiv.symm.injective
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h i]

/-- Let `f i : b ⟶ c i` be a family of morphisms of the base such that the maps `F.map (f i)`
identify `F.obj b` with the product of the sets `F.obj (c i)`.  Then the induced maps of fibres
of the nerve of the category of elements identify the fibre over `b` with the product of the
fibres over the `c i`. -/
theorem isIso_pi_lift_fibreElementsMap {I : Type*} {b : B} {c : I → B} (f : ∀ i, b ⟶ c i)
    [HasProduct fun i => (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)) :
      SSet.{max u v})]
    (hf : Function.Bijective fun (a : F.obj b) (i : I) => F.map (f i) a) :
    IsIso (Pi.lift fun i => fibreElementsMap F (f i)) := by
  have key : ∀ (Δ : SimplexCategoryᵒᵖ) (i : I)
      (x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).obj Δ),
      (Pi.π (fun i => (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)) :
        SSet.{max u v})) i).app Δ ((Pi.lift fun i => fibreElementsMap F (f i)).app Δ x) =
          (fibreElementsMap F (f i)).app Δ x := fun Δ i x =>
    congrArg (fun ψ : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) :
      SSet.{max u v}) ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)) :
        SSet.{max u v}) => ψ.app Δ x)
      (Pi.lift_π (fun i => fibreElementsMap F (f i)) i)
  have : ∀ Δ, IsIso ((Pi.lift fun i => fibreElementsMap F (f i)).app Δ) := fun Δ => by
    rw [isIso_iff_bijective]
    constructor
    · intro x x' h
      apply (fibreElementsEquiv F b Δ).injective
      apply hf.1
      funext i
      have hi : (fibreElementsMap F (f i)).app Δ x = (fibreElementsMap F (f i)).app Δ x' :=
        (key Δ i x).symm.trans ((congrArg _ h).trans (key Δ i x'))
      exact (fibreElementsEquiv_fibreElementsMap F (f i) Δ x).symm.trans
        ((congrArg _ hi).trans (fibreElementsEquiv_fibreElementsMap F (f i) Δ x'))
    · intro y
      obtain ⟨a, ha⟩ := hf.2 (fun i => fibreElementsEquiv F (c i) Δ
        ((Pi.π (fun i => (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)) :
          SSet.{max u v})) i).app Δ y))
      refine ⟨(fibreElementsEquiv F b Δ).symm a, pi_obj_ext _ _ _ fun i => ?_⟩
      refine (key Δ i _).trans ((fibreElementsEquiv F (c i) Δ).injective ?_)
      refine (fibreElementsEquiv_fibreElementsMap F (f i) Δ _).trans ?_
      exact (congrArg (F.map (f i)) (Equiv.apply_symm_apply _ a)).trans (congrFun ha i)
  exact NatIso.isIso_of_isIso_app _

/-! ### CoCartesian edges of the nerve of a functor -/

section Functor

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

/-- A morphism `f` of `E` whose edge is coCartesian for the map of nerves induced by `P` is
left cancellable among the morphisms with the same image under `P`. -/
theorem eq_of_isCoCartesianEdge_nerveMap (P : E ⥤ B) {x y z : E} (f : x ⟶ y)
    (he : IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f)) (h₁ h₂ : y ⟶ z)
    (hP : P.map h₁ = P.map h₂) (hf : f ≫ h₁ = f ≫ h₂) : h₁ = h₂ := by
  let t₁ : (nerve E) _⦋2⦌ := ComposableArrows.mk₂ (f ≫ h₁) (𝟙 z)
  let t₂ : (nerve E) _⦋2⦌ := ComposableArrows.mk₂ f h₂
  let t₃ : (nerve E) _⦋2⦌ := ComposableArrows.mk₂ f h₁
  have d11 : (nerve E).δ 1 t₁ = ComposableArrows.mk₁ (f ≫ h₁) :=
    (nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ (Category.comp_id _))
  have d21 : (nerve E).δ 2 t₁ = ComposableArrows.mk₁ (f ≫ h₁) := nerve.δ₂_mk₂_eq _ _
  have d01 : (nerve E).δ 0 t₁ = ComposableArrows.mk₁ (𝟙 z) := nerve.δ₀_mk₂_eq _ _
  have d12 : (nerve E).δ 1 t₂ = ComposableArrows.mk₁ (f ≫ h₁) :=
    (nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ hf.symm)
  have d22 : (nerve E).δ 2 t₂ = ComposableArrows.mk₁ f := nerve.δ₂_mk₂_eq _ _
  have d02 : (nerve E).δ 0 t₂ = ComposableArrows.mk₁ h₂ := nerve.δ₀_mk₂_eq _ _
  have d13 : (nerve E).δ 1 t₃ = ComposableArrows.mk₁ (f ≫ h₁) := nerve.δ₁_mk₂_eq _ _
  have d23 : (nerve E).δ 2 t₃ = ComposableArrows.mk₁ f := nerve.δ₂_mk₂_eq _ _
  have d03 : (nerve E).δ 0 t₃ = ComposableArrows.mk₁ h₁ := nerve.δ₀_mk₂_eq _ _
  let F : ∀ (j : Fin 4), j ≠ 0 → ((Δ[2] : SSet.{max u v}) ⟶ nerve E) := fun j _ =>
    SSet.yonedaEquiv.symm (if j = 1 then t₁ else if j = 2 then t₂ else t₃)
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hj | exact absurd hjk (by decide) | skip
    · exact (stdSimplex_δ_comp_yonedaEquiv_symm (1 : Fin 3) t₁).trans
        ((congrArg SSet.yonedaEquiv.symm (d11.trans d12.symm)).trans
          (stdSimplex_δ_comp_yonedaEquiv_symm (1 : Fin 3) t₂).symm)
    · exact (stdSimplex_δ_comp_yonedaEquiv_symm (2 : Fin 3) t₁).trans
        ((congrArg SSet.yonedaEquiv.symm (d21.trans d13.symm)).trans
          (stdSimplex_δ_comp_yonedaEquiv_symm (1 : Fin 3) t₃).symm)
    · exact (stdSimplex_δ_comp_yonedaEquiv_symm (2 : Fin 3) t₂).trans
        ((congrArg SSet.yonedaEquiv.symm (d22.trans d23.symm)).trans
          (stdSimplex_δ_comp_yonedaEquiv_symm (2 : Fin 3) t₃).symm)
  let τ : (nerve B) _⦋3⦌ := ComposableArrows.mk₃ (P.map f) (P.map h₁) (𝟙 _)
  have hτ : hF.desc ≫ nerveMap P = Λ[3, 0].ι ≫ SSet.yonedaEquiv.symm τ := by
    apply horn.hom_ext'
    intro j hj
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc]
    refine Eq.trans ?_ (stdSimplex_δ_comp_yonedaEquiv_symm j τ).symm
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    fin_cases j
    · exact absurd rfl hj
    · exact (nerveMap_app_mk₂ P _ _).trans (((congrArg₂ ComposableArrows.mk₂ (P.map_comp f h₁)
        (P.map_id z))).trans (nerve_δ₁_mk₃ _ _ _).symm)
    · exact (nerveMap_app_mk₂ P _ _).trans ((congrArg (ComposableArrows.mk₂ (P.map f))
        (hP.symm.trans (Category.comp_id _).symm)).trans (nerve_δ₂_mk₃ _ _ _).symm)
    · exact (nerveMap_app_mk₂ P _ _).trans (nerve_δ₃_mk₃ _ _ _).symm
  have hedge : hF.desc.app _ (hornInitialEdge 1) = ComposableArrows.mk₁ f := by
    have e : hornInitialEdge.{max u v} 1 =
        (Λ[3, 0] : SSet.{max u v}).δ 2 (horn.face 0 3 (by decide)) := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    rw [e, SSet.δ_naturality_apply, ← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp,
      horn.IsCompatible.ι_desc]
    exact (congrArg ((nerve E).δ 2) (Equiv.apply_symm_apply _ t₃)).trans d23
  obtain ⟨σ, hσ, -⟩ := he 1 hF.desc _ hτ hedge
  have hface : ∀ (j : Fin 4) (hj : j ≠ 0),
      (nerve E).δ j (SSet.yonedaEquiv σ) = SSet.yonedaEquiv (F j hj) := by
    intro j hj
    rw [← hF.ι_desc j hj, ← hσ, horn.ι_ι_assoc]
    exact SSet.yonedaEquiv_naturality (SimplexCategory.δ j) σ
  have e3 : (nerve E).δ 3 (SSet.yonedaEquiv σ) = t₃ :=
    (hface 3 (by decide)).trans (Equiv.apply_symm_apply _ t₃)
  have e2 : (nerve E).δ 2 (SSet.yonedaEquiv σ) = t₂ :=
    (hface 2 (by decide)).trans (Equiv.apply_symm_apply _ t₂)
  have e1 : (nerve E).δ 1 (SSet.yonedaEquiv σ) = t₁ :=
    (hface 1 (by decide)).trans (Equiv.apply_symm_apply _ t₁)
  have c2 : (nerve E).δ 2 ((nerve E).δ 0 (SSet.yonedaEquiv σ)) = ComposableArrows.mk₁ h₁ :=
    (SSet.δ_comp_δ_apply (S := nerve E) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (Fin.zero_le _)
      (SSet.yonedaEquiv σ)).symm.trans ((congrArg ((nerve E).δ 0) e3).trans d03)
  have c1 : (nerve E).δ 1 ((nerve E).δ 0 (SSet.yonedaEquiv σ)) = ComposableArrows.mk₁ h₂ :=
    (SSet.δ_comp_δ_apply (S := nerve E) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Fin.zero_le _)
      (SSet.yonedaEquiv σ)).symm.trans ((congrArg ((nerve E).δ 0) e2).trans d02)
  have c0 : (nerve E).δ 0 ((nerve E).δ 0 (SSet.yonedaEquiv σ)) = ComposableArrows.mk₁ (𝟙 z) :=
    (SSet.δ_comp_δ_apply (S := nerve E) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl
      (SSet.yonedaEquiv σ)).symm.trans ((congrArg ((nerve E).δ 0) e1).trans d01)
  obtain ⟨a₀, a₁, a₂, u, v, ht⟩ :=
    ComposableArrows.mk₂_surjective ((nerve E).δ 0 (SSet.yonedaEquiv σ))
  rw [ht, nerve.δ₂_mk₂_eq] at c2
  rw [ht, nerve.δ₁_mk₂_eq] at c1
  rw [ht, nerve.δ₀_mk₂_eq] at c0
  obtain ⟨k0, k1, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 c2
  subst k0 k1
  obtain ⟨_, k2, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 c0
  subst k2
  obtain ⟨_, _, huv⟩ := (mk₁_eq_mk₁_iff _ _).1 c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu hv huv
  rw [← huv, hu, hv, Category.comp_id]

/-- The edge of a morphism `f` of `E` is coCartesian for the map of nerves induced by a functor
`P : E ⥤ B` exactly when `f` is coCartesian over `B` in the sense of ordinary category theory:
every `g` out of the source of `f` whose image factors as `P f ≫ w` factors uniquely as
`f ≫ h` with `P h = w`. -/
theorem isCoCartesianEdge_nerveMap_mk₁_iff (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
        ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g := by
  constructor
  · intro he z g w hw
    obtain ⟨h, hh, hfh⟩ := exists_comp_eq_of_exists_two_simplex P f he.exists_two_simplex g w hw
    refine ⟨h, ⟨hh, hfh⟩, fun h' ⟨hh', hfh'⟩ => ?_⟩
    exact eq_of_isCoCartesianEdge_nerveMap P f he h' h (hh'.trans hh.symm) (hfh'.trans hfh.symm)
  · intro hf n σ₀ τ hτ hσ₀
    exact exists_lift_horn_zero_of_isCoCartesian P f hf n σ₀ τ hτ _ hσ₀

end Functor

/-! ### Functors associated to an edge -/

/-- A functor associated to an edge `f` sends each vertex `x` of the fibre to the target of a
coCartesian edge over `f` with source `x`. -/
theorem IsAssociatedFunctor.exists_isCoCartesianEdge {X S : SSet.{u}} {p : X ⟶ S}
    {s t : S _⦋0⦌} {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})}
    (hF : IsAssociatedFunctor p f F) (x : (fibre p s : SSet.{u}) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = x.1 ∧ X.δ 0 e = (F.app _ x).1 ∧ p.app _ e = f.edge ∧
      IsCoCartesianEdge p e := by
  obtain ⟨h, ⟨hp, hco⟩, h0, h1⟩ := hF
  refine ⟨SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h), ?_, ?_, ?_, hco x⟩
  · rw [δ_one_component, h0]
    rfl
  · rw [δ_zero_component, h1]
    rfl
  · rw [← component_comp, hp, component_snd_yonedaEquiv_symm]

/-! ### Naturally equivalent maps into the nerve of a thin category -/

section Thin

variable {J : Type u} [Category.{v} J] {K Y Z : SSet.{max u v}}

/-- Two maps into the nerve of a thin category that agree on vertices are equal. -/
theorem nerve_hom_ext_of_isThin [Quiver.IsThin J] {f g : K ⟶ nerve J}
    (h : ∀ k : K _⦋0⦌, f.app _ k = g.app _ k) : f = g := by
  ext Δ s i
  have key : ∀ φ : K ⟶ nerve J, (φ.app Δ s).obj i =
      (φ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s)).obj 0 := fun φ =>
    congrArg (fun t : ComposableArrows J 0 => t.obj 0)
      (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ Δ.unop i).op s).symm
  exact (key f).trans ((congrArg (fun t : ComposableArrows J 0 => t.obj 0) (h _)).trans
    (key g).symm)

/-- Invertible edges are preserved by maps of simplicial sets. -/
theorem IsInvertibleEdge.map {X : SSet.{u}} {Y : SSet.{u}} {x y : X _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) (φ : X ⟶ Y) : IsInvertibleEdge (e.map φ) := by
  obtain ⟨g, l, ⟨c₁⟩, ⟨c₂⟩⟩ := he
  exact ⟨g.map φ, l.map φ,
    ⟨(c₁.map φ).ofEq rfl rfl (Edge.ext_iff.mp (Edge.map_id _ _))⟩,
    ⟨(c₂.map φ).ofEq rfl rfl (Edge.ext_iff.mp (Edge.map_id _ _))⟩⟩

/-- Naturally equivalent maps stay naturally equivalent after composition with a map. -/
theorem AreNaturallyEquivalent.comp_right {X Y Z : SSet.{u}} {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) (φ : Y ⟶ Z) : AreNaturallyEquivalent (f ≫ φ) (g ≫ φ) := by
  obtain ⟨H, h0, h1, hH⟩ := h
  refine ⟨H ≫ φ, by rw [← Category.assoc, h0], by rw [← Category.assoc, h1], fun k => ?_⟩
  exact isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H))).map φ) rfl ((hH k).map φ)

/-- Naturally equivalent maps into the nerve of a thin category in which isomorphic objects are
equal are equal. -/
theorem eq_of_areNaturallyEquivalent_nerve [Quiver.IsThin J] (hJ : ∀ x y : J, (x ≅ y) → x = y)
    {f g : K ⟶ nerve J} (h : AreNaturallyEquivalent f g) : f = g := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  apply nerve_hom_ext_of_isThin
  intro k
  obtain ⟨e', -, -, -⟩ := hH k
  have iso : nerveEquiv ((nerve J).δ 1 (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H))) ≅
      nerveEquiv ((nerve J).δ 0 (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H))) :=
    ⟨nerve.homEquiv (Edge.mk' _), nerve.homEquiv e', Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  exact (δ_one_component H k).symm.trans
    ((nerveEquiv.injective (hJ _ _ iso)).trans (δ_zero_component H k))

end Thin

/-! ### Segal's condition for the nerve of a category of elements -/

/-- Every edge of the fibre over `b` of the nerve of the category of elements has the same
source and target. -/
theorem δ_one_eq_δ_zero_fibre_nerveMap_π (b : B)
    (e : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) _⦋1⦌) :
    (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).δ 1 e =
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).δ 0 e :=
  (fibreElementsEquiv F b _).injective
    ((fibreElementsEquiv_map F b _ e).trans (fibreElementsEquiv_map F b _ e).symm)

/-- Naturally equivalent maps into a simplicial set all of whose edges have the same source
and target agree on vertices. -/
theorem AreNaturallyEquivalent.app_eq {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) (hY : ∀ e : Y _⦋1⦌, Y.δ 1 e = Y.δ 0 e) (x : X _⦋0⦌) :
    f.app _ x = g.app _ x := by
  obtain ⟨H, rfl, rfl, -⟩ := h
  exact (δ_one_component H x).symm.trans ((hY _).trans (δ_zero_component H x))

/-- A functor associated to the edge of `f : b ⟶ b'` for the nerve of the category of elements
sends the vertex attached to an element `a` to the vertex attached to `F.map f a`. -/
theorem IsAssociatedFunctor.app_fibreElementsEquiv_symm {b b' : B} {f : b ⟶ b'}
    {G : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
      fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b')}
    (hG : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f) G)
    (a : F.obj b) :
    G.app _ ((fibreElementsEquiv F b (op ⦋0⦌)).symm a) =
      (fibreElementsEquiv F b' (op ⦋0⦌)).symm (F.map f a) := by
  obtain ⟨e, h1, h0, hp, -⟩ :=
    hG.exists_isCoCartesianEdge ((fibreElementsEquiv F b (op ⦋0⦌)).symm a)
  obtain ⟨a', ha'⟩ := (fibreElementsEquiv F b' (op ⦋0⦌)).symm.surjective
    (G.app _ ((fibreElementsEquiv F b (op ⦋0⦌)).symm a))
  rw [← ha'] at h0 ⊢
  rw [fibreElementsEquiv_symm_zero_val] at h1 h0
  obtain ⟨X, Y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hX : X = F.elementsMk b a := congrArg nerveEquiv h1
  have hY : Y = F.elementsMk b' a' := congrArg nerveEquiv h0
  subst hX hY
  have hp' : ComposableArrows.mk₁ ((CategoryOfElements.π F).map g) = ComposableArrows.mk₁ f :=
    (nerveMap_app_mk₁ _ g).symm.trans hp
  obtain ⟨h₁, h₂, hg⟩ := (mk₁_eq_mk₁_iff _ _).1 hp'
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hg' : g.1 = f := hg.trans ((congrArg₂ (fun φ ψ => φ ≫ f ≫ ψ) e1 e2).trans
    ((Category.id_comp _).trans (Category.comp_id _)))
  exact congrArg _ ((congrArg (fun φ => F.map φ a) hg').symm.trans g.2).symm

/-- A functor associated to the edge of `f : b ⟶ b'` for the nerve of the category of elements
is the map of fibres induced by `F.map f`. -/
theorem IsAssociatedFunctor.eq_fibreElementsMap {b b' : B} {f : b ⟶ b'}
    {G : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
      fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b')}
    (hG : IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f) G) :
    G = fibreElementsMap F f := by
  ext Δ x
  obtain ⟨a, rfl⟩ := (fibreElementsEquiv F b Δ).symm.surjective x
  refine Eq.trans ?_ (fibreElementsMap_app_symm F f Δ a).symm
  have hφ := map_fibreElementsEquiv_symm F b (Δ.unop.const ⦋0⦌ 0).op a
  have hφ' := map_fibreElementsEquiv_symm F b' (Δ.unop.const ⦋0⦌ 0).op (F.map f a)
  refine (congrArg (G.app Δ) hφ.symm).trans ?_
  refine (NatTrans.naturality_apply G (Δ.unop.const ⦋0⦌ 0).op _).trans ?_
  exact (congrArg _ (hG.app_fibreElementsEquiv_symm F a)).trans hφ'

/-- Let `f i : b ⟶ c i` be a family of morphisms of the base, with functors associated to their
edges whose product is an equivalence from the fibre over `b` of the nerve of the category of
elements to the product of the fibres over the `c i`.  Then the maps `F.map (f i)` identify
`F.obj b` with the product of the sets `F.obj (c i)`. -/
theorem bijective_of_isEquivalence_pi_lift {I : Type*} {b : B} {c : I → B} (f : ∀ i, b ⟶ c i)
    [HasProduct fun i => (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)) :
      SSet.{max u v})]
    (G : ∀ i, (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
      fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)))
    (hG : ∀ i, IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk (f i)) (G i))
    (h : IsEquivalence (Pi.lift G)) :
    Function.Bijective fun (a : F.obj b) (i : I) => F.map (f i) a := by
  obtain rfl : G = fun i => fibreElementsMap F (f i) :=
    funext fun i => (hG i).eq_fibreElementsMap F
  obtain ⟨-, -, G', h₁, h₂⟩ := h
  have key : ∀ (i : I)
      (x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) _⦋0⦌),
      (Pi.π (fun i => (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)) :
        SSet.{max u v})) i).app _ ((Pi.lift fun i => fibreElementsMap F (f i)).app _ x) =
          (fibreElementsMap F (f i)).app _ x := fun i x =>
    congrArg (fun ψ : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) :
      SSet.{max u v}) ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm (c i)) :
        SSet.{max u v}) => ψ.app _ x)
      (Pi.lift_π (fun i => fibreElementsMap F (f i)) i)
  constructor
  · intro a a' haa'
    have hx : (Pi.lift fun i => fibreElementsMap F (f i)).app _
        ((fibreElementsEquiv F b (op ⦋0⦌)).symm a) =
          (Pi.lift fun i => fibreElementsMap F (f i)).app _
            ((fibreElementsEquiv F b (op ⦋0⦌)).symm a') := by
      refine pi_obj_ext _ _ _ fun i => ?_
      refine (key i _).trans (Eq.trans ?_ (key i _).symm)
      rw [fibreElementsMap_app_symm, fibreElementsMap_app_symm]
      exact congrArg _ (congrFun haa' i)
    have e1 := h₁.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π F b)
      ((fibreElementsEquiv F b (op ⦋0⦌)).symm a)
    have e2 := h₁.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π F b)
      ((fibreElementsEquiv F b (op ⦋0⦌)).symm a')
    exact (fibreElementsEquiv F b (op ⦋0⦌)).symm.injective
      (e1.trans ((congrArg (G'.app _) hx).trans e2.symm))
  · intro y
    have hY : ∀ i, (Pi.π (fun i => (fibre (nerveMap (CategoryOfElements.π F))
        (nerveEquiv.symm (c i)) : SSet.{max u v})) i).app _
          (SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm
            ((fibreElementsEquiv F (c i) (op ⦋0⦌)).symm (y i)))) =
        (fibreElementsEquiv F (c i) (op ⦋0⦌)).symm (y i) := fun i => by
      rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
    refine ⟨fibreElementsEquiv F b _ (G'.app _ (SSet.yonedaEquiv (Pi.lift fun i =>
      SSet.yonedaEquiv.symm ((fibreElementsEquiv F (c i) (op ⦋0⦌)).symm (y i))))),
      funext fun i => ?_⟩
    have e := (h₂.comp_right (Pi.π _ i)).app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π F (c i))
      (SSet.yonedaEquiv (Pi.lift fun i =>
        SSet.yonedaEquiv.symm ((fibreElementsEquiv F (c i) (op ⦋0⦌)).symm (y i))))
    have e' : (fibreElementsMap F (f i)).app _ (G'.app _ (SSet.yonedaEquiv (Pi.lift fun i =>
        SSet.yonedaEquiv.symm ((fibreElementsEquiv F (c i) (op ⦋0⦌)).symm (y i))))) =
          (fibreElementsEquiv F (c i) (op ⦋0⦌)).symm (y i) :=
      (key i _).symm.trans (e.trans (hY i))
    exact (fibreElementsEquiv_fibreElementsMap F (f i) _ _).symm.trans
      ((congrArg (fibreElementsEquiv F (c i) (op ⦋0⦌)) e').trans (Equiv.apply_symm_apply _ _))

/-! ### Maps between the fibres of the nerve of a category of elements -/

/-- The map between the fibres over `b` and `b'` of the nerve of the category of elements
given by a function `φ` from `F.obj b` to `F.obj b'`: on the elements attached to the
simplices, it is `φ`. -/
def fibreElementsFunMap {b b' : B} (φ : F.obj b → F.obj b') :
    (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v}) where
  app Δ := ↾fun x => (fibreElementsEquiv F b' Δ).symm (φ (fibreElementsEquiv F b Δ x))
  naturality Δ Δ' ψ := by
    ext x
    change (fibreElementsEquiv F b' Δ').symm (φ (fibreElementsEquiv F b Δ' _)) =
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v}).map ψ
        ((fibreElementsEquiv F b' Δ).symm (φ (fibreElementsEquiv F b Δ x)))
    exact (congrArg (fun a => (fibreElementsEquiv F b' Δ').symm (φ a))
      (fibreElementsEquiv_map F b ψ x)).trans (map_fibreElementsEquiv_symm F b' ψ _).symm

/-- The element attached to the image of a simplex under the map of fibres given by a
function `φ` is the image under `φ` of the element attached to the simplex. -/
theorem fibreElementsEquiv_fibreElementsFunMap {b b' : B} (φ : F.obj b → F.obj b')
    (Δ : SimplexCategoryᵒᵖ)
    (x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}).obj Δ) :
    fibreElementsEquiv F b' Δ ((fibreElementsFunMap F φ).app Δ x) =
      φ (fibreElementsEquiv F b Δ x) :=
  Equiv.apply_symm_apply _ _

/-- The map of fibres given by a function `φ` sends the simplex attached to the element `a` to
the simplex attached to `φ a`. -/
theorem fibreElementsFunMap_app_symm {b b' : B} (φ : F.obj b → F.obj b')
    (Δ : SimplexCategoryᵒᵖ) (a : F.obj b) :
    (fibreElementsFunMap F φ).app Δ ((fibreElementsEquiv F b Δ).symm a) =
      (fibreElementsEquiv F b' Δ).symm (φ a) :=
  congrArg (fun a => (fibreElementsEquiv F b' Δ).symm (φ a)) (Equiv.apply_symm_apply _ a)

/-- The map of fibres induced by a morphism `f` is the map given by the function `F.map f`. -/
theorem fibreElementsMap_eq_fibreElementsFunMap {b b' : B} (f : b ⟶ b') :
    fibreElementsMap F f = fibreElementsFunMap F (F.map f) :=
  rfl

/-- Two maps into the fibre over `b` are equal if the elements attached to the images of all
simplices agree. -/
theorem fibreElements_hom_ext {b : B} {K : SSet.{max u v}}
    {g g' : K ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v})}
    (h : ∀ Δ k, fibreElementsEquiv F b Δ (g.app Δ k) = fibreElementsEquiv F b Δ (g'.app Δ k)) :
    g = g' := by
  ext Δ k
  exact (fibreElementsEquiv F b Δ).injective (h Δ k)

/-- Every map between two fibres of the nerve of the category of elements is given by a
function: its action on the elements attached to the vertices. -/
theorem eq_fibreElementsFunMap {b b' : B}
    (g : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') : SSet.{max u v})) :
    g = fibreElementsFunMap F fun a =>
      fibreElementsEquiv F b' (op ⦋0⦌) (g.app _ ((fibreElementsEquiv F b (op ⦋0⦌)).symm a)) := by
  refine fibreElements_hom_ext F fun Δ x => ?_
  obtain ⟨a, rfl⟩ := (fibreElementsEquiv F b Δ).symm.surjective x
  rw [fibreElementsFunMap_app_symm, Equiv.apply_symm_apply]
  have hφ := map_fibreElementsEquiv_symm F b (Δ.unop.const ⦋0⦌ 0).op a
  rw [← hφ]
  exact (congrArg (fibreElementsEquiv F b' Δ)
    (NatTrans.naturality_apply g (Δ.unop.const ⦋0⦌ 0).op _)).trans
      (fibreElementsEquiv_map F b' _ _)

/-- The composite of the maps of fibres given by two functions is given by their composite. -/
theorem fibreElementsFunMap_comp {b b' b'' : B} (φ : F.obj b → F.obj b')
    (ψ : F.obj b' → F.obj b'') :
    fibreElementsFunMap F φ ≫ fibreElementsFunMap F ψ = fibreElementsFunMap F (ψ ∘ φ) := by
  refine fibreElements_hom_ext F fun Δ x => ?_
  change fibreElementsEquiv F b'' Δ ((fibreElementsFunMap F ψ).app Δ
    ((fibreElementsFunMap F φ).app Δ x)) = _
  rw [fibreElementsEquiv_fibreElementsFunMap, fibreElementsEquiv_fibreElementsFunMap,
    fibreElementsEquiv_fibreElementsFunMap]
  rfl

/-- The map of fibres given by the identity function is the identity. -/
theorem fibreElementsFunMap_id (b : B) :
    fibreElementsFunMap F (id : F.obj b → F.obj b) = 𝟙 _ := by
  refine fibreElements_hom_ext F fun Δ x => ?_
  rw [fibreElementsEquiv_fibreElementsFunMap]
  rfl

/-- The map of fibres given by a constant function is the constant map at the vertex attached
to its value. -/
theorem fibreElementsFunMap_const (b : B) {b' : B} (a : F.obj b') :
    fibreElementsFunMap F (fun _ : F.obj b => a) =
      const ((fibreElementsEquiv F b' (op ⦋0⦌)).symm a) := by
  refine fibreElements_hom_ext F fun Δ x => ?_
  rw [fibreElementsEquiv_fibreElementsFunMap]
  exact ((fibreElementsEquiv_map F b' (Δ.unop.const ⦋0⦌ 0).op _).trans
    (Equiv.apply_symm_apply _ a)).symm

/-- The function giving a map of fibres is determined by the map. -/
theorem fibreElementsFunMap_injective {b b' : B} :
    Function.Injective (fibreElementsFunMap F : (F.obj b → F.obj b') → _) := by
  intro φ ψ h
  funext a
  have := congrArg (fun g : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) :
      SSet.{max u v}) ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b') :
        SSet.{max u v}) => fibreElementsEquiv F b' (op ⦋0⦌)
          (g.app _ ((fibreElementsEquiv F b (op ⦋0⦌)).symm a))) h
  simpa only [fibreElementsFunMap_app_symm, Equiv.apply_symm_apply] using this

/-- The maps of fibres given by two functions are naturally equivalent exactly when the
functions are equal: the fibres are discrete. -/
theorem areNaturallyEquivalent_fibreElementsFunMap_iff {b b' : B} (φ ψ : F.obj b → F.obj b') :
    AreNaturallyEquivalent (fibreElementsFunMap F φ) (fibreElementsFunMap F ψ) ↔ φ = ψ := by
  refine ⟨fun h => funext fun a => ?_, fun h => h ▸ areNaturallyEquivalent_refl _⟩
  have := congrArg (fibreElementsEquiv F b' (op ⦋0⦌))
    (h.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π F b') ((fibreElementsEquiv F b (op ⦋0⦌)).symm a))
  simpa only [fibreElementsFunMap_app_symm, Equiv.apply_symm_apply] using this

/-- For the nerve of the category of elements of `F`, let `r j : b₂ ⟶ b₁` be a family of
morphisms of the base, `m : b₂ ⟶ b₁` one more morphism, `i` an index and `a j`, for `j ≠ i`,
elements of `F.obj b₁`.  A map `G` of the fibre over `b₁` is a composite `L ≫ T`, where `T` is
a functor associated to the edge of `m` and `L` is a map to the fibre over `b₂` whose
composites with functors associated to the edges of the `r j` are naturally equivalent to the
identity for `j = i` and to the constant map at the vertex attached to `a j` for `j ≠ i`,
exactly when `G` sends the vertex attached to each `c` to the vertex attached to `F.map m x`
for some `x` in `F.obj b₂` whose image under `F.map (r i)` is `c` and whose image under
`F.map (r j)` is `a j` for `j ≠ i`. -/
theorem exists_comp_fibreElements_iff {I : Type*} {b₁ b₂ : B} (r : I → (b₂ ⟶ b₁))
    (m : b₂ ⟶ b₁) (i : I) (a : {j : I // j ≠ i} → F.obj b₁)
    (G : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₁) : SSet.{max u v}) ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₁) : SSet.{max u v})) :
    (∃ (Fs : I → ((fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₂) :
          SSet.{max u v}) ⟶
          (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₁) : SSet.{max u v})))
        (T : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₂) : SSet.{max u v}) ⟶
          (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₁) : SSet.{max u v}))
        (L : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₁) : SSet.{max u v}) ⟶
          (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b₂) : SSet.{max u v})),
        (∀ j, IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk (r j))
          (Fs j)) ∧
        IsAssociatedFunctor (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk m) T ∧
        G = L ≫ T ∧ AreNaturallyEquivalent (L ≫ Fs i) (𝟙 _) ∧
          ∀ j : {j : I // j ≠ i}, AreNaturallyEquivalent (L ≫ Fs j)
            (const ((fibreElementsEquiv F b₁ (op ⦋0⦌)).symm (a j)))) ↔
      ∀ c : F.obj b₁, ∃ x : F.obj b₂, F.map (r i) x = c ∧
        (∀ j : {j : I // j ≠ i}, F.map (r j) x = a j) ∧
          G.app _ ((fibreElementsEquiv F b₁ (op ⦋0⦌)).symm c) =
            (fibreElementsEquiv F b₁ (op ⦋0⦌)).symm (F.map m x) := by
  constructor
  · rintro ⟨Fs, T, L, hFs, hT, rfl, hi, hj⟩ c
    obtain rfl : Fs = fun j => fibreElementsMap F (r j) :=
      funext fun j => (hFs j).eq_fibreElementsMap F
    obtain rfl := hT.eq_fibreElementsMap F
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = fibreElementsFunMap F ℓ := ⟨_, eq_fibreElementsFunMap F L⟩
    simp only [fibreElementsMap_eq_fibreElementsFunMap, fibreElementsFunMap_comp,
      ← fibreElementsFunMap_const F b₁, ← fibreElementsFunMap_id F b₁,
      areNaturallyEquivalent_fibreElementsFunMap_iff] at hi hj
    exact ⟨ℓ c, congrFun hi c, fun j => congrFun (hj j) c,
      (congrArg ((fibreElementsMap F m).app _) (fibreElementsFunMap_app_symm F ℓ _ c)).trans
        (fibreElementsMap_app_symm F m _ (ℓ c))⟩
  · intro h
    choose ℓ hℓi hℓj hℓG using h
    refine ⟨fun j => fibreElementsMap F (r j), fibreElementsMap F m, fibreElementsFunMap F ℓ,
      fun j => isAssociatedFunctor_fibreElementsMap F _,
      isAssociatedFunctor_fibreElementsMap F _, ?_, ?_, fun j => ?_⟩
    · rw [fibreElementsMap_eq_fibreElementsFunMap, fibreElementsFunMap_comp]
      refine (eq_fibreElementsFunMap F G).trans (congrArg (fibreElementsFunMap F) ?_)
      funext c
      rw [hℓG c, Equiv.apply_symm_apply]
      rfl
    · change AreNaturallyEquivalent (fibreElementsFunMap F ℓ ≫ fibreElementsMap F (r i)) _
      rw [fibreElementsMap_eq_fibreElementsFunMap, fibreElementsFunMap_comp,
        ← fibreElementsFunMap_id F b₁, areNaturallyEquivalent_fibreElementsFunMap_iff]
      exact funext hℓi
    · change AreNaturallyEquivalent (fibreElementsFunMap F ℓ ≫ fibreElementsMap F (r j)) _
      rw [fibreElementsMap_eq_fibreElementsFunMap, fibreElementsFunMap_comp,
        ← fibreElementsFunMap_const F b₁, areNaturallyEquivalent_fibreElementsFunMap_iff]
      exact funext fun c => hℓj c j

end InfinityCat
