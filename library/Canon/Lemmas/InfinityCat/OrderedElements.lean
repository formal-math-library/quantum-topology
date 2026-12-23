import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Mathlib.Order.Category.PartOrd

/-!
# The nerve of the category of elements of a functor to partial orders

For a functor `F` from a category `B` to partial orders the *ordered elements* of `F` are the
pairs of an object `b` and an element of `F b`, a morphism to `(b', y)` from `(b, x)` being a
morphism `f : b ⟶ b'` with `F f x ≤ y`.  The projection to `B` induces a coCartesian fibration of
nerves whose coCartesian edges are the morphisms with `F f x = y`, whose fibre over `b` is the
nerve of `F b`, and in which the functor of the edge of `f` is the nerve of `F f`.

## Main definitions and results

* `InfinityCat.OrderedElements F`, with its projection `InfinityCat.OrderedElements.π F`.
* `InfinityCat.OrderedElements.isCoCartesianEdge_iff`
* `InfinityCat.OrderedElements.isCoCartesianFibration_nerveMap_π`
* `InfinityCat.OrderedElements.fibreIso`: the fibre over `b` is the nerve of `F b`.
* `InfinityCat.OrderedElements.isIso_pi_lift_pushMap`: when morphisms `f i` identify `F b`
  with a product of partial orders, they identify the fibre over `b` with a product of fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {B : Type u} [Category.{0} B]

/-- An ordered element of a functor to partial orders: an object with an element over it. -/
structure OrderedElements (F : B ⥤ PartOrd.{u}) : Type u where
  /-- The object of the base. -/
  base : B
  /-- The element over it. -/
  val : F.obj base

namespace OrderedElements

variable (F : B ⥤ PartOrd.{u})

/-- A morphism of ordered elements is a morphism of the base that carries the one element below
the other. -/
instance category : Category.{0} (OrderedElements F) where
  Hom x y := {f : x.base ⟶ y.base // F.map f x.val ≤ y.val}
  id x := ⟨𝟙 _, by simp⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, by
    rw [F.map_comp]
    exact le_trans ((F.map g.1).hom.monotone f.2) g.2⟩

/-- The images of an element under composable morphisms. -/
theorem map_map_apply {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    F.map g (F.map f x) = F.map (f ≫ g) x := by
  rw [F.map_comp]
  rfl

/-- The morphism of the base of an identification of ordered elements. -/
theorem eqToHom_val {x y : OrderedElements F} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg base h) := by
  subst h
  rfl

/-- The projection to the base. -/
def π : OrderedElements F ⥤ B where
  obj x := x.base
  map f := f.1

instance faithful_π : (π F).Faithful where
  map_injective h := Subtype.ext h

/-- A morphism that carries the one element to the other is coCartesian. -/
theorem isCoCartesian {x y : OrderedElements F} (f : x ⟶ y) (hf : F.map f.1 x.val = y.val)
    ⦃z : OrderedElements F⦄ (g : x ⟶ z) (w : (π F).obj y ⟶ (π F).obj z)
    (hw : (π F).map f ≫ w = (π F).map g) :
    ∃! h : y ⟶ z, (π F).map h = w ∧ f ≫ h = g := by
  have h1 : F.map w y.val ≤ z.val := by
    rw [← hf]
    exact ((map_map_apply F f.1 w x.val).trans (congrArg (fun φ => F.map φ x.val) hw)).le.trans g.2
  exact ⟨⟨w, h1⟩, ⟨rfl, Subtype.ext hw⟩, fun h hh => Subtype.ext hh.1⟩

/-- The coCartesian edges are the morphisms that carry the one element to the other. -/
theorem isCoCartesianEdge_iff {x y : OrderedElements F} (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap (π F)) (ComposableArrows.mk₁ f) ↔ F.map f.1 x.val = y.val := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  refine ⟨fun h => le_antisymm f.2 ?_, fun h => isCoCartesian F f h⟩
  let z : OrderedElements F := ⟨y.base, F.map f.1 x.val⟩
  let g : x ⟶ z := ⟨f.1, le_rfl⟩
  obtain ⟨⟨k, hk⟩, ⟨hk', -⟩, -⟩ := h (z := z) g (𝟙 _) (Category.comp_id _)
  obtain rfl : k = 𝟙 _ := hk'
  rw [F.map_id] at hk
  exact hk

/-- The map of nerves of the projection is a coCartesian fibration. -/
theorem isCoCartesianFibration_nerveMap_π :
    IsCoCartesianFibration (nerveMap (π F)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨⟨c', a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = c' := congrArg (fun s : ComposableArrows B 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁
    (⟨w, le_rfl⟩ : (⟨c, a⟩ : OrderedElements F) ⟶ ⟨b, F.map w a⟩),
    ComposableArrows.ext₀ rfl, ?_, (isCoCartesianEdge_iff F _).2 rfl⟩
  rw [nerveMap_app_mk₁]
  rfl

/-- The elements over `b`, as a category. -/
@[ext]
structure Fibre (b : B) : Type u where
  /-- The element. -/
  val : F.obj b

instance Fibre.category (b : B) : Category.{0} (Fibre F b) where
  Hom x y := PLift (x.val ≤ y.val)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance Fibre.subsingleton_hom {b : B} (x y : Fibre F b) : Subsingleton (x ⟶ y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- The inclusion of the elements over `b`. -/
def fibreIncl (b : B) : Fibre F b ⥤ OrderedElements F where
  obj x := ⟨b, x.val⟩
  map {x y} h := ⟨𝟙 b, show F.map (𝟙 b) x.val ≤ y.val by simpa using h.down⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Category.id_comp (𝟙 b)).symm

theorem fibreIncl_obj_injective (b : B) : Function.Injective (fibreIncl F b).obj := by
  rintro ⟨x⟩ ⟨y⟩ h
  injection h with _ h'
  exact Fibre.ext h'

/-- An element moved along an equality of objects is the same ordered element. -/
theorem mk_map_eqToHom {b : B} (x : OrderedElements F) (h : x.base = b) :
    (⟨b, F.map (eqToHom h) x.val⟩ : OrderedElements F) = x := by
  subst h
  simp

/-- The inclusion of the elements over `b` lies over `b`. -/
theorem nerveMap_fibreIncl_comp (b : B) :
    nerveMap (fibreIncl F b) ≫ nerveMap (π F) = const (nerveEquiv.symm b) :=
  (nerveMap_comp' (fibreIncl F b) (π F)).symm.trans (nerveMap_const (J := Fibre F b) b)

/-- The map from the nerve of the elements over `b` to the fibre over `b`. -/
def toFibre (b : B) : nerve (Fibre F b) ⟶
    (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) :=
  Subcomplex.lift (nerveMap (fibreIncl F b))
    (range_le_fibre _ _ _ (nerveMap_fibreIncl_comp F b))

/-- A chain of ordered elements over the constant chain at `b` is a chain of elements over
`b`. -/
theorem exists_fibre_functor {d : ℕ} (b : B) (s : ComposableArrows (OrderedElements F) d)
    (hs : s ⋙ π F = (Functor.const _).obj b) :
    ∃ τ : ComposableArrows (Fibre F b) d, τ ⋙ fibreIncl F b = s := by
  have hb : ∀ i, (s.obj i).base = b := fun i => Functor.congr_obj hs i
  have hmap : ∀ {i j : Fin (d + 1)} (f : i ⟶ j),
      (s.map f).1 = eqToHom ((hb i).trans (hb j).symm) := by
    intro i j f
    have h := Functor.congr_hom hs f
    refine h.trans ?_
    show eqToHom _ ≫ 𝟙 b ≫ eqToHom _ = eqToHom _
    rw [Category.id_comp, eqToHom_trans]
  let τ : ComposableArrows (Fibre F b) d :=
    { obj := fun i => ⟨F.map (eqToHom (hb i)) (s.obj i).val⟩
      map := fun {i j} f => ⟨by
        have h := (F.map (eqToHom (hb j))).hom.monotone (s.map f).2
        rw [hmap f] at h
        refine le_trans (le_of_eq ?_) h
        show _ = F.map (eqToHom (hb j)) (F.map _ (s.obj i).val)
        rw [map_map_apply, eqToHom_trans]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨τ, CategoryTheory.Functor.ext (fun i => mk_map_eqToHom F (s.obj i) (hb i))
    fun i j f => ?_⟩
  apply Subtype.ext
  have e₁ := eqToHom_val F (mk_map_eqToHom F (s.obj i) (hb i))
  have e₂ := eqToHom_val F (mk_map_eqToHom F (s.obj j) (hb j)).symm
  refine Eq.trans ?_ (congrArg₂ (fun a c => a ≫ (s.map f).1 ≫ c) e₁ e₂).symm
  show 𝟙 b = eqToHom _ ≫ (s.map f).1 ≫ eqToHom _
  rw [hmap f, eqToHom_trans, eqToHom_trans, eqToHom_refl]

theorem toFibre_app_bijective (b : B) (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toFibre F b).app Δ) := by
  constructor
  · intro σ τ h
    have h' : σ ⋙ fibreIncl F b = τ ⋙ fibreIncl F b := congrArg Subtype.val h
    exact CategoryTheory.Functor.ext
      (fun i => fibreIncl_obj_injective F b (Functor.congr_obj h' i))
      (fun i j f => Subsingleton.elim _ _)
  · rintro ⟨s, hs⟩
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
    obtain ⟨τ, hτ⟩ := exists_fibre_functor F b s hφ.symm
    exact ⟨τ, Subtype.ext hτ⟩

instance isIso_toFibre (b : B) : IsIso (toFibre F b) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  exact (isIso_iff_bijective _).2 (toFibre_app_bijective F b Δ)

/-- The fibre over `b` is the nerve of the elements over `b`. -/
noncomputable def fibreIso (b : B) :
    nerve (Fibre F b) ≅ (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) :=
  asIso (toFibre F b)

theorem fibreIso_hom_ι (b : B) :
    (fibreIso F b).hom ≫ (fibre (nerveMap (π F)) (nerveEquiv.symm b)).ι =
      nerveMap (fibreIncl F b) :=
  Subcomplex.lift_ι _ (range_le_fibre _ _ _ (nerveMap_fibreIncl_comp F b))

/-- The map of elements of a morphism of the base, as a functor. -/
def pushFunctor {b b' : B} (f : b ⟶ b') : Fibre F b ⥤ Fibre F b' where
  obj x := ⟨F.map f x.val⟩
  map h := ⟨(F.map f).hom.monotone h.down⟩

/-- The morphisms from the elements over `b` to their images. -/
def pushTransformation {b b' : B} (f : b ⟶ b') :
    fibreIncl F b ⟶ pushFunctor F f ⋙ fibreIncl F b' where
  app _ := ⟨f, le_rfl⟩
  naturality _ _ _ := Subtype.ext ((Category.id_comp f).trans (Category.comp_id f).symm)

theorem transformationFunctor_pushTransformation_comp_π {b b' : B} (f : b ⟶ b') :
    transformationFunctor (pushTransformation F f) ⋙ π F =
      CategoryTheory.Prod.fst (Fin 2) (Fibre F b) ⋙ ComposableArrows.mk₁ f := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, p⟩
    fin_cases i <;> rfl
  · rintro ⟨i, p⟩ ⟨j, q⟩ ⟨g, h⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq (Category.id_comp (𝟙 b))
    · exact heq_of_eq (Category.comp_id f)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
    · exact heq_of_eq (Category.id_comp (𝟙 b'))

/-- The map of fibres of a morphism of the base. -/
noncomputable def pushMap {b b' : B} (f : b ⟶ b') :
    (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{u}) ⟶
      fibre (nerveMap (π F)) (nerveEquiv.symm b') :=
  (fibreIso F b).inv ≫ nerveMap (pushFunctor F f) ≫ (fibreIso F b').hom

/-- The map of fibres of a morphism is a functor associated to its edge. -/
theorem isAssociatedFunctor_pushMap {b b' : B} (f : b ⟶ b') :
    IsAssociatedFunctor (nerveMap (π F)) (nerve.edgeMk f) (pushMap F f) :=
  isAssociatedFunctor_of_transformation (π F) f (pushFunctor F f) (pushTransformation F f)
    (fibreIso F b) (fibreIso_hom_ι F b) (fibreIso F b') (fibreIso_hom_ι F b')
    (transformationFunctor_pushTransformation_comp_π F f)
    fun _ => (isCoCartesianEdge_iff F _).2 rfl

/-- Morphisms out of `b` whose maps reflect the order and jointly hit every family identify the
fibre over `b` with the product of the fibres at their targets. -/
theorem isIso_pi_lift_pushMap {I : Type} {b : B} {c : I → B} (f : ∀ i, b ⟶ c i)
    (hle : ∀ a a' : F.obj b, (∀ i, F.map (f i) a ≤ F.map (f i) a') → a ≤ a')
    (hsurj : ∀ y : ∀ i, F.obj (c i), ∃ a : F.obj b, ∀ i, F.map (f i) a = y i) :
    IsIso (Pi.lift fun i => pushMap F (f i)) := by
  have h1 : IsIso (Pi.lift fun i => nerveMap (pushFunctor F (f i))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Δ
    rw [isIso_iff_bijective]
    have hπ : ∀ (i : I) (σ : (nerve (Fibre F b)).obj Δ),
        (Pi.π (fun i => nerve (Fibre F (c i))) i).app Δ
          ((Pi.lift fun i => nerveMap (pushFunctor F (f i))).app Δ σ) =
          σ ⋙ pushFunctor F (f i) := fun i σ =>
      congrArg (fun φ : nerve (Fibre F b) ⟶ nerve (Fibre F (c i)) => φ.app Δ σ)
        (Pi.lift_π (fun i => nerveMap (pushFunctor F (f i))) i)
    constructor
    · intro σ τ h
      have h' : ∀ i, σ ⋙ pushFunctor F (f i) = τ ⋙ pushFunctor F (f i) :=
        fun i => by rw [← hπ, ← hπ, h]
      refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => Subsingleton.elim _ _)
      have h'' := fun i => congrArg Fibre.val (Functor.congr_obj (h' i) j)
      exact Fibre.ext (le_antisymm (hle _ _ fun i => (h'' i).le) (hle _ _ fun i => (h'' i).ge))
    · intro z
      let zc : ∀ i, ComposableArrows (Fibre F (c i)) Δ.unop.len := fun i =>
        (Pi.π (fun i => nerve (Fibre F (c i))) i).app Δ z
      choose a ha using fun j : Fin (Δ.unop.len + 1) => hsurj fun i => ((zc i).obj j).val
      let σ : ComposableArrows (Fibre F b) Δ.unop.len :=
        { obj := fun j => ⟨a j⟩
          map := fun {j j'} g => ⟨hle _ _ fun i => by
            rw [ha, ha]
            exact ((zc i).map g).down⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      refine ⟨σ, pi_obj_ext _ _ _ fun i => (hπ i σ).trans ?_⟩
      exact CategoryTheory.Functor.ext (fun j => Fibre.ext (ha j i))
        (fun i j f => Subsingleton.elim _ _)
  have h2 : (Pi.lift fun i => pushMap F (f i)) = (fibreIso F b).inv ≫
      (Pi.lift fun i => nerveMap (pushFunctor F (f i))) ≫
        Limits.Pi.map (fun i => (fibreIso F (c i)).hom) := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    simp [pushMap]
  rw [h2]
  infer_instance

end OrderedElements

end InfinityCat
