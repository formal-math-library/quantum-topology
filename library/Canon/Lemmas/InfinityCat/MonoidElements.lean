import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.LabelledFamiliesMonoidal
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# The category of a functor to monoids

A functor `F` from a category to monoids gives a category over it with the same objects, whose
arrows to `b` are those of the base with a label in `F b`: the Grothendieck construction of `F`,
with the monoids as categories with one object.  Its nerve is a coCartesian fibration, and the
fibres are the nerves of these categories.

## Main definitions and results

* `InfinityCat.MonoidElements F`, with its projection `InfinityCat.MonoidElements.π F`.
* `InfinityCat.MonoidElements.isCoCartesianFibration_nerveMap_π`: it is a coCartesian fibration.
* `InfinityCat.MonoidElements.fibreIso`: the fibres.
* `InfinityCat.MonoidElements.isAssociatedFunctor_pushMap`: the functor of an arrow of the base.
* `InfinityCat.MonoidElements.isIso_pi_lift_pushMap`: Segal's condition.
* `InfinityCat.MonoidElements.mapFunctor α`: the functor of a transformation, with
  `InfinityCat.MonoidElements.isIsofibration_nerveMap_mapFunctor`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {B : Type} [Category.{0} B]

/-- The objects of the category of a functor to monoids: those of the base. -/
structure MonoidElements (F : B ⥤ MonCat.{0}) : Type where
  /-- The object of the base. -/
  base : B

namespace MonoidElements

variable (F : B ⥤ MonCat.{0})

/-- An arrow is one of the base with a label at its end. -/
instance : Category.{0} (MonoidElements F) where
  Hom x y := (x.base ⟶ y.base) × F.obj y.base
  id x := (𝟙 _, 1)
  comp f g := (f.1 ≫ g.1, g.2 * F.map g.1 f.2)
  id_comp f := Prod.ext (Category.id_comp _) (by simp)
  comp_id f := Prod.ext (Category.comp_id _) (by simp)
  assoc f g h := Prod.ext (Category.assoc _ _ _) (by simp [mul_assoc])

/-- The projection to the base. -/
def π : MonoidElements F ⥤ B where
  obj x := x.base
  map f := f.1

variable {F}

/-- An arrow with trivial label is coCartesian. -/
theorem isCoCartesianEdge_mk₁ {x y : MonoidElements F} (f : x.base ⟶ y.base) :
    IsCoCartesianEdge (nerveMap (π F)) (ComposableArrows.mk₁ ((f, 1) : x ⟶ y)) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (π F) _).2 fun z g w hw => ?_
  refine ⟨(w, g.2), ⟨rfl, Prod.ext hw ?_⟩, ?_⟩
  · exact (congrArg (g.2 * ·) (map_one (F.map w).hom)).trans (mul_one _)
  · rintro ⟨_, h⟩ ⟨rfl, rfl⟩
    exact Prod.ext rfl ((congrArg (h * ·) (map_one (F.map _).hom)).trans (mul_one h)).symm

/-- An arrow whose label is invertible is coCartesian. -/
theorem isCoCartesianEdge_of_mul_eq_one {x y : MonoidElements F} (f : x ⟶ y) {m : F.obj y.base}
    (hm : m * f.2 = 1) (hm' : f.2 * m = 1) :
    IsCoCartesianEdge (nerveMap (π F)) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (π F) _).2 fun z g (w : y.base ⟶ z.base) hw => ?_
  have h₁ : (F.map w).hom m * (F.map w).hom f.2 = 1 := by rw [← map_mul, hm, map_one]
  have h₂ : (F.map w).hom f.2 * (F.map w).hom m = 1 := by rw [← map_mul, hm', map_one]
  refine ⟨(w, g.2 * (F.map w).hom m), ⟨rfl, Prod.ext hw ?_⟩, ?_⟩
  · exact (mul_assoc _ _ _).trans ((congrArg (g.2 * ·) h₁).trans (mul_one _))
  · rintro ⟨_, h⟩ ⟨rfl, rfl⟩
    exact Prod.ext rfl ((mul_one h).symm.trans ((congrArg (h * ·) h₂.symm).trans
      (mul_assoc _ _ _).symm))

/-- The label of a coCartesian arrow has a left inverse. -/
theorem exists_mul_eq_one {x y : MonoidElements F} (f : x ⟶ y)
    (hf : IsCoCartesianEdge (nerveMap (π F)) (ComposableArrows.mk₁ f)) :
    ∃ m : F.obj y.base, m * f.2 = 1 := by
  obtain ⟨⟨_, h⟩, ⟨rfl, hh⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (π F) f).1 hf
    (z := y) (f.1, 1) (𝟙 _) (Category.comp_id _)
  refine ⟨h, (congrArg (h * ·) ?_).trans (congrArg Prod.snd hh)⟩
  exact (congrArg (fun φ => φ f.2) (F.map_id y.base)).symm

variable (F)

/-- The nerve of the projection is a coCartesian fibration. -/
theorem isCoCartesianFibration_nerveMap_π : IsCoCartesianFibration (nerveMap (π F)) := by
  refine ⟨innerFibration_nerveMap (π F), fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = (π F).obj X := congrArg (fun s : ComposableArrows B 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ ((α, 1) : X ⟶ ⟨b⟩), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_mk₁ _⟩
  exact nerveMap_app_mk₁ (π F) _

/-! ### The fibres -/

/-- The inclusion of the monoid of labels at `b`. -/
def fibreIncl (b : B) : SingleObj (F.obj b) ⥤ MonoidElements F where
  obj _ := ⟨b⟩
  map m := (𝟙 b, m)
  map_id _ := rfl
  map_comp f g := Prod.ext (Category.comp_id _).symm
    (congrArg (fun φ => (show F.obj b from g) * φ f) (F.map_id b)).symm

theorem fibreIncl_obj_injective (b : B) : Function.Injective (fibreIncl F b).obj :=
  fun _ _ _ => rfl

instance (b : B) : (fibreIncl F b).Faithful where
  map_injective h := congrArg Prod.snd h

theorem fibreIncl_comp_π (b : B) : fibreIncl F b ⋙ π F = (Functor.const _).obj b :=
  rfl

theorem range_nerveMap_fibreIncl_le (b : B) :
    Subcomplex.range (nerveMap (fibreIncl F b)) ≤ fibre (nerveMap (π F)) (nerveEquiv.symm b) :=
  range_le_fibre _ _ _ ((congrArg nerveMap (fibreIncl_comp_π F b)).trans
    (nerveMap_const (J := SingleObj (F.obj b)) b))

/-- The nerve of the monoid of labels at `b`, as a category with one object, is the fibre over
`b`. -/
noncomputable def fibreIso (b : B) : nerve (SingleObj (F.obj b)) ≅
    (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{0}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fibreIncl F b)) (range_nerveMap_fibreIncl_le F b)) :=
    isIso_lift_nerveMap (fibreIncl F b) (fibreIncl_obj_injective F b) _ _
      (fun y hy => by
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
        obtain ⟨⟨X⟩, rfl⟩ := ComposableArrows.mk₀_surjective y
        obtain rfl : X = b := (congrArg (fun s : ComposableArrows B 0 => s.obj 0) hφ).symm
        exact ⟨ComposableArrows.mk₀ (SingleObj.star _), nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
        obtain ⟨⟨X⟩, ⟨Y⟩, ⟨f, m⟩, rfl⟩ := ComposableArrows.mk₁_surjective y
        have h1 : (nerve B).map ψ.op (nerveEquiv.symm b) = ComposableArrows.mk₁ (𝟙 b) :=
          (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve B).map φ.op (nerveEquiv.symm b))
            (Subsingleton.elim ψ (SimplexCategory.σ 0))).trans
              (congrArg Edge.edge (nerve.edgeMk_id b)).symm
        obtain ⟨(h₁ : b = X), (h₂ : b = Y), hf⟩ := (mk₁_eq_mk₁_iff _ _).1
          (h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (π F) _)))
        subst h₁
        subst h₂
        obtain rfl : f = 𝟙 b := (hf.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
        exact ⟨ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) m,
          nerveMap_app_mk₁ (fibreIncl F b) _⟩)
  asIso (Subcomplex.lift (nerveMap (fibreIncl F b)) (range_nerveMap_fibreIncl_le F b))

theorem fibreIso_hom_ι (b : B) : (fibreIso F b).hom ≫
    (fibre (nerveMap (π F)) (nerveEquiv.symm b)).ι = nerveMap (fibreIncl F b) :=
  rfl

/-! ### The functor of an arrow of the base -/

variable {b b' : B} (f : b ⟶ b')

/-- The map of labels of an arrow of the base, as a functor. -/
abbrev pushFunctor : SingleObj (F.obj b) ⥤ SingleObj (F.obj b') :=
  MonoidHom.toFunctor (F.map f).hom

/-- The arrows with trivial label over an arrow of the base, as a transformation. -/
def pushTransformation : fibreIncl F b ⟶ pushFunctor F f ⋙ fibreIncl F b' where
  app _ := (f, 1)
  naturality _ _ m := Prod.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
    ((one_mul _).trans ((congrArg ((F.map f).hom m * ·) (map_one (F.map (𝟙 b')).hom)).trans
      (mul_one _)).symm)

theorem transformationFunctor_pushTransformation_comp_π :
    transformationFunctor (pushTransformation F f) ⋙ π F =
      CategoryTheory.Prod.fst (Fin 2) _ ⋙ ComposableArrows.mk₁ f := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨g, m⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq (Category.comp_id (𝟙 b))
    · exact heq_of_eq (Category.comp_id f)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
    · exact heq_of_eq (Category.comp_id (𝟙 b'))

/-- The map of fibres of an arrow of the base. -/
noncomputable def pushMap :
    (fibre (nerveMap (π F)) (nerveEquiv.symm b) : SSet.{0}) ⟶
      fibre (nerveMap (π F)) (nerveEquiv.symm b') :=
  (fibreIso F b).inv ≫ nerveMap (pushFunctor F f) ≫ (fibreIso F b').hom

/-- It is a functor associated to the edge of that arrow. -/
theorem isAssociatedFunctor_pushMap :
    IsAssociatedFunctor (nerveMap (π F)) (nerve.edgeMk f) (pushMap F f) :=
  isAssociatedFunctor_of_transformation (π F) f (pushFunctor F f) (pushTransformation F f)
    (fibreIso F b) (fibreIso_hom_ι F b) (fibreIso F b') (fibreIso_hom_ι F b')
    (transformationFunctor_pushTransformation_comp_π F f) (fun _ => isCoCartesianEdge_mk₁ f)

/-! ### Segal's condition -/

/-- If labels at `b` are families of labels at the targets of arrows out of `b`, then the fibre over
`b` is the product of the fibres over these targets. -/
theorem isIso_pi_lift_pushMap {I : Type} {b : B} {c : I → B} (f : ∀ i, b ⟶ c i)
    (hf : Function.Bijective fun (m : F.obj b) i => F.map (f i) m) :
    IsIso (Pi.lift fun i => pushMap F (f i)) := by
  have hI := isIso_pi_lift_nerveMap_eval (fun i => SingleObj (F.obj (c i)))
  let G : SingleObj (F.obj b) ⥤ ∀ i, SingleObj (F.obj (c i)) := Functor.pi' fun i =>
    pushFunctor F (f i)
  have hM : IsIso (nerveMap G) := isIso_nerveMap_of_bijective _
    ⟨fun _ _ _ => rfl, fun _ => ⟨SingleObj.star _, rfl⟩⟩ fun _ _ => hf
  have h : (Pi.lift fun i => pushMap F (f i)) = (fibreIso F b).inv ≫
      (nerveMap G ≫ Pi.lift fun i => nerveMap (Pi.eval _ i)) ≫
        Limits.Pi.map fun i => (fibreIso F (c i)).hom := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    simp [pushMap]
    rfl
  rw [h]
  infer_instance

/-! ### Transformations -/

variable {F} {G : B ⥤ MonCat.{0}} (α : F ⟶ G)

/-- The functor of a transformation of functors to monoids. -/
def mapFunctor : MonoidElements F ⥤ MonoidElements G where
  obj x := ⟨x.base⟩
  map {_ y} f := (f.1, (α.app y.base).hom f.2)
  map_id _ := Prod.ext rfl (map_one _)
  map_comp {_ _ z} f g := Prod.ext rfl ((map_mul (α.app z.base).hom _ _).trans
    (congrArg ((α.app z.base).hom g.2 * ·)
      (congrArg (fun φ => φ f.2) (congrArg MonCat.Hom.hom (α.naturality g.1)))))

theorem map_map_eq {F : B ⥤ MonCat.{0}} {b b' : B} {f : b ⟶ b'} {g : b' ⟶ b} (h : g ≫ f = 𝟙 b')
    (m : F.obj b') : (F.map f).hom ((F.map g).hom m) = m :=
  (congrArg (fun φ => φ.hom m) (F.map_comp g f)).symm.trans
    ((congrArg (fun φ => (F.map φ).hom m) h).trans (congrArg (fun φ => φ.hom m) (F.map_id b')))

/-- An arrow over an isomorphism with an invertible label is an isomorphism. -/
theorem isIso_of_mul_eq_one {x y : MonoidElements F} (f : x ⟶ y) (g : y.base ⟶ x.base)
    (hg : f.1 ≫ g = 𝟙 _) (hg' : g ≫ f.1 = 𝟙 _) {m : F.obj y.base} (hm : m * f.2 = 1)
    (hm' : f.2 * m = 1) : IsIso f := by
  refine ⟨(g, (F.map g).hom m), Prod.ext hg ?_, Prod.ext hg' ?_⟩
  · show (F.map g).hom m * (F.map g).hom f.2 = 1
    rw [← map_mul, hm, map_one]
  · show f.2 * (F.map f.1).hom ((F.map g).hom m) = 1
    rw [map_map_eq hg', hm']

/-- A transformation that is onto with a multiplicative section at each object gives an
isofibration. -/
theorem isIsofibration_nerveMap_mapFunctor (σ : ∀ b, G.obj b →* F.obj b)
    (hσ : ∀ b m, (α.app b).hom (σ b m) = m) : IsIsofibration (nerveMap (mapFunctor α)) := by
  refine ⟨inferInstance, inferInstance, innerFibration_nerveMap _, fun x y f hf => ?_⟩
  obtain ⟨⟨b⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨⟨b'⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨w, hfw⟩ : ∃ w : (⟨b⟩ : MonoidElements G) ⟶ ⟨b'⟩, f.edge = ComposableArrows.mk₁ w := by
    refine ⟨nerve.homEquiv (Edge.mk f.edge (f.src_eq.trans (ComposableArrows.ext₀ rfl))
      f.tgt_eq : (nerve _).Edge (nerveEquiv.symm _) (nerveEquiv.symm _)), ?_⟩
    exact (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _)).symm
  have : IsIso w := by
    have := (nerve.nonempty_invStruct_iff f).1 hf
    rwa [hfw] at this
  obtain ⟨⟨w', m⟩, hid, hid'⟩ := this
  have h₁ : w.1 ≫ w' = 𝟙 b := congrArg Prod.fst hid
  have h₂ : w' ≫ w.1 = 𝟙 b' := congrArg Prod.fst hid'
  have h₃ : m * (G.map w').hom w.2 = 1 := congrArg Prod.snd hid
  have h₄ : w.2 * (G.map w.1).hom m = 1 := congrArg Prod.snd hid'
  have h₅ : (G.map w.1).hom ((G.map w').hom w.2) = w.2 := map_map_eq h₂ w.2
  have h₆ : (G.map w.1).hom m * w.2 = 1 := by
    conv_lhs => rw [← h₅]
    rw [← map_mul, h₃, map_one]
  let e : (⟨b⟩ : MonoidElements F) ⟶ ⟨b'⟩ := (w.1, σ b' w.2)
  have : IsIso e := isIso_of_mul_eq_one e w' h₁ h₂ (m := σ b' ((G.map w.1).hom m))
    ((map_mul (σ b') _ _).symm.trans ((congrArg (σ b') h₆).trans (map_one _)))
    ((map_mul (σ b') _ _).symm.trans ((congrArg (σ b') h₄).trans (map_one _)))
  refine ⟨nerveEquiv.symm ⟨b'⟩, nerve.edgeMk e, nerve.nonempty_invStruct_edgeMk e, ?_⟩
  rw [hfw]
  exact (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (Prod.ext rfl (hσ _ _)))

/-- If labels at `b` are pairs of their images under the transformation and along an arrow out of
`b`, then the fibre over `b` is the product of the two fibres. -/
theorem isIso_lift_fibreMap_pushMap {b b' : B} (f : b ⟶ b')
    (hf : Function.Bijective fun m : F.obj b => ((α.app b).hom m, (F.map f).hom m)) :
    IsIso (lift (fibreMap (p := nerveMap (π F)) (q := nerveMap (π G)) (nerveMap (mapFunctor α)) rfl
      (nerveEquiv.symm b)) (pushMap F f)) := by
  let S : SingleObj (F.obj b) ⥤ SingleObj (G.obj b) × SingleObj (F.obj b') :=
    Functor.prod' (MonoidHom.toFunctor (α.app b).hom) (pushFunctor F f)
  have h1 : IsIso (nerveMap S) := isIso_nerveMap_of_bijective _
    ⟨fun _ _ _ => rfl, fun _ => ⟨SingleObj.star _, rfl⟩⟩ fun _ _ => hf
  have key : (fibreIso F b).hom ≫ lift (fibreMap (p := nerveMap (π F)) (q := nerveMap (π G))
        (nerveMap (mapFunctor α)) rfl (nerveEquiv.symm b)) (pushMap F f) =
      nerveMap S ≫ (nerveProdIso _ _).hom ≫ ((fibreIso G b).hom ⊗ₘ (fibreIso F b').hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (Subcomplex.ι _)).1 ?_
      simp only [Category.assoc, lift_fst]
      rfl
    · simp only [Category.assoc, lift_snd, pushMap, Iso.hom_inv_id_assoc]
      rfl
  have h3 : IsIso ((fibreIso F b).hom ≫ lift (fibreMap (p := nerveMap (π F)) (q := nerveMap (π G))
      (nerveMap (mapFunctor α)) rfl (nerveEquiv.symm b)) (pushMap F f)) := by
    rw [key]
    infer_instance
  exact IsIso.of_isIso_comp_left (fibreIso F b).hom _

end MonoidElements

end InfinityCat
