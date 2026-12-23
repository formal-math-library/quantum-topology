import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.OrderedElementsLift

/-!
# Maps of ordered elements and their fibres

A lax family of monotone maps `α b : F b → G b` gives a functor between the categories of ordered
elements over the base; on the fibre over `b` it is the nerve of `α b`.  A functor between fibres
that is associated to a morphism is the push-forward along it.

## Main results

* `InfinityCat.OrderedElements.mapLax` and its fibre maps.
* `InfinityCat.OrderedElements.eq_pushMap`: uniqueness of associated functors.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.OrderedElements

variable {B : Type} [Category.{0} B] {F G : B ⥤ PartOrd.{0}}
  (α : ∀ b, F.obj b →o G.obj b)
  (hα : ∀ {b b' : B} (f : b ⟶ b') (x : F.obj b), G.map f (α b x) ≤ α b' (F.map f x))

/-- The functor of ordered elements of a lax family of monotone maps. -/
def mapLax : OrderedElements F ⥤ OrderedElements G where
  obj x := ⟨x.base, α x.base x.val⟩
  map {x y} f := ⟨f.1, (hα f.1 x.val).trans ((α y.base).monotone f.2)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- A lax family acts over the base. -/
theorem nerveMap_mapLax_comp_π :
    nerveMap (mapLax α hα) ≫ nerveMap (π G) = nerveMap (π F) :=
  (nerveMap_comp' (mapLax α hα) (π G)).symm

/-- The functor on the elements over `b` of a monotone map. -/
def mapFibre (b : B) : Fibre F b ⥤ Fibre G b where
  obj x := ⟨α b x.val⟩
  map h := ⟨(α b).monotone h.down⟩

/-- On fibres a lax family is its monotone map at that object. -/
theorem fibreIso_hom_fibreMap_mapLax (b : B) :
    (fibreIso F b).hom ≫
        fibreMap (nerveMap (mapLax α hα)) (nerveMap_mapLax_comp_π α hα) (nerveEquiv.symm b) =
      nerveMap (mapFibre α b) ≫ (fibreIso G b).hom := by
  rw [← cancel_mono (fibre (nerveMap (π G)) (nerveEquiv.symm b)).ι]
  simp only [Category.assoc, fibreMap, Subcomplex.lift_ι]
  rw [fibreIso_hom_ι, ← Category.assoc, fibreIso_hom_ι, ← nerveMap_comp', ← nerveMap_comp']
  exact congrArg nerveMap (functor_ext G
    (CategoryTheory.Functor.ext (fun _ => rfl) fun x y h =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm) fun _ => rfl)

/-- The elements over `b` are the partial order at `b`. -/
noncomputable def fibreValIso (G : B ⥤ PartOrd.{0}) (b : B) :
    nerve (G.obj b) ≅ nerve (Fibre G b) :=
  let Φ : G.obj b ⥤ Fibre G b := { obj := fun x => ⟨x⟩, map := fun h => ⟨leOfHom h⟩ }
  let Ψ : Fibre G b ⥤ G.obj b := { obj := fun x => x.val, map := fun h => homOfLE h.down }
  { hom := nerveMap Φ
    inv := nerveMap Ψ
    hom_inv_id := by
      rw [← nerveMap_comp', show Φ ⋙ Ψ = 𝟭 _ from rfl]
      rfl
    inv_hom_id := by
      rw [← nerveMap_comp', show Ψ ⋙ Φ = 𝟭 _ from rfl]
      rfl }

/-- Through the elements over `b` the functor of a monotone map is the map of nerves. -/
theorem fibreValIso_hom_mapFibre (b : B) :
    (fibreValIso F b).hom ≫ nerveMap (mapFibre α b) =
      nerveMap (α b).monotone.functor ≫ (fibreValIso G b).hom :=
  rfl

/-- Through the elements over two objects the push-forward is the map of nerves. -/
theorem fibreValIso_hom_pushFunctor {b b' : B} (f : b ⟶ b') :
    (fibreValIso G b).hom ≫ nerveMap (pushFunctor G f) =
      nerveMap (G.map f).hom.monotone.functor ≫ (fibreValIso G b').hom :=
  rfl

/-- The map of fibres of a morphism preserves filtered colimits exactly when the monotone map
does. -/
theorem preservesFilteredColimits_pushMap_iff {b b' : B} (f : b ⟶ b') :
    PreservesFilteredColimits.{w} (pushMap G f) ↔
      PreservesFilteredColimits.{w} (nerveMap (G.map f).hom.monotone.functor) := by
  have e : pushMap G f = ((fibreValIso G b) ≪≫ fibreIso G b).symm.hom ≫
      nerveMap (G.map f).hom.monotone.functor ≫ (fibreValIso G b' ≪≫ fibreIso G b').hom := by
    rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.trans_hom, Iso.trans_hom, pushMap, Category.assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, fibreValIso_hom_pushFunctor, Category.assoc]
  refine ⟨fun h => ?_, fun h => e ▸ h.iso_comp_iso _ _⟩
  have := h.iso_comp_iso (fibreValIso G b ≪≫ fibreIso G b) (fibreValIso G b' ≪≫ fibreIso G b').symm
  rw [e] at this
  simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    Category.comp_id] using this

/-- Functors between categories of elements over an object are equal when they agree on
objects. -/
theorem fibre_functor_ext {J : Type} [Category.{0} J] {b : B} {Φ Ψ : J ⥤ Fibre G b}
    (h : ∀ j, Φ.obj j = Ψ.obj j) : Φ = Ψ :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- A functor associated to the edge of a morphism is the push-forward along it. -/
theorem eq_pushMap {b b' : B} (f : b ⟶ b')
    {T : (fibre (nerveMap (π G)) (nerveEquiv.symm b) : SSet.{0}) ⟶
      fibre (nerveMap (π G)) (nerveEquiv.symm b')}
    (hT : IsAssociatedFunctor (nerveMap (π G)) (nerve.edgeMk f) T) : T = pushMap G f := by
  obtain ⟨Φ, ⟨e⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor (π G) f (pushFunctor G f)
    (pushTransformation G f) (fibreIso G b) (fibreIso_hom_ι G b) (fibreIso G b')
    (fibreIso_hom_ι G b') (transformationFunctor_pushTransformation_comp_π G f)
    (fun _ => (isCoCartesianEdge_iff G _).2 rfl) hT
  rw [fibre_functor_ext (Φ := Φ) (Ψ := pushFunctor G f) fun j =>
    Fibre.ext (le_antisymm (e.hom.app j).down (e.inv.app j).down)]
  rfl

/-- The transition functors preserve filtered colimits when the maps of elements do. -/
theorem preservesFilteredColimits_of_isAssociatedFunctor
    (hG : ∀ {b b' : B} (f : b ⟶ b'),
      PreservesFilteredColimits.{w} (nerveMap (G.map f).hom.monotone.functor))
    {s t : (nerve B) _⦋0⦌} (f : Edge s t)
    (T : (fibre (nerveMap (π G)) s : SSet.{0}) ⟶ fibre (nerveMap (π G)) t)
    (hT : IsAssociatedFunctor (nerveMap (π G)) f T) : PreservesFilteredColimits.{w} T := by
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨φ, rfl⟩ : ∃ φ : b ⟶ b', nerve.edgeMk φ = f :=
    ⟨nerve.homEquiv f, nerve.homEquiv.symm_apply_apply f⟩
  rw [eq_pushMap _ hT]
  exact (preservesFilteredColimits_pushMap_iff φ).2 (hG φ)

/-- Fibrewise Ind-completion for ordered elements follows from that of the monotone maps. -/
theorem isIndCompletion_fibreMap (b : B)
    (h : IsIndCompletion.{w} (nerveMap (α b).monotone.functor)) :
    IsIndCompletion.{w}
      (fibreMap (nerveMap (mapLax α hα)) (nerveMap_mapLax_comp_π α hα) (nerveEquiv.symm b)) :=
  (h.of_iso (fibreValIso F b) (fibreValIso G b) (fibreValIso_hom_mapFibre α b)).of_iso
    (fibreIso F b) (fibreIso G b) (fibreIso_hom_fibreMap_mapLax α hα b)

end InfinityCat.OrderedElements
