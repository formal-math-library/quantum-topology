import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.FamilyColimitFinal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OrderedElements
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Colimits of diagrams of partial orders in `Pr^L`

A diagram of partial orders whose nerves are presentable and whose maps preserve colimits is a
family over the nerve of its shape.  If the shape has a terminal object, the value there is a
colimit of the family in `Pr^L`, with the maps of the diagram as the cocone.

## Main results

* `InfinityCat.OrderedElements.isFamilyColimit_toTerminal`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.OrderedElements

variable {B : Type u} [Category.{0} B] (F : B ⥤ PartOrd.{u}) {t : B} (ht : IsTerminal t)

/-- The maps of the diagram to the value at a terminal object. -/
def toTerminal : OrderedElements F ⥤ Fibre F t where
  obj x := ⟨F.map (ht.from x.base) x.val⟩
  map {x y} f := ⟨by
    have h := (F.map (ht.from y.base)).hom.monotone f.2
    refine le_trans (le_of_eq ?_) h
    change _ = F.map (ht.from y.base) (F.map f.1 x.val)
    rw [map_map_apply, ht.hom_ext (f.1 ≫ ht.from y.base) (ht.from x.base)]⟩

/-- Every element is below its image in the value at a terminal object. -/
def transTerminal : 𝟭 (OrderedElements F) ⟶ toTerminal F ht ⋙ fibreIncl F t where
  app x := ⟨ht.from x.base, le_rfl⟩
  naturality _ _ _ := Subtype.ext (ht.hom_ext _ _)

/-- **The colimit of a diagram of partial orders** whose shape has a terminal object. -/
theorem isFamilyColimit_toTerminal (hF : ∀ b, IsPresentable.{w} (nerve (Fibre F b)))
    (hmap : ∀ ⦃b b' : B⦄ (f : b ⟶ b'),
      SSet.PreservesSmallColimits.{w} (nerveMap (pushFunctor F f))) :
    IsFamilyColimit.{w} (nerveMap (π F)) (nerveMap (toTerminal F ht)) := by
  have hp := isCoCartesianFibration_nerveMap_π F
  have hiso : ∀ {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f], SSet.PreservesSmallColimits.{w} f :=
    fun f _ _ _ _ _ hc => mapsToColimit_of_isIso f hc
  have hfib : ∀ s : (nerve B) _⦋0⦌, ∃ _ : (fibre (nerveMap (π F)) s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre (nerveMap (π F)) s : SSet.{u}) := fun s => by
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
    have := quasicategory_of_iso (fibreIso F b)
    exact ⟨this, (isEquivalence_of_isIso (fibreIso F b).hom).isPresentable_iff.1 (hF b)⟩
  have hpush : ∀ {b b' : B} (f : b ⟶ b'), SSet.PreservesSmallColimits.{w} (pushMap F f) :=
    fun f => PresentableObj.preservesSmallColimits_comp (hiso _)
      (PresentableObj.preservesSmallColimits_comp (hmap f) (hiso _))
  refine isFamilyColimit_of_homotopy hp hfib (fun s s' f T hT => ?_) ⟨inferInstance, hF t⟩
    (i := (fibreIso F t).hom) (hiso _) (h := nerveHomotopy (transTerminal F ht))
    (ι₀_nerveHomotopy _) ?_ (fun x => ?_) ?_ ⟨fun s => ?_, fun e he => ?_⟩
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective s'
    obtain ⟨f', rfl⟩ := nerve.edgeMk_surjective f
    obtain ⟨hq, hb⟩ := hfib (nerveEquiv.symm b)
    obtain ⟨hq', hb'⟩ := hfib (nerveEquiv.symm b')
    exact preservesSmallColimits_of_areNaturallyEquivalent (fun K hK => hb'.hasColimitsOfShape hK)
      (hpush f') ((isAssociatedFunctor_pushMap F f').areNaturallyEquivalent hp rfl hT)
  · rw [fibreIso_hom_ι]
    exact ι₁_nerveHomotopy _
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    rw [component_nerveHomotopy]
    exact (isCoCartesianEdge_iff F _).2 rfl
  · rw [← Category.assoc, fibreIso_hom_ι]
    refine nerve_hom_ext_of_isThin fun k => ComposableArrows.ext₀ (Fibre.ext ?_)
    change F.map (ht.from t) (k.obj 0).val = (k.obj 0).val
    rw [ht.from_self, F.map_id]
    rfl
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
    have e : (fibre (nerveMap (π F)) (nerveEquiv.symm b)).ι ≫ nerveMap (toTerminal F ht) =
        (fibreIso F b).inv ≫ nerveMap (pushFunctor F (ht.from b)) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, fibreIso_hom_ι]
      rfl
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (hiso _) (hmap _)
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf := (isCoCartesianEdge_iff F f).1 he
    have h : (toTerminal F ht).obj x = (toTerminal F ht).obj y := Fibre.ext (by
      change F.map (ht.from x.base) x.val = F.map (ht.from y.base) y.val
      rw [← hf, map_map_apply, ht.hom_ext (f.1 ≫ ht.from y.base) (ht.from x.base)])
    have : IsIso ((toTerminal F ht).map f) :=
      ⟨eqToHom h.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have hI := isInvertibleEdge_nerve_mk₁ ((toTerminal F ht).map f)
    rw [← nerveMap_app_mk₁] at hI
    obtain ⟨I⟩ := hI
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat.OrderedElements
