/-
Central endomorphisms of the source of a weak equivalence.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Extended
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence

/-!
# Central endomorphisms of the source of a weak equivalence

The values of a weak equivalence of linear Gray categories generate its target, so that every
central endomorphism of the source has an image. Hence the central functor from `E` to the source is
an equivalence to the central endomorphisms as soon as that to the target is one.

## Main results

* `FurtherProofs.MultifusionClassification.isAdditivelyDense_of_isWeakEquivalence`: weak
  equivalences are additively dense.
* `FurtherProofs.MultifusionClassification.isEquivalence_lift_of_target`: the central functor of
  the source.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'}

/-- Weak equivalences are additively dense. -/
theorem isAdditivelyDense_of_isWeakEquivalence (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) :
    IsAdditivelyDense Φ where
  exists_sum {i j x y} h := by
    have := hΦ.isEquivalence i j x y
    let r := ((Φ.fn i j).map x y).objObjPreimageIso h
    exact ⟨1, fun _ => _, fun _ => r.inv, fun _ => r.hom, (Fin.sum_univ_one _).trans r.inv_hom_id⟩
  generates := hΦ.generates

/-- **The central functor of the source of a weak equivalence is an equivalence to the central
endomorphisms if that of the target is one.** -/
theorem isEquivalence_lift_of_target {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E}
    (Φ : X ⟶ Y) (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor)
    (h : Y.central.lift.IsEquivalence) : X.central.lift.IsEquivalence := by
  have := isEquivalence_endMap hΦ
  have := hΦ.isEquivalence
  let c (e : E) (i : ι) := (Φ.compat.iso i).app e
  have hc (e : E) : CentralEnd.IsImage Φ.functor (X.central.obj e) (Y.central.obj e) (c e) :=
    fun {_ _} x => Φ.compat.halfBraiding e x
  have hmap {e e' : E} (a : e ⟶ e') (i : ι) :
      (Φ.functor.endMap i).map ((X.central.fn i).map a) ≫ (c e' i).hom =
        (c e i).hom ≫ (Y.central.fn i).map a := (Φ.compat.iso i).hom.naturality a
  refine
    { faithful := ⟨fun {e e'} a b hab => ?_⟩
      full := ⟨fun {e e'} m => ?_⟩
      essSurj := ⟨fun w => ?_⟩ }
  · refine Y.central.lift.map_injective (CentralEnd.hom_ext fun i => (cancel_epi (c e i).hom).1 ?_)
    exact (hmap a i).symm.trans ((congrArg (fun t : X.central.obj e ⟶ X.central.obj e' =>
      (Φ.functor.endMap i).map (t.app i) ≫ (c e' i).hom) hab).trans (hmap b i))
  · let n i := (c e i).inv ≫ (Φ.functor.endMap i).map (m.app i) ≫ (c e' i).hom
    have hn i : (Φ.functor.endMap i).map (m.app i) ≫ (c e' i).hom = (c e i).hom ≫ n i :=
      ((c e i).hom_inv_id_assoc _).symm
    let n' : Y.central.obj e ⟶ Y.central.obj e' :=
      { app := n
        comm := fun {i j} => CentralEnd.comm_of_generates (z := Y.central.obj e)
          (z' := Y.central.obj e') n (hΦ.generates i j) fun x =>
            (CentralEnd.comm_iff (@hc e) (@hc e') hn x).1 (m.comm x) }
    refine ⟨Y.central.lift.preimage n', CentralEnd.hom_ext fun i =>
      (Φ.functor.endMap i).map_injective ((cancel_mono (c e' i).hom).1 ?_)⟩
    refine (hmap (Y.central.lift.preimage n') i).trans (Eq.trans ?_ (hn i).symm)
    exact congrArg (fun t : Y.central.obj e ⟶ Y.central.obj e' => (c e i).hom ≫ t.app i)
      (Y.central.lift.map_preimage n')
  · let z := CentralEnd.push ((isAdditivelyDense_of_isWeakEquivalence hΦ).hasImage w)
    let e := Y.central.lift.objPreimage z
    let r : Y.central.obj e ≅ z := Y.central.lift.objObjPreimageIso z
    let s (i : ι) : (X.central.obj e).app i ≅ w.app i := (Φ.functor.endMap i).preimageIso
      (c e i ≪≫ (LinearGrayCat.CentralEnd.eval i).mapIso r)
    have hs (i : ι) : (Φ.functor.endMap i).map (s i).hom ≫ 𝟙 _ = (c e i).hom ≫ r.hom.app i :=
      (Category.comp_id _).trans ((Φ.functor.endMap i).map_preimage _)
    exact ⟨e, ⟨CentralEnd.isoMk s fun {i j} x =>
      (CentralEnd.comm_iff (hc e) (CentralEnd.isImage_push _) hs x).2 (r.hom.comm _)⟩⟩

end FurtherProofs.MultifusionClassification
