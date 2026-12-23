/-
The central endomorphisms of weakly equivalent linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Generates
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Image
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Summand

/-!
# Central endomorphisms and weak equivalences

A family of 2-morphisms between central endomorphisms commutes with all half-braidings if it does
so at a generating family of objects. Hence a weak equivalence of linear Gray categories over `E`
carries the central endomorphisms of its source to those of its target: if the former are the
values of the central functor from `E`, then so are the latter.

## Main results

* `FurtherProofs.MultifusionClassification.CentralEnd.comm_of_generates`: generating objects.
* `FurtherProofs.MultifusionClassification.isEquivalence_lift_of_isWeakEquivalence`: the central
  functor of the target.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- 2-morphisms out of a 1-morphism to a condensate of sums of objects agree if they do after
whiskering with the 1-morphisms to these objects. -/
theorem eq_of_isCondensate {B : LinearTwoCat.{w, u} k} {α : Sort*} {p : α → B} {x y : B}
    (hy : B.IsCondensate p y) {u v : x ⟶ y} {θ η : u ⟶ v}
    (h : ∀ (a : α) (f : y ⟶ p a), θ ▷ f = η ▷ f) : θ = η := by
  obtain ⟨n, a, f, g, s, r, hs⟩ := hy
  have := locallyPreadditive B
  have e (θ : u ⟶ v) : θ = ∑ t, (postcompUnit (s t) x).app u ≫ (θ ▷ f t) ▷ g t ≫
      (postcompCounit (r t) x).app v := by
    have e' (t : Fin n) : (postcompUnit (s t) x).app u ≫ (θ ▷ f t) ▷ g t ≫
        (postcompCounit (r t) x).app v =
          (postcompUnit (s t) x ≫ postcompCounit (r t) x).app u ≫ θ :=
      (congrArg (_ ≫ ·) ((postcompCounit (r t) x).naturality θ)).trans (Category.assoc _ _ _).symm
    simp only [e', ← Preadditive.sum_comp, ← NatTrans.app_sum, sum_postcompUnit hs]
    simp
  rw [e θ, e η]
  simp only [h]

variable {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j : ι}

/-- A weak equivalence is an equivalence on the endomorphisms of the units. -/
theorem isEquivalence_endMap {Φ : D ⟶ D'} (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) (i : ι) :
    (Φ.endMap i).IsEquivalence := by
  have := hΦ.isEquivalence i i (D.unit i) (D.unit i)
  have (a b : D'.hom i i) (h : a = b) : (castEnd h).IsEquivalence := by
    subst h; exact inferInstanceAs (𝟭 _).IsEquivalence
  have := this _ _ (Φ.obj_unit i)
  exact inferInstanceAs (_ ⋙ castEnd _).IsEquivalence

namespace CentralEnd

/-- Families that commute with the half-braidings at generating objects commute with them. -/
theorem comm_of_generates {z z' : D.CentralEnd} (m : ∀ i, z.app i ⟶ z'.app i) {α : Sort*}
    {p : α → D.hom i j} (hp : (D.hom i j).Generates p)
    (h : ∀ a, (D.actRight (p a)).map (m i) ≫ (z'.halfBraiding (p a)).hom =
      (z.halfBraiding (p a)).hom ≫ (D.actLeft (p a)).map (m j)) (x : D.hom i j) :
    (D.actRight x).map (m i) ≫ (z'.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map (m j) := by
  refine eq_of_isCondensate (hp x) fun a f => ?_
  have h₁ : _ ≫ _ = _ ≫ _ := legsComm_swapRight D (m i) f
  have h₂ : _ ≫ _ = _ ≫ _ := legsComm_swapLeft D (m j) f
  rw [← cancel_mono (D.swapLeft (z'.app j) f).hom, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc, z'.natural, h₂, reassoc_of% h₁, ← whiskerLeft_comp, h,
    whiskerLeft_comp, reassoc_of% z.natural f]

section

variable {Φ : D ⟶ D'} (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) (z : D'.CentralEnd)
  {w : ∀ i, D.EndUnit i} (q : ∀ i, (Φ.endMap i).obj (w i) ≅ z.app i)

/-- Endomorphisms of the units of the source of a weak equivalence are central if their images are
isomorphic to the components of a central endomorphism of the target. -/
noncomputable def pullAlong : D.CentralEnd :=
  have := hΦ.isEquivalence
  pull Φ w (ofCover (fun _ : Unit => z) (fun _ i => (q i).inv) (fun _ i => (q i).hom)
    (fun i => by simp) (fun {i j} x => (D'.actRight x).mapIso (q i) ≪≫ z.halfBraiding x ≪≫
      (D'.actLeft x).mapIso (q j).symm) fun _ {i j} x => by
        simp [← Functor.map_comp_assoc]) fun _ => rfl

/-- The given central endomorphism is its image. -/
theorem isImage_pullAlong : IsImage Φ (pullAlong hΦ z q) z q := fun {i j} x => by
  have := hΦ.isEquivalence
  let R := D'.actRight (Φ.obj i j x)
  let L := D'.actLeft (Φ.obj i j x)
  have hR := Functor.congr_obj (Φ.actRight_comp_fn x) (w i)
  have hL := Functor.congr_obj (Φ.actLeft_comp_fn x) (w j)
  refine (congrArg (· ≫ _) (((Φ.fn i j).map x x).map_preimage _)).trans ?_
  change (eqToHom hR ≫ (R.map (q i).hom ≫ (z.halfBraiding _).hom ≫ L.map (q j).inv) ≫
    eqToHom hL.symm) ≫ eqToHom hL ≫ L.map (q j).hom = eqToHom hR ≫ R.map (q i).hom ≫ _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← L.map_comp, Iso.inv_hom_id, L.map_id, Category.comp_id]

end

/-- Every central endomorphism of the target of a weak equivalence is an image. -/
theorem exists_isImage {Φ : D ⟶ D'} (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ)
    (z : D'.CentralEnd) :
    ∃ (w : D.CentralEnd) (q : ∀ i, (Φ.endMap i).obj (w.app i) ≅ z.app i), IsImage Φ w z q := by
  have := isEquivalence_endMap hΦ
  exact ⟨_, _, isImage_pullAlong hΦ z fun i => (Φ.endMap i).objObjPreimageIso (z.app i)⟩

end CentralEnd

/-- **The central functor of the target of a weak equivalence is an equivalence to the central
endomorphisms if that of the source is one.** -/
theorem isEquivalence_lift_of_isWeakEquivalence {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E}
    (Φ : X ⟶ Y) (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor)
    (h : X.central.lift.IsEquivalence) : Y.central.lift.IsEquivalence := by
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
      essSurj := ⟨fun z => ?_⟩ }
  · refine X.central.lift.map_injective (CentralEnd.hom_ext fun i =>
      (Φ.functor.endMap i).map_injective ?_)
    exact (cancel_mono (c e' i).hom).1 ((hmap a i).trans ((congrArg
      (fun t : Y.central.obj e ⟶ Y.central.obj e' => (c e i).hom ≫ t.app i) hab).trans
        (hmap b i).symm))
  · let n i := (Φ.functor.endMap i).preimage (((c e i).hom ≫ m.app i) ≫ (c e' i).inv)
    have hn i : (Φ.functor.endMap i).map (n i) ≫ (c e' i).hom = (c e i).hom ≫ m.app i :=
      (Iso.eq_comp_inv _).1 ((Φ.functor.endMap i).map_preimage _)
    let n' : X.central.obj e ⟶ X.central.obj e' :=
      { app := n
        comm := fun {i j} x => (CentralEnd.comm_iff (hc e) (hc e') hn x).2 (m.comm _) }
    refine ⟨X.central.lift.preimage n', CentralEnd.hom_ext fun i => ?_⟩
    refine (cancel_epi (c e i).hom).1 ((hmap (X.central.lift.preimage n') i).symm.trans
      (Eq.trans ?_ (hn i)))
    exact congrArg (fun t : X.central.obj e ⟶ X.central.obj e' =>
      (Φ.functor.endMap i).map (t.app i) ≫ (c e' i).hom) (X.central.lift.map_preimage n')
  · obtain ⟨w, q, hq⟩ := CentralEnd.exists_isImage hΦ z
    let e := X.central.lift.objPreimage w
    let r : X.central.obj e ≅ w := X.central.lift.objObjPreimageIso w
    let s (i : ι) : (Y.central.obj e).app i ≅ z.app i := (c e i).symm ≪≫
      (Φ.functor.endMap i).mapIso ((LinearGrayCat.CentralEnd.eval i).mapIso r) ≪≫ q i
    have hs (i : ι) : (Φ.functor.endMap i).map (r.hom.app i) ≫ (q i).hom =
        (c e i).hom ≫ (s i).hom := ((c e i).hom_inv_id_assoc _).symm
    exact ⟨e, ⟨CentralEnd.isoMk s fun {i j} => CentralEnd.comm_of_generates (fun i => (s i).hom)
      (hΦ.generates i j) fun x => (CentralEnd.comm_iff (m := fun i => (s i).hom) (hc e) hq hs x).1
        (r.hom.comm x)⟩⟩

end FurtherProofs.MultifusionClassification
