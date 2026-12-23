/-
Weak equivalences of linear Gray categories reflect Morita contexts.
-/
import Canon.Lemmas.BraidedDualizability.AdjointCorrector
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Reach
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence
import Canon.Lemmas.ShortProofs.HigherFusion.WittInvertible
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# Morita contexts are reflected by weak equivalences

## Main results

* `FurtherProofs.MultifusionClassification.hasAdjoints_of_map`: strict 2-functors that are
  equivalences on 1-morphisms reflect adjoints.
* `FurtherProofs.MultifusionClassification.InvertibleContext.of_isWeakEquivalence`: the source of
  a weak equivalence to a Morita context is a Morita context if its objects have duals.
* `FurtherProofs.MultifusionClassification.InvertibleContext.of_isWeakEquivalence_source`: the
  target of a weak equivalence from a Morita context is a Morita context if it is locally finite
  semisimple with adjoints and duals.
-/

universe w u

open CategoryTheory Bicategory HigherFusion TensorCat Limits
open BraidedDualizability.ThreeCells (nonempty_adjunction_of_iso_left
  nonempty_adjunction_of_iso_right)
open LinearGrayCat.Functor (IsWeakEquivalence)
open ShortProofs.HigherFusion (InvertibleContext)
open ShortProofs.HigherFusion.WittInvertible (detectedBy_of_generates generates_unit)
open ShortProofs.WeakEquivalence (toPseudofunctor)

namespace FurtherProofs.MultifusionClassification

/-- Strict 2-functors that are equivalences on 1-morphisms reflect adjoints. -/
theorem hasAdjoints_of_map {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C}
    (Φ : LinearTwoFun B C F) (hΦ : ∀ x y, (Φ.map x y).IsEquivalence) {x y : B} {f : x ⟶ y}
    (hf : HasAdjoints ((Φ.map x y).obj f)) : HasAdjoints f := by
  obtain ⟨⟨g₁, ⟨a₁⟩⟩, g₂, ⟨a₂⟩⟩ := hf
  have h (x y) : ((toPseudofunctor Φ).mapFunctor x y).IsEquivalence := hΦ x y
  have := h x x
  have := h x y
  have := h y x
  have := h y y
  obtain ⟨b₁⟩ := nonempty_adjunction_of_iso_right a₁ ((Φ.map y x).objObjPreimageIso g₁).symm
  obtain ⟨b₂⟩ := nonempty_adjunction_of_iso_left a₂ ((Φ.map y x).objObjPreimageIso g₂).symm
  obtain ⟨c₁, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map (toPseudofunctor Φ) (f := f)
    (g := (Φ.map y x).objPreimage g₁) b₁
  obtain ⟨c₂, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map (toPseudofunctor Φ)
    (f := (Φ.map y x).objPreimage g₂) (g := f) b₂
  exact ⟨⟨_, ⟨c₁⟩⟩, _, ⟨c₂⟩⟩

/-- The image of a 1-morphism under a strict 2-functor that is an equivalence on 1-morphisms is zero
only if the 1-morphism is. -/
theorem isZero_of_isZero_map {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C}
    (Φ : LinearTwoFun B C F) {x y : B} [(Φ.map x y).Faithful] {f : x ⟶ y}
    (hf : IsZero ((Φ.map x y).obj f)) : IsZero f := by
  have := (Φ.linear x y).1
  rw [IsZero.iff_id_eq_zero]
  refine (Φ.map x y).map_injective ?_
  exact hf.eq_of_src _ _

variable {k : Type u} [Field k] {n : ℕ}
  {X Y : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}

/-- The source of a weak equivalence to a Morita context is one if its objects have duals. -/
theorem InvertibleContext.of_isWeakEquivalence (hY : InvertibleContext k Y) (Φ : X ⟶ Y)
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.functor) (hX : X.toGrayCat.HasDuals) :
    InvertibleContext k X where
  isFiniteSemisimple i j x y := by
    have := hΦ.isEquivalence i j x y
    obtain ⟨h₁, h₂⟩ := (Φ.functor.fn i j).linear x y
    let e := ((Φ.functor.fn i j).map x y).asEquivalence
    have : e.functor.Additive := h₁
    have : e.functor.Linear k := h₂
    exact isFiniteSemisimple_of_isEquivalence e.inverse (hY.isFiniteSemisimple _ _ _ _)
  hasAdjoints {i j x y} f := hasAdjoints_of_map (Φ.functor.fn i j) (hΦ.isEquivalence i j)
    (hY.hasAdjoints _)
  hasDuals := hX
  isFusion i := by
    obtain ⟨_, _⟩ := (Φ.functor.fn i i).linear (X.toGrayCat.unit i) (X.toGrayCat.unit i)
    have := isEquivalence_endMap hΦ i
    exact (IsTensorEquivalent.isFusion_iff ⟨Φ.functor.endMap i, inferInstance,
      ⟨inferInstanceAs (_ ⋙ LinearTwoCat.castEnd _).Additive,
        inferInstanceAs ((_ ⋙ LinearTwoCat.castEnd _).Linear k), inferInstance, inferInstance,
        inferInstance⟩, this⟩).2 (hY.isFusion i)
  mugerCenter_eq i := by
    have := isEquivalence_endMap hΦ i
    obtain ⟨h₁, h₂, h₃⟩ := hY.mugerCenter_eq i
    let e : X.central.fn i ⋙ Φ.functor.endMap i ≅ Y.central.fn i := Φ.compat.iso i
    have h₄ : (X.central.fn i).Faithful := .of_comp_iso e
    have h₅ : (X.central.fn i).Full := .of_comp_faithful_iso e
    refine ⟨h₅, h₄, ?_⟩
    ext z
    refine Iff.trans ⟨fun ⟨a, ⟨f⟩⟩ => ?_, fun ⟨a, ⟨f⟩⟩ => ?_⟩ ((congrFun h₃ _).to_iff.trans
      ⟨mugerCenter_of_map (Φ.functor.endMap i), mugerCenter_map_of_essSurj (Φ.functor.endMap i)⟩)
    · exact ⟨a, ⟨e.symm.app a ≪≫ (Φ.functor.endMap i).mapIso f⟩⟩
    · exact ⟨a, ⟨(Φ.functor.endMap i).preimageIso (e.app a ≪≫ f)⟩⟩
  detectedByUnit i := by
    intro y' y h H
    have := hΦ.isEquivalence i i
    refine isZero_of_isZero_map (Φ.functor.fn i i) (hY.detectedByUnit i _ fun _ f => ?_)
    let F := (Φ.functor.fn i i).map y (X.toGrayCat.unit i)
    let u : Φ.functor.obj i i (X.toGrayCat.unit i) ⟶ Y.toGrayCat.unit i :=
      eqToHom (Φ.functor.obj_unit i)
    let g := f ≫ eqToHom (Φ.functor.obj_unit i).symm
    have h₁ : IsZero (((Φ.functor.fn i i).map y' y).obj h ≫ F.obj (F.objPreimage g)) := by
      rw [← (Φ.functor.fn i i).map_comp]
      have := ((Φ.functor.fn i i).linear y' (X.toGrayCat.unit i)).1
      exact Functor.map_isZero _ (H ⟨⟩ _)
    have h₂ := LinearTwoCat.isZero_comp_right u
      (h₁.of_iso (whiskerLeftIso _ (F.objObjPreimageIso g).symm))
    refine h₂.of_iso (eqToIso ?_)
    simp [g, u]
  exists_not_isZero i j := by
    by_contra! H
    obtain ⟨y, hy⟩ := hY.exists_not_isZero i j
    refine hy (isZero_of_isCondensate (hΦ.generates i j y) fun x g => ?_)
    have h₁ : IsZero (𝟙 (Φ.functor.obj i j x)) := by
      rw [← (Φ.functor.fn i j).map_id]
      have := ((Φ.functor.fn i j).linear x x).1
      exact Functor.map_isZero _ (H x)
    exact (LinearTwoCat.isZero_comp_right g h₁).of_iso (ρ_ g ≪≫ (λ_ g).symm)

/-- The target of a weak equivalence from a Morita context is one if its 2-categories of morphisms
are locally finite semisimple with adjoints and its objects have duals. -/
theorem InvertibleContext.of_isWeakEquivalence_source (hX : InvertibleContext k X) (Φ : X ⟶ Y)
    (hΦ : IsWeakEquivalence Φ.functor)
    (h₁ : ∀ (i j : Fin (n + 1)) (x y : Y.toGrayCat.hom i j), Linear.IsFiniteSemisimple k (x ⟶ y))
    (h₂ : ∀ {i j : Fin (n + 1)} {x y : Y.toGrayCat.hom i j} (f : x ⟶ y), HasAdjoints f)
    (h₃ : Y.toGrayCat.HasDuals) : InvertibleContext k Y where
  isFiniteSemisimple := h₁
  hasAdjoints := h₂
  hasDuals := h₃
  isFusion i := by
    obtain ⟨_, _⟩ := (Φ.functor.fn i i).linear (X.toGrayCat.unit i) (X.toGrayCat.unit i)
    have := isEquivalence_endMap hΦ i
    exact (IsTensorEquivalent.isFusion_iff ⟨Φ.functor.endMap i, inferInstance,
      ⟨inferInstanceAs (_ ⋙ LinearTwoCat.castEnd _).Additive,
        inferInstanceAs ((_ ⋙ LinearTwoCat.castEnd _).Linear k), inferInstance, inferInstance,
        inferInstance⟩, this⟩).1 (hX.isFusion i)
  mugerCenter_eq i := by
    have := isEquivalence_endMap hΦ i
    obtain ⟨_, _, h⟩ := hX.mugerCenter_eq i
    let e : X.central.fn i ⋙ Φ.functor.endMap i ≅ Y.central.fn i := Φ.compat.iso i
    refine ⟨.of_iso e, .of_iso e, ?_⟩
    ext z
    let j := (Φ.functor.endMap i).objObjPreimageIso z
    refine Iff.trans ⟨fun ⟨a, ⟨f⟩⟩ => ?_, fun ⟨a, ⟨f⟩⟩ => ?_⟩ ((congrFun h _).to_iff.trans
      ⟨fun hz => (mugerCenter _).prop_of_iso j (mugerCenter_map_of_essSurj _ hz),
        fun hz => mugerCenter_of_map _ ((mugerCenter _).prop_of_iso j.symm hz)⟩)
    · exact ⟨a, ⟨(Φ.functor.endMap i).preimageIso (e.app a ≪≫ f ≪≫ j.symm)⟩⟩
    · exact ⟨a, ⟨e.symm.app a ≪≫ (Φ.functor.endMap i).mapIso f ≪≫ j⟩⟩
  detectedByUnit i := detectedBy_of_generates ((hΦ.generates i i).trans fun x => by
    have := (generates_unit hX i x).map (Φ.functor.fn i i)
    simpa only [Φ.functor.obj_unit] using this)
  exists_not_isZero i j := by
    obtain ⟨x, hx⟩ := hX.exists_not_isZero i j
    have := hΦ.isEquivalence i j x x
    refine ⟨Φ.functor.obj i j x, fun h => hx (isZero_of_isZero_map (Φ.functor.fn i j) ?_)⟩
    rwa [(Φ.functor.fn i j).map_id]

end FurtherProofs.MultifusionClassification
