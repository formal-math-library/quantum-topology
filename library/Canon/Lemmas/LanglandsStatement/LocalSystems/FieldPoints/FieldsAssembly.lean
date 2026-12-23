import Canon.ClassicalLanglands.ConnectionFamily
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.TorsorFamilies

/-!
# The points of the stack of local systems over fields

A map from the bundles with connection over fields to the stack of local systems, over animated
algebras, that is a weak equivalence on the fibre over every field is, after the passage to
constant simplicial algebras, an equivalence over the category of fields onto the points over
fields.

## Main results

* `LanglandsStatement.exists_isEquivalenceOver_fields`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The bundles with connection over fields. -/
abbrev fieldBundles (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    ObjectProperty (LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k)))) :=
  fun A => IsField A.toBunPoint.algebra

/-- The algebras that are fields. -/
abbrev fieldAlgebras (k : Type u) [Field k] : ObjectProperty (CommAlgCat.{u} k) :=
  fun K => IsField K

/-- The field under a bundle with connection over a field. -/
abbrev toField (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    (fieldBundles X H).FullSubcategory ⥤ (fieldAlgebras k).FullSubcategory :=
  (fieldAlgebras k).lift ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) fun A => A.2

/-- Bundles with connection over fields are cofibred in groupoids over fields. -/
theorem leftFibrations_toField : SSet.leftFibrations (nerveMap (toField X H)) := by
  refine leftFibrations_nerveMap_of_existsUnique _ (fun a S f => ?_) fun {a b} φ c g w h => ?_
  · let f' : a.1.toBunPoint.algebra ⟶ S.obj := f.hom
    obtain ⟨C, m, hm⟩ := a.1.exists_lift f'
    have hC : C.toBunPoint.algebra = S.obj :=
      IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) f' m
    let b : (fieldBundles X H).FullSubcategory := ⟨C, by
      change IsField C.toBunPoint.algebra
      rw [hC]
      exact S.2⟩
    let φ : a ⟶ b := ObjectProperty.homMk m
    have hb : (toField X H).obj b = S := ObjectProperty.FullSubcategory.ext hC
    refine ⟨b, φ, IsHomLift.of_fac' _ _ _ rfl hb (ObjectProperty.hom_ext _ ?_)⟩
    refine (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) f' m).trans ?_
    simp [ObjectProperty.eqToHom_hom]
    rfl
  · obtain ⟨χ, ⟨hχ, hc⟩, huniq⟩ :=
      LocalSystemPoint.existsUnique_factor φ.hom g.hom w.hom
        (congrArg (·.hom) h)
    refine ⟨ObjectProperty.homMk χ, ⟨ObjectProperty.hom_ext _ hχ, ObjectProperty.hom_ext _ hc⟩,
      fun χ' h' => ObjectProperty.hom_ext _ (huniq χ'.hom ⟨?_, ?_⟩)⟩
    · exact congrArg (·.hom) h'.1
    · exact congrArg (·.hom) h'.2

/-- Passing from the bundles over a field to those of its fibre. -/
theorem exists_fibreEquivalence (R : (fieldAlgebras k).FullSubcategory) :
    ∃ Φ : (toField X H).Fiber R ⥤ ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).Fiber R.obj,
      Φ.IsEquivalence ∧ Φ ⋙ Functor.Fiber.fiberInclusion = Functor.Fiber.fiberInclusion := by
  have h : Functor.Fiber.fiberInclusion ⋙ (fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) =
        (Functor.const ((toField X H).Fiber R)).obj R.obj :=
    congrArg (fun F => F ⋙ (fieldAlgebras k).ι)
      (Functor.Fiber.fiberInclusion_comp_eq_const (p := toField X H) (S := R))
  let Φ := Functor.Fiber.inducedFunctor h
  have : Φ.EssSurj := ⟨fun A => by
    let a : (toField X H).Fiber R := ⟨A.1, ObjectProperty.FullSubcategory.ext A.2⟩
    exact ⟨a, ⟨eqToIso (Subtype.ext rfl)⟩⟩⟩
  have : Φ.Faithful := ⟨fun {a b} f g e => Functor.Fiber.hom_ext
    (congrArg (fun z : Φ.obj a ⟶ Φ.obj b => Functor.Fiber.fiberInclusion.map z) e)⟩
  have : Φ.Full := ⟨fun {a b} f => by
    let φ : a.1 ⟶ b.1 := f.1
    have := f.2
    have hφ : (toField X H).IsHomLift (𝟙 R) φ := IsHomLift.of_fac' _ _ _ a.2 b.2
      (ObjectProperty.hom_ext _ (by
        refine (IsHomLift.fac' ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
          ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (𝟙 R.obj) f.1).trans ?_
        simp [ObjectProperty.eqToHom_hom]
        rfl))
    exact ⟨⟨φ, hφ⟩, Subtype.ext rfl⟩⟩
  exact ⟨Φ, { }, rfl⟩

/-- A fibre of a base change is the fibre over the image of the point. -/
private theorem isIso_lift_fst_comp {C : Type*} [Category C] [HasPullbacks C] {E A B T : C}
    (q : E ⟶ A) (d : B ⟶ A) (s : T ⟶ B) {c : T ⟶ A} (hc : s ≫ d = c)
    {w : (pullback.fst (pullback.snd q d) s ≫ pullback.fst q d) ≫ q = pullback.snd _ _ ≫ c} :
    IsIso (pullback.lift (pullback.fst (pullback.snd q d) s ≫ pullback.fst q d)
      (pullback.snd _ _) w) := by
  subst hc
  refine ⟨pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ s)
    (by rw [Category.assoc, pullback.condition])) (pullback.snd _ _) (pullback.lift_snd _ _ _),
    pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_, pullback.hom_ext ?_ ?_⟩
  all_goals simp only [Category.assoc, Category.id_comp, pullback.lift_fst,
    pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.condition]

/-- **The points of local systems over fields are the bundles with connection**, given a map
that is a weak equivalence on every fibre. -/
theorem exists_isEquivalenceOver_fields (BG : Prestack k)
    (f : Over.mk (nerveMap ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
    (hf : ∀ R : CommAlgCat.{u} k, IsField R → HigherCat.IsWeakEquivalence
      (familyAt ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
          ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) R
        Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f)) :
    ∃ e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        pullback (localSystems X BG).proj
          (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
            animatedAlgebras.ofSimplicialAlgebraFunctor k),
      IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e ∧
        AreNaturallyEquivalent f.left (e ≫ pullback.fst _ _) := by
  have := animatedAlgebras.quasicategory k
  have hq : SSet.leftFibrations (localSystems X BG).proj := (localSystems X BG).property
  let d₀ := nerveMap (fieldAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k
  let d₁ := nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k
  obtain ⟨G, hG₀, hG₁, hG⟩ : AreNaturallyEquivalent d₀ d₁ :=
    (areNaturallyEquivalent_ofAlgebraFunctor_const k).comp_left (nerveMap (fieldAlgebras k).ι)
  obtain ⟨e₁, he₁, hfst⟩ := hq.exists_isEquivalenceOver_of_invertibleTransformation G hG₀ hG₁ hG
    (IsPullback.of_hasPullback (localSystems X BG).proj d₀)
    (IsPullback.of_hasPullback (localSystems X BG).proj d₁)
  have hw : f.left ≫ (localSystems X BG).proj = nerveMap (toField X H) ≫ d₀ := Over.w f
  let T₀ : Over (nerve (fieldAlgebras k).FullSubcategory : SSet.{u + 1}) :=
    Over.mk (nerveMap (toField X H))
  let P₀ : Over (nerve (fieldAlgebras k).FullSubcategory : SSet.{u + 1}) :=
    Over.mk (pullback.snd (localSystems X BG).proj d₀)
  have hT₀ : SSet.leftFibrations T₀.hom := leftFibrations_toField
  have hP₀ : SSet.leftFibrations P₀.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback (localSystems X BG).proj d₀) hq
  let e₀ : T₀ ⟶ P₀ := Over.homMk (pullback.lift f.left (nerveMap (toField X H)) hw)
    (pullback.lift_snd _ _ _)
  have h₀ : IsEquivalenceOver T₀.hom P₀.hom e₀.left := by
    refine isEquivalenceOver_of_isWeakEquivalence_fibres hT₀ hP₀ e₀ fun b => ?_
    obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective b
    let c := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      ((nerveEquiv (C := CommAlgCat.{u} k)).symm R.obj)
    have hc : (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) ≫ d₀ = SSet.const c :=
      (SSet.const_comp _ _).trans (congrArg SSet.const
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)))
    let ψ : pullback P₀.hom (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) ⟶
        pullback (localSystems X BG).proj (SSet.const (X := Δ[0]) c) :=
      pullback.lift (pullback.fst _ _ ≫ pullback.fst (localSystems X BG).proj d₀)
        (pullback.snd _ _) (by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact (congrArg (· ≫ d₀) pullback.condition).trans
            ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) hc)))
    have : IsIso ψ := isIso_lift_fst_comp (localSystems X BG).proj d₀ _ hc
    obtain ⟨Φ, hΦ, hΦx⟩ := exists_fibreEquivalence (X := X) (H := H) R
    have hsq : nerveFiberToPullback (toField X H) R ≫ SSet.overFibreMap e₀ (nerveEquiv.symm R) ≫ ψ =
        nerveMap Φ ≫ familyAt _ R.obj Functor.Fiber.fiberInclusion
          Functor.Fiber.fiberInclusion_comp_eq_const f := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      calc (nerveFiberToPullback (toField X H) R ≫
              SSet.overFibreMap e₀ (nerveEquiv.symm R) ≫ ψ) ≫ pullback.fst _ _
          = nerveFiberToPullback (toField X H) R ≫ SSet.overFibreMap e₀ (nerveEquiv.symm R) ≫
              pullback.fst P₀.hom _ ≫ pullback.fst (localSystems X BG).proj d₀ := by
            simp only [Category.assoc]
            exact congrArg (fun z => _ ≫ _ ≫ z) (pullback.lift_fst _ _ _)
        _ = nerveFiberToPullback (toField X H) R ≫ pullback.fst T₀.hom _ ≫ f.left := by
            exact congrArg (nerveFiberToPullback (toField X H) R ≫ ·)
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))))
        _ = nerveMap Φ ≫ nerveMap Functor.Fiber.fiberInclusion ≫ f.left :=
            (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.left) ((pullback.lift_fst _ _ _).trans
              (congrArg nerveMap hΦx.symm))).trans
              (Category.assoc (nerveMap Φ) (nerveMap Functor.Fiber.fiberInclusion) f.left))
        _ = _ := by
            exact (congrArg (nerveMap Φ ≫ ·) (pullback.lift_fst _ _ _).symm).trans
              (Category.assoc _ _ _).symm
    have h := (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence Φ).comp (hf R.obj R.2)
    rw [← hsq, ← Category.assoc] at h
    exact HigherCat.IsWeakEquivalence.of_comp_left
      (HigherCat.isWeakEquivalence_of_isIso (nerveFiberToPullback (toField X H) R))
      (HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso ψ) h)
  refine ⟨e₀.left ≫ e₁, h₀.trans hT₀
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback (localSystems X BG).proj d₁) hq) he₁, ?_⟩
  have := hfst.comp_left e₀.left
  rw [← Category.assoc, show e₀.left ≫ pullback.fst (localSystems X BG).proj d₀ = f.left from
    pullback.lift_fst _ _ _] at this
  exact this

end LanglandsStatement

end
