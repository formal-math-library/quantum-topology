import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.NerveSections
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.InfinityCat.LocalOverBaseIso

/-!
# Fibres of sections over their value at an object

A functor whose fibre over an object is, strictly, a nonempty category with exactly one arrow over
the identity between any two objects has a weakly contractible fibre of nerves there.  So the
maps over the nerve of a base from the nerve of a category, with a given value at one object, form
a weakly contractible space when there is one section with that value and exactly one map, the
identity at the object, between any two.

## Main results

* `InfinityCat.isWeakEquivalence_toUnit_fibre_nerveMap`
* `InfinityCat.isWeakEquivalence_toUnit_sectionsFibre`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace InfinityCat

section Fibre

variable {X Y : Type u} [SmallCategory X] [SmallCategory Y] (R : X ⥤ Y) (y : Y)

/-- **A strict fibre with unique maps has a contractible nerve.** -/
theorem isWeakEquivalence_toUnit_fibre_nerveMap (h₀ : ∃ x, R.obj x = y)
    (h : ∀ (x x' : X) (hx : R.obj x = y) (hx' : R.obj x' = y),
      ∃! f : x ⟶ x', R.map f = eqToHom (hx.trans hx'.symm)) :
    HigherCat.IsWeakEquivalence
      (toUnit (pullback (nerveMap R) (SSet.const (X := Δ[0]) (nerveEquiv.symm y)))) := by
  let T := {x : X // R.obj x = y}
  obtain ⟨x₀, hx₀⟩ := h₀
  have : Nonempty T := ⟨⟨x₀, hx₀⟩⟩
  let lift : ∀ a b : Codiscrete T, a.as.1 ⟶ b.as.1 := fun a b ↦ (h _ _ a.as.2 b.as.2).choose
  have hlift : ∀ a b, R.map (lift a b) = eqToHom (a.as.2.trans b.as.2.symm) :=
    fun a b ↦ (h _ _ a.as.2 b.as.2).choose_spec.1
  have huniq : ∀ (a b : Codiscrete T) (f : a.as.1 ⟶ b.as.1),
      R.map f = eqToHom (a.as.2.trans b.as.2.symm) → f = lift a b :=
    fun a b f hf ↦ (h _ _ a.as.2 b.as.2).choose_spec.2 f hf
  let I₀ : Codiscrete T ⥤ X :=
    { obj := fun a ↦ a.as.1
      map := fun {a b} _ ↦ lift a b
      map_id := fun a ↦ (huniq a a _ ((R.map_id _).trans rfl)).symm
      map_comp := fun {a b c} _ _ ↦ (huniq a c _ (by
        rw [R.map_comp, hlift, hlift, eqToHom_trans])).symm }
  let I : AsSmall.{u} (Codiscrete T) ⥤ X := AsSmall.down ⋙ I₀
  have hI : I ⋙ R = (Functor.const (AsSmall.{u} (Codiscrete T))).obj y :=
    CategoryTheory.Functor.ext (fun a ↦ (AsSmall.down.obj a).as.2) fun a b _ ↦ by
      simp [I, I₀, hlift]
  let z : nerve (AsSmall.{u} (Codiscrete T)) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hw : nerveMap I ≫ nerveMap R = z ≫ SSet.const (X := Δ[0]) (nerveEquiv.symm y) := by
    refine Eq.trans ?_ (SSet.comp_const z _).symm
    change nerveMap (I ⋙ R) = _
    rw [hI]
    exact nerveMap_const y
  let e := pullback.lift (nerveMap I) z hw
  have : ∀ d, IsIso (e.app d) := fun d ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun c c' hc ↦ ?_, fun q ↦ ?_⟩
    · have h' : c ⋙ I = c' ⋙ I := by
        have := congrArg ((pullback.fst (nerveMap R)
          (SSet.const (X := Δ[0]) (nerveEquiv.symm y))).app d) hc
        rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_fst] at this
        exact this
      exact CategoryTheory.Functor.ext
        (fun i ↦ ULift.ext _ _ (congrArg Codiscrete.mk (Subtype.ext (Functor.congr_obj h' i))))
        fun i i' _ ↦ rfl
    · let c : ComposableArrows X d.unop.len :=
        (pullback.fst (nerveMap R) (SSet.const (X := Δ[0]) (nerveEquiv.symm y))).app d q
      have hc : c ⋙ R = (Functor.const _).obj y := by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := nerveMap R) (g := SSet.const (X := Δ[0]) (nerveEquiv.symm y))) d) q
        exact this.trans rfl
      let d₀ : ComposableArrows (Codiscrete T) d.unop.len :=
        { obj := fun i ↦ Codiscrete.mk ⟨c.obj i, Functor.congr_obj hc i⟩
          map := fun _ ↦ ⟨⟩ }
      let d' : ComposableArrows (AsSmall.{u} (Codiscrete T)) d.unop.len := d₀ ⋙ AsSmall.up
      have hd' : d' ⋙ I = c := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ by
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        refine (huniq (d₀.obj i) (d₀.obj j) (c.map g) ?_).symm
        exact (Functor.congr_hom hc g).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
          (eqToHom_trans _ _))
      refine ⟨d', SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      refine congrArg SSet.yonedaEquiv.symm ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ hw) _) d').trans
        hd'
  have : IsIso e := NatIso.isIso_of_isIso_app _
  exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso e)).1
    ((HigherCat.isWeakEquivalence_toUnit_iff
      (HigherCat.isWeakEquivalence_of_isIso (nerveToAsSmall (Codiscrete T)))).1
      (HigherCat.isWeakEquivalence_toUnit_nerve_codiscrete T))

end Fibre

section Sections

variable {K X C : Type (u + 1)} [Category.{u} K] [Category.{u} X] [Category.{u} C] (p : X ⥤ C)
  (D : K ⥤ C) (k₀ : K) (x₀ : X)

/-- A functor, between small categories. -/
abbrev smallMapFunctor {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) :
    AsSmall.{u + 1} A ⥤ AsSmall.{u + 1} B :=
  AsSmall.down.{u, u + 1, u + 1} ⋙ F ⋙ AsSmall.up.{u, u + 1, u + 1}

/-- The value of sections at an object. -/
abbrev sectionEvaluationAt : SectionCat (smallMapFunctor p) (smallMapFunctor D) ⥤ AsSmall.{u + 1} X :=
  CategoryTheory.Prod.sectR (AsSmall.up.{u, u + 1, u + 1}.obj k₀) _ ⋙
    SectionCat.evalFunctor (smallMapFunctor p) (smallMapFunctor D)

/-- The value of a map of sections is its component. -/
theorem sectionEvaluationAt_map {s s' : SectionCat (smallMapFunctor p) (smallMapFunctor D)} (f : s ⟶ s') :
    (sectionEvaluationAt p D k₀).map f = f.app.app (AsSmall.up.{u, u + 1, u + 1}.obj k₀) := by
  change s.toFunctor.map (𝟙 _) ≫ f.app.app _ = _
  rw [s.toFunctor.map_id, Category.id_comp]
  rfl

/-- **The maps over the base are the nerve of the sections**, evaluation at an object being the
value of the sections. -/
theorem exists_iso_sectionsMapOver :
    ∃ Φ : nerve (SectionCat (smallMapFunctor p) (smallMapFunctor D)) ⟶
        mapOver (nerveMap D) (nerveMap p), IsIso Φ ∧
      Φ ≫ lift (SSet.const (nerveEquiv.symm k₀)) (𝟙 (mapOver (nerveMap D) (nerveMap p))) ≫
          mapOver.ev (nerveMap D) (nerveMap p) =
        nerveMap (sectionEvaluationAt p D k₀) ≫ nerveOfAsSmall X := by
  have : IsIso (nerveOfAsSmall C) := ⟨⟨nerveToAsSmall C, rfl, rfl⟩⟩
  have : IsIso (nerveOfAsSmall X) := ⟨⟨nerveToAsSmall X, rfl, rfl⟩⟩
  have hh : nerveToAsSmall K ≫ nerveMap (smallMapFunctor D) ≫ nerveOfAsSmall C = nerveMap D := rfl
  let P := mapOver.precomp (nerveToAsSmall K) hh (nerveMap p)
  have : IsIso P :=
    ⟨mapOver.precomp (nerveOfAsSmall K) (rfl : nerveOfAsSmall K ≫ nerveMap D = _) _,
      (SSet.ArrowRetraction.precomp_comp _ _ _ _ _).trans
        (SSet.ArrowRetraction.precomp_id _ _ _ rfl),
      (SSet.ArrowRetraction.precomp_comp _ _ _ _ _).trans
        (SSet.ArrowRetraction.precomp_id _ _ _ rfl)⟩
  refine ⟨sectionsToMapOver (smallMapFunctor p) (smallMapFunctor D) ≫
    (mapOver.baseIso (nerveMap (smallMapFunctor D)) (nerveOfAsSmall C) (asIso (nerveOfAsSmall X))
      (rfl : nerveOfAsSmall X ≫ nerveMap p = nerveMap (smallMapFunctor p) ≫ nerveOfAsSmall C)).hom ≫ P,
    inferInstance, ?_⟩
  ext n c
  exact CategoryTheory.Functor.ext (fun i ↦ rfl) fun i j g ↦ by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Sections with a given value at an object.** When one exists and any two have exactly one map
over the identities that is the identity at the object, their space is weakly contractible. -/
theorem isWeakEquivalence_toUnit_sectionsFibre (h₀ : ∃ s : K ⥤ X, s ⋙ p = D ∧ s.obj k₀ = x₀)
    (h₁ : ∀ (s s' : K ⥤ X) (hs : s ⋙ p = D) (hs' : s' ⋙ p = D) (h : s.obj k₀ = x₀)
      (h' : s'.obj k₀ = x₀), ∃! f : s ⟶ s',
        (∀ k, p.map (f.app k) =
          eqToHom ((Functor.congr_obj hs k).trans (Functor.congr_obj hs' k).symm)) ∧
        f.app k₀ = eqToHom (h.trans h'.symm)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (lift (SSet.const (nerveEquiv.symm k₀)) (𝟙 (mapOver (nerveMap D) (nerveMap p))) ≫
        mapOver.ev (nerveMap D) (nerveMap p))
      (SSet.const (X := Δ[0]) (nerveEquiv.symm x₀)))) := by
  let R := sectionEvaluationAt p D k₀
  have hR : ∀ {s s' : SectionCat (smallMapFunctor p) (smallMapFunctor D)} (f : s ⟶ s'),
      R.map f = f.app.app (AsSmall.up.{u, u + 1, u + 1}.obj k₀) := fun f ↦ sectionEvaluationAt_map p D k₀ f
  have hcon := isWeakEquivalence_toUnit_fibre_nerveMap R (AsSmall.up.{u, u + 1, u + 1}.obj x₀) ?_ ?_
  · have : IsIso (nerveOfAsSmall X) := ⟨⟨nerveToAsSmall X, rfl, rfl⟩⟩
    obtain ⟨Φ, _, hΦ⟩ := exists_iso_sectionsMapOver p D k₀
    have hc : SSet.const (X := Δ[0]) (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj x₀)) ≫ nerveOfAsSmall X =
        SSet.const (nerveEquiv.symm x₀) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
      (pullback.map (nerveMap R) _ _ _ Φ (𝟙 _) (nerveOfAsSmall X) hΦ.symm
        (hc.trans (Category.id_comp _).symm)))).1 hcon
  · obtain ⟨s, hs, hx⟩ := h₀
    exact ⟨⟨AsSmall.down.{u, u + 1, u + 1} ⋙ s ⋙ AsSmall.up.{u, u + 1, u + 1},
      congrArg (fun G ↦ AsSmall.down.{u, u + 1, u + 1} ⋙ G ⋙ AsSmall.up.{u, u + 1, u + 1}) hs⟩, congrArg AsSmall.up.{u, u + 1, u + 1}.obj hx⟩
  · intro t t' ht ht'
    let s : K ⥤ X := AsSmall.up.{u, u + 1, u + 1} ⋙ t.toFunctor ⋙ AsSmall.down.{u, u + 1, u + 1}
    let s' : K ⥤ X := AsSmall.up.{u, u + 1, u + 1} ⋙ t'.toFunctor ⋙ AsSmall.down.{u, u + 1, u + 1}
    obtain ⟨f, ⟨hf, hf₀⟩, hu⟩ := h₁ s s'
      (congrArg (fun G ↦ AsSmall.up.{u, u + 1, u + 1} ⋙ G ⋙ AsSmall.down.{u, u + 1, u + 1}) t.comp_eq)
      (congrArg (fun G ↦ AsSmall.up.{u, u + 1, u + 1} ⋙ G ⋙ AsSmall.down.{u, u + 1, u + 1}) t'.comp_eq)
      (congrArg AsSmall.down.{u, u + 1, u + 1}.obj ht) (congrArg AsSmall.down.{u, u + 1, u + 1}.obj ht')
    refine ⟨⟨{ app := fun a ↦ AsSmall.up.{u, u + 1, u + 1}.map (f.app (AsSmall.down.{u, u + 1, u + 1}.obj a))
               naturality := fun a b g ↦
                 congrArg AsSmall.up.{u, u + 1, u + 1}.map (f.naturality (AsSmall.down.{u, u + 1, u + 1}.map g)) },
        fun a ↦ (congrArg AsSmall.up.{u, u + 1, u + 1}.map (hf (AsSmall.down.{u, u + 1, u + 1}.obj a))).trans (eqToHom_map _ _)⟩,
      (hR _).trans ((congrArg AsSmall.up.{u, u + 1, u + 1}.map hf₀).trans (eqToHom_map _ _)), fun g hg ↦ ?_⟩
    let g₀ : s ⟶ s' :=
      { app := fun x ↦ AsSmall.down.{u, u + 1, u + 1}.map (g.app.app (AsSmall.up.{u, u + 1, u + 1}.obj x))
        naturality := fun x y a ↦
          congrArg AsSmall.down.{u, u + 1, u + 1}.map (g.app.naturality (AsSmall.up.{u, u + 1, u + 1}.map a)) }
    have hg₀ := hu g₀ ⟨fun x ↦
      (congrArg AsSmall.down.{u, u + 1, u + 1}.map (g.w (AsSmall.up.{u, u + 1, u + 1}.obj x))).trans (eqToHom_map _ _),
      (congrArg AsSmall.down.{u, u + 1, u + 1}.map ((hR g).symm.trans hg)).trans (eqToHom_map _ _)⟩
    exact SectionCat.Hom.ext (NatTrans.ext (funext fun a ↦
      congrArg AsSmall.up.{u, u + 1, u + 1}.map (congr_app hg₀ (AsSmall.down.{u, u + 1, u + 1}.obj a))))

end Sections

end InfinityCat
