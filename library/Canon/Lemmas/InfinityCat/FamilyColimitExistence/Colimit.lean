import Canon.Lemmas.InfinityCat.CommutativeModuleRightAdjoint
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Universal
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies

/-!
# Cartesian sections as a colimit of a family

Let `p : R ⟶ S` be a family of presentable infinity-categories.  Suppose that evaluation of
Cartesian sections is right adjoint over `S` to `(p, j)`, for a map `j` to the Cartesian sections,
and that every cocone `F` has a right adjoint of `(p, F)` over `S` with Cartesian values.  Then `F`
extends along `j` to a left adjoint, by uniqueness of left adjoints, and `j` is a colimit of the
family (Lurie, *Higher topos theory*, Corollary 5.5.3.4 and Theorem 5.5.3.18).

## Main results

* `InfinityCat.exists_extension_cartesianSections`: extension of cocones.
* `InfinityCat.isFamilyColimit_cartesianSections`: the colimit.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat timesMap)

attribute [local instance] TwoCells.homCategoryQCat

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcatObjColimit (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

section Uniqueness

variable {A B : SSet.QCat.{u}}

/-- Functors with a common right adjoint are naturally equivalent. -/
theorem Adjunction.areNaturallyEquivalent_of_rightAdjoint {F F' : A ⟶ B} {G : B ⟶ A}
    (a : Adjunction F G) (a' : Adjunction F' G) : AreNaturallyEquivalent F.hom F'.hom := by
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory F G).1 ⟨a⟩
  obtain ⟨b'⟩ := (Adjunction.nonempty_iff_bicategory F' G).1 ⟨a'⟩
  let i : F ≅ F' := (Bicategory.conjugateIsoEquiv b' b).symm (Iso.refl G)
  obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq i.hom
  have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ i.isIso_hom
  exact ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩

/-- The exchange of the two factors. -/
private abbrev swap (A B : SSet.QCat.{u}) : timesQCat A B ⟶ timesQCat B A :=
  ObjectProperty.homMk (lift (snd A.obj B.obj) (fst A.obj B.obj))

/-- An adjunction times a quasicategory on the left. -/
theorem Adjunction.nonempty_timesLeft {L : A ⟶ B} {G : B ⟶ A} (a : Adjunction L G)
    (S : SSet.QCat.{u}) :
    Nonempty (Adjunction (ObjectProperty.homMk (S.obj ◁ L.hom) : timesQCat S A ⟶ timesQCat S B)
      (ObjectProperty.homMk (S.obj ◁ G.hom))) := by
  have h : ∀ X Y : SSet.QCat.{u}, (swap X Y).hom ≫ (swap Y X).hom = 𝟙 _ := fun X Y => by
    ext d x
    rfl
  obtain ⟨aS, -⟩ := a.exists_times S
  obtain ⟨a₁⟩ := Adjunction.nonempty_comp (Adjunction.ofIso (swap S A) (swap A S) (h S A) (h A S))
    aS
  obtain ⟨a₂⟩ := Adjunction.nonempty_comp a₁
    (Adjunction.ofIso (swap B S) (swap S B) (h B S) (h S B))
  have e₁ : (swap S A ≫ timesMap L S) ≫ swap B S =
      (ObjectProperty.homMk (S.obj ◁ L.hom) : timesQCat S A ⟶ timesQCat S B) :=
    InducedCategory.hom_ext (by ext d x; rfl)
  have e₂ : swap S B ≫ timesMap G S ≫ swap A S =
      (ObjectProperty.homMk (S.obj ◁ G.hom) : timesQCat S B ⟶ timesQCat S A) :=
    InducedCategory.hom_ext (by ext d x; rfl)
  exact ⟨e₁ ▸ e₂ ▸ a₂⟩

end Uniqueness

variable {S R E : SSet.QCat.{u}} {p : R.obj ⟶ S.obj} [InnerFibration p]

/-- **Extension of cocones to Cartesian sections.**  A map `F` for which `(p, F)` has a right
adjoint over the base with Cartesian values is, up to equivalence, the composite of `j` with a
left adjoint. -/
theorem exists_extension_cartesianSections
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S.obj⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    (hE : HasColimitsOfShape S.obj E.obj) {j : R ⟶ cartesianSectionsQCat p}
    {Gj : timesQCat S (cartesianSectionsQCat p) ⟶ R}
    (adj : Adjunction
      (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S (cartesianSectionsQCat p)) Gj)
    (hGj : Gj.hom = MonoidalClosed.uncurry
      ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι))
    (F : R ⟶ E) {G : timesQCat S E ⟶ R}
    (adjF : Adjunction (ObjectProperty.homMk (lift p F.hom) : R ⟶ timesQCat S E) G)
    (hG : G.hom ≫ p = fst S.obj E.obj) (hu : adjF.unit ≫ p = fst R.obj Δ[1] ≫ p)
    (hc : adjF.counit ≫ fst S.obj E.obj = fst (timesQCat S E).obj Δ[1] ≫ fst S.obj E.obj)
    (hcart : ∀ (y : E.obj _⦋0⦌) (e : S.obj _⦋1⦌),
      SSet.IsCartesianEdge p ((lift (𝟙 S.obj) (SSet.const y) ≫ G.hom).app _ e)) :
    ∃ L : cartesianSectionsQCat p ⟶ E, SSet.PreservesSmallColimits.{w} L.hom ∧
      AreNaturallyEquivalent (j.hom ≫ L.hom) F.hom := by
  obtain ⟨L, Gc, a, hGc⟩ := exists_leftAdjoint_extension hS hE F adjF hG hu hc hcart
  refine ⟨L, fun K _ q c hq => a.mapsToColimit hq, ?_⟩
  obtain ⟨a'⟩ := a.nonempty_timesLeft S
  obtain ⟨b⟩ := Adjunction.nonempty_comp adj a'
  have eF : (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S (cartesianSectionsQCat p)) ≫
      (ObjectProperty.homMk (S.obj ◁ L.hom) :
        timesQCat S (cartesianSectionsQCat p) ⟶ timesQCat S E) =
        (ObjectProperty.homMk (lift p (j.hom ≫ L.hom)) : R ⟶ timesQCat S E) :=
    InducedCategory.hom_ext (lift_whiskerLeft _ _ _)
  have eG : (ObjectProperty.homMk (S.obj ◁ Gc.hom) :
      timesQCat S E ⟶ timesQCat S (cartesianSectionsQCat p)) ≫ Gj = G :=
    InducedCategory.hom_ext ((congrArg ((S.obj ◁ Gc.hom) ≫ ·) hGj).trans hGc)
  have h := ((eF ▸ eG ▸ b : Adjunction
    (ObjectProperty.homMk (lift p (j.hom ≫ L.hom)) : R ⟶ timesQCat S E) G)
      ).areNaturallyEquivalent_of_rightAdjoint adjF
  have h' := h.comp_right (snd S.obj E.obj)
  exact (congrArg₂ AreNaturallyEquivalent (lift_snd p (j.hom ≫ L.hom)) (lift_snd p F.hom)).mp h'

/-- **Cartesian sections are the colimit of a family in `Pr^L`**, given the relative adjunctions
of evaluation and of every cocone. -/
theorem isFamilyColimit_cartesianSections
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S.obj⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    (hp : IsCoCartesianFibration p)
    (hfib : ∀ s : S.obj _⦋0⦌, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre p s : SSet.{u}))
    (htr : ∀ (s t : S.obj _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)
    (hC : IsPresentable.{w} (cartesianSectionsQCat p).obj)
    {j : R ⟶ cartesianSectionsQCat p} (hj : IsFamilyCocone.{w} p j.hom)
    {Gj : timesQCat S (cartesianSectionsQCat p) ⟶ R}
    (adj : Adjunction
      (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S (cartesianSectionsQCat p)) Gj)
    (hGj : Gj.hom = MonoidalClosed.uncurry
      ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι))
    (hGjp : Gj.hom ≫ p = fst S.obj _) (hu : adj.unit ≫ p = fst R.obj Δ[1] ≫ p)
    (hc : adj.counit ≫ fst S.obj (cartesianSectionsQCat p).obj =
      fst (timesQCat S (cartesianSectionsQCat p)).obj Δ[1] ≫ fst S.obj _)
    (hshape : ∀ E : SSet.QCat.{u}, IsPresentable.{w} E.obj → HasColimitsOfShape S.obj E.obj)
    (hpres : ∀ E : SSet.QCat.{u}, IsPresentable.{w} E.obj →
      ∀ L : cartesianSectionsQCat p ⟶ E, SSet.PreservesSmallColimits.{w} L.hom →
        PreservesColimitsOfShape S.obj L.hom)
    (hadj : ∀ (E : SSet.QCat.{u}) (F : R ⟶ E), IsPresentable.{w} E.obj →
      IsFamilyCocone.{w} p F.hom →
      ∃ (G : timesQCat S E ⟶ R)
        (adjF : Adjunction (ObjectProperty.homMk (lift p F.hom) : R ⟶ timesQCat S E) G),
        G.hom ≫ p = fst S.obj E.obj ∧ adjF.unit ≫ p = fst R.obj Δ[1] ≫ p ∧
        adjF.counit ≫ fst S.obj E.obj = fst (timesQCat S E).obj Δ[1] ≫ fst S.obj E.obj ∧
        ∀ (y : E.obj _⦋0⦌) (e : S.obj _⦋1⦌),
          SSet.IsCartesianEdge p ((lift (𝟙 S.obj) (SSet.const y) ≫ G.hom).app _ e)) :
    IsFamilyColimit.{w} p j.hom := by
  refine ⟨hp, hfib, htr, ⟨(cartesianSectionsQCat p).property, hC⟩, hj, ?_⟩
  intro E _ hE
  let E' : SSet.QCat.{u} := ⟨E, inferInstanceAs (Quasicategory E)⟩
  exact exists_isEquivalence_familyCocones (E := E') hj adj
    (isColimitCocone_counit_cartesianSections hS (hshape _ hC) j adj hGj hGjp hu hc)
    (hshape E' hE) (fun K hK => hE.hasColimitsOfShape hK) (hpres E' hE) fun F hF => by
      obtain ⟨G, adjF, hG, hu', hc', hcart⟩ := hadj E' F hE hF
      exact exists_extension_cartesianSections hS (hshape E' hE) adj hGj F adjF hG hu' hc' hcart

end InfinityCat
