import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.SectionsFunctor.Basic
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# Changing the family or the indices of a functor of sections

Composition with an equivalence of coCartesian fibrations, and restriction along a natural family
of equivalences of indices, are natural transformations by equivalences between functors of
coCartesian sections, so the maps to the infinity-category of infinity-categories are naturally
equivalent.

## Main results

* `InfinityCat.SectionsFunctor.areNaturallyEquivalent_postcomp`
* `InfinityCat.SectionsFunctor.areNaturallyEquivalent_restrict`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory (sHom)
open CoherentNerve (mapOfEnriched)

noncomputable section

namespace InfinityCat.SectionsFunctor

/-- Precomposition of maps of simplicial sets, on simplices. -/
theorem pre_app_apply {K K' X : SSet.{w}} (r : K ⟶ K') {m m' : SimplexCategoryᵒᵖ}
    (x : ((ihom K').obj X).obj m) (f : m ⟶ m') (z : K.obj m') :
    (Functor.HomObj.app (((MonoidalClosed.pre r).app X).app m x) m' f) z =
      (Functor.HomObj.app x m' f) (r.app m' z) := by
  have h : (MonoidalClosed.pre r).app X =
      MonoidalClosed.curry (r ▷ ((ihom K').obj X) ≫ (ihom.ev K').app X) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_curry]
  rw [h]
  exact Eq.trans (b := (Functor.HomObj.app x m' (f ≫ 𝟙 m')) (r.app m' z)) rfl
    (by rw [Category.comp_id])

variable {E : Type (w + 1)} [Category.{w} E] [SimplicialCategory E]
  [∀ e e' : E, KanComplex (sHom e e')] {T : SSet.{w}} [Quasicategory T] (v : T _⦋0⦌)

section Postcomp

variable {P : EnrichedFunctor SSet.{w} E SSet.{w}} {M X B B' : SSet.{w}} {p : M ⟶ B'}
  {q : X ⟶ B} {t : B' ⟶ B} {j : M ⟶ X}

/-- **Composition with an equivalence of families is a natural equivalence.** -/
theorem areNaturallyEquivalent_postcomp {a : ∀ e : E, P.obj e ⊗ T ⟶ B'} (ha : IsInvariant P a)
    (ha' : IsInvariant P fun e => a e ≫ t) (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (ht : IsEquivalence t) (hj : IsEquivalence j)
    (hw : j ≫ q = p ≫ t)
    (hQ : ∀ e : E, Quasicategory (sectionsAt P p a v e : SSet.{w}))
    (hQ' : ∀ e : E, Quasicategory (sectionsAt P q (fun e => a e ≫ t) v e : SSet.{w})) :
    AreNaturallyEquivalent (mapOfEnriched (sectionsFunctor p v ha hQ))
      (mapOfEnriched (sectionsFunctor q v ha' hQ')) := by
  have := hp.1
  have := hq.1
  have : Quasicategory B' := ht.1
  have : Quasicategory B := ht.2.1
  have hJ : ∀ e, ∃ h : Subcomplex.range ((coCartesianSections p (a e)).ι ≫
      (ihom (P.obj e)).map j ▷ T) ≤ coCartesianSections q (a e ≫ t),
      IsEquivalence (Subcomplex.lift _ h) := fun e => by
    obtain ⟨Φ, hΦ, hΦι⟩ :=
      exists_isEquivalence_coCartesianSections_postcomp hp hq ht hj hw (a e)
    have hr : Subcomplex.range ((coCartesianSections p (a e)).ι ≫
        (ihom (P.obj e)).map j ▷ T) ≤ coCartesianSections q (a e ≫ t) := by
      rw [← hΦι]
      rintro d _ ⟨x, rfl⟩
      exact (Φ.app d x).2
    refine ⟨hr, ?_⟩
    rwa [show Subcomplex.lift _ hr = Φ from
      (cancel_mono (coCartesianSections q (a e ≫ t)).ι).1 hΦι.symm]
  choose hr hΦ using hJ
  have hπ : ∀ e, Subcomplex.lift _ (hr e) ≫ coCartesianSectionsProj q (a e ≫ t) =
      coCartesianSectionsProj p (a e) := fun e => by
    rw [coCartesianSectionsProj, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd]
  have := fun e => innerFibration_familiesProj (g := a e) hp.1
  have := fun e => innerFibration_familiesProj (g := a e ≫ t) hq.1
  refine areNaturallyEquivalent_mapOfEnriched _ _
    (fun e => fibreMap (Subcomplex.lift _ (hr e.unop)) (hπ e.unop) v) ?_ fun e => ?_
  · intro e e' d σ
    apply Subtype.ext
    apply Functor.functorHom_ext
    intro m f
    ext s
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    apply Functor.functorHom_ext
    intro m' f'
    ext z
    rfl
  · exact (((hΦ e.unop).isEquivalenceOver hp.isCoCartesianFibration_familiesProj
      hq.isCoCartesianFibration_familiesProj (hπ e.unop)).isEquivalence_fibreMap v :)

end Postcomp

section Restrict

variable {P P' : EnrichedFunctor SSet.{w} E SSet.{w}} {X B : SSet.{w}} {q : X ⟶ B}

/-- **Restriction along natural equivalences of indices is a natural equivalence.** -/
theorem areNaturallyEquivalent_restrict (r : ∀ e : E, P.obj e ⟶ P'.obj e)
    (hr : ∀ (e e' : E) (d : SimplexCategoryᵒᵖ) (σ : (sHom e e').obj d) (m : SimplexCategoryᵒᵖ)
      (f : d ⟶ m) (z : (P.obj e).obj m), (r e').app m (((P.map e e').app d σ).app m f z) =
        ((P'.map e e').app d σ).app m f ((r e).app m z))
    {a : ∀ e : E, P.obj e ⊗ T ⟶ B} {a' : ∀ e : E, P'.obj e ⊗ T ⟶ B} (ha : IsInvariant P a)
    (ha' : IsInvariant P' a') (hra : ∀ e, r e ▷ T ≫ a' e = a e)
    [Quasicategory B] (hq : IsCoCartesianFibration q) (hre : ∀ e, IsEquivalence (r e))
    (hQ : ∀ e : E, Quasicategory (sectionsAt P q a v e : SSet.{w}))
    (hQ' : ∀ e : E, Quasicategory (sectionsAt P' q a' v e : SSet.{w})) :
    AreNaturallyEquivalent (mapOfEnriched (sectionsFunctor q v ha' hQ'))
      (mapOfEnriched (sectionsFunctor q v ha hQ)) := by
  obtain rfl : a = fun e => r e ▷ T ≫ a' e := (funext hra).symm
  have := hq.1
  have := fun e => innerFibration_familiesProj (g := a' e) hq.1
  have := fun e => innerFibration_familiesProj (g := r e ▷ T ≫ a' e) hq.1
  refine areNaturallyEquivalent_mapOfEnriched _ _ (fun e => fibreMap
    (coCartesianSectionsRestrict q (a' e.unop) (r e.unop))
    (coCartesianSectionsRestrict_proj q _ _) v) ?_ fun e => ?_
  · intro e e' d σ
    apply Subtype.ext
    apply Functor.functorHom_ext
    intro m f
    ext s
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    apply Functor.functorHom_ext
    intro m' f'
    ext z
    refine Eq.trans ?_ (pre_app_apply (r e'.unop) _ f' z).symm
    refine Eq.trans (b := (Functor.HomObj.app (((MonoidalClosed.pre (r e.unop)).app X).app m
      s.1.1.1) m' f') (Functor.HomObj.app ((P.map e'.unop e.unop).app m
        ((sHom e'.unop e.unop).map f σ)) m' f' z)) rfl ?_
    rw [pre_app_apply]
    exact congrArg (fun y => Functor.HomObj.app s.1.1.1 m' f' y)
      (hr e'.unop e.unop m ((sHom e'.unop e.unop).map f σ) m' f' z)
  · exact ((isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq (a' e.unop)
      (hre e.unop)).isEquivalence_fibreMap v :)

end Restrict

end InfinityCat.SectionsFunctor
