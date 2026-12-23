import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.LinearFunctors.FibredLift
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionInclusion

/-!
# Restriction of coCartesian sections along a functor of fibred categories

Let `π : D ⥤ O` and `j : D' ⥤ D` be functors and `p'` the base change along `N(j)` of a coCartesian
fibration `p` over `N(D)`.  The coCartesian sections of `p` over the fibres of `π` restrict to
coCartesian sections of `p'` over those of `j ⋙ π`.  If `π` and `j ⋙ π` are fibred categories,
restriction is an equivalence over `N(O)` as soon as it is one on the fibres.

## Main definitions and results

* `InfinityCat.exists_isIso_fibre_fibredSections`: the fibres of the family of coCartesian sections.
* `InfinityCat.fibredRestriction`: the restriction, with values `fibredValue_fibredRestriction`.
* `InfinityCat.isEquivalenceOver_fibredRestriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Functor
open SatakeTheory.SectionFamily (ofFiber fiberValues fiberValues_ofFiber fiberValues_comp
  fiberValues_comp_ofFiber eq_of_fiberValues_eq)

noncomputable section

namespace InfinityCat

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {E L : SSet.{u}}
  {p : E ⟶ nerve D}

/-- The family of coCartesian sections over a fibre category lies over it. -/
theorem familyOver_fiberInclusion_comp (o : O) :
    MarkedPair.familyOver p (nerveMap (Fiber.fiberInclusion (p := π) (S := o))) ≫ p =
      fst _ _ ≫ nerveMap Fiber.fiberInclusion := by
  rw [MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst]

/-- **The fibre of the family of coCartesian sections** over an object consists of the coCartesian
sections over its fibre category. -/
theorem exists_isIso_fibre_fibredSections (o : O) :
    ∃ θ : MarkedPair.sectionsOver p (nerveMap (Fiber.fiberInclusion (p := π) (S := o))) ⟶
        fibre (fibredSectionsProj π p) (nerveEquiv.symm o),
      IsIso θ ∧ θ ≫ (fibre _ _).ι ≫ (fibredSections π p).ι =
        ofFiber (MarkedPair.familyOver p _) (familyOver_fiberInclusion_comp o) := by
  let v : nerve (π.Fiber o) ⟶ nerve D := nerveMap Fiber.fiberInclusion
  let F := MarkedPair.familyOver p v
  have hF : F ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion := familyOver_fiberInclusion_comp o
  let V := fibre (fibredSectionsProj π p) (nerveEquiv.symm o)
  let θ₀ : MarkedPair.sectionsOver p v ⟶ fibredSections π p :=
    Subcomplex.lift (ofFiber F hF) (range_le_fullSubcomplex _ fun s y h => by
      have e := σ_naturality_apply (ofFiber F hF) 0 s
      let y' : (nerve (π.Fiber o)) _⦋1⦌ :=
        Fiber.inducedFunctor (F := (y : ComposableArrows D 1)) (p := π) (S := o) h
      have h' := h.trans (congrArg ((SatakeTheory.SectionFamily.proj _ _).app _) e.symm)
      refine (congrArg (IsCoCartesianEdge p) ((SatakeTheory.SectionFamily.eval_congr e.symm rfl h
        h').trans (SatakeTheory.SectionFamily.eval_ofFiber F hF _ y' h'))).mpr ?_
      exact MarkedPair.isCoCartesianEdge_sectionFamily y' s)
  let θ : MarkedPair.sectionsOver p v ⟶ V := Subcomplex.lift θ₀ (range_le_fibre _ _ _ rfl)
  have hV : (V.ι ≫ (fibredSections π p).ι) ≫ SatakeTheory.SectionFamily.proj _ _ =
      SSet.const (nerveEquiv.symm o) := fibre_ι_comp _ _
  obtain ⟨ψ, hψ⟩ := MarkedPair.exists_hom_sectionsAt (q := p) (g := fst _ (Δ[0] : SSet.{u}) ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (fiberValues _ hV)
    (by rw [fiberValues_comp, MarkedPair.baseAt_fst]) fun y s =>
      (vertex_mem_fullSubcomplex_iff _).1 s.1.2 _ (SatakeTheory.SectionFamily.app_eq_of_comp_eq
        (SatakeTheory.SectionFamily.snd_comp_proj hV) (y, (V : SSet.{u}).σ 0 s))
  refine ⟨θ, ⟨ψ, MarkedPair.sectionsAt_hom_ext ?_, ?_⟩, rfl⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, MonoidalCategory.whiskerLeft_id]
    exact fiberValues_ofFiber F hF
  · refine (cancel_mono V.ι).1 ((cancel_mono (fibredSections π p).ι).1
      (eq_of_fiberValues_eq (f := ψ ≫ ofFiber F hF) rfl hV ?_))
    rw [fiberValues_comp_ofFiber]
    exact hψ

section Restriction

variable {D' : Type u} [Category.{0} D'] {j : D' ⥤ D} {E' : SSet.{u}} {p' : E' ⟶ nerve D'}
  {a : E' ⟶ E} (sq : IsPullback a p' p (nerveMap j))

variable (π) in
/-- The coCartesian sections and the objects of `D'` over the same object, as objects of `D`. -/
theorem matchedPairs_comp : ((matchedPairs (fibredSectionsProj π p) (nerveMap (j ⋙ π))).ι ≫
    fst _ _) ≫ fibredSectionsProj π p =
      ((matchedPairs (fibredSectionsProj π p) (nerveMap (j ⋙ π))).ι ≫ snd _ _ ≫ nerveMap j) ≫
        nerveMap π :=
  (isPullback_matchedPairs (fibredSectionsProj π p) (nerveMap (j ⋙ π))).w

/-- **Restriction of coCartesian sections** along a functor of fibred categories. -/
def fibredRestriction : (fibredSections π p : SSet.{u}) ⟶ fibredSections (j ⋙ π) p' :=
  fibredLift sq (fibredValue _ _ (matchedPairs_comp π)) (fibredValue_comp _ _ _) fun s _ h =>
    (vertex_mem_fullSubcomplex_iff _).1 s.2 _ h.symm

/-- The values of the restriction. -/
theorem fibredValue_fibredRestriction (c : L ⟶ fibredSections π p) (y : L ⟶ nerve D')
    (h : c ≫ fibredSectionsProj π p = (y ≫ nerveMap j) ≫ nerveMap π) :
    fibredValue (c ≫ fibredRestriction sq) y h ≫ a = fibredValue c (y ≫ nerveMap j) h := by
  have sq' := isPullback_matchedPairs (fibredSectionsProj π p) (nerveMap (j ⋙ π))
  obtain ⟨r, h₁, h₂⟩ : ∃ r, r ≫ (matchedPairs (fibredSectionsProj π p) (nerveMap (j ⋙ π))).ι ≫
      fst _ _ = c ∧ r ≫ (matchedPairs _ _).ι ≫ snd _ _ = y :=
    ⟨sq'.lift c y h, sq'.lift_fst _ _ _, sq'.lift_snd _ _ _⟩
  subst h₁ h₂
  exact fibredValue_fibredLift sq _ _ _ r rfl rfl h

variable [π.IsFibered] [(j ⋙ π).IsFibered] (hp : IsCoCartesianFibration p)

include hp

/-- Restriction keeps coCartesian edges. -/
theorem isCoCartesianEdge_fibredRestriction {e : (fibredSections π p : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (fibredSectionsProj π p) e) :
    IsCoCartesianEdge (fibredSectionsProj (j ⋙ π) p') ((fibredRestriction sq).app _ e) :=
  isCoCartesianEdge_fibredLift _ _ _ _ hp fun _ h =>
    hasCoCartesianValues_of_isCoCartesianEdge hp he _ h.symm

omit [π.IsFibered] [(j ⋙ π).IsFibered]

variable (π j) in
/-- The functor of the fibre categories over an object. -/
def compFiberFunctor (o : O) : (j ⋙ π).Fiber o ⥤ π.Fiber o :=
  Fiber.inducedFunctor (F := Fiber.fiberInclusion ⋙ j)
    (Fiber.fiberInclusion_comp_eq_const (p := j ⋙ π) (S := o))

/-- **Restriction is an equivalence on the fibre** over an object if coCartesian sections descend
along the functor of the fibre categories. -/
theorem isEquivalence_fibreMap_fibredRestriction {o : O} (h : MarkedPair.Descends p
      (nerveMap (Fiber.fiberInclusion (p := π) (S := o))) (nerveMap (compFiberFunctor π j o))) :
    IsEquivalence (fibreMap (p := fibredSectionsProj π p) (q := fibredSectionsProj (j ⋙ π) p')
      (fibredRestriction sq) rfl (nerveEquiv.symm o)) := by
  obtain ⟨θ, hθ, hθF⟩ := exists_isIso_fibre_fibredSections (π := π) (p := p) o
  obtain ⟨θ', hθ', hθF'⟩ := exists_isIso_fibre_fibredSections (π := j ⋙ π) (p := p') o
  let v : nerve (π.Fiber o) ⟶ nerve D := nerveMap Fiber.fiberInclusion
  let v' : nerve ((j ⋙ π).Fiber o) ⟶ nerve D' := nerveMap Fiber.fiberInclusion
  let r : nerve ((j ⋙ π).Fiber o) ⟶ nerve (π.Fiber o) := nerveMap (compFiberFunctor π j o)
  have e : r ≫ v = v' ≫ nerveMap j := rfl
  obtain ⟨F, hF, hFf⟩ := MarkedPair.exists_isIso_sectionsOver_of_isPullback sq hp v'
  let R : MarkedPair.sectionsOver p v ⟶ MarkedPair.sectionsOver p' v' :=
    MarkedPair.restriction p r e ≫ inv F
  have hR : nerve ((j ⋙ π).Fiber o) ◁ R ≫ MarkedPair.familyOver p' v' ≫ a =
      r ▷ _ ≫ MarkedPair.familyOver p v := by
    have hRF : R ≫ F = MarkedPair.restriction p r e := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← hFf, ← MonoidalCategory.whiskerLeft_comp_assoc, hRF]
    exact MarkedPair.restriction_family r e
  have key : θ ≫ fibreMap (p := fibredSectionsProj π p) (q := fibredSectionsProj (j ⋙ π) p')
      (fibredRestriction sq) rfl (nerveEquiv.symm o) = R ≫ θ' := by
    refine (cancel_mono (fibre _ _).ι).1 ((cancel_mono (fibredSections (j ⋙ π) p').ι).1 ?_)
    have h₁ : (θ ≫ (fibre _ _).ι ≫ fibredRestriction sq ≫ (fibredSections (j ⋙ π) p').ι) ≫
        SatakeTheory.SectionFamily.proj _ _ = SSet.const (nerveEquiv.symm o) :=
      (congrArg (θ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)
    refine (eq_of_fiberValues_eq (f' := R ≫ ofFiber _ (familyOver_fiberInclusion_comp o)) h₁ rfl
      ?_).trans (congrArg (R ≫ ·) hθF').symm
    rw [fiberValues_comp_ofFiber]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hR]
      refine (fibredValue_fibredRestriction sq (snd _ _ ≫ θ ≫ (fibre _ _).ι) (fst _ _ ≫ v')
        (SatakeTheory.SectionFamily.snd_comp_proj h₁)).trans ?_
      have h₂ : ∀ {k k' : MarkedPair.sectionsOver p v ⟶ SatakeTheory.sectionFamily (nerveMap π) p}
          (_ : k = k') (hk) (hk'), fiberValues (o := o) k hk = fiberValues k' hk' := by
        rintro k _ rfl _ _
        rfl
      exact congrArg (r ▷ MarkedPair.sectionsOver p v ≫ ·) ((h₂ hθF
        (congrArg (· ≫ SatakeTheory.SectionFamily.proj _ _) hθF) rfl).trans (fiberValues_ofFiber _ _))
    · rw [fiberValues_comp, Category.assoc, familyOver_fiberInclusion_comp, whiskerLeft_fst_assoc]
  have := hp.1
  have := MarkedPair.quasicategory_sectionsOver hp.1 v
  have := MarkedPair.quasicategory_sectionsOver hp.1 (v' ≫ nerveMap j)
  have := MarkedPair.quasicategory_sectionsOver (hp.of_isPullback sq).1 v'
  have hRe : IsEquivalence R :=
    ((MarkedPair.descends_iff_isEquivalence e).1 h).comp (isEquivalence_of_isIso (inv F))
  refine .of_comp_left (isEquivalence_of_isIso θ) ?_
  rw [key]
  exact hRe.comp (isEquivalence_of_isIso θ')

/-- **Restriction is an equivalence over the base** if coCartesian sections descend along the
functors of the fibre categories. -/
theorem isEquivalenceOver_fibredRestriction [π.IsFibered] [(j ⋙ π).IsFibered]
    (h : ∀ o : O, MarkedPair.Descends p (nerveMap (Fiber.fiberInclusion (p := π) (S := o)))
      (nerveMap (compFiberFunctor π j o))) :
    IsEquivalenceOver (fibredSectionsProj π p) (fibredSectionsProj (j ⋙ π) p')
      (fibredRestriction sq) := by
  have hW := isCoCartesianFibration_fibredSections (π := π) hp
  have hW' := isCoCartesianFibration_fibredSections (π := j ⋙ π) (hp.of_isPullback sq)
  refine IsEquivalence.isEquivalenceOver (isEquivalence_of_fibrewise (F := fibredRestriction sq) hW'
    hW (fun _ he => isCoCartesianEdge_fibredRestriction sq hp he) fun s => ?_) hW hW' rfl
  obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective s
  exact isEquivalence_fibreMap_fibredRestriction sq hp (h o)

end Restriction

end InfinityCat
