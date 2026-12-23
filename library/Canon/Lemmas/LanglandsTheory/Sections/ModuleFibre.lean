import Canon.Lemmas.LanglandsTheory.Sections.Assembly
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.FibreAdjoints
import Canon.Lemmas.LanglandsSpectral.CF.GlobalSections
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback

/-!
# Global sections over the module without labels

Over the module without labels, global sections relative to scalars are the right adjoint of
pullback from the point on sheaves.  Hence, given base change, a map of families that underlies a
functor `c` has the sections clause of a Langlands functor for every coefficient equivalent to `c`
followed by global sections.

## Main results

* `LanglandsTheory.Sections.areNaturallyEquivalent_moduleFibre`: the sections over the module.
* `LanglandsTheory.Sections.hasSections_spectralFamily`: the sections clause.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.Sections

open LanglandsSpectral

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

section General

variable {B Γ : SSet.{u + 1}} {qB : B ⟶ nerve HeckeActionOperad.{u + 1}}
  {qP : Γ ⟶ nerve HeckeActionOperad.{u + 1}} {toB : Γ ⟶ B} (htoB : toB ≫ qB = qP)
  {Lp Lb : SSet.QCat.{u + 1}} {includeP : Lp.obj ⟶ fibre qP moduleVertex}
  {includeB : Lb.obj ⟶ fibre qB moduleVertex}

include htoB in
/-- **Sections over the module**: a right adjoint of `toB` on the part without points is, on the
fibre over the module without labels, the right adjoint of the models of this map there. -/
theorem areNaturallyEquivalent_moduleFibre (R : (withoutPoints qB : SSet.{u + 1}) ⟶ Γ)
    (hR : R ≫ qP = (withoutPoints qB).ι ≫ qB)
    (hRe : PreservesLocallyCoCartesianEdges ((withoutPoints qB).ι ≫ qB) qP R)
    (hadj : IsRightAdjointOn toB (withoutPoints qB).ι R)
    (heP : InfinityCat.IsEquivalence includeP) (heB : InfinityCat.IsEquivalence includeB)
    {pull : Lp ⟶ Lb} {right : Lb ⟶ Lp} (adj : InfinityCat.Adjunction pull right)
    (sq : AreNaturallyEquivalent (pull.hom ≫ includeB)
      (includeP ≫ fibreMap toB htoB moduleVertex)) :
    AreNaturallyEquivalent (includeB ≫ moduleLift qB ≫ fibreMap R hR moduleVertex)
      (right.hom ≫ includeP) := by
  have := heP.2.1
  have := heB.2.1
  obtain ⟨ΨP, -, hP₁, hP₂⟩ := exists_inverse_isEquivalence heP
  let d := (includeB ≫ moduleLift qB ≫ fibreMap R hR moduleVertex) ≫ ΨP
  have hd : AreNaturallyEquivalent (d ≫ includeP)
      (includeB ≫ moduleLift qB ≫ fibreMap R hR moduleVertex) := by
    simpa [d] using hP₂.comp_left (includeB ≫ moduleLift qB ≫ fibreMap R hR moduleVertex)
  have hid : fibreMap (𝟙 B) (Category.id_comp qB) moduleVertex = 𝟙 _ :=
    (cancel_mono (fibre qB moduleVertex).ι).1 (by
      rw [fibreMap, Subcomplex.lift_ι, Category.comp_id, Category.id_comp])
  have hs : HasSections qP toB (SSet.stdSimplex.isTerminalObj₀.from B) qB
      (SSet.stdSimplex.isTerminalObj₀.from B) (𝟙 B) includeB includeP d :=
    hasSections_of_sections (𝟙 B) (Category.id_comp qB) (fun x hx => hx) (Category.id_comp _)
      R hR hRe (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) hadj (by
        rw [hid, Category.id_comp]
        exact hd.symm)
  have := areNaturallyEquivalent_of_hasSections (c := 𝟙 Lb.obj) (Category.id_comp qB) htoB hs
    (by
      rw [hid, Category.comp_id, Category.id_comp]
      exact areNaturallyEquivalent_refl _) heP heB adj sq
  rw [Category.id_comp] at this
  exact hd.symm.trans (this.comp_right includeP)

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **The sections clause for the spectral family**: a map of families underlying `c` has it for
every coefficient equivalent to `c` followed by global sections. -/
theorem hasSections_spectralFamily (hbase : HasSectionsBaseChange X W)
    (heP : InfinityCat.IsEquivalence (pointFamily.fromComplexes k))
    (heB : InfinityCat.IsEquivalence (spectralFamily.fromSheaves X W))
    {right : (⟨Prestack.QCoh (localSystems X W), heB.1⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨Prestack.QCoh (Prestack.point k), heP.1⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk
      (Prestack.underlyingPullback (Prestack.toPoint (localSystems X W)))) right)
    {A P : SSet.{u + 1}} {qM : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {scalarsM : A ⟶ scalarFamily k} (Φ : A ⟶ spectralFamily X W)
    (h : Φ ≫ spectralFamily.proj X W = qM)
    (hΦ : PreservesLocallyCoCartesianEdges qM (spectralFamily.proj X W) Φ)
    (hs : Φ ≫ spectralFamily.keepScalars X W = scalarsM) {e : P ⟶ fibre qM moduleVertex}
    {c : P ⟶ Prestack.QCoh (localSystems X W)}
    (hc : AreNaturallyEquivalent (e ≫ fibreMap Φ h moduleVertex)
      (c ≫ spectralFamily.fromSheaves X W))
    {coeff : P ⟶ Prestack.QCoh (Prestack.point k)}
    (hcoeff : AreNaturallyEquivalent coeff (c ≫ right.hom)) :
    HasSections (pointFamily.proj k) (pointFamily.toLocalSystems X W)
      (spectralFamily.keepScalars X W) qM scalarsM Φ e (pointFamily.fromComplexes k) coeff := by
  obtain ⟨R, hR, hRe, hRs, hadj⟩ :=
    exists_sections (hasFibreRightAdjoints_of_pullback X W heP heB adj) hbase
  have : Quasicategory (fibre (pointFamily.proj k) moduleVertex : SSet.{u + 1}) := heP.2.1
  have : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) := heP.1
  refine hasSections_of_intertwinesHecke Φ h hΦ hs hc R hR hRe hRs hadj ?_
  have sq : AreNaturallyEquivalent
      (Prestack.underlyingPullback (Prestack.toPoint (localSystems X W)) ≫
        spectralFamily.fromSheaves X W)
      (pointFamily.fromComplexes k ≫ fibreMap (pointFamily.toLocalSystems X W)
        (pointFamily.toLocalSystems_proj X W) moduleVertex) := by
    have := heB.2.1
    rw [← fromComplexes_toLocalSystems]
    exact areNaturallyEquivalent_refl _
  have key := areNaturallyEquivalent_moduleFibre (pointFamily.toLocalSystems_proj X W) R hR hRe
    hadj heP heB adj sq
  refine (key.comp_left c).trans ?_
  exact (congrArg (AreNaturallyEquivalent · (coeff ≫ pointFamily.fromComplexes k))
    (Category.assoc c right.hom _)).mp (hcoeff.symm.comp_right _)

end LanglandsTheory.Sections

end
