import Canon.Lemmas.InfinityCat.LimitsAlong.Fibre
import Canon.Lemmas.InfinityCat.MarkedDescent.Points

/-!
# Values of the limits along a Cartesian fibration

The coCartesian sections over the fibre of `t` at `s` have a value at each point of that fibre.  They
are families of objects of the fibres of `p` if they descend to finitely many points.

## Main definitions and results

* `InfinityCat.limitsAlong.valueAt`: the value of the sections over a vertex at a point above it.
* `InfinityCat.limitsAlong.isEquivalence_lift_valueAt`: the values at points to which coCartesian
  sections descend are jointly an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.limitsAlong

open MarkedPair

variable {S T E : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {s : S _⦋0⦌}

variable (p) in
/-- The value of the sections over a vertex at a point above it. -/
def valueAt (a : (fibre t s : SSet.{u}) _⦋0⦌) :
    (fibre (proj t p) s : SSet.{u}) ⟶ fibre p ((fibre t s).ι.app _ a) :=
  Subcomplex.lift (lift (SSet.const a) (𝟙 _) ≫ fibreEval t p s) (range_le_fibre p _ _ (by
    rw [Category.assoc, fibreEval_comp, lift_fst_assoc, const_comp]))

/-- Sections over a vertex lie over each point above it. -/
theorem ι_comp_eq (a : (fibre t s : SSet.{u}) _⦋0⦌) :
    ((fibre (proj t p) s).ι ≫ (limitsAlong t p).ι) ≫ SatakeTheory.SectionFamily.proj t p =
      SSet.const ((fibre t s).ι.app _ a) ≫ t := by
  have h := lift (SSet.const a) (𝟙 (fibre (proj t p) s : SSet.{u})) ≫= fibre_comp_eq
  simp only [Category.assoc, lift_snd_assoc, lift_fst_assoc, Category.id_comp] at h
  rw [Category.assoc, h, ← const_comp, Category.assoc]

/-- The value at a point, as a map of values. -/
theorem valueAt_ι (a : (fibre t s : SSet.{u}) _⦋0⦌) : valueAt p a ≫ (fibre p _).ι =
    SatakeTheory.SectionFamily.valueMap _ _ (ι_comp_eq a) :=
  Subcomplex.lift_ι _ _

/-- **Descent to points**: if coCartesian sections over the fibre of `t` descend to points, the
values there are jointly an equivalence. -/
theorem isEquivalence_lift_valueAt [Quasicategory T] (hp : IsCoCartesianFibration p) {I : Type}
    {r : nerve (Discrete (ULift.{u} I)) ⟶ (fibre t s : SSet.{u})}
    (hr : Descends p (fibre t s).ι r) :
    IsEquivalence (Pi.lift fun i : I => valueAt p (r.app _ (nerveEquiv.symm ⟨⟨i⟩⟩))) := by
  obtain ⟨φ, hφ⟩ := exists_fibreIso t p s
  have hv (a : (fibre t s : SSet.{u}) _⦋0⦌) :
      φ.hom ≫ MarkedPair.valueAt p (fibre t s).ι a = valueAt p a := by
    refine (cancel_mono (fibre p _).ι).1 ?_
    rw [Category.assoc, comp_valueAt_ι, hφ]
    exact (Subcomplex.lift_ι _ _).symm
  have := hp.1
  have := quasicategory_sectionsOver hp.1 (fibre t s).ι
  have := quasicategory_sectionsOver hp.1 (r ≫ (fibre t s).ι)
  have : Quasicategory (fibre (proj t p) s : SSet.{u}) := quasicategory_of_iso φ.symm
  let Z (i : I) : SSet.{u} := fibre p ((r ≫ (fibre t s).ι).app _ (nerveEquiv.symm ⟨⟨i⟩⟩))
  let w (i : I) : sectionsOver p (r ≫ (fibre t s).ι) ⟶ Z i := MarkedPair.valueAt p _ _
  let w' (i : I) : (fibre (proj t p) s : SSet.{u}) ⟶ Z i := valueAt p _
  have hw (i : I) : φ.hom ≫ restriction p r rfl ≫ w i = w' i :=
    (congrArg (φ.hom ≫ ·) (restriction_valueAt _ r _)).trans (hv _)
  have : IsIso (Pi.lift w) := isIso_lift_valueAt hp.1 (r ≫ (fibre t s).ι)
  have e : Pi.lift w' = φ.hom ≫ restriction p r rfl ≫ Pi.lift w := Pi.hom_ext _ _ fun i => by
    rw [Pi.lift_π, Category.assoc, Category.assoc, Pi.lift_π, hw]
  change IsEquivalence (Pi.lift w')
  rw [e]
  exact (isEquivalence_of_isIso φ.hom).comp (IsEquivalence.comp hr (isEquivalence_of_isIso _))

end InfinityCat.limitsAlong
