import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FrameData
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.LanglandsStatement.Whittaker.ChartDescent

/-!
# Natural transformations on the reduced points reached from charts

If a family of points reaches every point over a reduced algebra smooth locally, D-modules on a
prestack are those on the sub-prestack of the points with a morphism from the family, so a
transformation of two morphisms natural on these points over reduced algebras identifies their
pullbacks of D-modules.

## Main results

* `LanglandsSpectral.isEquivalence_pullback_reached`.
* `LanglandsSpectral.areNaturallyEquivalent_dmodPullback_of_reached`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k} {ι : Type (u + 1)}
  (a : ι → X.obj)

/-- The points with a morphism from the family. -/
abbrev reachedObjects : ObjectProperty X.obj := fun q => ∃ i, Nonempty (a i ⟶ q)

omit [CharZero k] in
/-- Targets of reached points are reached. -/
theorem reachedObjects_of_hom {p q : X.obj} (f : p ⟶ q) :
    reachedObjects a p → reachedObjects a q :=
  fun ⟨i, ⟨g⟩⟩ => ⟨i, ⟨g ≫ f⟩⟩

variable (ha : ∀ x : X.obj, _root_.IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include ha

/-- **D-modules are those on the reached points.** -/
theorem isEquivalence_pullback_reached :
    InfinityCat.IsEquivalence (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.restrictPointsι X (reachedObjects a) (reachedObjects_of_hom a)))) := by
  let hP : ∀ {p q : X.obj}, (p ⟶ q) → reachedObjects a p → reachedObjects a q :=
    reachedObjects_of_hom a
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let di := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (ClassicalPrestack.restrictPointsι X (reachedObjects a) hP))
  have : Mono di := ClassicalPrestack.mono_dgPointsMap_restrictPointsι _ hP
  have hrange : Subcomplex.range di = InfinityCat.fullSubcomplex _ (X.reachedPoints a) :=
    ClassicalPrestack.range_dgPointsMap_restrictPointsι _ hP
  refine (MarkedPair.Descends.iff_isEquivalence hq.1 rfl
    (ClassicalPrestack.dgPointsMap_comp_baseAt _).symm
    (Prestack.whiskerLeft_underlyingPullback_family _)).2 ?_
  rw [show Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.restrictPointsι X (reachedObjects a) hP)) =
    (Subcomplex.toRange di ≫ (Subcomplex.eqToIso hrange).hom) ≫
      (InfinityCat.fullSubcomplex _ _).ι from rfl]
  exact (ClassicalPrestack.descends_reachedPoints X a ha).comp
    (MarkedPair.descends_of_isIso hq.1 _)

/-- **A transformation natural on the reduced reached points identifies the pullbacks of
D-modules.** -/
theorem areNaturallyEquivalent_dmodPullback_of_reached
    {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (η : ∀ q, _root_.IsReduced (X.p.obj q) → reachedObjects a q → (F.obj q ⟶ G.obj q))
    (hη : ∀ q hr hq, Y.p.map (η q hr hq) = eqToHom ((F.w_obj q).trans (G.w_obj q).symm))
    (hnat : ∀ {p q : X.obj} (hrp : _root_.IsReduced (X.p.obj p))
      (hrq : _root_.IsReduced (X.p.obj q)) (hp : reachedObjects a p) (hq : reachedObjects a q)
      (f : p ⟶ q), F.map f ≫ η q hrq hq = η p hrp hp ≫ G.map f) :
    AreNaturallyEquivalent (ClassicalPrestack.dmodPullback F)
      (ClassicalPrestack.dmodPullback G) := by
  let R := ClassicalPrestack.restrictPointsι X (reachedObjects a) (reachedObjects_of_hom a)
  have h := areNaturallyEquivalent_dmodPullback_of_reduced (F := R.comp F) (G := R.comp G)
    (fun q hq => η q.obj hq q.property) (fun q hq => hη q.obj hq q.property)
    fun {p q} hp hq f => hnat hp hq p.property q.property f.hom
  have hc : ∀ H : X.toBasedCategory ⥤ᵇ Y.toBasedCategory,
      ClassicalPrestack.dmodPullback (R.comp H) = ClassicalPrestack.dmodPullback H ≫
        Prestack.underlyingPullback (ClassicalPrestack.deRhamMap R) := fun H =>
    (congrArg Prestack.underlyingPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
      ext d x; rfl)) : ClassicalPrestack.deRhamMap (R.comp H) = ClassicalPrestack.deRhamMap R ≫
        ClassicalPrestack.deRhamMap H)).trans (Prestack.underlyingPullback_comp _ _)
  rw [hc F, hc G] at h
  obtain ⟨-, -, L, h₁, -⟩ := isEquivalence_pullback_reached a ha
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_qcoh X.deRham
  have cancel : ∀ H : X.toBasedCategory ⥤ᵇ Y.toBasedCategory,
      AreNaturallyEquivalent (ClassicalPrestack.dmodPullback H)
        ((ClassicalPrestack.dmodPullback H ≫
          Prestack.underlyingPullback (ClassicalPrestack.deRhamMap R)) ≫ L) := fun H => by
    simpa only [Category.assoc, Category.comp_id] using
      h₁.comp_left (ClassicalPrestack.dmodPullback H)
  exact (cancel F).trans ((h.comp_right L).trans (cancel G).symm)

end LanglandsSpectral

end
