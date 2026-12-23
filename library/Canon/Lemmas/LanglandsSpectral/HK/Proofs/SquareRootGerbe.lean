import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteCover
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootCover
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootIsom
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootLocalIso
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbePointsDescend
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Crystals on the gerbe of square roots of a line

The gerbe of square roots of a line over a point of finite type has a cover finite over it, étale
locally every square root comes from the cover, and comparisons of square roots are finite.  So
over a prestack whose points over reduced algebras come from reduced algebras of finite type the
de Rham map of the gerbe is universally left adjointable.

## Main results

* `LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj`
-/

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The slice of the gerbe of square roots at a point over a reduced algebra of finite type has
universally left adjointable de Rham map. -/
theorem isUniversallyLeftAdjointable_deRhamMap_sliceMap_squareRootGerbeProj (v : X.obj)
    (hv : Algebra.FiniteType k (X.p.obj v)) (hv' : IsReduced (X.p.obj v)) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (sliceMap (squareRootGerbeProj L) v)) := by
  obtain ⟨Qc, mc, hfin, hlift⟩ := exists_finite_squareRootPoint L v
  let F := squareRootGerbeProj L
  let W := sliceTotal F v
  let mk : ∀ Q : SquareRootPoint L, (v ⟶ Q.point) → W.obj := fun Q m =>
    (⟨Q, m⟩ : (F.toFunctor ⋙ coyoneda.obj (op v)).Elements)
  have hom : ∀ {a b : W.obj} (μ : a.1 ⟶ b.1), a.2 ≫ (μ : SquareRootPoint.Hom _ _).point = b.2 →
      Nonempty (a ⟶ b) := fun μ h => ⟨CategoryOfElements.homMk _ _ μ h⟩
  refine isUniversallyLeftAdjointable_deRhamMap_of_finite_cover hv hv' (sliceMap F v)
    (sliceToPoints v) (isPointwiseEquivalence_deRhamMap_sliceToPoints v) (mk Qc mc) ?_ ?_ ?_
  · rw [ClassicalPrestack.valueAt_comp, valueAt_sliceToPoints]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (eqToHom ((sliceMap F v).w_obj (mk Qc mc)))).2) hfin
  · rintro ⟨Q, m⟩ hx
    change SquareRootPoint L at Q
    change v ⟶ Q.point at m
    obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule (X.p.obj Q.point) Q.root).FG)
    obtain ⟨Q₀, μ, m₀, hft, hinj, hm₀, -⟩ :=
      SquareRootPoint.exists_descend_families Q m hv G G hG hG
    obtain ⟨Y, f, g, hfg, hg, huniv⟩ := exists_finite_pushout_squareRootPoint mc m₀ hfin
    have hred : IsReduced (X.p.obj Q₀.point) :=
      have : IsReduced (X.p.obj Q.point) := hx
      isReduced_of_injective (X.p.map μ.point).hom.toRingHom hinj
    refine ⟨mk Q₀ m₀, hom (a := mk Q₀ m₀) (b := mk Q m) μ hm₀, hft, hred,
      mk Y (mc ≫ f.point), CategoryOfElements.homMk _ _ f rfl,
      CategoryOfElements.homMk _ _ g hfg.symm, hg, fun y' _ f' g' => ?_⟩
    have hf : mc ≫ (f'.1 : Qc ⟶ y'.1).point = y'.2 := f'.2
    have hg' : m₀ ≫ (g'.1 : Q₀ ⟶ y'.1).point = y'.2 := g'.2
    obtain ⟨χ, ⟨hχf, hχg⟩, hu⟩ := huniv y'.1 f'.1 g'.1 (hf.trans hg'.symm)
    refine ⟨CategoryOfElements.homMk _ _ χ ?_, ⟨CategoryOfElements.ext _ _ _ hχf,
      CategoryOfElements.ext _ _ _ hχg⟩, fun χ' hχ' => CategoryOfElements.ext _ _ _
        (hu χ'.1 ⟨congrArg Subtype.val hχ'.1, congrArg Subtype.val hχ'.2⟩)⟩
    change (mc ≫ f.point) ≫ χ.point = y'.2
    exact (Category.assoc _ _ _).trans ((congrArg (mc ≫ ·)
      ((SquareRootPoint.comp_point _ _).symm.trans
      (congrArg SquareRootPoint.Hom.point hχf))).trans hf)
  · intro K _ _ φ
    let K' := AlgebraicClosure K
    obtain ⟨r, hr⟩ := hlift (CommAlgCat.of k K') (Field.toIsField K')
      (fun x => by
        obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
        exact ⟨y, by rw [← hy, pow_two]⟩)
      ((φ : X.p.obj v ⟶ CommAlgCat.of k K) ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k K K'))
    refine ⟨K', inferInstance, inferInstance, IsScalarTower.toAlgHom k K K',
      fun x ι hx hι P => ?_⟩
    obtain ⟨Q, m⟩ := x
    change SquareRootPoint L at Q
    change v ⟶ Q.point at m
    have hval : (φ ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k K K') ≫ ι : X.p.obj v ⟶ _) =
        X.p.map m := by
      exact hι.trans ((ClassicalPrestack.valueAt_comp _ _ _).trans
        ((congrArg (fun g => g ≫ eqToHom _) (valueAt_sliceToPoints v _)).trans
          (Category.comp_id _)))
    obtain ⟨χ, ⟨-, hχ⟩, -⟩ := ClassicalPrestack.existsUnique_factor X mc m
      (r ≫ (ι : CommAlgCat.of k K' ⟶ X.p.obj Q.point))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans
        ((Category.assoc _ _ _).trans hval)))
    have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
    obtain ⟨Q₂, μ, n, hn, het, hP⟩ := exists_etale_hom_squareRootPoint h2 χ P
    refine ⟨mk Q₂ (m ≫ μ.point), CategoryOfElements.homMk _ _ μ rfl,
      hom (a := mk Qc mc) (b := mk Q₂ (m ≫ μ.point)) n ?_,
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 het).2, hP⟩
    change mc ≫ n.point = m ≫ μ.point
    rw [hn, ← Category.assoc, hχ]

/-- **Crystals on the gerbe of square roots of a line**: when every point over a reduced algebra
comes from one over a reduced algebra of finite type, the de Rham map of the gerbe is universally
left adjointable. -/
theorem isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj
    (hX : ∀ x : X.obj, IsReduced (X.p.obj x) → ∃ v : X.obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k (X.p.obj v) ∧ IsReduced (X.p.obj v)) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (squareRootGerbeProj L)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine isUniversallyLeftAdjointable_deRhamMap_of_slices _ fun x hx => ?_
  obtain ⟨v, hvx, hv, hv'⟩ := hX x hx
  exact ⟨v, hvx,
    isUniversallyLeftAdjointable_deRhamMap_sliceMap_squareRootGerbeProj L v hv hv'⟩

end LanglandsSpectral
