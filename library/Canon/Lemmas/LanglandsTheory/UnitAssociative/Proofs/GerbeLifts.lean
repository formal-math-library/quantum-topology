import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootCover
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dominant lifts of points over domains along roots of a line

A point over a domain of finite type has a square root of a line after an injective change of
domains of finite type: a component of the finite algebra with a root that dominates it.  So the
prestack of points with roots of lines has points dominating it, as soon as every root of one line
over such a domain comes from it.

## Main results

* `LanglandsTheory.UnitAssociative.exists_dominant_squareRootPoint`
* `LanglandsTheory.UnitAssociative.exists_dominant_lift`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory.UnitAssociative

variable {k : Type u} [Field k] {V : ClassicalPrestack k}

/-- **A point over a domain of finite type has a square root over a larger one.** -/
theorem exists_dominant_squareRootPoint (L : StackLine V) (a : V.obj) [IsDomain (V.p.obj a)]
    [Algebra.FiniteType k (V.p.obj a)] :
    ∃ (Q : SquareRootPoint L) (m : a ⟶ Q.point), IsDomain (V.p.obj Q.point) ∧
      Algebra.FiniteType k (V.p.obj Q.point) ∧ Function.Injective (V.p.map m).hom := by
  obtain ⟨Q, m, hfin, hext⟩ := exists_finite_squareRootPoint L a
  let F := FractionRing (V.p.obj a)
  let K := AlgebraicClosure F
  let φ : V.p.obj a ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (V.p.obj a) K)
  have hφ : Function.Injective φ.hom := by
    change Function.Injective (algebraMap (V.p.obj a) K)
    rw [IsScalarTower.algebraMap_eq (V.p.obj a) F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective (V.p.obj a) F)
  obtain ⟨r, hr⟩ := hext (CommAlgCat.of k K) (Field.toIsField K)
    (fun x => (IsAlgClosed.exists_eq_mul_self x).imp fun _ h => h.symm) φ
  let q : V.p.obj Q.point ⟶ CommAlgCat.of k r.hom.range :=
    CommAlgCat.ofHom r.hom.rangeRestrict
  obtain ⟨b, χ, hχ⟩ := V.exists_lift Q.point q
  have hb : V.p.obj b = CommAlgCat.of k r.hom.range :=
    @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hχ
  have hmap : V.p.map χ = q ≫ eqToHom hb.symm :=
    (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hχ).trans (by simp)
  obtain ⟨N, hN, sq, hs, -, -⟩ := exists_squareRootPoint_push Q χ
  have hft : Algebra.FiniteType k (V.p.obj Q.point) := by
    have : (algebraMap k (V.p.obj Q.point)).FiniteType := by
      rw [← AlgHom.comp_algebraMap (V.p.map m).hom]
      exact (RingHom.FiniteType.of_finite hfin).comp
        (RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType k (V.p.obj a)›)
    exact RingHom.finiteType_algebraMap.1 this
  refine ⟨⟨b, N, hN, sq, hs⟩, m ≫ χ, ?_, ?_, ?_⟩
  · exact (CommAlgCat.algEquivOfIso (eqToIso hb)).toRingEquiv.isDomain_iff.2
      (inferInstanceAs (IsDomain r.hom.range))
  · exact (Algebra.FiniteType.of_surjective r.hom.rangeRestrict
      r.hom.rangeRestrict_surjective).equiv (CommAlgCat.algEquivOfIso (eqToIso hb.symm))
  · have e : V.p.map (m ≫ χ) ≫ eqToHom hb ≫
        CommAlgCat.ofHom (Subalgebra.val r.hom.range) = φ := by
      rw [Functor.map_comp, hmap, ← hr]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact congrArg (V.p.map m ≫ ·) (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
    refine Function.Injective.of_comp
      (f := (eqToHom hb ≫ CommAlgCat.ofHom (Subalgebra.val r.hom.range)).hom) ?_
    intro x y h
    apply hφ
    rw [← e]
    exact h

/-- **Points over domains of finite type lift dominantly along roots of lines**, when the roots of
one of the lines over such domains come from points with roots. -/
theorem exists_dominant_lift {W : ClassicalPrestack k}
    {Φ : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {ι : Type*} {L : ι → StackLine V}
    (P : Hecke.RootFamily Φ L) (i : ι)
    (hsurj : ∀ Q : SquareRootPoint (L i), IsDomain (V.p.obj Q.point) →
      Algebra.FiniteType k (V.p.obj Q.point) →
        ∃ (w : W.obj) (ν : Q ⟶ (P.root i w).point), IsIso (V.p.map ν.point))
    (a : V.obj) [IsDomain (V.p.obj a)] [Algebra.FiniteType k (V.p.obj a)] :
    ∃ (z : W.obj) (m : a ⟶ Φ.obj z), IsDomain (W.p.obj z) ∧
      Algebra.FiniteType k (W.p.obj z) ∧ Function.Injective (V.p.map m).hom := by
  obtain ⟨Q, m, hd, hft, hinj⟩ := exists_dominant_squareRootPoint (L i) a
  obtain ⟨w, ν, hν⟩ := hsurj Q hd hft
  let e := CommAlgCat.algEquivOfIso (asIso (V.p.map ν.point) ≪≫ eqToIso (Φ.w_obj w))
  refine ⟨w, m ≫ ν.point, e.toRingEquiv.isDomain_iff.1 hd, hft.equiv e, ?_⟩
  rw [Functor.map_comp]
  exact (ConcreteCategory.bijective_of_isIso (V.p.map ν.point)).1.comp hinj

end LanglandsTheory.UnitAssociative

end
