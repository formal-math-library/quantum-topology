import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.LanglandsTheory.RankOne.SkyscraperTwoPoints
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyLaws

/-!
# Sheaves on two points and pullback from the point

A sheaf on two points is a pair of sheaves on the point.  The pair of the structure sheaf and a
zero sheaf is not pulled back from the point: no functor reads it.

## Main results

* `LanglandsStatement.exists_sheaf_twoPoints`: sheaves on two points with given values.
* `LanglandsStatement.exists_forall_not_isPullbackToPoint`: a sheaf that is read by no functor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] [CommRing k] in
/-- Maps to the factors of a product have any two values at some vertex. -/
theorem exists_app_eq_of_isIso_lift {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) [IsIso (lift f g)]
    (a : B _⦋0⦌) (b : C _⦋0⦌) : ∃ s : A _⦋0⦌, f.app _ s = a ∧ g.app _ s = b := by
  have hf : inv (lift f g) ≫ f = fst _ _ := by rw [IsIso.inv_comp_eq, lift_fst]
  have hg : inv (lift f g) ≫ g = snd _ _ := by rw [IsIso.inv_comp_eq, lift_snd]
  let p : (B ⊗ C) _⦋0⦌ := (a, b)
  exact ⟨(inv (lift f g)).app _ p, ConcreteCategory.congr_hom (NatTrans.congr_app hf _) p,
    ConcreteCategory.congr_hom (NatTrans.congr_app hg _) p⟩

/-- **Sheaves on two points have any two values.** -/
theorem exists_sheaf_twoPoints (i : Bool)
    (a b : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    ∃ s : (Prestack.QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.underlyingPullback (twoPointPrestack.sect k i)).app _ s = a ∧
        (Prestack.underlyingPullback (twoPointPrestack.sect k !i)).app _ s = b :=
  have := isIso_lift_sect (k := k) i
  exists_app_eq_of_isIso_lift _ _ a b

/-- **Some sheaf on two points is not pulled back from the point**: the pair of the structure
sheaf and a zero sheaf. -/
theorem exists_forall_not_isPullbackToPoint [Nontrivial k] :
    ∃ s : (Prestack.QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌,
      ∀ c, ¬ IsPullbackToPoint
        (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ Prestack.QCoh (twoPointPrestack k)) c := by
  obtain ⟨z, hz⟩ := exists_isZeroVertex_point (k := k)
  obtain ⟨s, hs, hs'⟩ := exists_sheaf_twoPoints true (Prestack.structureSheaf (Prestack.point k)) z
  refine ⟨s, fun c hc => ?_⟩
  have := quasicategory_sheaves (Prestack.point k)
  have h := (hc.areNaturallyEquivalent (twoPointPrestack.sect k true)).symm.trans
    (hc.areNaturallyEquivalent (twoPointPrestack.sect k !true))
  rw [const_comp, const_comp, hs, hs'] at h
  obtain ⟨φ⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h (stdSimplex.obj₀Equiv.symm 0)
  rw [InfinityCat.const_app_zero, InfinityCat.const_app_zero] at φ
  exact not_isZeroVertex_of_iso_structureSheaf φ.symm hz

end LanglandsStatement

end
