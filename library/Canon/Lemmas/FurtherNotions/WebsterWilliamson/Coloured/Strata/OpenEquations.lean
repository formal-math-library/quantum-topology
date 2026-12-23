import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.CoordinateEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.EntryEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.OpenCover

/-!
# Closed substacks in an open substack

Let a function be invertible on a closed substack of a quotient stack. Then the closed substack lies
in the open substack where the function is invertible, and its cohomology can be computed there.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.bijective_mapExactFunctor_comp_of_isUnit`
-/

universe w w'

open CategoryTheory Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- If an element of a ring is invertible modulo an ideal, then its localisation has the same
quotient. -/
theorem bijective_quotientMap_away {A : Type*} [CommRing A] {I : Ideal A} {a : A}
    (ha : IsUnit (Ideal.Quotient.mk I a)) {I' : Ideal (Localization.Away a)}
    (hI : I.map (algebraMap A (Localization.Away a)) = I')
    (h : I ≤ I'.comap (algebraMap A (Localization.Away a))) :
    Function.Bijective (Ideal.quotientMap I' (algebraMap A (Localization.Away a)) h) := by
  subst hI
  let f : Localization.Away a →+* A ⧸ I := IsLocalization.Away.lift a ha
  have hf : f.comp (algebraMap A _) = Ideal.Quotient.mk I := IsLocalization.Away.lift_comp ..
  have hI (b : Localization.Away a) (hb : b ∈ I.map (algebraMap A (Localization.Away a))) :
      f b = 0 := by
    have h : I.map (algebraMap A (Localization.Away a)) ≤ RingHom.ker f := by
      refine Ideal.map_le_iff_le_comap.2 fun b hb ↦ ?_
      exact congr($hf b).trans (Ideal.Quotient.eq_zero_iff_mem.2 hb)
    exact h hb
  refine Function.bijective_iff_has_inverse.2 ⟨Ideal.Quotient.lift _ f hI, fun b ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact congr($hf b)
  · have key : (Ideal.quotientMap _ (algebraMap A (Localization.Away a)) h).comp f =
        Ideal.Quotient.mk _ := by
      refine IsLocalization.ringHom_ext (.powers a) ?_
      rw [RingHom.comp_assoc, hf]
      rfl
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact congr($key b)

/-- The localisations at a function are the fibre products of the open substack where it is
invertible. -/
theorem SemiInvariant.isUniversal_inclusion {k : Type} [CommRing k] {S : QuotientStack k}
    (f : SemiInvariant S) {A : Type} [CommRing A] [Algebra k A] (y : S.Points A) :
    f.openPart.inclusion.IsUniversal y (awayPoint f y) 1 where
  smul_onPoints := one_smul _ _
  existsUnique {C} _ _ g x' t h := by
    have hg : IsUnit (g (f.value y)) := by
      rw [f.map_value, ← h]
      exact (f.associated_value_smul t x'.1).isUnit_iff.2 x'.2
    obtain ⟨g', rfl, hg'⟩ := existsUnique_comp_away _ g hg
    refine ⟨(g', t), ⟨rfl, Subtype.ext (h.trans (mapPoint_comp g' _ y)), ?_⟩, fun ⟨u, s⟩ h' ↦ ?_⟩
    · exact (congrArg (· * t) (map_one (mapGroup (S := S) g'))).trans (one_mul t)
    · refine Prod.ext (hg' u h'.1) (Eq.trans ?_ h'.2.2)
      exact ((congrArg (· * s) (map_one (mapGroup (S := S) u))).trans (one_mul s)).symm

namespace Equations

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : Equations S} {f : SemiInvariant S}
  (hf : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    IsUnit (Ideal.Quotient.mk (E.ideal x) (f.value x))) (b : ℤ)
  {Y : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {s : Charts.constantSheaf F ℓ ∅ b ⟶ Y}
  (hs : IsOpenQuotient (Charts.openSubstack_of_hom F E.openPart) s)
  {Y' : Sheaf (etaleTopology (Weil.openSubstack f.openPart) F) (ModuleCat.{0} ℤ_[ℓ])}
  {s' : Charts.constantSheaf F ℓ ∅ b ⟶ Y'}
  (hs' : IsOpenQuotient (Charts.openSubstack_of_hom F (E.comap f.openPart.inclusion).openPart) s')
  {r : (inverseImage f.openPart.isSmooth_inclusion ℤ_[ℓ]).obj Y ⟶ Y'}
  (hr : (inverseImage f.openPart.isSmooth_inclusion ℤ_[ℓ]).map s ≫ r =
    (constantIso F f.openPart.isSmooth_inclusion ℓ b).hom ≫ s')

include hf hs hs' hr in
/-- **A closed substack where a function is invertible** has the same cohomology in the open
substack where the function is invertible. -/
theorem bijective_mapExactFunctor_comp_of_isUnit
    [HasExt.{w} (Sheaf (etaleTopology (Weil.openSubstack f.openPart) F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor (inverseImage f.openPart.isSmooth_inclusion ℤ_[ℓ])).comp (Ext.mk₀ r)
        (add_zero n) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  refine bijective_mapExactFunctor_comp_of_isUniversal f.openPart.isSmooth_inclusion b hs hs' hr
    (B := fun q : Chart S F ↦ Localization.Away (f.value q.point))
    (fun q ↦ f.isUniversal_inclusion q.point) (fun _ ↦ le_rfl) (J := J) (fun q h ↦ ?_) X n
  let e := AlgEquiv.ofBijective (Ideal.quotientMapₐ _ _ h) (bijective_quotientMap_away
    (hf _ q.point) (E.map_ideal (IsScalarTower.toAlgHom k q.ring _) q.point) h)
  exact FlasqueComplex.isTorsionEquiv_algEquiv e

end Equations

end WebsterWilliamson.QuotientStack
