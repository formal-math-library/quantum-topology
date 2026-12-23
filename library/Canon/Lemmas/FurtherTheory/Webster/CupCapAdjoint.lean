import Canon.Lemmas.FurtherTheory.Webster.CapEvaluation
import Canon.Lemmas.FurtherTheory.Webster.VectorCup
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.Support
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.TwoEndBlock
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.Blocks
import Canon.Lemmas.RootSystem.LongestWords

/-!
# A cap over the empty row is the shifted left adjoint of the cup

The trace is an adjoint of the coevaluation with the shift `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`. Over the empty row
of red strands the functor of a cap is the left adjoint of the functor of the cup on the same ends
with this shift.

## Main results

* `FurtherTheory.WebsterCups.adjunctionOfFactor`: functors between products of categories that are
  adjoint on one factor and zero on the others are adjoint.
* `FurtherTheory.WebsterCups.exists_leftAdjoint_of_isCap`: the cap and the left adjoint of the cup.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FurtherTheory.WebsterCups

section Products

open scoped Classical
open FloerLinks.Webster (insertFactor insertFactorEval)
open KhovanovStudies.WebsterCrossingAdjoint (evalAdjInsert insertAdjEval isZero_insertFactor)

variable {J J' : Type*} {𝒜 : J → Type*} {ℬ : J' → Type*} [∀ j, Category (𝒜 j)]
  [∀ j, Category (ℬ j)]

/-- A functor to a product that is zero away from one factor is that factor with zeros inserted. -/
def isoInsertFactor {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ ∀ j, 𝒜 j) {c : ∀ j, 𝒜 j}
    (hc : ∀ j, IsZero (c j)) (i : J) (hF : ∀ X j, j ≠ i → IsZero (F.obj X j)) :
    F ≅ (F ⋙ Pi.eval 𝒜 i) ⋙ insertFactor c i :=
  NatIso.pi' fun j =>
    if h : j = i then by
      subst h
      exact (Functor.isoWhiskerLeft (F ⋙ Pi.eval 𝒜 j) (insertFactorEval c j)).symm
    else NatIso.ofComponents
      (fun X => (hF X j h).iso (isZero_insertFactor c hc i _ h))
      fun {X Y} f => (hF X j h).eq_of_src _ _

/-- Functors between products of categories that are adjoint on one factor of each and zero on the
others are adjoint. -/
def adjunctionOfFactor {F : (∀ j, 𝒜 j) ⥤ ∀ j, ℬ j} {G : (∀ j, ℬ j) ⥤ ∀ j, 𝒜 j} {i : J} {i' : J'}
    {K : 𝒜 i ⥤ ℬ i'} {R : ℬ i' ⥤ 𝒜 i} (a : K ⊣ R) (e : F ⋙ Pi.eval ℬ i' ≅ Pi.eval 𝒜 i ⋙ K)
    (e' : G ⋙ Pi.eval 𝒜 i ≅ Pi.eval ℬ i' ⋙ R) {c : ∀ j, 𝒜 j} (hc : ∀ j, IsZero (c j))
    {c' : ∀ j, ℬ j} (hc' : ∀ j, IsZero (c' j)) (hF : ∀ X j, j ≠ i' → IsZero (F.obj X j))
    (hG : ∀ X j, j ≠ i → IsZero (G.obj X j)) : F ⊣ G :=
  (((evalAdjInsert c hc i).comp (a.comp (insertAdjEval c' hc' i'))).ofNatIsoLeft
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
      (isoInsertFactor F hc' i' hF).symm)).ofNatIsoRight
    (Functor.isoWhiskerRight e'.symm _ ≪≫ (isoInsertFactor G hc i hG).symm)

end Products

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (HasUpperResolutions castBlock derivedShiftAdd derivedShiftZero
  shiftAllAdd shiftAllZero)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] {w : List I}
  {lam mu : I → ℕ}

section Shifts

variable {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

variable (C Q D ls ν) in
/-- The shift by `(-a)[-t]` is left adjoint to the shift by `(a)[t]`, its inverse. -/
def shiftAdjunction (a t : ℤ) : shift C Q D ls ν (-a) (-t) ⊣ shift C Q D ls ν a t :=
  (CategoryTheory.Equivalence.mk _ _
    ((derivedShiftZero C Q D ls ν).symm ≪≫ eqToIso (by rw [neg_add_cancel, neg_add_cancel]) ≪≫
      (derivedShiftAdd C Q D ls ν (-a) (-t) a t).symm)
    (derivedShiftAdd C Q D ls ν a t (-a) (-t) ≪≫
      eqToIso (by rw [add_neg_cancel, add_neg_cancel]) ≪≫ derivedShiftZero C Q D ls ν)).toAdjunction

/-- The linear maps into a shifted graded space are the shifted linear maps. -/
def shiftHomFunctorIso (a : ℤ) :
    gradingShift C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0 (-a) ⋙ homFunctor C Q D w lam mu 0 ≅
      homFunctor C Q D w lam mu a :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom := ⟨LinearMap.id, fun n f hf j x hx => by
        have h : f.1 x ∈ M.obj.deg (j + (n - -0) - -a) := hf j x hx
        show f.1 x ∈ M.obj.deg (j + (n - -a))
        rwa [show j + (n - -a) = j + (n - -0) - -a by omega]⟩
      inv := ⟨LinearMap.id, fun n f hf j x hx => by
        have h : f.1 x ∈ M.obj.deg (j + (n - -a)) := hf j x hx
        show f.1 x ∈ M.obj.deg (j + (n - -0) - -a)
        rwa [show j + (n - -0) - -a = j + (n - -a) by omega]⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

variable (C Q D w lam mu) in
/-- The same for complexes. -/
def shiftHomComplexIso (a t : ℤ) :
    shiftComplex C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0 a t ⋙ homComplex C Q D w lam mu 0 0 ≅
      homComplex C Q D w lam mu a t :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
    (Functor.isoWhiskerLeft ((scaledComplexes C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0).ι ⋙
        shiftFunctor (CochainComplex (EmptyMod C Q D) ℤ) t)
      (Functor.isoWhiskerLeft ((gradingShift C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0
          (-a)).mapHomologicalComplex (ComplexShape.up ℤ))
        (Functor.isoWhiskerRight (shiftFunctorZero (CochainComplex (EmptyMod C Q D) ℤ) ℤ)
          ((homFunctor C Q D w lam mu 0).mapHomologicalComplex (ComplexShape.up ℤ)) ≪≫
            Functor.leftUnitor _) ≪≫
        NatIso.mapHomologicalComplex (shiftHomFunctorIso a) (ComplexShape.up ℤ)))

variable (C Q D w lam mu) in
/-- The same in the derived categories. -/
def shiftDerivedHomIso (a t : ℤ) :
    shift C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0 a t ⋙ derivedHom C Q D w lam mu 0 0 ≅
      derivedHom C Q D w lam mu a t :=
  (Localization.whiskeringLeftFunctor' (scaledQuasiIso C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0).Q
    (scaledQuasiIso C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0)
    (ScaledDerivedCategory C Q D ![lam, mu] (content C w lam))).preimageIso
      (Functor.isoWhiskerRight (shiftHomComplexIso C Q D w lam mu a t)
        (scaledQuasiIso C Q D ![lam, mu] (content C w lam)).Q)

end Shifts

/-- A functor to the empty row that is left adjoint to the linear maps out of `L_λ` on one block is,
shifted back, left adjoint to the shifted linear maps. -/
theorem nonempty_adjunction_of_block {ls : Fin 0 → I → ℕ} (h : ls = Fin.elim0) {a t : ℤ}
    {Φ : Cat C Q D ls ⥤ Cat C Q D ![lam, mu]}
    (hΦ : ∀ X ν, ν ≠ content C w lam → IsZero (Φ.obj X ν))
    (e : Φ ⋙ Pi.eval _ (content C w lam) ≅ Pi.eval _ (0 : Multiset I) ⋙
      castBlock C Q D h (rfl : (0 : Multiset I) = 0) ⋙ derivedHom C Q D w lam mu a t)
    {Ψ : Cat C Q D ![lam, mu] ⥤ Cat C Q D ls}
    {E : ScaledDerivedCategory C Q D ![lam, mu] (content C w lam) ⥤
      ScaledDerivedCategory C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0}
    (aE : E ⊣ derivedHom C Q D w lam mu 0 0)
    (e₀ : Ψ ⋙ Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D h (rfl : (0 : Multiset I) = 0) ≅
      Pi.eval _ (content C w lam) ⋙ E) :
    Nonempty (Ψ ⋙ shiftAll C Q D ls (-a) (-t) ⊣ Φ) := by
  subst h
  refine ⟨adjunctionOfFactor (aE.comp (shiftAdjunction C Q D Fin.elim0 0 a t))
    (i := content C w lam) (i' := (0 : Multiset I)) ?_ ?_ (isZero_zeroObj C Q D ![lam, mu])
    (isZero_zeroObj C Q D Fin.elim0)
    (fun X ν hν => haveI := TensorProductAlgebra.subsingleton_of_no_red Q Fin.elim0 hν
      KhovanovStudies.WebsterBlocks.isZero_of_subsingleton_algebra C Q D Fin.elim0 _) hΦ⟩
  · exact Functor.isoWhiskerRight e₀ (shift C Q D Fin.elim0 0 (-a) (-t))
  · exact e ≪≫ Functor.isoWhiskerLeft _ (Functor.leftUnitor _ ≪≫
      (shiftDerivedHomIso C Q D w lam mu a t).symm)

variable [DecidableEq I]

/-- **A cap over the empty row is the left adjoint of the cup, shifted as the cup is.** -/
theorem exists_leftAdjoint_of_isCap {a t : ℤ}
    (hres : HasUpperResolutions C Q D ![lam, mu] (content C w lam))
    {Φ : Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ![lam, mu]}
    (hΦ : ∀ X ν, ν ≠ content C w lam → IsZero (Φ.obj X ν))
    (e : Φ ⋙ Pi.eval _ (content C w lam) ≅ Pi.eval _ (0 : Multiset I) ⋙
      castBlock C Q D (Subsingleton.elim (![lam, mu] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
        (rfl : (0 : Multiset I) = 0) ⋙ derivedHom C Q D w lam mu a t)
    {Ψ : Cat C Q D ![lam, mu] ⥤ Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap C D Q w ![lam, mu] (0 : Fin 1) Ψ) :
    ∃ T : Cat C Q D ![lam, mu] ⥤ Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)),
      Nonempty (T ⊣ Φ) ∧ Nonempty (Ψ ≅ T ⋙ shiftAll C Q D _ a t) := by
  obtain ⟨E, ⟨aE⟩, ⟨e₀⟩⟩ := exists_adjunction_of_isCap hres hΨ
  exact ⟨Ψ ⋙ shiftAll C Q D _ (-a) (-t), nonempty_adjunction_of_block _ hΦ e aE e₀,
    ⟨(Functor.rightUnitor Ψ).symm ≪≫ Functor.isoWhiskerLeft Ψ ((shiftAllZero C Q D _).symm ≪≫
      eqToIso (by rw [neg_add_cancel, neg_add_cancel]) ≪≫
      (shiftAllAdd C Q D _ (-a) (-t) a t).symm)⟩⟩

/-- **For the vector representation of `𝔰𝔩_(n + 1)` the cap is the left adjoint of the cup, with the
shift `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`.** -/
theorem exists_leftAdjoint_of_isCap_vector {n : ℕ} {Q : Fin n → Fin n → MvPolynomial (Fin 2) k}
    [Fact (IsParameterPolynomials (CartanDatum.typeA n) Q)] {w : List (Fin n)} {lam mu : Fin n → ℕ}
    (hw : (CartanDatum.typeA n).IsLongestWord w) (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0)
    (hmu : ∀ i, mu i = if (i : ℕ) + 1 = n then 1 else 0)
    (hres : HasUpperResolutions (CartanDatum.typeA n) Q D ![lam, mu]
      (content (CartanDatum.typeA n) w lam))
    {Φ : Cat (CartanDatum.typeA n) Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA n) Q D ![lam, mu]}
    (hΦ : IsCup (CartanDatum.typeA n) D Q w ![lam, mu] (0 : Fin 1) Φ)
    {Ψ : Cat (CartanDatum.typeA n) Q D ![lam, mu] ⥤
      Cat (CartanDatum.typeA n) Q D (![lam, mu] ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap (CartanDatum.typeA n) D Q w ![lam, mu] (0 : Fin 1) Ψ) :
    ∃ T, Nonempty (T ⊣ Φ) ∧ Nonempty (Ψ ≅ T ⋙ shiftAll (CartanDatum.typeA n) Q D _
      (D * twoRho (CartanDatum.typeA n) w lam)
      (-(twoRhoCheck (CartanDatum.typeA n) w lam : ℤ))) := by
  obtain rfl : mu = dualWeight (CartanDatum.typeA n) w lam :=
    funext fun i => (hmu i).trans (dualWeight_vector hw hlam i).symm
  obtain ⟨e⟩ := nonempty_iso_coevaluationFunctor_vector hw hlam hΦ
  exact exists_leftAdjoint_of_isCap hres (fun X _ => isZero_isCup _ D Q w hΦ X) e hΨ

/-- The case of `𝔰𝔩₂`, where the block has the resolutions. -/
theorem exists_leftAdjoint_of_isCap_sl2 {k : Type} [Field k]
    {P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k}
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)]
    {Φ : Cat (CartanDatum.typeA 1) P D (fundamentalEnds ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA 1) P D fundamentalEnds}
    (hΦ : IsCup (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Φ)
    {Ψ : Cat (CartanDatum.typeA 1) P D fundamentalEnds ⥤
      Cat (CartanDatum.typeA 1) P D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Ψ) :
    ∃ T, Nonempty (T ⊣ Φ) ∧ Nonempty (Ψ ≅ T ⋙ shiftAll (CartanDatum.typeA 1) P D _ D (-1)) := by
  have h1 : twoRho (CartanDatum.typeA 1) [0] (fun _ => 1) = 1 := by decide
  have h2 : twoRhoCheck (CartanDatum.typeA 1) [0] (fun _ => 1) = 1 := by decide
  have h := exists_leftAdjoint_of_isCap_vector CartanDatum.isLongestWord_typeA_one
    (lam := fun _ => 1) (mu := fun _ => 1) (by simp) (by simp)
    (KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds P 0) hΦ hΨ
  rwa [h1, h2, Nat.cast_one, mul_one] at h

end FurtherTheory.WebsterCups
