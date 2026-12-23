import Canon.FoamCategories.Webster.Proofs.TargetInputs
import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.FirstPlace

/-!
# Cups and caps at every place

A cup or cap slides past a red strand beside it, by two crossings. These are equivalences and
commute with shifts. So what holds for the functors of the cup and the cap at the first place of
every row, and is kept by such equivalences, holds at every place.

## Main results

* `FurtherNotions.WebsterTrace.exists_slide`: the slide of an arc by an equivalence.
* `FurtherNotions.WebsterTrace.nonempty_adjunction_cap_cup`: a cap, shifted by `(-2⟨μ, ρ⟩)[2ρ^∨(μ)]`, is
  left adjoint to the cup.
-/

noncomputable section

universe u v

open CategoryTheory Limits

namespace FurtherNotions.WebsterTrace

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ}

section Cast

variable {l : ℕ} {ls ls' : Fin l → I → ℕ}

/-- Identifications of equal rows are adjoint. -/
theorem nonempty_adjunction_castFunctor (h : ls = ls') :
    Nonempty (castFunctor (C := C) (Q := Q) (D := D) h ⊣ castFunctor h.symm) := by
  subst h
  exact ⟨Adjunction.id⟩

/-- Identifications of equal rows are inverse. -/
theorem nonempty_castFunctor_comp (h : ls = ls') :
    Nonempty (castFunctor (C := C) (Q := Q) (D := D) h ⋙ castFunctor h.symm ≅ 𝟭 _) := by
  subst h
  exact ⟨Functor.rightUnitor _⟩

/-- Identifications of equal rows commute with shifts. -/
theorem nonempty_shiftAll_castFunctor (h : ls = ls') (a t : ℤ) :
    Nonempty (shiftAll C Q D ls a t ⋙ castFunctor h ≅
      castFunctor h ⋙ shiftAll C Q D ls' a t) := by
  subst h
  exact ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩

end Cast

variable [Fintype I] [DecidableEq I] [NeZero D] {w : List I}

/-- A crossing of neighbours is an equivalence. -/
theorem exists_isPositiveCrossing_isEquivalence (hC : C.IsFiniteType) {n : ℕ}
    (lam : Fin n → I → ℕ) (i : Fin (n - 1)) :
    ∃ Φ, IsPositiveCrossing C D Q lam i Φ ∧ Φ.IsEquivalence := by
  obtain ⟨Φ, hΦ⟩ := exists_isPositiveCrossing (C := C) (D := D) (Q := Q) (lam := lam) (i := i)
    fun ν => by
      have := finite_carrier_crossingBimodule Q C D lam i ν
      exact exists_isDerivedTensor C Q D (hasUpperResolutions_of_isFiniteType hC lam ν) _
  exact ⟨Φ, hΦ, hasCrossingEquivalences (w := []) hC (fun p => (lam p, true)) i Φ hΦ⟩

variable {l : ℕ}

/-- **An arc slides to the next place** by an equivalence. -/
theorem exists_slide (hC : C.IsFiniteType) (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index)
    (lam : Fin (l + 2) → I → ℕ) {j j' : Fin (l + 1)} (hj : (j' : ℕ) = j + 1)
    (hd : lam j'.succ = dualWeight C w (lam j'.castSucc)) :
    ∃ (mu : Fin (l + 2) → I → ℕ) (e : mu ∘ gapSkip j = lam ∘ gapSkip j')
      (Ψ : Cat C Q D mu ≌ Cat C Q D lam),
      mu j.castSucc = lam j'.castSucc ∧ mu j.succ = lam j'.succ ∧
      (∀ Φ Φ', IsCup C D Q w mu j Φ → IsCup C D Q w lam j' Φ' →
        Nonempty (castFunctor e.symm ⋙ Φ ⋙ Ψ.functor ≅ Φ')) ∧
      ∀ Γ Γ', IsCap C D Q w mu j Γ → IsCap C D Q w lam j' Γ' →
        Nonempty (Γ' ≅ Ψ.inverse ⋙ Γ ⋙ castFunctor e) := by
  have hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν :=
    hasUpperResolutions_of_isFiniteType hC
  have hprod : HasReducedProducts k Q :=
    hasReducedProducts (Fact.out (p := IsParameterPolynomials C Q))
  have hS : HasSlidingArcs C Q w D :=
    hasSlidingArcs_of_steps hprod (hasSlideSteps hD hw) (hasEndAcyclicity hw)
  let i₁ : Fin (l + 2 - 1) := ⟨j + 1, by omega⟩
  let i₂ : Fin (l + 2 - 1) := ⟨j, by omega⟩
  have hij : (i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
      (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j := .inl ⟨rfl, rfl, hj⟩
  have hτ := movesGap_crossingPerm hij
  obtain ⟨mu, rfl⟩ : ∃ mu : Fin (l + 2) → I → ℕ,
      lam = (mu ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹ :=
    ⟨(lam ∘ ⇑(crossingPerm i₂)) ∘ ⇑(crossingPerm i₁), funext fun a => by simp⟩
  have h₁ : mu j.castSucc = _ := hτ.comp_castSucc mu
  have h₂ : mu j.succ = (mu ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.succ :=
    congrArg mu (Equiv.Perm.eq_inv_iff_eq.2 hτ.second)
  have hlab : mu j.succ = dualWeight C w (mu j.castSucc) := by
    rw [h₁, h₂]
    exact hd
  obtain ⟨Φ₁, hΦ₁, _⟩ := exists_isPositiveCrossing_isEquivalence (Q := Q) (D := D) hC mu i₁
  obtain ⟨Φ₂, hΦ₂, _⟩ := exists_isPositiveCrossing_isEquivalence (Q := Q) (D := D) hC
    (mu ∘ ⇑(crossingPerm i₁)⁻¹) i₂
  have hΨ := IsBraidingFunctor.comp (inversions_crossingPerm_mul_adjacent (by omega)) hprod
      (fun ν => hres _ ν) (fun ν => hres _ ν) (isBraidingFunctor_of_isPositiveCrossing hΦ₁)
      (isBraidingFunctor_of_isPositiveCrossing hΦ₂)
  obtain ⟨hcup, hcap⟩ := hS mu j j' i₁ i₂ hij hlab
  have e := hτ.comp_gapSkip mu
  obtain ⟨c⟩ := nonempty_castFunctor_comp (C := C) (Q := Q) (D := D) e.symm
  refine ⟨mu, e, (Φ₁ ⋙ Φ₂).asEquivalence, h₁, h₂, fun Φ Φ' hΦ hΦ' => ?_, fun Γ Γ' hΓ hΓ' => ?_⟩
  · obtain ⟨i⟩ := nonempty_iso_cup_braiding hres hcup e h₁ hΦ hΨ hΦ'
    exact ⟨Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight c Φ' ≪≫ Φ'.leftUnitor⟩
  · obtain ⟨i⟩ := nonempty_iso_braiding_cap hres (hcap hj) e h₁ hΨ hΓ' hΓ
    exact ⟨Γ'.leftUnitor.symm ≪≫
      Functor.isoWhiskerRight (Φ₁ ⋙ Φ₂).asEquivalence.counitIso.symm Γ' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ c.symm ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ i) (castFunctor e))⟩

/-- Functors of cups and caps exist in finite type. -/
theorem exists_isCup_and_isCap (hC : C.IsFiniteType) (lam : Fin (l + 2) → I → ℕ)
    (j : Fin (l + 1)) :
    (∃ Φ, IsCup C D Q w lam j Φ) ∧ ∃ Γ, IsCap C D Q w lam j Γ := by
  have := finite_cupBimodule C D Q w lam j
  have := finite_capBimodule C D Q w lam j
  exact ⟨exists_isCup fun ν => exists_isDerivedTensor C Q D
      (hasUpperResolutions_of_isFiniteType hC _ ν) _,
    exists_isCap fun ν => exists_isDerivedTensor C Q D
      (hasUpperResolutions_of_isFiniteType hC _ _) _⟩

/-- **A cap, shifted by `(-2⟨μ, ρ⟩)[2ρ^∨(μ)]`, is left adjoint to the cup**, for all labels, places
and outer strands. -/
theorem nonempty_adjunction_cap_cup (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hD : (D : ℤ) = C.index) {lam : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    (hd : lam j.succ = dualWeight C w (lam j.castSucc))
    {Φ : Cat C Q D (lam ∘ gapSkip j) ⥤ Cat C Q D lam} (hΦ : IsCup C D Q w lam j Φ)
    {Γ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ gapSkip j)} (hΓ : IsCap C D Q w lam j Γ) :
    Nonempty (Γ ⋙ shiftAll C Q D _ (-(D * twoRho C w (lam j.castSucc)))
      (twoRhoCheck C w (lam j.castSucc)) ⊣ Φ) := by
  obtain ⟨n, hn⟩ : ∃ n, (j : ℕ) = n := ⟨_, rfl⟩
  induction n generalizing lam j with
  | zero =>
    obtain rfl : j = 0 := Fin.ext hn
    exact nonempty_adjunction_cap_cup_zero hC hw hd hΦ hΓ
  | succ n ih =>
    let j₀ : Fin (l + 1) := ⟨n, by omega⟩
    obtain ⟨mu, e, Ψ, h₁, h₂, hcup, hcap⟩ := exists_slide (Q := Q) (j := j₀) hC hw hD lam hn hd
    obtain ⟨⟨Φ₀, hΦ₀⟩, Γ₀, hΓ₀⟩ := exists_isCup_and_isCap (D := D) (Q := Q) (w := w) hC mu j₀
    obtain ⟨a⟩ := ih (by rw [h₁, h₂, hd]) hΦ₀ hΓ₀ rfl
    obtain ⟨cup⟩ := hcup _ _ hΦ₀ hΦ
    obtain ⟨cap⟩ := hcap _ _ hΓ₀ hΓ
    obtain ⟨b⟩ := nonempty_adjunction_castFunctor (C := C) (Q := Q) (D := D) e
    obtain ⟨s⟩ := nonempty_shiftAll_castFunctor (C := C) (Q := Q) (D := D) e
      (-(D * twoRho C w (mu j₀.castSucc))) (twoRhoCheck C w (mu j₀.castSucc))
    rw [← h₁]
    exact ⟨((Ψ.symm.toAdjunction.comp (a.comp b)).ofNatIsoRight cup).ofNatIsoLeft <|
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Γ₀ s ≪≫
        (Functor.associator _ _ _).symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight cap.symm _⟩

end FurtherNotions.WebsterTrace

end
