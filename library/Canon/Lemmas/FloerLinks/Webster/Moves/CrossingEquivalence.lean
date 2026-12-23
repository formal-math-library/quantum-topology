/-
Lemmas only: crossings are equivalences once the half twist is.
-/
import Canon.Lemmas.FloerLinks.Webster.Assembly
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Lemmas.FoamCategories.Webster.BraidingOne
import Canon.Lemmas.Garside.Inversion

/-!
# Crossings from the half twist

The half twist is a reduced product that begins, and one that ends, with any given crossing.  So
along reduced products of the bimodules the functor of a positive crossing is a first and a last
factor of that of the half twist, and is an equivalence where the latter is.

## Main definitions

* `FloerLinks.Webster.HasHalfTwistEquivalences`: derived tensoring with the bimodule of the
  half twist is an equivalence on every block.

## Main results

* `FloerLinks.Webster.finite_braidingGradedBimodule`: the bimodules have finite dimension.
* `FloerLinks.Webster.hasCrossingEquivalences_of_halfTwist`.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

section General

variable {𝒜 ℬ 𝒞 𝒟 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒞] [Category 𝒟]

/-- A functor is an equivalence where it is a first and a last factor of equivalences. -/
theorem isEquivalence_of_comp_comp (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒞) (H : 𝒟 ⥤ 𝒜)
    [(F ⋙ G).IsEquivalence] [(H ⋙ F).IsEquivalence] : F.IsEquivalence := by
  let L := G ⋙ (F ⋙ G).inv
  let R := (H ⋙ F).inv ⋙ H
  let l : F ⋙ L ≅ 𝟭 𝒜 := (Functor.associator _ _ _).symm ≪≫ (F ⋙ G).asEquivalence.unitIso.symm
  let r : R ⋙ F ≅ 𝟭 ℬ := Functor.associator _ _ _ ≪≫ (H ⋙ F).asEquivalence.counitIso
  let i : R ≅ L := R.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft R l.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight r L ≪≫ L.leftUnitor
  exact (CategoryTheory.Equivalence.mk F L l.symm
    (Functor.isoWhiskerRight i.symm F ≪≫ r)).isEquivalence_functor

end General

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {l : ℕ}

/-- The two counts of inversions agree. -/
theorem inversions_eq_invCount (σ : Equiv.Perm (Fin l)) :
    inversions σ = Garside.Perm.invCount σ :=
  congrArg Finset.card (Finset.ext fun p => by simp [Garside.Perm.mem_inversions])

/-- A crossing of neighbours is the transposition of neighbouring places. -/
theorem crossingPerm_eq_adjSwap {m : ℕ} (i : Fin m) :
    crossingPerm (l := m + 1) i = Garside.Perm.adjSwap i :=
  rfl

variable (C D) in
/-- **The bimodule of a permutation of red strands has finite dimension**, given reduced
products. -/
theorem finite_braidingGradedBimodule (hprod : HasReducedProducts k Q) (lam : Fin l → I → ℕ)
    (σ : Equiv.Perm (Fin l)) (ν : Multiset I) :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
      (braidingGradedBimodule C D Q lam σ ν).carrier) := by
  induction hN : inversions σ using Nat.strong_induction_on generalizing lam σ with
  | _ N ih =>
    by_cases hσ : σ = 1
    · subst hσ
      have h : Fact (IsParameterPolynomials C Q) := inferInstance
      have := TensorProductAlgebra.finite_of_parameters h.out lam ν
      exact Module.Finite.of_surjective
        ({ toFun := fun a => braidingOneEquiv (Q := Q) (lam := lam) (ν := ν) a
           map_add' := map_add _
           map_smul' := fun r a => by
             rw [Algebra.smul_def]
             exact map_smul (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν))
               (algebraMap k (TensorProductAlgebra Q lam ν) r) a } :
          TensorProductAlgebra Q lam ν →ₗ[k] RestrictScalars k (TensorProductAlgebra Q lam ν)
            (braidingGradedBimodule C D Q lam 1 ν).carrier)
        (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).surjective
    · cases l with
      | zero => exact absurd (Subsingleton.elim σ 1) hσ
      | succ m =>
        obtain ⟨i, hi⟩ := Garside.Perm.exists_descent_of_ne_one hσ
        have hlt := Garside.Perm.invCount_mul_adjSwap_of_gt hi
        rw [← inversions_eq_invCount, ← inversions_eq_invCount, ← crossingPerm_eq_adjSwap] at hlt
        have hσ' : σ = σ * crossingPerm (l := m + 1) i * crossingPerm (l := m + 1) i := by
          rw [mul_assoc, Equiv.swap_mul_self, mul_one]
        have hlen : inversions (σ * crossingPerm (l := m + 1) i * crossingPerm (l := m + 1) i) =
            inversions (crossingPerm (l := m + 1) i) +
              inversions (σ * crossingPerm (l := m + 1) i) := by
          rw [← hσ', inversions_swap_lo_hi]
          omega
        have h₂ := ih _ (by omega) (lam ∘ ⇑(crossingPerm (l := m + 1) i)⁻¹)
          (σ * crossingPerm (l := m + 1) i) rfl
        rw [hσ']
        exact finite_braidingGradedBimodule_mul hlen hprod
          (finite_carrier_crossingBimodule Q C D lam i ν) h₂

/-- The functors of a permutation exist. -/
theorem exists_isBraidingFunctor (hprod : HasReducedProducts k Q)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (lam : Fin l → I → ℕ) (σ : Equiv.Perm (Fin l)) :
    ∃ Φ, IsBraidingFunctor C D Q lam σ Φ := by
  have h := fun ν => haveI := finite_braidingGradedBimodule C D hprod lam σ ν
    exists_isDerivedTensor C Q D (hres lam ν) (braidingGradedBimodule C D Q lam σ ν)
  choose K hK using h
  exact ⟨Functor.pi K, fun ν => ⟨K ν, hK ν, ⟨Iso.refl _⟩⟩⟩

variable (C Q D) in
/-- Derived tensoring with the bimodule of the half twist of a row is an equivalence on every
block. -/
abbrev HasHalfTwistEquivalences (w : List I) : Prop :=
  ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (ν : Multiset I)
    (K : ScaledDerivedCategory C Q D (labels C w r) ν ⥤
      ScaledDerivedCategory C Q D (labels C w r ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin n))⁻¹) ν),
    IsDerivedTensor (braidingGradedBimodule C D Q (labels C w r) Fin.revPerm ν) K →
      K.IsEquivalence

variable {w : List I}

/-- The functor of the half twist is an equivalence. -/
theorem isEquivalence_of_halfTwist (hhalf : HasHalfTwistEquivalences C Q D w) {n : ℕ}
    (r : Fin n → (I → ℕ) × Bool) {σ : Equiv.Perm (Fin n)} (hσ : σ = Fin.revPerm)
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w r ∘ ⇑σ⁻¹)}
    (h : IsBraidingFunctor C D Q (labels C w r) σ Φ) : Φ.IsEquivalence := by
  subst hσ
  choose K hK e using h
  have := fun ν => hhalf r ν (K ν) (hK ν)
  exact Functor.isEquivalence_of_iso (F := Functor.pi K) (NatIso.pi' fun ν => (e ν).some).symm

/-- **Positive crossings are equivalences**, given reduced products and the half twist. -/
theorem hasCrossingEquivalences_of_halfTwist (hprod : HasReducedProducts k Q)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hhalf : HasHalfTwistEquivalences C Q D w) : HasCrossingEquivalences C k Q w D := by
  intro n r i Φ hΦ
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hdesc : ∀ j : Fin m, (Fin.revPerm : Equiv.Perm (Fin (m + 1))) j.succ <
        (Fin.revPerm : Equiv.Perm (Fin (m + 1))) j.castSucc := fun j =>
      Fin.rev_lt_rev.2 j.castSucc_lt_succ
    have hinv : (Fin.revPerm : Equiv.Perm (Fin (m + 1)))⁻¹ = Fin.revPerm := Fin.revPerm_symm
    -- the crossing is a first factor
    have hfirst := Garside.Perm.invCount_mul_adjSwap_of_gt (hdesc i)
    rw [← inversions_eq_invCount, ← inversions_eq_invCount, ← crossingPerm_eq_adjSwap] at hfirst
    have e₁ : Fin.revPerm * crossingPerm (l := m + 1) i * crossingPerm (l := m + 1) i =
        Fin.revPerm := by
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    obtain ⟨Φ₁, h₁⟩ := exists_isBraidingFunctor hprod hres
      (labels C w r ∘ ⇑(crossingPerm i)⁻¹) (Fin.revPerm * crossingPerm (l := m + 1) i)
    have hc₁ := IsBraidingFunctor.comp (by rw [e₁, inversions_swap_lo_hi]; omega) hprod
      (fun ν => hres _ ν) (fun ν => hres _ ν) (isBraidingFunctor_of_isPositiveCrossing hΦ) h₁
    have he₁ := isEquivalence_of_halfTwist hhalf r e₁ hc₁
    -- and a last one
    have hlast := Garside.Perm.invCount_adjSwap_mul_of_gt (v := Fin.revPerm) (i := i)
      (by rw [hinv]; exact hdesc i)
    rw [← inversions_eq_invCount, ← inversions_eq_invCount, ← crossingPerm_eq_adjSwap] at hlast
    have e₂ : crossingPerm (l := m + 1) i * (crossingPerm (l := m + 1) i * Fin.revPerm) =
        Fin.revPerm := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    set σ := crossingPerm (l := m + 1) i * Fin.revPerm
    obtain ⟨r', rfl⟩ : ∃ r' : Fin (m + 1) → (I → ℕ) × Bool, r = r' ∘ ⇑σ⁻¹ :=
      ⟨r ∘ ⇑σ, by rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel,
        Equiv.Perm.coe_one, Function.comp_id]⟩
    obtain ⟨Φ₂, h₂⟩ := exists_isBraidingFunctor hprod hres (labels C w r') σ
    have hc₂ := IsBraidingFunctor.comp (σ := σ) (by rw [e₂, inversions_swap_lo_hi]; omega) hprod
      (fun ν => hres _ ν) (fun ν => hres _ ν) h₂ (isBraidingFunctor_of_isPositiveCrossing hΦ)
    have he₂ := isEquivalence_of_halfTwist hhalf r' e₂ hc₂
    exact @isEquivalence_of_comp_comp _ _ _ _ _ _ _ _ Φ Φ₁ Φ₂ he₁ he₂

end FloerLinks.Webster

end
