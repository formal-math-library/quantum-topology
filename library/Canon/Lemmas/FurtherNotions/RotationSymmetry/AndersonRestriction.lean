import Canon.Lemmas.Algebra.ComplexCharacter
import Canon.Lemmas.StableHomotopy.SignLoopAdditive
import Canon.Lemmas.StableHomotopy.TorsionCriterion

/-!
# Restriction of maps to the Anderson dual along a map that kills an element of finite order

If a map of spectra `i : A → M` takes an element `t ≠ 1` of finite order of `π_{d-1} A` to the
identity, then some class of finite order in `[A, Σᵈ Iℤ(1)]` is not the restriction of a class of
finite order in `[M, Σᵈ Iℤ(1)]`: a class of finite order comes from a character of `π_{d-1}`, which
is determined up to the exponential of a homomorphism to `ℂ`, so its value at `t` is determined, and
for a restriction this value is one.

## Main results

* `FurtherNotions.RotationSymmetry.exists_isOfFinAddOrder_comp_ne`: the statement above.
-/

universe u

open CategoryTheory SequentialSpectrum

namespace FurtherNotions.RotationSymmetry

variable {H I A M : SequentialSpectrum.{u}} {θ : H.homotopyGroup 0 →* Multiplicative ℂ}
  {ε : I.homotopyGroup 0 →* ℂˣ} {f : H ⟶ I}

/-- The character of the composite of a class of maps to `Hℂ` with the exponential. -/
theorem pullbackCharacter_comp_map (hf : RepresentsExponential f θ ε) (η : HomotopyClasses A H)
    (x : A.homotopyGroup 0) :
    (pullbackCharacter ε (η ≫ toHomotopyCategory.map f) x : ℂ) =
      Complex.exp (Multiplicative.toAdd (θ (((hoHomotopyGroupCommGrp 0).map η).hom x))) :=
  (congrArg (fun y => (ε y : ℂ))
    (map_comp_hom_apply (F := hoHomotopyGroupCommGrp 0) η (toHomotopyCategory.map f) x)).trans
      (hf _)

/-- A class of finite order of maps to `Hℂ` is zero. -/
theorem eq_zero_of_isOfFinAddOrder (hH : H.RepresentsCharacters θ) {v : HomotopyClasses M H}
    (hv : IsOfFinAddOrder v) : v = 0 := by
  obtain ⟨k, hk, hv⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hv
  refine (hH M).1 (MonoidHom.ext fun b => Multiplicative.toAdd.injective ?_)
  have h0 : Multiplicative.toAdd (θ (((hoHomotopyGroupCommGrp 0).map
      (0 : HomotopyClasses M H)).hom b)) = 0 :=
    congrArg Multiplicative.toAdd ((congrArg θ (hoHomotopyGroupCommGrp_map_zero
      (toHomotopyCategory.obj M) (toHomotopyCategory.obj H) 0 b)).trans (map_one θ))
  refine Eq.trans (smul_right_injective ℂ hk.ne' (Eq.trans ?_ (nsmul_zero k).symm)) h0.symm
  refine Eq.trans ?_ h0
  rw [← hv]
  exact (congrArg Multiplicative.toAdd
    ((congrArg θ (hoHomotopyGroupCommGrp_map_nsmul k 0 v b)).trans (map_pow θ _ _))).symm

/-- The character of a difference of classes. -/
theorem pullbackCharacter_sub (x x' : HomotopyClasses A I) (y : A.homotopyGroup 0) :
    pullbackCharacter ε (x - x') y = pullbackCharacter ε x y / pullbackCharacter ε x' y := by
  refine eq_div_of_mul_eq' ?_
  have h := hoHomotopyGroupCommGrp_map_add 0 (x - x') x' y
  rw [sub_add_cancel] at h
  exact (map_mul ε _ _).symm.trans (congrArg ε h.symm)

/-- **Restriction to the fibre of the exponential** along a map whose suspension kills an element of
finite order of `π_0`: some class of finite order is not a restriction of one. -/
theorem exists_isOfFinAddOrder_comp_fiber_ne (hH : H.RepresentsCharacters θ)
    (hI : I.IsBrownComenetzDual ε) (hf : RepresentsExponential f θ ε) (i : HomotopyClasses A M)
    {t : A.suspension.homotopyGroup 0} (ht : t ≠ 1) (ht' : IsOfFinOrder t)
    (hit : ((hoHomotopyGroupCommGrp 0).map (hoSuspension.map i)).hom t = 1)
    (hA : CharactersHaveLogarithms (A.suspension.homotopyGroup 0)) :
    ∃ z : HomotopyClasses A (fiber f), IsOfFinAddOrder z ∧
      ∀ u : HomotopyClasses M (fiber f), IsOfFinAddOrder u → i ≫ u ≠ z := by
  obtain ⟨χ, hχ⟩ := CommGroup.exists_character_apply_ne_one ht
  obtain ⟨c, hc⟩ := (hI A.suspension).1.2 χ
  refine ⟨connecting f A c, ?_, fun u hu hiu => ?_⟩
  · obtain ⟨k, hk, ψ, hψ⟩ := hA χ
    obtain ⟨η, hη⟩ := (hH A.suspension).2 ψ
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, hk, ?_⟩
    rw [← map_nsmul, connecting_eq_zero_iff]
    refine ⟨η, (hI A.suspension).1.1 (MonoidHom.ext fun y => Units.ext ?_)⟩
    rw [hI.pullbackCharacter_nsmul, hc, pullbackCharacter_comp_map hf]
    exact (congrArg (fun ψ : A.suspension.homotopyGroup 0 →* Multiplicative ℂ =>
      Complex.exp (Multiplicative.toAdd (ψ y))) hη).trans (hψ y)
  · -- the class `u` comes from a character
    obtain ⟨ξ, rfl⟩ := (exists_connecting_eq_iff f M u).2 (eq_zero_of_isOfFinAddOrder hH
      ((Preadditive.rightComp _ (toHomotopyCategory.map (fiberProj f))).isOfFinAddOrder hu))
    -- the two characters differ by the exponential of a homomorphism to `ℂ`, which is zero at `t`
    let d : HomotopyClasses A.suspension I := hoSuspension.map i ≫ ξ
    obtain ⟨η, hη⟩ := (connecting_eq_zero_iff f A (c - d)).1 (by
      rw [map_sub, show connecting f A d = _ from connecting_map_comp f i ξ, hiu, sub_self])
    have h₁ := pullbackCharacter_comp_map hf η t
    have h₂ : pullbackCharacter ε d t = 1 :=
      (congrArg ε ((map_comp_hom_apply (F := hoHomotopyGroupCommGrp 0) (hoSuspension.map i) ξ
        t).trans ((congrArg _ hit).trans (map_one _)))).trans (map_one ε)
    have h₃ : Multiplicative.toAdd (θ (((hoHomotopyGroupCommGrp 0).map η).hom t)) = 0 :=
      (isOfFinAddOrder_iff_eq_zero _).1
        ((θ.comp ((hoHomotopyGroupCommGrp 0).map η).hom).isOfFinOrder ht')
    rw [hη, pullbackCharacter_sub, hc, h₂, div_one, h₃, Complex.exp_zero] at h₁
    exact hχ (Units.ext h₁)

/-- **Restriction to the Anderson dual** along a map that kills an element of finite order of
`π_{d-1}`: some class of finite order is not the restriction of a class of finite order. -/
theorem exists_isOfFinAddOrder_comp_ne {J : SequentialSpectrum.{u}} (hJ : J.IsAndersonDual 0)
    (d : ℕ) : ∀ {A M : SequentialSpectrum.{u}} (i : HomotopyClasses A M)
      {t : A.homotopyGroup ((d : ℤ) - 1)}, t ≠ 1 → IsOfFinOrder t →
      ((hoHomotopyGroupCommGrp ((d : ℤ) - 1)).map i).hom t = 1 →
      CharactersHaveLogarithms (A.homotopyGroup ((d : ℤ) - 1)) →
      ∃ z : HomotopyClasses A (suspension^[d] J), IsOfFinAddOrder z ∧
        ∀ u : HomotopyClasses M (suspension^[d] J), IsOfFinAddOrder u → i ≫ u ≠ z := by
  induction d with
  | zero =>
    intro A M i t ht ht' hit hA
    obtain ⟨H, I, θ, ε, f, -, hR, hI, hf, ⟨e⟩⟩ := hJ
    obtain ⟨τ, hτ⟩ := exists_mulEquiv_suspension.{u} (((0 : ℕ) : ℤ) - 1) 0 (by norm_num)
    obtain ⟨z, hz, h⟩ := exists_isOfFinAddOrder_comp_fiber_ne hR hI hf i (t := τ A t)
      ((τ A).map_eq_one_iff.not.2 ht) ((τ A).toMonoidHom.isOfFinOrder ht')
      ((hτ i t).symm.trans ((congrArg (τ M) hit).trans (map_one _))) (hA.of_mulEquiv (τ A))
    refine ⟨z ≫ e.inv, (Preadditive.rightComp _ e.inv).isOfFinAddOrder hz, fun u hu hiu =>
      h (u ≫ e.hom) ((Preadditive.rightComp _ e.hom).isOfFinAddOrder hu) ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv e).1 hiu)
  | succ d ih =>
    rw [Function.iterate_succ_apply', show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 1 + 1 by
      push_cast; ring]
    intro A M i t ht ht' hit hA
    let ν (B : SequentialSpectrum.{u}) := loopMulEquiv B ((d : ℤ) - 1)
    let E (B : SequentialSpectrum.{u}) := loopAddEquiv B (suspension^[d] J)
    obtain ⟨z, hz, h⟩ := ih (hoLoop.map i) (t := ν A t) ((ν A).map_eq_one_iff.not.2 ht)
      ((ν A).toMonoidHom.isOfFinOrder ht')
      ((loopMulEquiv_map _ i t).symm.trans ((congrArg (ν M) hit).trans (map_one _)))
      (hA.of_mulEquiv (ν A))
    refine ⟨(E A).symm z, (E A).symm.toAddMonoidHom.isOfFinAddOrder hz, fun u hu hiu =>
      h (E M u) ((E M).toAddMonoidHom.isOfFinAddOrder hu) ?_⟩
    exact (loopAddEquiv_comp i u).symm.trans ((E A).eq_symm_apply.1 hiu)

end FurtherNotions.RotationSymmetry
