import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Laplacian

/-!
# A factorization is equivalent to its strict form

The inverse of the Laplacian turns the orbit maps into a map from a factorization to its strict
form.  It is inverse to the values at the identity, up to homotopy.

## Main results

* `FurtherTheory.EquivariantSplitting.strict_equivalence`: each factorization is homotopy equivalent
  to its strict form, which has no corrections.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}

/-- A section up to homotopy, from an invertible Laplacian. -/
theorem homotopy_section {DX : Module.End ℂ (S.cochains W)}
    {DY ι R : Module.End ℂ (S.cochains W')} {q : S.cochains W' →ₗ[ℂ] S.cochains W}
    {v : S.cochains W →ₗ[ℂ] S.cochains W'}
    (hq : ∀ y, q (DY y) = DX (q y)) (hqv : ∀ x, q (v x) = x) (hqι : ∀ y, q (ι y) = 0)
    (hι : ∀ y, DY (DY (ι y)) = ι (DY (DY y)))
    (hR : ∀ y, R (DY (ι y) + ι (DY y) + v (q y)) = y)
    (hR' : ∀ y, DY (ι (R y)) + ι (DY (R y)) + v (q (R y)) = y) :
    (∀ x, q (R (v x)) = x) ∧ (∀ x, R (v (DX x)) = DY (R (v x))) ∧
      ∀ y, y - R (v (q y)) = DY (R (ι y)) + R (ι (DY y)) := by
  have hqR : ∀ y, q (R y) = q y := fun y => by
    have := congrArg q (hR' y)
    rwa [map_add, map_add, hq, hqι, hqι, map_zero, zero_add, zero_add, hqv] at this
  have hinj : ∀ y y', DY (ι y) + ι (DY y) + v (q y) = DY (ι y') + ι (DY y') + v (q y') → y = y' :=
    fun y y' h => by rw [← hR y, ← hR y', h]
  have hcomm : ∀ y, DY (R y) = R (DY y + v (DX (q y)) - DY (v (q y))) := fun y => by
    refine hinj _ _ ?_
    rw [hR', hq, hqR, ← hι]
    have := congrArg DY (hR' y)
    rw [map_add, map_add, hqR] at this
    rw [← this]
    abel
  refine ⟨fun x => by rw [hqR, hqv], fun x => ?_, fun y => ?_⟩
  · rw [hcomm, hqv, add_sub_cancel_left]
  · rw [hcomm, hqι, map_zero, map_zero, map_zero, add_zero, sub_zero, ← map_add]
    refine (congrArg (· - R (v (q y))) (hR y).symm).trans ?_
    rw [← map_sub, add_sub_cancel_right]

variable {Γ : Subgroup (StrongGroup G n ℓ)} (h : IsParityRep R₀ ρ σ) {d : S.Field W W}
  (hd : IsHomogeneousFor S Γ ρ σ ρ σ 1 d)

theorem evalC_orbitOp (m : S.cochains W) : evalC S σ (orbitOp h m) = m := by
  have hA := (isFormMap_evalC (S := S) (Γ := ⊤) h).comp (isFormMap_orbitOp h)
  induction m using cochains_induction with
  | const w =>
    have e : orbitOp h (constC w : S.cochains W) = constC (orbitC S.isAlgebraic h.rational w) := by
      refine Subtype.ext ((coe_actC_constC _ _ w).trans (funext fun T => funext fun z => ?_))
      by_cases hT : T = ∅ <;> simp [Forms.single, hT]
    rw [e]
    refine Subtype.ext ((coe_evalC_constC _).trans (funext fun T => funext fun z => ?_))
    rw [coe_orbitC, coe_constC]
    by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self, Forms.single_apply_self, Subgroup.coe_one, map_one,
        Module.End.one_apply]
    · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
      rfl
  | add m m' hm hm' => rw [map_add, map_add, hm, hm']
  | mul g m hm => exact (hA.map_mul g m).trans (congrArg _ hm)
  | ext a m hm =>
    refine (hA.map_ext a m).trans ?_
    rw [add_zero, zpow_zero, one_smul]
    exact congrArg _ hm

include h in
theorem evalC_coneContr
    (m : S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W)) :
    evalC S σ (coneContr S σ m) = 0 := by
  have hA := (isFormMap_evalC (S := S) (Γ := ⊤) h).comp (isFormMap_coneContr h)
  refine LinearMap.congr_fun (hA.eq_zero fun x => ?_) m
  rw [LinearMap.comp_apply, coneContr_constC]
  refine Subtype.ext ((coe_evalC_constC _).trans (funext fun T => funext fun z => ?_))
  exact contrC_coneField_coeff_one x T

/-- The square of the total operator of the strict form is the potential. -/
theorem strictTotal_strictTotal {F : S.Point → ℂ}
    (hF : ∀ m : S.cochains W, (totalC h.rational σ hd.regular
      (totalC h.rational σ hd.regular m)).1 = fun T z => F z • m.1 T z)
    (m : S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W)) :
    (strictTotal h hd (strictTotal h hd m)).1 = fun T z => F z • m.1 T z :=
  totalC_totalC_single (isParityRep_coindRep S.isAlgebraic h)
    (isHomogeneous_strictDiff h hd).regular
    (fun z m => by rw [strictDiff_signC h hd, neg_neg]) (fun a t z m => by
      rw [strictDiff_smul h hd _ (by rw [torusPart_rootSubgroup]; exact Γ.one_mem)]
      exact one_smul ℂ _) (strictDiff_strictDiff h hd hF) m

/-- A factorization is homotopy equivalent to its strict form. -/
theorem strict_equivalence {F : S.Point → ℂ}
    (hF : ∀ m : S.cochains W, (totalC h.rational σ hd.regular
      (totalC h.rational σ hd.regular m)).1 = fun T z => F z • m.1 T z)
    {Φ : ℕ → Submodule ℂ W} {N : ℕ} (h₀ : Φ 0 = ⊤) (hN : Φ N = ⊥)
    (hΦ : Antitone Φ) (hρΦ : ∀ k g, ∀ w ∈ Φ k, ρ g w ∈ Φ k)
    (hdΦ : ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, d T z w ∈ Φ (k + 1)) :
    ∃ (u : S.cochains W →ₗ[ℂ]
        S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W))
      (k : Module.End ℂ
        (S.cochains ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W))),
      IsFormMap Γ 0 ρ σ (coindRep S.isAlgebraic ρ) (signC σ) u ∧
      IsFormMap Γ (-1) (coindRep S.isAlgebraic ρ) (signC σ) (coindRep S.isAlgebraic ρ) (signC σ) k ∧
      (∀ m, evalC S σ (u m) = m) ∧
      (∀ m, u (totalC h.rational σ hd.regular m) = strictTotal h hd (u m)) ∧
      ∀ m, m - u (evalC S σ m) = strictTotal h hd (k m) + k (strictTotal h hd m) := by
  have hb := bijective_laplacian h hd h₀ hN hΦ hρΦ hdΦ
  have hR := (isFormMap_laplacian h hd).symm hb
  set R := (LinearEquiv.ofBijective (laplacian h hd) hb).symm.toLinearMap
  have h₁ : ∀ m, R (laplacian h hd m) = m := (LinearEquiv.ofBijective _ hb).symm_apply_apply
  have h₂ : ∀ m, laplacian h hd (R m) = m := (LinearEquiv.ofBijective _ hb).apply_symm_apply
  have h₃ : ∀ m, strictTotal h hd (strictTotal h hd (coneContr S σ m)) =
      coneContr S σ (strictTotal h hd (strictTotal h hd m)) := by
    intro m
    refine Subtype.ext ((strictTotal_strictTotal h hd hF _).trans
      (funext fun T => funext fun z => ?_))
    rw [coe_coneContr h, coe_coneContr h, strictTotal_strictTotal h hd hF, map_smul, smul_comm]
  exact ⟨R ∘ₗ orbitOp h, R ∘ₗ coneContr S σ, hR.comp (isFormMap_orbitOp h),
    hR.comp (isFormMap_coneContr h), homotopy_section
      (LinearMap.congr_fun (evalC_comp_strictTotal h hd)) (evalC_orbitOp h) (evalC_coneContr h)
        h₃ h₁ h₂⟩

end FurtherTheory.EquivariantSplitting
