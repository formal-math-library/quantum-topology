/-
The charge of the vectors of the Fock space of the ghosts.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Fock

/-!
# The ghost charge

The modes of the field `c` raise the ghost charge by one, those of the field `b` lower it by one,
and the vacuum has charge zero.  The energy-momentum operators keep the charge.

## Main definitions

* `FurtherNotions.Ghost.chargePart`: the part of a vector of a given charge.
-/

noncomputable section

open CFT.InsertionData (powerTuples)

namespace FurtherNotions.Ghost

variable {ι : Type*} [Fintype ι]

/-- A map of the Fock space to the sequences of its vectors which shifts them along with the
charge. -/
theorem exists_chargeMap : ∃ Ψ : Fock ι →ₗ[ℂ] ℤ → Fock ι, Ψ (vacuum ι) = Pi.single 0 (vacuum ι) ∧
    (∀ f v q, Ψ (functionMode f v) q = functionMode f (Ψ v (q + 1))) ∧
      ∀ w v q, Ψ (formMode w v) q = formMode w (Ψ v (q - 1)) := by
  classical
  let F : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ (ℤ → Fock ι) :=
    { toFun f := LinearMap.pi fun q => functionMode f ∘ₗ LinearMap.proj (q + 1)
      map_add' f g := by
        ext v q
        exact LinearMap.congr_fun (map_add functionModes f g) _
      map_smul' a f := by
        ext v q
        exact LinearMap.congr_fun (map_smul functionModes a f) _ }
  let G : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ (ℤ → Fock ι) :=
    { toFun f := LinearMap.pi fun q => formMode f ∘ₗ LinearMap.proj (q - 1)
      map_add' f g := by
        ext v q
        exact LinearMap.congr_fun (map_add formModes f g) _
      map_smul' a f := by
        ext v q
        exact LinearMap.congr_fun (map_smul formModes a f) _ }
  obtain ⟨Ψ, h₀, hb, hc⟩ := exists_fockMap (F := F) (G := G) (v₀ := Pi.single 0 (vacuum ι))
    (fun f g => LinearMap.ext fun v => funext fun q =>
      LinearMap.congr_fun (functionMode_mul_functionMode_add f g) (v (q + 1 + 1)))
    (fun f g => LinearMap.ext fun v => funext fun q =>
      LinearMap.congr_fun (formMode_mul_formMode_add f g) (v (q - 1 - 1)))
    (fun f w => LinearMap.ext fun v => funext fun q => by
      have h := LinearMap.congr_fun (functionMode_mul_formMode_add f w) (v q)
      change functionMode f (formMode w (v (q + 1 - 1))) +
        formMode w (functionMode f (v (q - 1 + 1))) = _
      rw [add_sub_cancel_right, sub_add_cancel]
      exact h)
    (fun f hf => funext fun q => by
      change functionMode f ((Pi.single 0 (vacuum ι) : ℤ → Fock ι) (q + 1)) = 0
      rcases eq_or_ne (q + 1) 0 with h | h
      · rw [h, Pi.single_eq_same, functionMode_vacuum hf]
      · rw [Pi.single_eq_of_ne h, map_zero])
    (fun f hf => funext fun q => by
      change formMode f ((Pi.single 0 (vacuum ι) : ℤ → Fock ι) (q - 1)) = 0
      rcases eq_or_ne (q - 1) 0 with h | h
      · rw [h, Pi.single_eq_same, formMode_vacuum hf]
      · rw [Pi.single_eq_of_ne h, map_zero])
  exact ⟨Ψ, h₀, fun f v q => congrFun (hb f v) q, fun f v q => congrFun (hc f v) q⟩

/-- The part of charge `q` of a vector of the Fock space. -/
def chargePart (q : ℤ) : Module.End ℂ (Fock ι) :=
  LinearMap.proj q ∘ₗ exists_chargeMap.choose

theorem chargePart_vacuum (q : ℤ) :
    chargePart q (vacuum ι) = if q = 0 then vacuum ι else 0 := by
  change exists_chargeMap.choose (vacuum ι) q = _
  rw [exists_chargeMap.choose_spec.1, Pi.single_apply]

theorem chargePart_functionMode (q : ℤ) (f : ι → LaurentSeries ℂ) (v : Fock ι) :
    chargePart q (functionMode f v) = functionMode f (chargePart (q + 1) v) :=
  exists_chargeMap.choose_spec.2.1 f v q

theorem chargePart_formMode (q : ℤ) (w : ι → LaurentSeries ℂ) (v : Fock ι) :
    chargePart q (formMode w v) = formMode w (chargePart (q - 1) v) :=
  exists_chargeMap.choose_spec.2.2 w v q

/-- The parts of a given charge are charged. -/
theorem chargePart_chargePart (q : ℤ) (v : Fock ι) :
    chargePart q (chargePart q v) = chargePart q v := by
  classical
  have key : (⨅ q, LinearMap.eqLocus (chargePart (ι := ι) q ∘ₗ chargePart q) (chargePart q)) =
      ⊤ := by
    refine eq_top_of_modes ?_ (fun i n v hv => ?_) fun i n v hv => ?_
    · refine (Submodule.mem_iInf _).2 fun q => ?_
      change chargePart q (chargePart q (vacuum ι)) = chargePart q (vacuum ι)
      rw [chargePart_vacuum]
      split_ifs with h
      · rw [chargePart_vacuum, if_pos h]
      · rw [map_zero]
    · refine (Submodule.mem_iInf _).2 fun q => ?_
      have h := (Submodule.mem_iInf _).1 hv (q + 1)
      change chargePart (q + 1) (chargePart (q + 1) v) = chargePart (q + 1) v at h
      change chargePart q (chargePart q (bMode i n v)) = chargePart q (bMode i n v)
      rw [← functionMode_monomialAt, chargePart_functionMode, chargePart_functionMode, h]
    · refine (Submodule.mem_iInf _).2 fun q => ?_
      have h := (Submodule.mem_iInf _).1 hv (q - 1)
      change chargePart (q - 1) (chargePart (q - 1) v) = chargePart (q - 1) v at h
      change chargePart q (chargePart q (cMode i n v)) = chargePart q (cMode i n v)
      rw [← sub_add_cancel n 1, ← formMode_monomialAt, chargePart_formMode, chargePart_formMode, h]
  exact (Submodule.mem_iInf _).1 (key.ge (Submodule.mem_top (x := v))) q

/-- The charge of a product of functions with a vector. -/
theorem chargePart_functionMode_prod (q : ℤ) (l : List (ι → LaurentSeries ℂ)) (v : Fock ι) :
    chargePart q ((l.map functionMode).prod v) =
      (l.map functionMode).prod (chargePart (q + l.length) v) := by
  induction l generalizing q with
  | nil => simp
  | cons f l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
      chargePart_functionMode, ih, List.length_cons, Nat.cast_succ, add_right_comm, add_assoc]

/-- The charge of a product of one-forms with a vector. -/
theorem chargePart_formMode_prod (q : ℤ) (l : List (ι → LaurentSeries ℂ)) (v : Fock ι) :
    chargePart q ((l.map formMode).prod v) =
      (l.map formMode).prod (chargePart (q - l.length) v) := by
  induction l generalizing q with
  | nil => simp
  | cons f l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
      chargePart_formMode, ih, List.length_cons, Nat.cast_succ, sub_sub, add_comm (1 : ℤ)]

/-- The energy-momentum operators keep the charge. -/
theorem chargePart_energyMomentum (q : ℤ) (ℓ : ι → LaurentSeries ℂ) (v : Fock ι) :
    chargePart q (energyMomentum ℓ v) = energyMomentum ℓ (chargePart q v) := by
  classical
  have key : (⨅ q, LinearMap.eqLocus (chargePart q ∘ₗ energyMomentum ℓ)
      (energyMomentum ℓ ∘ₗ chargePart q)) = ⊤ := by
    refine eq_top_of_modes ?_ (fun i n v hv => ?_) fun i n v hv => ?_
    · refine (Submodule.mem_iInf _).2 fun q => ?_
      change chargePart q (energyMomentum ℓ (vacuum ι)) =
        energyMomentum ℓ (chargePart q (vacuum ι))
      obtain ⟨M, hM⟩ := (Finset.univ.image fun i => (-(ℓ i).order).toNat).exists_le
      have hℓ : ∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0 := fun i k hk => by
        have := hM (-(ℓ i).order).toNat (by simp)
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      rw [energyMomentum_vacuum hℓ, chargePart_vacuum]
      simp only [map_neg, map_sum, map_smul, ← functionMode_monomialAt, chargePart_functionMode]
      have hc : ∀ i (r : ℕ), chargePart (q + 1) (cMode i (-r - 1) (vacuum ι)) =
          if q = 0 then cMode i (-r - 1) (vacuum ι) else 0 := fun i r => by
        rw [← sub_add_cancel (-(r : ℤ) - 1) 1, ← formMode_monomialAt, chargePart_formMode,
          add_sub_cancel_right, chargePart_vacuum]
        split_ifs
        · rfl
        · rw [map_zero]
      simp only [hc]
      split_ifs with h
      · rw [energyMomentum_vacuum hℓ]
        simp only [← functionMode_monomialAt]
      · simp
    · refine (Submodule.mem_iInf _).2 fun q => ?_
      have h := (Submodule.mem_iInf _).1 hv (q + 1)
      change chargePart (q + 1) (energyMomentum ℓ v) = energyMomentum ℓ (chargePart (q + 1) v) at h
      change chargePart q (energyMomentum ℓ (bMode i n v)) =
        energyMomentum ℓ (chargePart q (bMode i n v))
      rw [← functionMode_monomialAt, energyMomentum_functionMode, map_sub, chargePart_functionMode,
        chargePart_functionMode, chargePart_functionMode, energyMomentum_functionMode, h]
    · refine (Submodule.mem_iInf _).2 fun q => ?_
      have h := (Submodule.mem_iInf _).1 hv (q - 1)
      change chargePart (q - 1) (energyMomentum ℓ v) = energyMomentum ℓ (chargePart (q - 1) v) at h
      change chargePart q (energyMomentum ℓ (cMode i n v)) =
        energyMomentum ℓ (chargePart q (cMode i n v))
      rw [← sub_add_cancel n 1, ← formMode_monomialAt, energyMomentum_formMode, map_sub,
        chargePart_formMode, chargePart_formMode, chargePart_formMode, energyMomentum_formMode, h]
  exact (Submodule.mem_iInf _).1 (key.ge (Submodule.mem_top (x := v))) q

end FurtherNotions.Ghost
