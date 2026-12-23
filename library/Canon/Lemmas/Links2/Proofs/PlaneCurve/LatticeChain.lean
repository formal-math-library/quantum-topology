import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Chains
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient
import Canon.Published2.PeriodicLatticeChain
import Mathlib.RingTheory.LaurentSeries

/-!
# Periodic chains of lattices read modulo a power of the variable

The proofs read lattices of power series in `n` coordinates modulo `x ^ L` and continue finitely
many of them by their images under the powers of `x`. Officially a periodic chain consists of
lattices in the space of all Laurent series, where `x` is invertible. The official chain, read
modulo `x ^ L`, is that of the proofs.

## Main definitions

* `Published2.Links.PlaneCurve.readCoeffs`: the first `L` coefficients of `n` Laurent series.
* `Published2.Links.PlaneCurve.timesX`: multiplication by the variable.
* `Published2.Links.PlaneCurve.latticeOf`: the lattice of the power series with given first
  coefficients.

## Main results

* `Published2.Links.PlaneCurve.map_periodicLatticeChain`: an official chain of lattices of power
  series, read modulo `x ^ L`, is one of the proofs.
* `Published2.Links.PlaneCurve.periodic_eq`: every chain of the proofs arises in this way.
-/

open LaurentSeries SkeinStructure.PlaneCurve

noncomputable section

namespace Published2.Links.PlaneCurve

/-- The coefficients of `x ^ i`, for `0 ≤ i < L`, of `n` Laurent series. -/
def readCoeffs (L n : ℕ) : (Fin n → ℂ⸨X⸩) →ₗ[ℂ] Fin L × Fin n → ℂ :=
  LinearMap.pi fun q => HahnSeries.coeff.linearMap ((q.1 : ℕ) : ℤ) ∘ₗ LinearMap.proj q.2

/-- Multiplication of `n` Laurent series by the variable. -/
def timesX (n : ℕ) : (Fin n → ℂ⸨X⸩) ≃ₗ[ℂ] Fin n → ℂ⸨X⸩ :=
  LinearEquiv.piCongrRight fun _ =>
    { toFun := fun f => HahnSeries.single 1 1 * f
      invFun := fun f => HahnSeries.single (-1) 1 * f
      map_add' := mul_add _
      map_smul' := fun c f => by ext; simp [HahnSeries.coeff_single_mul]
      left_inv := fun f => by ext; simp [HahnSeries.coeff_single_mul]
      right_inv := fun f => by ext; simp [HahnSeries.coeff_single_mul] }

variable {L n D : ℕ}

/-- The coefficients after multiplication by a power of the variable. -/
theorem coeff_timesX_pow (m : ℕ) (v : Fin n → ℂ⸨X⸩) (i : Fin n) (k : ℤ) :
    ((timesX n ^ m) v i).coeff k = (v i).coeff (k - m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have h : ∀ w : Fin n → ℂ⸨X⸩, (timesX n w i).coeff k = (w i).coeff (k - 1) := fun w => by
      simp [timesX, HahnSeries.coeff_single_mul]
    rw [pow_succ', LinearEquiv.mul_apply, h, ih, sub_sub, add_comm, Nat.cast_succ]

/-- On power series, multiplication by a power of the variable is read as that of the proofs. -/
theorem readCoeffs_timesX_pow {v : Fin n → ℂ⸨X⸩} (hv : ∀ i, ∀ k < 0, (v i).coeff k = 0) (m : ℕ) :
    readCoeffs L n ((timesX n ^ m) v) = (mulX L n ^ m) (readCoeffs L n v) := by
  funext q
  rw [mulX_pow_apply]
  change ((timesX n ^ m) v q.2).coeff _ = _
  rw [coeff_timesX_pow]
  split_ifs with h
  · rw [← Nat.cast_sub h]
    rfl
  · exact hv _ _ (by omega)

/-- The chain that continues lattices `Λ` of power series, read modulo `x ^ L`, is that of the
proofs which continues the lattices `Λ` read modulo `x ^ L`. -/
theorem map_periodicLatticeChain [NeZero D] {Λ : Fin D → Submodule ℂ (Fin n → ℂ⸨X⸩)}
    (hΛ : ∀ j, ∀ v ∈ Λ j, ∀ i, ∀ k < 0, (v i).coeff k = 0) (u : ℕ) :
    (periodicLatticeChain (timesX n) Λ u).map (readCoeffs L n) =
      periodic L n D (fun j => (Λ j).map (readCoeffs L n)) u := by
  have e : Fin.ofNat D ((u : ℤ) % D).toNat = ⟨u % D, Nat.mod_lt u (NeZero.pos D)⟩ := by
    ext
    rw [Fin.val_ofNat, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_mod]
  rw [periodic, dif_pos (NeZero.pos D), periodicLatticeChain, e, ← Int.natCast_ediv, zpow_natCast]
  ext w
  simp only [Submodule.mem_map, exists_exists_and_eq_and]
  exact exists_congr fun v => and_congr_right fun hv => by
    rw [← readCoeffs_timesX_pow (hΛ _ v hv)]
    rfl

/-- The lattice of the `n`-tuples of power series whose coefficients lie in `F` when they are read
modulo `x ^ L`. -/
def latticeOf (F : Submodule ℂ (Fin L × Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ⸨X⸩) where
  carrier := {v | (∀ i, ∀ k < 0, (v i).coeff k = 0) ∧ readCoeffs L n v ∈ F}
  add_mem' := fun {v w} hv hw => ⟨fun i k hk => by simp [hv.1 i k hk, hw.1 i k hk], by
    rw [map_add]
    exact F.add_mem hv.2 hw.2⟩
  zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
  smul_mem' := fun c v hv => ⟨fun i k hk => by simp [hv.1 i k hk], by
    rw [map_smul]
    exact F.smul_mem c hv.2⟩

/-- **A chain of the proofs is the official periodic chain of lattices of power series, read modulo
`x ^ L`.** -/
theorem periodic_eq [NeZero D] (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) (u : ℕ) :
    periodic L n D F u =
      (periodicLatticeChain (timesX n) (fun j => latticeOf (F j)) u).map (readCoeffs L n) := by
  rw [map_periodicLatticeChain fun j v (hv : v ∈ latticeOf (F j)) => hv.1]
  congr 1
  funext j
  refine le_antisymm (fun w hw => ?_) (Submodule.map_le_iff_le_comap.2 fun _ hv => hv.2)
  let v : Fin n → ℂ⸨X⸩ := fun i => HahnSeries.ofPowerSeries ℤ ℂ
    (PowerSeries.mk fun k => if h : k < L then w (⟨k, h⟩, i) else 0)
  have hr : readCoeffs L n v = w := by
    funext q
    simp [readCoeffs, v]
  exact ⟨v, ⟨fun i k hk => (PowerSeries.coeff_coe _ k).trans (if_pos hk), hr ▸ hw⟩, hr⟩

end Published2.Links.PlaneCurve

end
