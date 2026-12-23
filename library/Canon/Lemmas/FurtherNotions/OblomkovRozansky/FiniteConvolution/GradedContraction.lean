import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.EquivariantContraction
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.RingTheory.Idempotents

/-!
# Equivariant contractions that keep a grading

If a differential, and the group for which it is equivariant, keep the summands of a finite direct
sum, then so does the equivariant contraction onto the homology.

## Main definitions

* `FurtherNotions.OblomkovRozansky.levelSpace`: the sum of the summands of a level at least `k`.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_graded_contraction`: the contraction.
-/

open MatrixFactorization Module

namespace FurtherNotions.OblomkovRozansky

variable {Γ V ι : Type*} [CommGroup Γ] [AddCommGroup V] [Module ℂ V] [Fintype ι]
  {π : ι → Module.End ℂ V}

/-! ### Levels of the summands -/

variable (π) in
/-- The vectors whose components of a level less than `k` vanish. -/
def levelSpace (level : ι → ℕ) (k : ℕ) : Submodule ℂ V :=
  ⨅ (a) (_ : level a < k), LinearMap.ker (π a)

omit [Fintype ι] in
theorem mem_levelSpace {level : ι → ℕ} {k : ℕ} {v : V} :
    v ∈ levelSpace π level k ↔ ∀ a, level a < k → π a v = 0 := by
  simp [levelSpace]

omit [Fintype ι] in
theorem levelSpace_zero (level : ι → ℕ) : levelSpace π level 0 = ⊤ := by
  simp [levelSpace]

omit [Fintype ι] in
theorem levelSpace_antitone (level : ι → ℕ) : Antitone (levelSpace π level) := fun _ _ h _ hv =>
  mem_levelSpace.2 fun a ha => mem_levelSpace.1 hv a (ha.trans_le h)

theorem sum_apply_eq (hπ : CompleteOrthogonalIdempotents π) (v : V) : ∑ a, π a v = v := by
  rw [← LinearMap.sum_apply, hπ.complete, Module.End.one_apply]

theorem levelSpace_length (hπ : CompleteOrthogonalIdempotents π) (level : ι → ℕ) :
    levelSpace π level (Finset.univ.sup level + 1) = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  rw [Submodule.mem_bot, ← sum_apply_eq hπ v]
  exact Finset.sum_eq_zero fun a _ => mem_levelSpace.1 hv a
    (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a)))

/-! ### The contraction -/

/-- The operators that are scalar on the summands of a direct sum. -/
def summandAction (hπ : CompleteOrthogonalIdempotents π) : (ι → ℂˣ) →* Module.End ℂ V where
  toFun s := ∑ a, (s a : ℂ) • π a
  map_one' := by simp [hπ.complete]
  map_mul' s t := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ h => by rw [hπ.ortho h, smul_zero]) (by simp),
      (hπ.idem a).eq]
    rfl

theorem summandAction_mulSingle [DecidableEq ι] (hπ : CompleteOrthogonalIdempotents π) (a : ι) :
    summandAction hπ (Pi.mulSingle a (Units.mk0 2 two_ne_zero)) = 1 + π a := by
  rw [← hπ.complete, summandAction, MonoidHom.coe_mk, OneHom.coe_mk,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ π (Finset.mem_univ a)]
  have h : ∑ b ∈ Finset.univ.erase a,
      ((Pi.mulSingle a (Units.mk0 2 two_ne_zero) : ι → ℂˣ) b : ℂ) • π b =
        ∑ b ∈ Finset.univ.erase a, π b := Finset.sum_congr rfl fun b hb => by
    rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hb), Units.val_one, one_smul]
  rw [h, Pi.mulSingle_eq_same, Units.val_mk0, two_smul]
  abel

/-- **Graded contractions.**  If the summands of a direct sum are kept by the differential and by
the group, then an equivariant contraction onto a finite sum of characters can be chosen that keeps
them. -/
theorem exists_graded_contraction {τ : Γ →* Module.End ℂ V} (hτ : ⨆ χ, weightVectors τ χ = ⊤)
    {D : Module.End ℂ V} (hD : ∀ v, D (D v) = 0) (c : Γ →* ℂˣ)
    (hc : ∀ g v, D (τ g v) = (c g : ℂ) • τ g (D v)) {E : Submodule ℂ V} [FiniteDimensional ℂ E]
    (hE : ∀ v, D v = 0 → ∃ e ∈ E, ∃ u, v = e + D u) (hπ : CompleteOrthogonalIdempotents π)
    (hτπ : ∀ a g v, π a (τ g v) = τ g (π a v)) (hDπ : ∀ a v, π a (D v) = D (π a v)) :
    ∃ (m : ℕ) (χ : Fin m → Γ →* ℂˣ) (r : Fin m → ι) (i : (Fin m → ℂ) →ₗ[ℂ] V)
      (p : V →ₗ[ℂ] Fin m → ℂ) (h : Module.End ℂ V),
      (∀ g j, τ g (i (Pi.single j 1)) = (χ j g : ℂ) • i (Pi.single j 1)) ∧
      (∀ g v j, p (τ g v) j = (χ j g : ℂ) * p v j) ∧
      (∀ g v, h (τ g v) = (c g : ℂ)⁻¹ • τ g (h v)) ∧ (∀ x, p (i x) = x) ∧ (∀ x, h (i x) = 0) ∧
      (∀ v, p (h v) = 0) ∧ (∀ v, h (h v) = 0) ∧ (∀ x, D (i x) = 0) ∧
      (∀ v, D (h v) + h (D v) + i (p v) = v) ∧
      (∀ j, π (r j) (i (Pi.single j 1)) = i (Pi.single j 1)) ∧
      (∀ v j, p (π (r j) v) j = p v j) ∧ ∀ a v, h (π a v) = π a (h v) := by
  classical
  have hL : ∀ g s, Commute (τ g) (summandAction hπ s) := fun g s =>
    Commute.sum_right _ _ _ fun a _ =>
      Commute.smul_right (LinearMap.ext fun v => (hτπ a g v).symm) _
  let τ' : Γ × (ι → ℂˣ) →* Module.End ℂ V := τ.noncommCoprod (summandAction hπ) hL
  have hτ' : ⨆ χ, weightVectors τ' χ = ⊤ := by
    refine top_unique (hτ ▸ iSup_le fun χ v hv => ?_)
    rw [← sum_apply_eq hπ v]
    refine Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem
      (χ.comp (MonoidHom.fst _ _) *
        (Units.coeHom ℂ).comp ((Pi.evalMonoidHom _ a).comp (MonoidHom.snd _ _))) fun s => ?_
    have h₁ : summandAction hπ s.2 (π a v) = (s.2 a : ℂ) • π a v := by
      rw [summandAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.sum_apply,
        Finset.sum_eq_single a (fun b _ h => ?_) (by simp), LinearMap.smul_apply,
        ← Module.End.mul_apply, (hπ.idem a).eq]
      rw [LinearMap.smul_apply, ← Module.End.mul_apply, hπ.ortho h, LinearMap.zero_apply, smul_zero]
    show τ s.1 (summandAction hπ s.2 (π a v)) = (χ s.1 * s.2 a) • π a v
    rw [h₁, map_smul, ← hτπ, hv, map_smul, smul_smul, mul_comm]
  have hDL : ∀ s v, D (summandAction hπ s v) = summandAction hπ s (D v) := fun s v => by
    simp [summandAction, LinearMap.sum_apply, hDπ]
  obtain ⟨m, χ, i, p, h, hi, hp, hh, hpi, hhi, hph, hhh, hDi, hDh⟩ :=
    exists_equivariant_contraction hτ' hD (c.comp (MonoidHom.fst _ _))
      (fun s v => by
        show D (τ s.1 (summandAction hπ s.2 v)) = (c s.1 : ℂ) • τ s.1 (summandAction hπ s.2 (D v))
        rw [hc, hDL]) hE
  let s (a : ι) : Γ × (ι → ℂˣ) := (1, Pi.mulSingle a (Units.mk0 2 two_ne_zero))
  have hs : ∀ a v, π a v = τ' (s a) v - v := fun a v => by
    show _ = τ 1 (summandAction hπ _ v) - v
    rw [summandAction_mulSingle, map_one, Module.End.one_apply, LinearMap.add_apply,
      Module.End.one_apply, add_sub_cancel_left]
  have hi' : ∀ a j, π a (i (Pi.single j 1)) = ((χ j (s a) : ℂ) - 1) • i (Pi.single j 1) :=
    fun a j => by rw [hs, hi, sub_smul, one_smul]
  have hr : ∀ j, ∃ r, (χ j (s r) : ℂ) - 1 = 1 := fun j => by
    have hne : i (Pi.single j 1) ≠ 0 := fun h => one_ne_zero (α := ℂ) (by
      simpa using (congrFun (hpi (Pi.single j 1)) j).symm.trans (congrFun (congrArg p h) j))
    obtain ⟨r, hr⟩ : ∃ r, π r (i (Pi.single j 1)) ≠ 0 := by
      by_contra! h
      exact hne ((sum_apply_eq hπ _).symm.trans (Finset.sum_eq_zero fun a _ => h a))
    have h₁ : π r (π r (i (Pi.single j 1))) = π r (i (Pi.single j 1)) := by
      rw [← Module.End.mul_apply, (hπ.idem r).eq]
    rw [hi', map_smul, hi', smul_smul] at h₁
    have h₂ : (χ j (s r) : ℂ) - 1 ≠ 0 := fun h => hr (by rw [hi', h, zero_smul])
    exact ⟨r, mul_left_cancel₀ h₂ ((smul_left_injective ℂ hne h₁).trans (mul_one _).symm)⟩
  choose r hr using hr
  refine ⟨m, fun j => (χ j).comp (MonoidHom.inl _ _), r, i, p, h, fun g j => ?_, fun g v j => ?_,
    fun g v => ?_, hpi, hhi, hph, hhh, hDi, hDh, fun j => by rw [hi', hr, one_smul], fun v j => ?_,
      fun a v => ?_⟩
  · simpa [τ'] using hi (g, 1) j
  · simpa [τ'] using hp (g, 1) v j
  · simpa [τ'] using hh (g, 1) v
  · rw [hs, map_sub, Pi.sub_apply, hp, ← sub_one_mul, hr, one_mul]
  · rw [hs, hs, map_sub, hh]
    simp [s]

end FurtherNotions.OblomkovRozansky
