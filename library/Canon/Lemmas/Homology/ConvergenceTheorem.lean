/-
The convergence theorem for the spectral sequence of a filtered complex.
-/
import Canon.Lemmas.Homology.FiniteFiltration

/-!
# Exhaustive filtrations that reach zero

The spectral sequence of a filtered complex converges to its homology if every element lies in some
step of the filtration and the filtration reaches zero in each degree (J. P. May and K. Ponto,
*More Concise Algebraic Topology*, Theorem 24.3.3). In the local form of
`Canon.Homology.SpectralSequence` the first condition is needed at the source of the first map and
the second at the target of the last one. Neither can be dropped.

## Main results

* `FilteredComplex.converges_of_exhaustive`
* `FilteredComplex.exists_not_converges`
-/

namespace FilteredComplex

variable {R : Type*} [Ring R] {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]

/-- **The convergence theorem.** Let `A → B → C` be consecutive terms of a filtered complex. If
every element of `A` lies in some step of the filtration and the filtration of `C` reaches zero,
then the spectral sequence converges at `B`. -/
theorem converges_of_exhaustive (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hd : dOut ∘ₗ dIn = 0) (hA : Antitone FA)
    (hB : Antitone FB) (hC : Antitone FC) (hIn : ∀ p, FA p ≤ (FB p).comap dIn)
    (hOut : ∀ p, FB p ≤ (FC p).comap dOut) (hex : ∀ a, ∃ p, a ∈ FA p) {s : ℤ} (hs : FC s = ⊥) :
    Converges dIn dOut FA FB FC := by
  refine ⟨⟨hd, fun p => hA (by omega), fun p => hB (by omega), fun p => hC (by omega), hIn, hOut⟩,
    fun p => exists_subquotient_sup_equiv (I := FB p ⊓ LinearMap.range dIn)
      (inf_le_inf_left _ (LinearMap.range_le_ker_iff.2 hd)) (iInf_cycles_sup_eq dOut FB FC hC hs p)
      (congrArg (· ⊔ FB (p + 1)) (le_antisymm (iSup_le fun r => ?_) ?_)) ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h := (mem_cycles.1 ha).2
    rw [show p - (r : ℤ) + 1 + (r - 1) = p by ring] at h
    exact ⟨h, a, rfl⟩
  · rintro _ ⟨h, a, rfl⟩
    obtain ⟨q, hq⟩ := hex a
    refine Submodule.mem_iSup_of_mem (p + 1 - q).toNat ⟨a, mem_cycles.2 ⟨hA (by omega) hq, ?_⟩, rfl⟩
    rwa [show p - ((p + 1 - q).toNat : ℤ) + 1 + ((p + 1 - q).toNat - 1) = p by ring]
  · rw [inf_right_comm, inf_eq_right.2 (hB (by omega : p ≤ p + 1))]

/-- **Some spectral sequences do not converge.** The complex `M → M → 0` with the identity fails if
the first term has the filtration zero, which does not exhaust it, and `0 → M → M` fails if the last
term is the whole of every step, so that the filtration never reaches zero. In both cases the middle
term is filtered by `M ⊇ 0`, the homology vanishes and the limit term is `M`. -/
theorem exists_not_converges (M : Type*) [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ F : ℤ → Submodule R M, Antitone F ∧ F 0 = ⊤ ∧ F 1 = ⊥ ∧
      ¬ Converges (LinearMap.id : M →ₗ[R] M) (0 : M →ₗ[R] M) (fun _ => ⊥) F (fun _ => ⊥) ∧
        ¬ Converges (0 : M →ₗ[R] M) (LinearMap.id : M →ₗ[R] M) (fun _ => ⊥) F (fun _ => ⊤) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let F : ℤ → Submodule R M := fun p => if p ≤ 0 then ⊤ else ⊥
  have h0 : F 0 = ⊤ := if_pos le_rfl
  have h1 : F (0 + 1) = ⊥ := if_neg (by omega)
  have key {dIn dOut : M →ₗ[R] M} {FC : ℤ → Submodule R M} (hle : LinearMap.ker dOut ≤
      LinearMap.range dIn) (hc : ∀ r : ℕ, m ∈ cycles dOut F FC r 0) :
      ¬ Converges dIn dOut (fun _ => ⊥) F FC := by
    intro h
    obtain ⟨e, -⟩ := h.2 0
    have : Subsingleton (grHomology dIn dOut F 0) :=
      Submodule.subsingleton_subquotient_of_le (le_sup_of_le_right (inf_le_inf_left _ hle))
    have hx := (Submodule.Quotient.mk_eq_zero _).1 (e.injective (Subsingleton.elim (e
      (Submodule.Quotient.mk ⟨m, (Submodule.mem_iInf _).2 fun r => Submodule.mem_sup_left (hc r)⟩))
        (e 0)))
    refine hm ((Submodule.mem_bot R).1 ((sup_le (iSup_le fun r => ?_) h1.le :) hx))
    rintro _ ⟨a, ha, rfl⟩
    rw [(Submodule.mem_bot R).1 (mem_cycles.1 ha).1, map_zero]
    exact zero_mem _
  have hm0 : m ∈ F 0 := h0 ▸ Submodule.mem_top
  refine ⟨F, fun p q h => ?_, h0, h1, key (LinearMap.range_id (R := R) (M := M) ▸ le_top) fun r =>
    mem_cycles.2 ⟨hm0, zero_mem _⟩, key (LinearMap.ker_id (R := R) (M := M) ▸ bot_le) fun r =>
      mem_cycles.2 ⟨hm0, Submodule.mem_top⟩⟩
  by_cases hp : p ≤ 0
  · exact le_top.trans_eq (if_pos hp).symm
  · exact (if_neg (by omega : ¬ q ≤ 0)).trans_le bot_le

end FilteredComplex
