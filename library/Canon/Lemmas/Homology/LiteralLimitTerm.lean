/-
The limit term of a filtered complex and the quotient that May and Ponto print for it.
-/
import Canon.Lemmas.Homology.PageHomology
import Canon.Lemmas.Homology.FiniteFiltration

/-!
# The limit term of a filtered complex as it is printed

The limit term `E_∞^p` of a filtered complex consists of the classes which survive to every page.
An element of the step `p` has such a class if for every `r` it differs from a cycle up to
filtration `r` by an element of the step `p + 1`.  In formula (24.7.4) of May and Ponto this element
of the step `p + 1` does not depend on `r`.  Both are the same if the filtration reaches zero, as in
the theorem which the formula serves, but not in general.

## Main results

* `FilteredComplex.exists_pageInfty_equiv_iInf`: the printed quotient is the limit term if the
  filtration reaches zero.
* `FilteredComplex.exists_isEmpty_pageInfty_equiv_iInf`: in general it is not.
-/

universe u

namespace FilteredComplex

variable {R : Type*} [Ring R]

/-- **The limit term as it is printed** in formula (24.7.4) of May and Ponto, for a filtration which
reaches zero. -/
theorem exists_pageInfty_equiv_iInf {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hC : Antitone FC)
    {s : ℤ} (hs : FC s = ⊥) (p : ℤ) :
    ∃ e : pageInfty dIn dOut FA FB FC p ≃ₗ[R]
        ↥((⨅ r : ℕ, cycles dOut FB FC r p) ⊔ FB (p + 1)) ⧸
          ((⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ⊔ FB (p + 1)).submoduleOf
            ((⨅ r : ℕ, cycles dOut FB FC r p) ⊔ FB (p + 1)),
      ∀ (x : ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))))
        (y : ↥((⨅ r : ℕ, cycles dOut FB FC r p) ⊔ FB (p + 1))),
          (x : B) = y → e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  exists_subquotient_congr ((iInf_cycles_sup_eq dOut FB FC hC hs p).trans
    (by rw [iInf_cycles_eq_inf_ker dOut FB FC hC hs p])) rfl

/-- **The quotient, as we read it, is not the limit term in general**, not even for filtrations with union
everything and intersection zero. -/
theorem exists_isEmpty_pageInfty_equiv_iInf (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (B C : Type u) (_ : AddCommGroup B) (_ : Module R B) (_ : AddCommGroup C) (_ : Module R C)
      (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C),
      Antitone FB ∧ Antitone FC ∧ (∀ p, FB p ≤ (FC p).comap d) ∧
        ⨆ p, FB p = ⊤ ∧ ⨆ p, FC p = ⊤ ∧ ⨅ p, FB p = ⊥ ∧ ⨅ p, FC p = ⊥ ∧
          IsEmpty (pageInfty (0 : B →ₗ[R] B) d FB FB FC 0 ≃ₗ[R]
            ↥((⨅ r : ℕ, cycles d FB FC r 0) ⊔ FB (0 + 1)) ⧸
              ((⨆ r : ℕ, (cycles 0 FB FB (r - 1) (0 - r + 1)).map (0 : B →ₗ[R] B)) ⊔
                FB (0 + 1)).submoduleOf ((⨅ r : ℕ, cycles d FB FC r 0) ⊔ FB (0 + 1))) := by
  let d : (ℕ →₀ R) →ₗ[R] ℕ → R := LinearMap.pi fun n => Finsupp.lapply 0 + Finsupp.lapply (n + 1)
  have hd (f : ℕ →₀ R) (n : ℕ) : d f n = f 0 + f (n + 1) := rfl
  let FB (p : ℤ) : Submodule R (ℕ →₀ R) :=
    if p ≤ 0 then ⊤ else if p = 1 then LinearMap.ker (Finsupp.lapply 0) else ⊥
  let FC (p : ℤ) : Submodule R (ℕ → R) := ⨅ n : ℕ, ⨅ _ : (n : ℤ) + 1 < p, LinearMap.ker (.proj n)
  have hFB₀ {p : ℤ} (hp : p ≤ 0) : FB p = ⊤ := if_pos hp
  have hFB₁ : FB (0 + 1) = LinearMap.ker (Finsupp.lapply 0) := by simp [FB]
  have hFB₂ {p : ℤ} (hp : 1 < p) : FB p = ⊥ := by simp [FB, hp.ne', (zero_lt_one.trans hp).not_ge]
  have hFC {p : ℤ} {g : ℕ → R} : g ∈ FC p ↔ ∀ n : ℕ, (n : ℤ) + 1 < p → g n = 0 := by
    simp [FC, Submodule.mem_iInf]
  refine ⟨ℕ →₀ R, ℕ → R, inferInstance, inferInstance, inferInstance, inferInstance, d, FB, FC,
    fun p q hpq => ?_, fun p q hpq g hg => hFC.2 fun n hn => hFC.1 hg n (hn.trans_le hpq),
    fun p f hf => hFC.2 fun n hn => ?_, eq_top_iff.2 (le_iSup_of_le 0 (hFB₀ le_rfl).ge),
    eq_top_iff.2 (le_iSup_of_le 0 fun g _ => (hFC (p := 0)).2 fun n hn => by omega),
    eq_bot_iff.2 (iInf_le_of_le 2 (hFB₂ one_lt_two).le), eq_bot_iff.2 fun g hg => ?_, ⟨fun e => ?_⟩⟩
  · rcases le_or_gt p 0 with hp | hp
    · exact le_top.trans (hFB₀ hp).ge
    rcases hpq.eq_or_lt with rfl | hpq
    · rfl
    · exact (hFB₂ (by omega)).le.trans bot_le
  · rcases lt_or_ge 1 p with hp | hp
    · rw [hFB₂ hp] at hf
      rw [(Submodule.mem_bot R).1 hf, map_zero, Pi.zero_apply]
    · omega
  · exact (Submodule.mem_bot R).2 (funext fun n =>
      hFC.1 ((Submodule.mem_iInf _).1 hg (n + 2)) n (by omega))
  · have h1 : Finsupp.single 0 (1 : R) ∈ ⨅ r : ℕ, (cycles d FB FC r 0 ⊔ FB (0 + 1)) := by
      refine (Submodule.mem_iInf _).2 fun r => ?_
      let z : ℕ →₀ R := ∑ n ∈ Finset.range r, Finsupp.single (n + 1) 1
      have hz (n : ℕ) : z (n + 1) = if n < r then 1 else 0 := by
        simp [z, Finsupp.finsetSum_apply, Finsupp.single_apply]
      have hz₀ : z 0 = 0 := by simp [z, Finsupp.finsetSum_apply]
      refine Submodule.mem_sup.2 ⟨Finsupp.single 0 1 - z, mem_cycles.2 ⟨hFB₀ le_rfl ▸ trivial,
        hFC.2 fun n hn => ?_⟩, z, hFB₁ ▸ hz₀, sub_add_cancel _ _⟩
      rw [hd, Finsupp.sub_apply, Finsupp.sub_apply, hz, hz₀, if_pos (by omega)]
      simp
    have h2 : (⨅ r : ℕ, cycles d FB FC r 0) ⊔ FB (0 + 1) ≤ FB (0 + 1) := sup_le (fun f hf => by
      obtain ⟨n, hn⟩ := f.support.exists_nat_subset_range
      have h3 := (mem_cycles.1 ((Submodule.mem_iInf _).1 hf (n + 2))).2
      replace h3 := hFC.1 h3 n (by push_cast; omega)
      have h4 : f (n + 1) = 0 := Finsupp.notMem_support_iff.1 fun h => by
        have := Finset.mem_range.1 (hn h)
        omega
      rw [hd, h4, add_zero] at h3
      exact hFB₁ ▸ h3) le_rfl
    have h3 : Submodule.Quotient.mk ⟨_, h1⟩ = (0 : pageInfty 0 d FB FB FC 0) := by
      refine e.injective ?_
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk ⟨_, h1⟩))
      rw [← hy, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (h2 y.2))
    have h4 := (Submodule.Quotient.mk_eq_zero _).1 h3
    simp only [Submodule.map_zero, iSup_bot, bot_sup_eq, hFB₁] at h4
    exact one_ne_zero ((Finsupp.single_eq_same (a := 0) (b := (1 : R))).symm.trans h4)

end FilteredComplex
