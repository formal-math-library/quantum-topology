/-
A deformed filtered complex with acyclic doubled first page is acyclic modulo its variable.
-/
import Canon.Lemmas.FloerLinks.Detection.Degeneration.Decalage
import Canon.Lemmas.FloerLinks.Detection.Degeneration.SeriesAcyclic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Twisted cubes are acyclic modulo their variable

Let `D p` be the coefficients of a polynomial family of endomorphisms of `C` that keep a finite
filtration `H`, with square zero at the parameter zero, first order square `w u ^ 2` and square
divisible by `u` at every order.  If the doubled first page of `(C, D 0, H)` is acyclic, then the
scaled family is acyclic on series with coefficients in `C / u C`.  The hypothesis is what the
freeness of Khovanov homology gives for the twisted cube of a designed grid, and the conclusion
is the vanishing of its twisted homology at a transcendental parameter.

## Main results

* `FloerLinks.Detection.exists_seriesMap_sub_smul`: the acyclicity modulo `u`.
-/

namespace FloerLinks.Detection

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- **Acyclicity modulo the variable.**  A series in `C` that vanishes below some index and is a
cycle modulo `u` is modulo `u` the image of such a series. -/
theorem exists_seriesMap_sub_smul {H : ℤ → Submodule R C} {D : ℕ → C →ₗ[R] C} {u w s c : R}
    {M : ℕ} {lo hi : ℤ} (hanti : Antitone H) (hlo : H lo = ⊤) (hhi : H hi = ⊥)
    (hkeep : ∀ p n, H n ≤ (H n).comap (D p)) (hreg : ∀ n x, u • x ∈ H n → x ∈ H n)
    (h₀ : ∀ x, D 0 (D 0 x) = 0) (hw : ∀ x, D 0 (D 1 x) + D 1 (D 0 x) = w • u • u • x)
    (hsq : ∀ (x : ℤ → C) n, ∃ z, seriesMap D s M (seriesMap D s M x) n = u • z)
    (hM : 2 ≤ M) (hc : c + s * w = 0) (hpage : IsDoubledPageAcyclic H (D 0) u c)
    {x : ℤ → C} {N : ℤ} (hx : ∀ n < N, x n = 0)
    (hcyc : ∀ n, ∃ z, seriesMap D s M x n = u • z) :
    ∃ (y : ℤ → C) (N' : ℤ), (∀ n < N', y n = 0) ∧
      ∀ n, ∃ z, x n - seriesMap D s M y n = u • z := by
  classical
  have hsucc : ∀ n, H (n + 1) ≤ H n := fun n => hanti (by omega)
  let U : Submodule R C := LinearMap.range (u • LinearMap.id : C →ₗ[R] C)
  let Dq : ℕ → (C ⧸ U) →ₗ[R] (C ⧸ U) := fun p => U.mapQ U (D p) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨D p z, by simp⟩)
  let F : ℤ → Submodule R (C ⧸ U) := fun n => (decStep H (D 0) n).map U.mkQ
  have hq : ∀ (z : ℤ → C) n,
      seriesMap Dq s M (fun m => U.mkQ (z m)) n = U.mkQ (seriesMap D s M z n) := fun z n => by
    simp only [seriesMap_apply, map_sum, map_smul]
    rfl
  have hmem : ∀ {z : C}, U.mkQ z = 0 ↔ ∃ z', z = u • z' := fun {z} => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨z', h⟩ => ⟨z', h.symm⟩, fun ⟨z', h⟩ => ⟨z', h.symm⟩⟩
  have hlift : ∀ z : ℤ → C ⧸ U, ∃ z' : ℤ → C,
      (fun n => U.mkQ (z' n)) = z ∧ ∀ n, z n = 0 → z' n = 0 := fun z => by
    choose g hg using U.mkQ_surjective
    exact ⟨fun n => if z n = 0 then 0 else g (z n), funext fun n => by
      by_cases h : z n = 0 <;> simp [h, hg], fun n h => if_pos h⟩
  have hFanti : Antitone F := antitone_int_of_succ_le fun n =>
    Submodule.map_mono (decStep_succ_le hsucc (hkeep 0) n)
  have hF₁ : ∀ p n, F (n + 1) ≤ (F n).comap (Dq (p + 1)) := by
    rintro p n _ ⟨z, hz, rfl⟩
    exact ⟨D (p + 1) z, deform_mem_decStep hsucc (hkeep 0) (hkeep (p + 1)) hz, rfl⟩
  have hbot : F hi = ⊥ := by
    rw [eq_bot_iff]
    exact (Submodule.map_mono ((decStep_le hi).trans hhi.le)).trans (Submodule.map_bot _).le
  have htop : F (lo - 1) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨z, rfl⟩ := U.mkQ_surjective z
    exact ⟨z, le_decStep hsucc (hkeep 0) _ (by simp [hlo]), rfl⟩
  have hqpage : ∀ v : ℤ → C ⧸ U, (∀ n, v n ∈ F n) →
      (∀ n, Dq 0 (v (n - 1)) + s • Dq 1 (v (n + 1)) ∈ F (n + 1)) →
        ∃ y : ℤ → C ⧸ U, (∀ n, y n ∈ F n) ∧
          ∀ n, v n - (Dq 0 (y (n - 1)) + s • Dq 1 (y (n + 1))) ∈ F (n + 1) := by
    intro v hv hvc
    choose v' hv' hvv' using hv
    obtain ⟨a, ha, hab⟩ := exists_decStep_primitive hsucc (hkeep 0) h₀ (hkeep 1) hreg hw hc hpage
      hv' fun n => by
        obtain ⟨e, he, heq⟩ := hvc n
        rw [← hvv', ← hvv'] at heq
        have h := (sub_eq_zero.2 heq)
        rw [show Dq 0 (U.mkQ (v' (n - 1))) = U.mkQ (D 0 (v' (n - 1))) from rfl,
          show Dq 1 (U.mkQ (v' (n + 1))) = U.mkQ (D 1 (v' (n + 1))) from rfl, ← map_smul,
          ← map_add, ← map_sub] at h
        obtain ⟨z, hz⟩ := hmem.1 h
        refine ⟨z, mem_decStep_of_smul_mem hreg ?_, ?_⟩
        · rw [← hz]
          exact Submodule.sub_mem _ (decStep_succ_le hsucc (hkeep 0) n he) (Submodule.add_mem _
            (by simpa using apply_mem_decStep h₀ (hv' (n - 1)))
            (Submodule.smul_mem _ _ (deform_mem_decStep hsucc (hkeep 0) (hkeep 1) (hv' (n + 1)))))
        · rw [← hz, add_sub_cancel]
          exact he
    refine ⟨fun n => U.mkQ (a n), fun n => ⟨a n, ha n, rfl⟩, fun n => ?_⟩
    obtain ⟨b, -, hb⟩ := hab n
    refine ⟨_, hb, ?_⟩
    rw [← hvv' n, map_sub, map_add, map_add, hmem.2 ⟨b, rfl⟩, add_zero, map_smul]
    rfl
  have hsqq : ∀ z : ℤ → C ⧸ U, seriesMap Dq s M (seriesMap Dq s M z) = 0 := fun z => by
    obtain ⟨z', rfl, -⟩ := hlift z
    funext n
    rw [show seriesMap Dq s M (fun m => U.mkQ (z' m)) =
      fun m => U.mkQ (seriesMap D s M z' m) from funext (hq z'), hq]
    exact hmem.2 (hsq z' n)
  obtain ⟨y, N', hy, hyx⟩ := exists_seriesMap_eq hFanti hF₁ hM hbot htop hqpage hsqq
    (x := fun n => U.mkQ (x n)) (N := N) (fun n hn => by rw [hx n hn, map_zero])
    (funext fun n => (hq x n).trans (hmem.2 (hcyc n)))
  obtain ⟨y', rfl, hy'⟩ := hlift y
  refine ⟨y', N', fun n hn => hy' n (hy n hn), fun n => hmem.1 ?_⟩
  rw [map_sub, ← hq, hyx, sub_self]

end FloerLinks.Detection
