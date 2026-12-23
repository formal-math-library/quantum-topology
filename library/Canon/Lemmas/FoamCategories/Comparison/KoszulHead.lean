/-
A tensor product whose first factor is a Koszul factorization.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.KoszulExact
import Canon.Lemmas.FoamCategories.Comparison.FactorMap

/-!
# A Koszul factorization as the first factor

When the first factor is a Koszul factorization in homological degree `0`, an element of the
tensor product is a family, indexed by the bases of the other factors, of elements of the
factorization, and also a family, indexed by the sets of rows, of elements of the tensor product
of the others.

* `FoamCat.ColouredKR.IsKoszulHead`: the first factor is such a factorization.
* `FoamCat.ColouredKR.peel`, `FoamCat.ColouredKR.coordAt`: the two families.
* `FoamCat.ColouredKR.peel_totalD`: the differential in their terms.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ : Type} [CommRing k] {m c : ℕ} (F : Fin (m + 1) → Factor k σ)

/-- The first factor is the Koszul factorization of the rows `(a r, b r)`. -/
structure IsKoszulHead (a b : Fin c → MvPolynomial σ k) (e : (F 0).Gen ≃ Finset (Fin c)) :
    Prop where
  /-- The parity is the number of rows. -/
  parity_eq : ∀ g, (F 0).parity g = ((e g).card : ZMod 2)
  /-- The homological degree is zero. -/
  homDegree_eq : ∀ g, (F 0).homDegree g = 0
  /-- The differential is the Koszul differential. -/
  d_eq : ∀ g, (F 0).d g =
    (Koszul.differential a b (Finsupp.single (e g) 1)).mapDomain e.symm
  /-- The differential of the complex is zero. -/
  δ_eq : ∀ g, (F 0).δ g = 0

variable {F} (e : (F 0).Gen ≃ Finset (Fin c))

/-- The basis element of a set of rows and a basis element of the other factors. -/
def join (g : ∀ i : Fin m, (F i.succ).Gen) (S : Finset (Fin c)) : ∀ i, (F i).Gen :=
  Fin.cons (e.symm S) g

/-- The bases of the other factors and the sets of rows index the basis. -/
def joinEquiv : ((∀ i : Fin m, (F i.succ).Gen) × Finset (Fin c)) ≃ ∀ i, (F i).Gen :=
  ((Equiv.prodComm _ _).trans (Equiv.prodCongr e.symm (Equiv.refl _))).trans
    (Fin.consEquiv fun i => (F i).Gen)

/-- An element as a family of elements of the factorization. -/
noncomputable def peel :
    Total F ≃ₗ[MvPolynomial σ k]
      ((∀ i : Fin m, (F i.succ).Gen) →₀ Finset (Fin c) →₀ MvPolynomial σ k) :=
  (Finsupp.domLCongr (joinEquiv e).symm).trans (Finsupp.curryLinearEquiv _)

/-- The coefficients of the family. -/
theorem peel_apply (x : Total F) (g : ∀ i : Fin m, (F i.succ).Gen) (S : Finset (Fin c)) :
    peel e x g S = x (join e g S) :=
  rfl

/-- The element of the other factors at a set of rows. -/
noncomputable def coordAt (S : Finset (Fin c)) :
    Total F →ₗ[MvPolynomial σ k] Total fun i : Fin m => F i.succ :=
  Finsupp.mapRange.linearMap (Finsupp.lapply S) ∘ₗ (peel e).toLinearMap

/-- The coefficients at a set of rows. -/
theorem coordAt_apply (S : Finset (Fin c)) (x : Total F) (g : ∀ i : Fin m, (F i.succ).Gen) :
    coordAt e S x g = x (join e g S) :=
  rfl

variable {e}

/-- Joining is injective. -/
theorem join_injective {g g' : ∀ i : Fin m, (F i.succ).Gen} {S S' : Finset (Fin c)}
    (h : join e g S = join e g' S') : g = g' ∧ S = S' := by
  obtain ⟨h₁, h₂⟩ := Fin.cons_inj.1 h
  exact ⟨h₂, e.symm.injective h₁⟩

/-- The sign of a parity. -/
theorem negOnePow_val (n : ℕ) :
    (((n : ZMod 2).val : ℤ).negOnePow : ℤ) = (-1) ^ n := by
  rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, ZMod.val_natCast]
  exact (neg_one_pow_eq_pow_mod_two n).symm

variable {a b : Fin c → MvPolynomial σ k}

/-- The differentials on a basis element. -/
theorem totalD_join (h : IsKoszulHead F a b e) (g : ∀ i : Fin m, (F i.succ).Gen)
    (S : Finset (Fin c)) (p : MvPolynomial σ k) :
    totalD F (Finsupp.single (join e g S) p) =
        (Koszul.differential a b (Finsupp.single S p)).mapDomain (join e g) +
          ((-1) ^ S.card : ℤ) •
            (totalD (fun i : Fin m => F i.succ) (Finsupp.single g p)).mapDomain
              (join e · S) ∧
      totalDelta F (Finsupp.single (join e g S) p) =
        (totalDelta (fun i : Fin m => F i.succ) (Finsupp.single g p)).mapDomain (join e · S) := by
  classical
  have hp : ∀ i : Fin m, parityBefore F (join e g S) i.succ =
      ((S.card : ZMod 2).val : ℤ) + parityBefore (fun i : Fin m => F i.succ) g i := fun i => by
    simp only [parityBefore, Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_lt_succ_iff,
      Fin.succ_pos, if_true, h.parity_eq]
    simp [join]
  have hh : ∀ i : Fin m, homDegreeBefore F (join e g S) i.succ =
      homDegreeBefore (fun i : Fin m => F i.succ) g i := fun i => by
    simp only [homDegreeBefore, Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_lt_succ_iff,
      Fin.succ_pos, if_true, h.homDegree_eq, zero_add]
    rfl
  have hu : ∀ (i : Fin m) (y : (F i.succ).Gen →₀ MvPolynomial σ k),
      y.mapDomain (Function.update (join e g S) i.succ) =
        (y.mapDomain (Function.update g i)).mapDomain (join e · S) := fun i y => by
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun q _ =>
      (Fin.cons_update (α := fun i => (F i).Gen) (e.symm S) g i q).symm
  have hu₀ : ((F 0).d (e.symm S)).mapDomain (Function.update (join e g S) 0) =
      (Koszul.differential a b (Finsupp.single S 1)).mapDomain (join e g) := by
    rw [h.d_eq, e.apply_symm_apply, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun q _ => Fin.update_cons_zero _ _ _
  constructor
  · rw [totalD, totalD, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Fin.sum_univ_succ, smul_add]
    congr 1
    · rw [show parityBefore F (join e g S) 0 = 0 by simp [parityBefore]]
      rw [show (join e g S) 0 = e.symm S from rfl, hu₀, Int.negOnePow_zero, Units.val_one,
        one_smul, ← Finsupp.mapDomain_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [Finsupp.mapDomain_smul, smul_comm, Finsupp.mapDomain_finsetSum]
      refine congrArg (p • ·) ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp, Int.negOnePow_add, Units.val_mul, negOnePow_val, mul_smul, Finsupp.mapDomain_smul,
        show (join e g S) i.succ = g i from rfl, hu]
  · rw [totalDelta, totalDelta, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Fin.sum_univ_succ, h.δ_eq, Finsupp.mapDomain_zero, smul_zero, zero_add,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    refine congrArg (p • ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hh, Finsupp.mapDomain_smul, show (join e g S) i.succ = g i from rfl, hu]

/-- **The differentials in the terms of the two families.** -/
theorem peel_totalD (h : IsKoszulHead F a b e) (x : Total F) (S : Finset (Fin c)) :
    (∀ g, peel e (totalD F x) g S = Koszul.differential a b (peel e x g) S +
        (-1) ^ S.card * totalD (fun i : Fin m => F i.succ) (coordAt e S x) g) ∧
      coordAt e S (totalDelta F x) =
        totalDelta (fun i : Fin m => F i.succ) (coordAt e S x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    refine ⟨fun g => ?_, by simp only [map_add, hx.2, hy.2]⟩
    simp only [map_add, Finsupp.add_apply, hx.1, hy.1]
    ring
  | single g₀ p =>
    obtain ⟨g₁, S₁, rfl⟩ : ∃ g₁ S₁, g₀ = join e g₁ S₁ :=
      ⟨_, _, ((joinEquiv e).apply_symm_apply g₀).symm⟩
    obtain ⟨hd, hδ⟩ := totalD_join h g₁ S₁ p
    have hc : coordAt e S (Finsupp.single (join e g₁ S₁) p) =
        if S₁ = S then Finsupp.single g₁ p else 0 := by
      refine Finsupp.ext fun g' => ?_
      by_cases e₁ : S₁ = S <;> by_cases e₂ : g₁ = g'
      · subst e₁ e₂
        simp [coordAt_apply]
      all_goals
        rw [coordAt_apply, Finsupp.single_eq_of_ne' fun E => by
          have := join_injective E
          tauto]
        simp_all
    have hq : ∀ g, peel e (Finsupp.single (join e g₁ S₁) p) g =
        if g₁ = g then Finsupp.single S₁ p else 0 := fun g => by
      refine Finsupp.ext fun S' => ?_
      by_cases e₁ : g₁ = g <;> by_cases e₂ : S₁ = S'
      · subst e₁ e₂
        simp [peel_apply]
      all_goals
        rw [peel_apply, Finsupp.single_eq_of_ne' fun E => by
          have := join_injective E
          tauto]
        simp_all
    have hin : Function.Injective (join e g₁) := fun _ _ E => (join_injective E).2
    have hin' : Function.Injective (join e · S₁) := fun _ _ E => (join_injective E).1
    have hS : ∀ z : Total fun i : Fin m => F i.succ, coordAt e S (z.mapDomain (join e · S₁)) =
        if S₁ = S then z else 0 := fun z => by
      refine Finsupp.ext fun g' => ?_
      split_ifs with e₁
      · subst e₁
        exact Finsupp.mapDomain_apply hin' z g'
      · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => e₁ (join_injective hq).2
    refine ⟨fun g => ?_, ?_⟩
    · rw [hd, map_add, Finsupp.add_apply, Finsupp.add_apply, peel_apply, peel_apply, hq, hc]
      congr 1
      · split_ifs with e₁
        · subst e₁
          exact Finsupp.mapDomain_apply hin _ _
        · rw [map_zero, Finsupp.zero_apply]
          exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => e₁ (join_injective hq).1
      · rw [Finsupp.smul_apply, ← coordAt_apply, hS]
        split_ifs with e₁
        · subst e₁
          simp [zsmul_eq_mul]
        · simp
    · rw [hδ, hS, hc]
      split_ifs <;> simp

end FoamCat.ColouredKR
