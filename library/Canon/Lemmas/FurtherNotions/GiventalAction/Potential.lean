/-
The potential of a translated family of classes.
-/
import Canon.Lemmas.FurtherTheory.GiventalAction.TranslationAdd

/-!
# Translations shift the potential

On the Deligne–Mumford spaces let `F_g(x)` be the sum over `n` of the integrals of
`Θ_{g,n}(x(ψ₁), …, x(ψ_n)) / n!`.  The translate of `Θ` by `-a` has the potential `F_g(x - a)`.

Route: the coefficients of `F_g(x + ty)` in `t` are integrals of the translate of `Θ` by `x`
against `y(ψ)`, and translations add.

## Main definitions

* `FurtherNotions.GiventalAction.correlator`: the integral of `Θ_{g,n}(x₁(ψ₁), …, x_n(ψ_n))`.
* `FurtherNotions.GiventalAction.potential`: the series `F_g(x + ty)`.

## Main results

* `FurtherNotions.GiventalAction.coeff_potential`: its coefficients.
* `FurtherNotions.GiventalAction.potential_translate`: the shift.
-/

open Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon FurtherTheory.Translation

noncomputable section

namespace FurtherNotions.GiventalAction

variable {M : ModuliIntersectionData.{1}} {V : Type*}

/-- **The correlator** of series of vectors: the integral of `Θ_{g,n}(x₁(ψ₁), …, x_n(ψ_n))`. -/
def correlator (Θ : M.ClassFamily V) (g n : ℕ) (x : Fin n → ℕ → V) : ℂ :=
  M.integral g n (∑ k : Fin n → Fin (3 * g + n - 2),
    Θ g n (fun i => x i (k i)) * (List.ofFn fun i => M.psiClass i ^ (k i : ℕ)).prod)

open Classical in
/-- **The potential** of a family in genus `g` at `x + ty`, as a power series in `t`: the sum over
the stable types of the correlators with `x + ty` at every point, divided by `n!`.  In the term of
a set `S` of points these carry `ty`, the others `x`. -/
def potential (Θ : M.ClassFamily V) (g : ℕ) (x y : ℕ → V) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∑ᶠ (n : ℕ) (_ : 2 < 2 * g + n), (n.factorial : ℂ)⁻¹ *
    ∑ S ∈ powersetCard k (univ : Finset (Fin n)), correlator Θ g n fun i => if i ∈ S then y else x

/-- A larger bound on the powers of `ψ` gives the same correlator. -/
theorem correlator_eq_of_le (hM : M.IsDeligneMumford) (Θ : M.ClassFamily V) {g n K : ℕ}
    (h : 2 < 2 * g + n) (hK : 3 * g + n - 2 ≤ K) (x : Fin n → ℕ → V) :
    correlator Θ g n x = M.integral g n (∑ k : Fin n → Fin K,
      Θ g n (fun i => x i (k i)) * (List.ofFn fun i => M.psiClass i ^ (k i : ℕ)).prod) := by
  refine congrArg _ (IsDeligneMumford.sum_exponents_of_le hK (fun k => Θ g n (fun i => x i (k i)) *
    (List.ofFn fun i => M.psiClass i ^ k i).prod) fun k ⟨j, hj⟩ => ?_).symm
  rw [List.prod_eq_zero, mul_zero]
  exact List.mem_ofFn.2 ⟨j, hM.psiClass_pow_eq_zero h j hj⟩

variable [AddCommGroup V] [Module ℂ V] (hM : M.IsDeligneMumford) {Θ : M.ClassFamily V}
  (hΘ : Θ ∈ naturalFamilies M V)

include hM hΘ

/-- A correlator does not depend on the order of the points. -/
theorem correlator_comp_perm {g n : ℕ} (h : 2 < 2 * g + n) (x : Fin n → ℕ → V)
    (σ : Equiv.Perm (Fin n)) : correlator Θ g n (x ∘ σ) = correlator Θ g n x := by
  refine Eq.symm (((relabelFacts_of_isDeligneMumford hM).integral_relabel g n h σ _).symm.trans ?_)
  rw [map_sum, correlator]
  refine congrArg _ (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun k => ?_)
  have e := prod_map_eq_prod_ofFn (G := fun i => M.psiClass (g := g) i ^ (k (σ i) : ℕ))
    (fun i j => (commute_psiClass M _ _).pow_left _) (List.nodup_ofFn.2 σ.symm.injective)
    fun i => List.mem_ofFn.2 ⟨σ i, σ.symm_apply_apply i⟩
  rw [map_mul, (hΘ g n h).2, map_list_prod, List.map_ofFn]
  refine congrArg₂ (· * ·) rfl (Eq.trans ?_ e)
  rw [List.map_ofFn]
  simp [Function.comp_def, (psiGluingFacts_of_isDeligneMumford hM).relabel g n h]

/-- **One more point**: a series `x` at the last point, without a term of degree zero. -/
theorem correlator_snoc {x : ℕ → V} (hx : x 0 = 0) {g n : ℕ} (h : 2 < 2 * g + n)
    (y : Fin n → ℕ → V) : correlator Θ g (n + 1) (Fin.snoc (α := fun _ => ℕ → V) y x) =
      correlator (derivative M x Θ) g n y := by
  set K := 3 * g + n with hK
  rw [correlator_eq_of_le hM Θ (K := K) (by omega) (by omega),
    correlator_eq_of_le hM (derivative M x Θ) (K := K) h (by omega),
    ← (Fin.snocEquiv fun _ => Fin K).sum_comp, Fintype.sum_prod_type_right, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [isPushforward_derivative hM x Θ h (K := K) (by omega) _ _, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  have e1 : (fun i => (Fin.snoc (α := fun _ => ℕ → V) y x : Fin (n + 1) → ℕ → V) i
      ((Fin.snocEquiv fun _ => Fin K) (l, k) i)) =
      Fin.snoc (α := fun _ => V) (fun i => y i (k i)) (x l) := by
    funext i
    cases i using Fin.lastCases <;> simp
  have e2 : (List.ofFn fun i => M.psiClass (g := g) i ^
      ((Fin.snocEquiv fun _ => Fin K) (l, k) i : ℕ)).prod =
      (List.ofFn fun j => M.psiClass (g := g) j.castSucc ^ (k j : ℕ)).prod *
        M.psiClass (Fin.last n) ^ (l : ℕ) := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp
  rw [e1, e2]
  by_cases hl : (l : ℕ) = 0
  · rw [hl, hx, eq_zero_of_mem hΘ (by omega) _ ⟨Fin.last n, by simp⟩]
    simp
  · rw [psiClass_castSucc_pow_mul hM h (fun j => j) (fun j => (k j : ℕ)) hl, mul_assoc,
      ((commute_psiClass M _ _).pow_left _).eq]

/-- Several more points with the same series. -/
theorem correlator_append {x : ℕ → V} (hx : x 0 = 0) {g n : ℕ} (h : 2 < 2 * g + n) (m : ℕ)
    (y : Fin n → ℕ → V) : correlator Θ g (n + m) (Fin.append y fun _ => x) =
      correlator ((derivative M x ^ m) Θ) g n y := by
  induction m generalizing Θ with
  | zero => exact congrArg (correlator Θ g n) (funext fun i => Fin.append_left y _ i)
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ← ih (derivative_mem hM x hΘ),
      ← correlator_snoc hM hΘ hx (by omega), ← Fin.append_snoc]
    congr 2
    funext i
    cases i using Fin.lastCases <;> simp

/-- The correlators with `y` at `k` of the points and `x` at the others all agree. -/
theorem sum_correlator {g k m : ℕ} (h : 2 < 2 * g + (k + m)) (x y : ℕ → V) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin (k + m))),
        correlator Θ g (k + m) (fun i => if i ∈ S then y else x) =
      (k + m).choose k * correlator Θ g (k + m) (Fin.append (fun _ => y) fun _ => x) := by
  have key : ∀ S ∈ powersetCard k (univ : Finset (Fin (k + m))),
      correlator Θ g (k + m) (fun i => if i ∈ S then y else x) =
        correlator Θ g (k + m) (Fin.append (fun _ => y) fun _ => x) := fun S hS => by
    have hc : S.card = ((univ : Finset (Fin k)).map (Fin.castAddEmb m)).card := by
      rw [(mem_powersetCard.1 hS).2, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← correlator_comp_perm hM hΘ h (Fin.append _ _) (Finset.equivOfCardEq hc).extendSubtype]
    congr 1
    funext i
    have h1 := (Finset.equivOfCardEq hc).extendSubtype_mem i
    have h2 := (Finset.equivOfCardEq hc).extendSubtype_not_mem i
    rw [Function.comp_apply]
    generalize (Finset.equivOfCardEq hc).extendSubtype i = j at h1 h2
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, if_pos]
      by_contra hi
      exact h2 hi (by simp)
    | right j =>
      rw [Fin.append_right, if_neg]
      intro hi
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (h1 hi)
      exact absurd (congrArg Fin.val ha) (by simp; omega)
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- For dimensional reasons only finitely many points can carry a series that starts in degree
two. -/
theorem correlator_eq_zero {x : ℕ → V} (hx : ∀ j < 2, x j = 0) {g k m : ℕ}
    (h : 2 < 2 * g + (k + m)) (hm : 3 * g + k - 2 ≤ m) (y : Fin k → ℕ → V) :
    correlator Θ g (k + m) (Fin.append y fun _ => x) = 0 := by
  rw [correlator, Finset.sum_eq_zero fun l _ => ?_, map_zero]
  by_cases hl : ∃ j : Fin m, (l (Fin.natAdd k j) : ℕ) < 2
  · obtain ⟨j, hj⟩ := hl
    rw [eq_zero_of_mem hΘ h _ ⟨Fin.natAdd k j, by rw [Fin.append_right]; exact hx _ hj⟩, zero_mul]
  · push Not at hl
    have hsum : ∑ _j : Fin m, 2 * 2 ≤ ∑ i, (l i : ℕ) * 2 := by
      rw [Fin.sum_univ_add]
      exact (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right 2 (hl j)).trans (Nat.le_add_left _ _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [eq_zero_of_isPureDegree_gt hM h (isPureDegree_prod _ (fun i => (l i : ℕ) * 2) fun i =>
      IsPureDegree.pow (⟨M.psi i, rfl⟩ : IsPureDegree 2 (M.psiClass i)) _) (by omega), mul_zero]

omit hM hΘ in
/-- **The coefficients of the potential** are the integrals of the translate by `x`. -/
theorem coeff_potential {x : ℕ → V} (hx : ∀ j < 2, x j = 0) {Φ : M.ClassFamily V}
    (hΦ : M.IsTranslation x Θ Φ) (g k : ℕ) (y : ℕ → V) :
    PowerSeries.coeff k (potential Θ g x y) =
      if 2 < 2 * g + k then (k.factorial : ℂ)⁻¹ * correlator Φ g k fun _ => y else 0 := by
  classical
  obtain ⟨hM, -, hΘ, -⟩ := id hΦ
  have hf : ∀ n, (∑ᶠ _ : 2 < 2 * g + n, (n.factorial : ℂ)⁻¹ *
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        correlator Θ g n fun i => if i ∈ S then y else x) ≠ 0 →
      ∃ m < 3 * g + k - 2, n = k + m := fun n hn => by
    by_cases h : 2 < 2 * g + n
    · rcases lt_or_ge n k with hk | hk
      · refine absurd ?_ hn
        rw [finsum_eq_if, if_pos h, powersetCard_eq_empty.2 (by simpa), sum_empty, mul_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        refine ⟨m, ?_, rfl⟩
        by_contra! hm
        refine hn ?_
        rw [finsum_eq_if, if_pos h, sum_correlator hM hΘ h,
          correlator_eq_zero hM hΘ hx h hm, mul_zero, mul_zero]
    · exact absurd (by rw [finsum_eq_if, if_neg h]) hn
  rw [potential, PowerSeries.coeff_mk, finsum_eq_sum_of_support_subset _ (s := (range
    (3 * g + k - 2)).map (addLeftEmbedding k)) fun n hn => by
      obtain ⟨m, hm, rfl⟩ := hf n hn
      simpa using hm, Finset.sum_map]
  split_ifs with h
  · have e : correlator Φ g k (fun _ => y) = ∑ m ∈ range (3 * g + k - 2), (m.factorial : ℂ)⁻¹ *
        correlator ((derivative M x ^ m) Θ) g k fun _ => y := by
      simp only [correlator, (isTranslation_iff hM hx ⟨Θ, hΘ⟩ Φ).1 hΦ g k _ h le_rfl,
        coe_derivativeOn_pow, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_comm
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h' : 2 < 2 * g + (k + m) := by omega
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have hkm : ((k + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (k + m).factorial_ne_zero
    rw [addLeftEmbedding_apply, finsum_eq_if, if_pos h', sum_correlator hM hΘ h',
      correlator_append hM hΘ (hx 0 two_pos) h, Nat.cast_add_choose]
    field_simp
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := mem_range.1 hm
    rw [addLeftEmbedding_apply, finsum_eq_if, if_neg (by omega)]

omit hM hΘ in
/-- **Translations shift the potential**: `F_g(x + ty)` of the translate by `-a` is
`F_g(x - a + ty)` of the family. -/
theorem potential_translate {a x : ℕ → V} (ha : ∀ j < 2, a j = 0) (hx : ∀ j < 2, x j = 0)
    {Θ' : M.ClassFamily V} (h : M.IsTranslation (-a) Θ Θ') (g : ℕ) (y : ℕ → V) :
    potential Θ' g x y = potential Θ g (x - a) y := by
  obtain ⟨Φ, hΦ⟩ := exists_isTranslation h.1 hx (mem_of_isTranslation h)
  have h' : M.IsTranslation (x - a) Θ Φ := by
    rw [← neg_add_eq_sub]
    exact isTranslation_add hx h hΦ
  have hxa : ∀ j < 2, (x - a) j = 0 := fun j hj => by simp [ha j hj, hx j hj]
  ext k
  rw [coeff_potential hx hΦ, coeff_potential hxa h']

end FurtherNotions.GiventalAction
