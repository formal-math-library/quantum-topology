/-
Translations of families of classes add on the Deligne–Mumford spaces.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.CutOffs
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly

/-!
# Translations add

On the Deligne–Mumford spaces let `∂_T Θ` be the push-forward of `Θ_{g,n+1}(v, T(ψ_{n+1}))` along
forgetting the last point.  Forgetting a point changes the classes `ψ` of the others by classes
which the `ψ` of that point kills, so the `m`-th term of the translation by `T` is `∂_T^m Θ`.  The
last two points may be exchanged, so these operators commute and translations add when one of the
two series starts in degree two.

## Main definitions

* `FurtherTheory.Translation.derivative M T`: the operator `∂_T`.

## Main results

* `FurtherTheory.Translation.isTranslation_iff_derivative`: the terms of a translation.
* `FurtherTheory.Translation.isTranslation_add`: translations add.
* `FurtherTheory.Translation.exists_isTranslation_add_iff`: the linear term decides whether there is
  a translate.
-/

open AlgebraicTopology Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon FurtherNotions.GiventalAction

noncomputable section

namespace FurtherTheory.Translation

variable (M : ModuliIntersectionData.{1}) {V : Type*}

/-- **The derivative** `∂_T Θ` of a family: the push-forward of `Θ(v, T(ψ))` along forgetting the
last point. -/
def derivative (T : ℕ → V) : M.ClassFamily V →ₗ[ℂ] M.ClassFamily V where
  toFun Θ g n v :=
    if h : 2 < 2 * g + n then
      pushMap (M.forget h) (M.integral g (n + 1)) (M.integral g n)
        (∑ k ∈ range (3 * g + n - 1), Θ g (n + 1) (Fin.snoc v (T k)) * M.psiClass (Fin.last n) ^ k)
    else 0
  map_add' Θ Θ' := by
    funext g n v
    by_cases h : 2 < 2 * g + n <;> simp [h, add_mul, Finset.sum_add_distrib]
  map_smul' c Θ := by
    funext g n v
    by_cases h : 2 < 2 * g + n <;> simp [h, Finset.smul_sum]

variable {M}

/-- Its defining property, with any bound on the exponents from the dimension on. -/
theorem isPushforward_derivative (hM : M.IsDeligneMumford) (T : ℕ → V) (Θ : M.ClassFamily V)
    {g n K : ℕ} (h : 2 < 2 * g + n) (hK : 3 * g + n - 1 ≤ K) (v : Fin n → V) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (∑ k : Fin K, Θ g (n + 1) (Fin.snoc v (T k)) * M.psiClass (Fin.last n) ^ (k : ℕ))
      (derivative M T Θ g n v) := by
  have e : derivative M T Θ g n v = pushMap (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (∑ k ∈ range (3 * g + n - 1), Θ g (n + 1) (Fin.snoc v (T k)) *
        M.psiClass (Fin.last n) ^ k) := dif_pos h
  rw [e, ← Finset.sum_range fun k => Θ g (n + 1) (Fin.snoc v (T k)) * M.psiClass (Fin.last n) ^ k,
    Finset.eventually_constant_sum (fun k hk => by
      rw [hM.psiClass_pow_eq_zero (by omega) _ (by omega), mul_zero]) hK]
  exact isPushforward_pushMap (exists_linearPush hM h _ _) _

variable [AddCommGroup V]

/-- The classes of the points that stay, against a power of that of the last point. -/
theorem psiClass_castSucc_pow_mul (hM : M.IsDeligneMumford) {g k : ℕ} (h : 2 < 2 * g + k)
    {m : ℕ} (i : Fin m → Fin k) (e : Fin m → ℕ) {l : ℕ} (hl : l ≠ 0) :
    (List.ofFn fun j => M.psiClass (g := g) (i j).castSucc ^ e j).prod *
        M.psiClass (Fin.last k) ^ l =
      ComplexCohomology.pullback (M.forget h) (List.ofFn fun j => M.psiClass (i j) ^ e j).prod *
        M.psiClass (Fin.last k) ^ l := by
  have := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  have hc := commute_psiClass M (g := g) (Fin.last k)
  rw [pow_succ', ← mul_assoc, ← mul_assoc]
  congr 1
  rw [map_list_prod, List.map_ofFn]
  refine prod_ofFn_mul_congr hc fun j => ?_
  have h1 := aeval_mul_congr (psiClass_castSucc_mul_last hM (psiGluingFacts_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM) pt (fun g n h a => eq_zero_of_integral_mul hM h) h (i j))
    hc (Polynomial.X ^ e j)
  simpa using h1

/-- **The classes of the old points**, read before or after the new points are forgotten, agree
against positive powers of those of all new points. -/
theorem prod_mul_pullback_forgetMany (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n)
    {s : ℕ} (i : Fin s → Fin n) (e : Fin s → ℕ) {m : ℕ} (k : Fin m → ℕ) (hk : ∀ j, k j ≠ 0) :
    (List.ofFn fun j => M.psiClass (g := g) (Fin.natAdd n j) ^ k j).prod *
        ComplexCohomology.pullback (M.forgetMany h m)
          (List.ofFn fun j => M.psiClass (i j) ^ e j).prod =
      (List.ofFn fun j => M.psiClass (g := g) (Fin.natAdd n j) ^ k j).prod *
        (List.ofFn fun j => M.psiClass (Fin.castAdd m (i j)) ^ e j).prod := by
  induction m with
  | zero => simp [forgetMany, singularCohomologyRingMap_id]
  | succ m ih =>
    have h' : 2 < 2 * g + (n + m) := by omega
    have hc := fun l x => (commute_psiClass M (g := g) (Fin.last (n + m)) x).pow_left l
    have e1 : (List.ofFn fun j => M.psiClass (g := g) (Fin.natAdd n j) ^ k j).prod =
        ComplexCohomology.pullback (M.forget h')
          (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ k j.castSucc).prod *
            M.psiClass (Fin.last (n + m)) ^ k (Fin.last m) := by
      rw [← psiClass_castSucc_pow_mul hM h' (fun j => Fin.natAdd n j) (fun j => k j.castSucc)
        (hk (Fin.last m)), List.ofFn_succ', List.concat_eq_append, List.prod_append,
        List.prod_singleton]
      rfl
    have e2 := congrArg (fun x => ComplexCohomology.pullback (M.forget h') x *
      M.psiClass (Fin.last (n + m)) ^ k (Fin.last m)) (ih (fun j => k j.castSucc) fun j => hk _)
    simp only [map_mul (ComplexCohomology.pullback (M.forget h')), mul_assoc] at e2
    rw [← psiClass_castSucc_pow_mul hM h' (fun j => Fin.castAdd m (i j)) e (hk (Fin.last m))] at e2
    rw [e1, mul_assoc, mul_assoc, (hc _ _).eq, (hc _ _).eq, forgetMany,
      ← singularCohomologyRingMap_map]
    exact e2

/-- **One point at a time**: forgetting the last of the new points turns a term of the translation
of `Θ` into one of the translation of `∂_T Θ`. -/
theorem isPushforward_translationTerm_succ (hM : M.IsDeligneMumford) {T : ℕ → V} (hT : T 0 = 0)
    (Θ : M.ClassFamily V) {g n m : ℕ} (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + m))
    (hΘ : ∀ x : Fin (n + m + 1) → V, (∃ i, x i = 0) → Θ g (n + m + 1) x = 0) (v : Fin n → V) :
    IsPushforward (M.forget h') (M.integral g (n + m + 1)) (M.integral g (n + m))
      (M.translationTerm T Θ g n (m + 1) v) (M.translationTerm T (derivative M T Θ) g n m v) := by
  rw [hM.translationTerm_eq_sum_of_le T Θ h (K := 3 * g + (n + m) - 1) (by omega),
    hM.translationTerm_eq_sum_of_le T (derivative M T Θ) h (K := 3 * g + (n + m) - 1) (by omega),
    ← (Fin.snocEquiv fun _ => Fin (3 * g + (n + m) - 1)).sum_comp, Fintype.sum_prod_type_right]
  refine IsPushforward.sum fun k _ => ?_
  have h1 := IsPushforward.projection
    (isPushforward_derivative hM T Θ h' le_rfl (Fin.append v fun j => T (k j)))
    (List.ofFn fun j => M.psiClass (g := g) (Fin.natAdd n j) ^ (k j : ℕ)).prod
  rw [Finset.sum_mul] at h1
  refine Eq.mp ?_ h1
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : (Fin.append v fun j =>
      T ((Fin.snocEquiv fun _ => Fin (3 * g + (n + m) - 1)) (l, k) j)) =
      Fin.snoc (α := fun _ => V) (Fin.append v fun j => T (k j)) (T l) := by
    rw [← Fin.append_snoc]
    exact congrArg (Fin.append v)
      (Fin.comp_snoc (fun x : Fin (3 * g + (n + m) - 1) => T x) k l)
  have e2 : (List.ofFn fun j => M.psiClass (g := g) (Fin.natAdd n j) ^
      ((Fin.snocEquiv fun _ => Fin (3 * g + (n + m) - 1)) (l, k) j : ℕ)).prod =
      (List.ofFn fun j => M.psiClass (g := g) (Fin.natAdd n j).castSucc ^ (k j : ℕ)).prod *
        M.psiClass (Fin.last (n + m)) ^ (l : ℕ) := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    congr 1
    · congr 2
      funext j
      congr 2
      exact Fin.snoc_castSucc (α := fun _ => Fin (3 * g + (n + m) - 1)) l k j
    · congr 2
      exact Fin.snoc_last (α := fun _ => Fin (3 * g + (n + m) - 1)) l k
  refine Eq.trans ?_ (congrArg₂ (· * ·) (congrArg (Θ g (n + m + 1)) e1.symm) e2.symm)
  by_cases hl : (l : ℕ) = 0
  · rw [hl, hT, hΘ _ ⟨Fin.last _, Fin.snoc_last _ _⟩]
    simp
  · rw [psiClass_castSucc_pow_mul hM h' _ _ hl, mul_assoc,
      ((commute_psiClass M _ _).pow_left _).eq]

/-- The derivative of a family vanishing where an argument is zero does so too. -/
theorem derivative_eq_zero (hM : M.IsDeligneMumford) (T : ℕ → V) {Θ : M.ClassFamily V} {g n : ℕ}
    (h : 2 < 2 * g + n) (hΘ : ∀ x : Fin (n + 1) → V, (∃ i, x i = 0) → Θ g (n + 1) x = 0)
    (x : Fin n → V) (hx : ∃ i, x i = 0) : derivative M T Θ g n x = 0 := by
  obtain ⟨i, hi⟩ := hx
  refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h)
    (isPushforward_derivative hM T Θ h le_rfl x) ?_
  rw [Finset.sum_eq_zero fun k _ => by
    rw [hΘ _ ⟨i.castSucc, (Fin.snoc_castSucc (α := fun _ => V) _ _ _).trans hi⟩, zero_mul]]
  exact isPushforward_zero

/-- **The terms of a translation** push forward to the powers of the derivative. -/
theorem isPushforward_translationTerm (hM : M.IsDeligneMumford) {T : ℕ → V} (hT : T 0 = 0)
    {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ) (Θ : M.ClassFamily V)
    (hΘ : ∀ k ≤ m, ∀ x : Fin (n + k) → V, (∃ i, x i = 0) → Θ g (n + k) x = 0) :
    IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
      (M.translationTerm T Θ g n m v) ((derivative M T ^ m) Θ g n v) := by
  induction m generalizing Θ with
  | zero =>
    have e : M.translationTerm T Θ g n 0 v = Θ g n v := by
      rw [translationTerm, Fintype.sum_unique, List.ofFn_zero, List.prod_nil, mul_one]
      exact congrArg (Θ g n) (funext fun i => Fin.append_left v _ i)
    rw [e]
    intro γ
    simp [forgetMany, singularCohomologyRingMap_id]
  | succ m ih =>
    exact IsPushforward.comp
      (isPushforward_translationTerm_succ hM hT Θ h (by omega) (hΘ (m + 1) le_rfl) v)
      (ih (derivative M T Θ) fun k hk =>
        derivative_eq_zero hM T (by omega) (hΘ (k + 1) (by omega)))

/-- Exchanging the last two points does not change where they are forgotten. -/
theorem isPushforward_swap (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n)
    (h' : 2 < 2 * g + (n + 1)) {α : ComplexCohomology (M.space g (n + 2))}
    {β : ComplexCohomology (M.space g n)}
    (hα : IsPushforward ((M.forget h).comp (M.forget h')) (M.integral g (n + 2)) (M.integral g n)
      α β) :
    IsPushforward ((M.forget h).comp (M.forget h')) (M.integral g (n + 2)) (M.integral g n)
      (ComplexCohomology.pullback
        (M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom α) β := by
  have e : ((M.forget h).comp (M.forget h')).comp
      (M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom =
      (M.forget h).comp (M.forget h') :=
    ContinuousMap.ext fun z => forget_forgetPenultimate hM h h' z
  rw [← e]
  exact IsPushforward.comp_of_integral_eq
    ((relabelFacts_of_isDeligneMumford hM).integral_relabel g (n + 2) (by omega) _) hα

/-- The second derivative, pushed forward along forgetting both points at once. -/
theorem isPushforward_derivative_derivative (hM : M.IsDeligneMumford) (S : ℕ → V) {T : ℕ → V}
    (hT : T 0 = 0) (Θ : M.ClassFamily V) {g n : ℕ} (h : 2 < 2 * g + n)
    (h' : 2 < 2 * g + (n + 1))
    (hΘ : ∀ x : Fin (n + 2) → V, (∃ i, x i = 0) → Θ g (n + 2) x = 0) (v : Fin n → V) :
    IsPushforward ((M.forget h).comp (M.forget h')) (M.integral g (n + 2)) (M.integral g n)
      (∑ k : Fin (3 * g + n), ∑ l : Fin (3 * g + n),
        Θ g (n + 2) (Fin.snoc (Fin.snoc v (S k) : Fin (n + 1) → V) (T l)) *
          (M.psiClass (Fin.last n).castSucc ^ (k : ℕ) * M.psiClass (Fin.last (n + 1)) ^ (l : ℕ)))
      (derivative M S (derivative M T Θ) g n v) := by
  refine IsPushforward.comp (IsPushforward.sum fun k _ => ?_)
    (isPushforward_derivative hM S (derivative M T Θ) h (by omega) v)
  have h1 := IsPushforward.projection
    (isPushforward_derivative hM T Θ h' (K := 3 * g + n) (by omega) (Fin.snoc v (S k)))
    (M.psiClass (g := g) (Fin.last n) ^ (k : ℕ))
  rw [Finset.sum_mul] at h1
  refine Eq.mp ?_ h1
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : (l : ℕ) = 0
  · rw [hl, hT, hΘ _ ⟨Fin.last _, Fin.snoc_last _ _⟩]
    simp
  · have h2 := psiClass_castSucc_pow_mul hM h' (fun _ : Fin 1 => Fin.last n) (fun _ => k) hl
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h2
    rw [h2, mul_assoc, ((commute_psiClass M _ _).pow_left _).eq]

/-- **The derivatives commute** on a family natural in the last two points. -/
theorem derivative_comm (hM : M.IsDeligneMumford) {S T : ℕ → V} (hS : S 0 = 0) (hT : T 0 = 0)
    (Θ : M.ClassFamily V) {g n : ℕ} (h : 2 < 2 * g + n)
    (hΘ : ∀ x : Fin (n + 2) → V, (∃ i, x i = 0) → Θ g (n + 2) x = 0)
    (hσ : ∀ (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2) → V),
      ComplexCohomology.pullback (M.relabel σ).hom (Θ g (n + 2) x) = Θ g (n + 2) (x ∘ σ))
    (v : Fin n → V) :
    derivative M S (derivative M T Θ) g n v = derivative M T (derivative M S Θ) g n v := by
  refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h)
    (isPushforward_swap hM h (by omega)
      (isPushforward_derivative_derivative hM S hT Θ h (by omega) hΘ v)) ?_
  refine Eq.mp ?_ (isPushforward_derivative_derivative hM T hS Θ h (by omega) hΘ v)
  congr 1
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hψ := (psiGluingFacts_of_isDeligneMumford hM).relabel g (n + 2) (by omega)
    (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
  rw [map_mul, map_mul, map_pow, map_pow, hψ, hψ, hσ, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, ((commute_psiClass M _ _).pow_left _).eq]
  congr 2
  funext i
  induction i using Fin.lastCases with
  | last => simp [Equiv.swap_apply_right]
  | cast i =>
    induction i using Fin.lastCases with
    | last => simp [Equiv.swap_apply_left]
    | cast i =>
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne) (Fin.castSucc_lt_last _).ne]
      simp

variable [Module ℂ V]

/-- A multilinear natural family vanishes where an argument is zero. -/
theorem eq_zero_of_mem {Θ : M.ClassFamily V} (hΘ : Θ ∈ naturalFamilies M V) {g n : ℕ}
    (h : 2 < 2 * g + n) (x : Fin n → V) (hx : ∃ i, x i = 0) : Θ g n x = 0 := by
  obtain ⟨⟨W, hW⟩, -⟩ := hΘ g n h
  obtain ⟨i, hi⟩ := hx
  rw [hW, W.map_coord_zero i hi]

/-- The derivative of such a family is one. -/
theorem derivative_mem (hM : M.IsDeligneMumford) (T : ℕ → V) {Θ : M.ClassFamily V}
    (hΘ : Θ ∈ naturalFamilies M V) : derivative M T Θ ∈ naturalFamilies M V := by
  intro g n h
  obtain ⟨⟨W, hW⟩, hσ⟩ := hΘ g (n + 1) (by omega)
  refine ⟨⟨∑ k ∈ range (3 * g + n - 1), (((pushMap (M.forget h) (M.integral g (n + 1))
    (M.integral g n)).comp (LinearMap.mulRight ℂ (M.psiClass (Fin.last n) ^ k))).comp
      (LinearMap.applyₗ (T k))).compMultilinearMap W.curryRight, fun x => ?_⟩, fun σ x => ?_⟩
  · refine (dif_pos h).trans ?_
    simp [hW]
  · have h1 := IsPushforward.comp_of_integral_eq
      ((relabelFacts_of_isDeligneMumford hM).integral_relabel g (n + 1) (by omega) (extendPerm σ))
      (IsPushforward.pullback_of_inverse (relabel_comp_inv σ)
        ((relabelFacts_of_isDeligneMumford hM).integral_relabel g n h σ)
        (isPushforward_derivative hM T Θ h le_rfl x))
    have e : ((M.relabel (g := g) σ⁻¹).hom.comp (M.forget h)).comp
        (M.relabel (g := g) (extendPerm σ)).hom = M.forget h := by
      rw [ContinuousMap.comp_assoc, (relabelFacts_of_isDeligneMumford hM).forget_relabel,
        ← ContinuousMap.comp_assoc, relabel_comp_inv, ContinuousMap.id_comp]
    rw [e] at h1
    refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h) h1 ?_
    refine Eq.mp ?_ (isPushforward_derivative hM T Θ h le_rfl (x ∘ σ))
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hσ, (psiGluingFacts_of_isDeligneMumford hM).relabel g (n + 1) (by omega),
      ← extendPerm_symm, extendPerm_last]
    congr 2
    funext i
    induction i using Fin.lastCases with
    | last => simp [extendPerm_last]
    | cast i => simp [extendPerm_castSucc]

/-- The derivative is linear in the series. -/
theorem derivative_add_smul (S T : ℕ → V) (c : ℂ) {Θ : M.ClassFamily V}
    (hΘ : Θ ∈ naturalFamilies M V) :
    derivative M (S + c • T) Θ = derivative M S Θ + c • derivative M T Θ := by
  funext g n v
  by_cases h : 2 < 2 * g + n
  · obtain ⟨⟨W, hW⟩, -⟩ := hΘ g (n + 1) (by omega)
    have e : ∀ x y : V, W (Fin.snoc v (x + c • y)) = W (Fin.snoc v x) + c • W (Fin.snoc v y) :=
      fun x y => by
        simpa only [MultilinearMap.curryRight_apply, map_smul] using
          map_add (W.curryRight v) x (c • y)
    simp [derivative, h, hW, e, add_mul, Finset.sum_add_distrib, Finset.smul_sum]
  · simp [derivative, h]

/-- The derivative on the multilinear natural families. -/
def derivativeOn (hM : M.IsDeligneMumford) (T : ℕ → V) : Module.End ℂ (naturalFamilies M V) :=
  (derivative M T).restrict fun _ hΘ => derivative_mem hM T hΘ

/-- The powers of the derivative. -/
theorem coe_derivativeOn_pow (hM : M.IsDeligneMumford) (T : ℕ → V) (m : ℕ)
    (Θ : naturalFamilies M V) :
    ((derivativeOn hM T ^ m) Θ : M.ClassFamily V) = (derivative M T ^ m) Θ := by
  rw [derivativeOn, Module.End.pow_restrict]
  rfl

/-- The derivatives commute. -/
theorem commute_derivativeOn (hM : M.IsDeligneMumford) {S T : ℕ → V} (hS : S 0 = 0)
    (hT : T 0 = 0) : Commute (derivativeOn hM S) (derivativeOn hM T) := by
  refine LinearMap.ext fun Θ => Subtype.ext (funext fun g => funext fun n => funext fun v => ?_)
  by_cases h : 2 < 2 * g + n
  · exact derivative_comm hM hS hT Θ h (eq_zero_of_mem Θ.2 (by omega))
      (Θ.2 g (n + 2) (by omega)).2 v
  · show derivative M S _ g n v = derivative M T _ g n v
    simp [derivative, h]

/-- The binomial expansion of a translation. -/
theorem derivativeOn_add_smul_pow (hM : M.IsDeligneMumford) {S T : ℕ → V} (hS : S 0 = 0)
    (hT : T 0 = 0) (c : ℂ) (N : ℕ) :
    derivativeOn hM (S + c • T) ^ N = ∑ m ∈ range (N + 1),
      ((N.choose m : ℂ) * c ^ (N - m)) • (derivativeOn hM S ^ m * derivativeOn hM T ^ (N - m)) := by
  have e : derivativeOn hM (S + c • T) = derivativeOn hM S + c • derivativeOn hM T :=
    LinearMap.ext fun Θ => Subtype.ext (derivative_add_smul S T c Θ.2)
  rw [e, ((commute_derivativeOn hM hS hT).smul_right c).add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_pow, mul_smul_comm, smul_mul_assoc, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_comm]

/-- There are no more translations than the dimension. -/
theorem derivativeOn_pow_eq_zero (hM : M.IsDeligneMumford) {T : ℕ → V} (hT : ∀ k < 2, T k = 0)
    (Θ : naturalFamilies M V) {g n m : ℕ} (h : 2 < 2 * g + n) (hm : 3 * g + n - 2 ≤ m)
    (v : Fin n → V) : ((derivativeOn hM T ^ m) Θ : M.ClassFamily V) g n v = 0 := by
  rw [coe_derivativeOn_pow]
  refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h)
    (isPushforward_translationTerm hM (hT 0 two_pos) h v m Θ fun k _ =>
      eq_zero_of_mem Θ.2 (by omega)) ?_
  rw [hM.translationTerm_eq_zero T hT Θ h (eq_zero_of_mem Θ.2 (by omega)) hm]
  exact isPushforward_zero

omit [AddCommGroup V] [Module ℂ V] in
/-- The powers of the derivative see one type only. -/
theorem derivative_pow_congr (T : ℕ → V) {g n : ℕ} (m : ℕ) {Θ Φ : M.ClassFamily V}
    (e : Θ g (n + m) = Φ g (n + m)) :
    (derivative M T ^ m) Θ g n = (derivative M T ^ m) Φ g n := by
  induction m generalizing Θ Φ with
  | zero => exact e
  | succ m ih =>
    refine ih (Θ := derivative M T Θ) (Φ := derivative M T Φ) (funext fun v => ?_)
    have e' : Θ g (n + m + 1) = Φ g (n + m + 1) := e
    simp [derivative, e']

omit [AddCommGroup V] [Module ℂ V] in
/-- Rational sums pass through the powers of the derivative. -/
theorem isRationalSum_derivative_pow (T : ℕ → V) (l : ℕ) {X : ℕ → M.ClassFamily V}
    {Y : M.ClassFamily V} {g n : ℕ}
    (h : ∀ w, IsRationalSum (fun m => X m g (n + l) w) (Y g (n + l) w)) (v : Fin n → V) :
    IsRationalSum (fun m => (derivative M T ^ l) (X m) g n v) ((derivative M T ^ l) Y g n v) := by
  induction l generalizing X Y with
  | zero => exact h v
  | succ l ih =>
    refine ih (X := fun m => derivative M T (X m)) (Y := derivative M T Y) fun w => ?_
    by_cases hs : 2 < 2 * g + (n + l)
    · have h1 := (isRationalSum_finsetSum (range (3 * g + (n + l) - 1)) fun k _ =>
        (h (Fin.snoc w (T k))).map (LinearMap.mulRight ℂ (M.psiClass (Fin.last (n + l)) ^ k))).map
          (pushMap (M.forget hs) (M.integral g (n + l + 1)) (M.integral g (n + l)))
      simpa [derivative, hs] using! h1
    · simp [derivative, hs, isRationalSum_iff_eq_sum (N := 0)]

/-- **A translation is the exponential of the derivative.** -/
theorem isTranslation_iff_derivative (hM : M.IsDeligneMumford) {T : ℕ → V} (hT : T 0 = 0)
    (Θ : naturalFamilies M V) (Θ' : M.ClassFamily V) :
    M.IsTranslation T Θ Θ' ↔ ∀ g n, 2 < 2 * g + n → ∀ v : Fin n → V,
      IsRationalSum (fun m => (m.factorial : ℂ)⁻¹ •
        ((derivativeOn hM T ^ m) Θ : M.ClassFamily V) g n v) (Θ' g n v) := by
  have hp : ∀ {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ),
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm T Θ g n m v) (((derivativeOn hM T ^ m) Θ : M.ClassFamily V) g n v) :=
    fun h v m => by
      rw [coe_derivativeOn_pow]
      exact isPushforward_translationTerm hM hT h v m Θ fun k _ => eq_zero_of_mem Θ.2 (by omega)
  rw [isTranslation_iff_isRationalSum]
  refine ⟨fun ⟨_, _, _, h⟩ g n hs v => ?_, fun h =>
    ⟨hM, hT, Θ.2, fun g n hs v => ⟨_, hp hs v, h g n hs v⟩⟩⟩
  obtain ⟨β, hβ, hv⟩ := h g n hs v
  obtain rfl : β = _ := funext fun m =>
    IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM hs) (hβ m) (hp hs v m)
  exact hv

/-- **A translation by a series that starts in degree two** is a finite sum. -/
theorem isTranslation_iff (hM : M.IsDeligneMumford) {T : ℕ → V} (hT : ∀ k < 2, T k = 0)
    (Θ : naturalFamilies M V) (Θ' : M.ClassFamily V) :
    M.IsTranslation T Θ Θ' ↔ ∀ (g n K : ℕ), 2 < 2 * g + n → 3 * g + n - 2 ≤ K → ∀ v : Fin n → V,
      Θ' g n v = ∑ m ∈ range K, (m.factorial : ℂ)⁻¹ •
        ((derivativeOn hM T ^ m) Θ : M.ClassFamily V) g n v := by
  have h0 : ∀ {g n K : ℕ}, 2 < 2 * g + n → 3 * g + n - 2 ≤ K → ∀ v : Fin n → V,
      IsRationalSum (fun m => (m.factorial : ℂ)⁻¹ •
        ((derivativeOn hM T ^ m) Θ : M.ClassFamily V) g n v) (Θ' g n v) ↔
      Θ' g n v = ∑ m ∈ range K, (m.factorial : ℂ)⁻¹ •
        ((derivativeOn hM T ^ m) Θ : M.ClassFamily V) g n v := fun h hK v =>
    isRationalSum_iff_eq_sum fun m hm => by
      rw [derivativeOn_pow_eq_zero hM hT Θ h (hK.trans hm), smul_zero]
  rw [isTranslation_iff_derivative hM (hT 0 two_pos)]
  exact ⟨fun h g n K hs hK v => (h0 hs hK v).1 (h g n hs v),
    fun h g n hs v => (h0 hs le_rfl v).2 (h g n _ hs le_rfl v)⟩

/-- A translate is multilinear and natural in the points. -/
theorem mem_of_isTranslation {T : ℕ → V} {Θ Θ' : M.ClassFamily V} (h' : M.IsTranslation T Θ Θ') :
    Θ' ∈ naturalFamilies M V := by
  obtain ⟨hM, hT, hΘ, -⟩ := id h'
  intro g n h
  have hs := (isTranslation_iff_derivative hM hT ⟨Θ, hΘ⟩ Θ').1 h' g n h
  have hW := fun m => ((derivativeOn hM T ^ m) ⟨Θ, hΘ⟩).2 g n h
  refine ⟨⟨⟨Θ' g n, fun x i a b => ?_, fun x i c a => ?_⟩, fun x => rfl⟩, fun σ x => ?_⟩
  · refine (hs _).unique ?_
    convert (hs (Function.update x i a)).add (hs (Function.update x i b)) using 1
    funext m
    obtain ⟨⟨W, e⟩, -⟩ := hW m
    simp [e]
  · refine (hs _).unique ?_
    convert (hs (Function.update x i a)).smul c using 1
    funext m
    obtain ⟨⟨W, e⟩, -⟩ := hW m
    simp [e, smul_comm c]
  · have h1 := (hs x).map (ComplexCohomology.pullback (M.relabel σ).hom).toLinearMap
    refine h1.unique ?_
    have e : (fun m => (m.factorial : ℂ)⁻¹ •
        ((derivativeOn hM T ^ m) ⟨Θ, hΘ⟩ : M.ClassFamily V) g n (x ∘ σ)) = _ :=
      funext fun m => by rw [← (hW m).2 σ x, ← map_smul]
    exact e ▸ hs (x ∘ σ)

/-- **Translations add** when the second series starts in degree two. -/
theorem isTranslation_add {S T : ℕ → V} (hT : ∀ k < 2, T k = 0) {Θ Θ' Θ'' : M.ClassFamily V}
    (h₁ : M.IsTranslation S Θ Θ') (h₂ : M.IsTranslation T Θ' Θ'') :
    M.IsTranslation (S + T) Θ Θ'' := by
  have hΘ' := mem_of_isTranslation h₁
  obtain ⟨hM, hS, hΘ, -⟩ := id h₁
  have hT0 : T 0 = 0 := hT 0 two_pos
  rw [isTranslation_iff_derivative hM hS ⟨Θ, hΘ⟩] at h₁
  refine (isTranslation_iff_derivative hM (by simp [hS, hT0]) ⟨Θ, hΘ⟩ _).2 fun g n h v => ?_
  rw [(isTranslation_iff hM hT ⟨Θ', hΘ'⟩ Θ'').1 h₂ g n _ h le_rfl v]
  let D (l m : ℕ) : ComplexCohomology (M.space g n) :=
    ((derivativeOn hM T ^ l * derivativeOn hM S ^ m) ⟨Θ, hΘ⟩ : M.ClassFamily V) g n v
  have hD (l m : ℕ) (hl : 3 * g + n - 2 ≤ l) : D l m = 0 :=
    derivativeOn_pow_eq_zero hM hT _ h hl v
  have h3 (l : ℕ) : IsRationalSum (fun m => (m.factorial : ℂ)⁻¹ • D l m)
      (((derivativeOn hM T ^ l) ⟨Θ', hΘ'⟩ : M.ClassFamily V) g n v) := by
    have h4 := isRationalSum_derivative_pow T l (X := fun m => (m.factorial : ℂ)⁻¹ •
      ((derivativeOn hM S ^ m) ⟨Θ, hΘ⟩ : M.ClassFamily V)) (h₁ g (n + l) (by omega)) v
    simpa [D, coe_derivativeOn_pow] using h4
  have h4 := isRationalSum_finsetSum (range (3 * g + n - 2)) fun l _ =>
    ((h3 l).shift l).smul (l.factorial : ℂ)⁻¹
  refine Eq.mp ?_ h4
  congr 1
  funext N
  rw [add_comm S, ← one_smul ℂ S, derivativeOn_add_smul_pow hM hT0 hS]
  let f (l : ℕ) : ComplexCohomology (M.space g n) :=
    (l.factorial : ℂ)⁻¹ • if N < l then 0 else ((N - l).factorial : ℂ)⁻¹ • D l (N - l)
  have e1 := Finset.eventually_constant_sum (u := f) (N := 3 * g + n - 2)
    (fun l hl => by simp [f, hD l _ hl]) (Nat.le_add_right _ (N + 1))
  have e2 := Finset.eventually_constant_sum (u := f) (N := N + 1)
    (fun l hl => by simp [f, Nat.lt_of_succ_le hl]) (Nat.le_add_left _ (3 * g + n - 2))
  refine (e1.symm.trans e2).trans ?_
  simp only [one_pow, mul_one, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  simp only [f, if_neg hl'.not_gt, smul_smul, Nat.cast_choose ℂ hl']
  congr 1
  field_simp

/-- A multilinear natural family has a translate by a series that starts in degree two. -/
theorem exists_isTranslation (hM : M.IsDeligneMumford) {T : ℕ → V} (hT : ∀ k < 2, T k = 0)
    {Θ : M.ClassFamily V} (hΘ : Θ ∈ naturalFamilies M V) : ∃ Θ', M.IsTranslation T Θ Θ' :=
  ⟨fun g n v => ∑ m ∈ range (3 * g + n - 2), (m.factorial : ℂ)⁻¹ •
      ((derivativeOn hM T ^ m) ⟨Θ, hΘ⟩ : M.ClassFamily V) g n v,
    (isTranslation_iff hM hT ⟨Θ, hΘ⟩ _).2 fun g n K h hK v =>
      (Finset.eventually_constant_sum (fun m hm => by
        rw [derivativeOn_pow_eq_zero hM hT _ h hm, smul_zero]) hK).symm⟩

/-- Translating a translate is translating by the sum. -/
theorem isTranslation_add_iff {S T : ℕ → V} (hT : ∀ k < 2, T k = 0) {Θ Θ' : M.ClassFamily V}
    (h₁ : M.IsTranslation S Θ Θ') (Θ'' : M.ClassFamily V) :
    M.IsTranslation T Θ' Θ'' ↔ M.IsTranslation (S + T) Θ Θ'' := by
  refine ⟨isTranslation_add hT h₁, fun h => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_isTranslation h.1 hT (mem_of_isTranslation h₁)
  refine isTranslation_congr (fun _ _ _ => rfl) (fun g n hs => ?_) hΦ
  exact translation_unique hs (fun m α β β' => IsPushforward.unique fun _ =>
    eq_zero_of_integral_mul h.1 hs) (isTranslation_add hT h₁ hΦ) h

/-- **The linear term decides** whether there is a translate. -/
theorem exists_isTranslation_add_iff {S T : ℕ → V} (hT : ∀ k < 2, T k = 0)
    {Θ : M.ClassFamily V} :
    (∃ Θ', M.IsTranslation (S + T) Θ Θ') ↔ ∃ Θ', M.IsTranslation S Θ Θ' := by
  have key : ∀ {S T : ℕ → V}, (∀ k < 2, T k = 0) → (∃ Θ', M.IsTranslation S Θ Θ') →
      ∃ Θ', M.IsTranslation (S + T) Θ Θ' := fun hT ⟨Θ', h⟩ =>
    (exists_isTranslation h.1 hT (mem_of_isTranslation h)).imp fun _ => isTranslation_add hT h
  refine ⟨fun h => ?_, key hT⟩
  simpa using key (T := -T) (fun k hk => by simp [hT k hk]) h

end FurtherTheory.Translation
