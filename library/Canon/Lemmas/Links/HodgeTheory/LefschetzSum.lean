/-
Sums of commuting operators of Lefschetz type.
-/
import Canon.Lemmas.RootDatum.HighestWeight.Lefschetz

/-!
# The sum of two commuting operators of Lefschetz type

Let `f` and `f'` be commuting lowering operators of Lefschetz type on a finite-dimensional graded
space, along functionals `c` and `c'` for which neither operator changes the values of the other
one. Their sum is of Lefschetz type along `c + c'`, like the lowering operator of the diagonal in a
representation of `sl₂ × sl₂`.

## Main results

* `Published.Links.LefschetzSum.raising_commute`: the raising operator of `f` commutes with `f'`.
* `Published.Links.LefschetzSum.eq_zero_of_add_pow`: the power `q` of `f + f'` is injective where
  `c + c'` has the value `q`.
-/

noncomputable section

namespace Published.Links.LefschetzSum

open RootDatum

variable {k X V : Type*} [Field k] [AddCommGroup X] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {wt : X → Submodule k V} {c c' : X →+ ℤ} {α α' : X}
  {f f' e : Module.End k V}

/-- The raising operator of `f` commutes with the operators that commute with `f` and keep the
values of `c`. -/
theorem raising_commute (hf : IsLefschetz wt c α f) (he : ∀ μ, ∀ x ∈ wt μ, e x ∈ wt (μ + α))
    (hcomm : ∀ μ, ∀ x ∈ wt μ, e (f x) - f (e x) = (c μ : k) • x) {β : X} (hβ : c β = 0)
    (hf' : ∀ μ, ∀ x ∈ wt μ, f' x ∈ wt (μ - β)) (hff' : ∀ x, f (f' x) = f' (f x)) (x : V) :
    e (f' x) = f' (e x) := by
  set D : Module.End k V := e * f' - f' * e with hD
  have hDx : ∀ x, D x = e (f' x) - f' (e x) := fun x => rfl
  have hDmem : ∀ μ, ∀ x ∈ wt μ, D x ∈ wt (μ + α - β) := fun μ x hx => by
    refine sub_mem ?_ (hf' _ _ (he _ _ hx))
    rw [add_sub_right_comm]
    exact he _ _ (hf' _ _ hx)
  have hDf : ∀ μ, ∀ x ∈ wt μ, D (f x) = f (D x) := fun μ x hx => by
    have h1 := sub_eq_iff_eq_add'.1 (hcomm _ _ (hf' _ _ hx))
    rw [map_sub, hβ, sub_zero] at h1
    rw [hDx, hDx, map_sub, ← hff', h1, sub_eq_iff_eq_add'.1 (hcomm _ _ hx), map_add, map_smul,
      hff' (e x)]
    abel
  have hDpow : ∀ (n : ℕ) (μ : X), ∀ x ∈ wt μ, D ((f ^ n) x) = (f ^ n) (D x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro μ x hx
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih _ _ (hf.f_mem _ _ hx),
        hDf _ _ hx]
  have key : ∀ μ, ∀ n : ℕ, c μ = n → ∀ x ∈ wt μ, D x = 0 := by
    refine hf.induction_down (fun μ h n _ x hx => ?_) fun μ ih n hn x hx => ?_
    · rw [h, Submodule.mem_bot] at hx
      simp [hx]
    · have hc : c (μ + α) = (n + 2 : ℕ) := by rw [hf.c_add, hn]; omega
      obtain ⟨y, hy, hyx⟩ := (hf.bijOn _ _ hc).surjOn
        (show (f ^ (n + 1)) x ∈ wt (μ + α - (n + 2) • α) by
          convert hf.f_pow_mem hx (n + 1) using 2
          rw [succ_nsmul α (n + 1)]; abel)
      have hfy : f y ∈ wt μ := by simpa using hf.f_mem _ _ hy
      have hp : (f ^ (n + 1)) (x - f y) = 0 := by
        rw [map_sub, ← hyx, pow_succ f (n + 1), Module.End.mul_apply, sub_self]
      have h1 : D (x - f y) = 0 := by
        refine hf.eq_zero_of_f_pow (hDmem _ _ (sub_mem hx hfy)) (n := n + 2)
          (by rw [map_sub, hβ, hc, sub_zero]) ?_
        rw [← hDpow _ _ _ (sub_mem hx hfy), pow_succ', Module.End.mul_apply, hp, map_zero, map_zero]
      rw [← sub_add_cancel x (f y), map_add, h1, hDf _ _ hy, ih (n + 2) hc y hy, map_zero, add_zero]
  suffices ⊤ ≤ LinearMap.ker D from sub_eq_zero.1 (this (Submodule.mem_top (x := x)))
  rw [← hf.iSup_wt]
  refine iSup_le fun μ x hx => ?_
  rw [LinearMap.mem_ker]
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (c μ)
  · exact key μ n hn x hx
  · have hc : c (μ + n • α) = n := by rw [hf.c_add_nsmul, hn]; ring
    obtain ⟨z, hz, hzx⟩ := (hf.bijOn _ _ hc).surjOn
      (show x ∈ wt (μ + n • α - n • α) by rwa [add_sub_cancel_right])
    rw [← hzx, hDpow _ _ _ hz, key _ _ hc z hz, map_zero]

omit [FiniteDimensional k V] in
/-- If two operators on a graded space have the commutators of `sl₂` and the degrees are bounded
above, the lowering operator is injective from degree `q` to degree `-q`. -/
theorem eq_zero_of_sl2_pow [CharZero k] {T : ℤ → Submodule k V} {E F : Module.End k V} {B : ℤ}
    (hB : ∀ m, B ≤ m → T m = ⊥) (hE : ∀ m, ∀ x ∈ T m, E x ∈ T (m + 2))
    (hF : ∀ m, ∀ x ∈ T m, F x ∈ T (m - 2))
    (hEF : ∀ m, ∀ x ∈ T m, E (F x) - F (E x) = (m : k) • x) (q : ℕ) {x : V} (hx : x ∈ T q)
    (h : (F ^ q) x = 0) : x = 0 := by
  have hpow : ∀ (n : ℕ) (m : ℤ), ∀ x ∈ T m, (F ^ n) x ∈ T (m - 2 * n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro m x hx
      rw [pow_succ', Module.End.mul_apply]
      convert hF _ _ (ih m x hx) using 2
      push_cast
      ring
  have hEpow : ∀ (n : ℕ) (m : ℤ), ∀ x ∈ T m,
      E ((F ^ (n + 1)) x) = (F ^ (n + 1)) (E x) + (((n + 1) * (m - n) : ℤ) : k) • (F ^ n) x := by
    intro n
    induction n with
    | zero => intro m x hx; simpa [sub_eq_iff_eq_add'] using hEF m x hx
    | succ n ih =>
      intro m x hx
      rw [pow_succ' F (n + 1), Module.End.mul_apply, sub_eq_iff_eq_add'.1 (hEF _ _ (hpow _ _ _ hx)),
        ih m x hx, map_add, map_smul, Module.End.mul_apply, add_assoc,
        show F ((F ^ n) x) = (F ^ (n + 1)) x by rw [pow_succ', Module.End.mul_apply], ← add_smul]
      congr 2
      push_cast
      ring
  suffices key : ∀ (p q : ℕ), B ≤ q + p → ∀ x ∈ T q, (F ^ q) x = 0 → x = 0 from
    key (B - q).toNat q (by omega) x hx h
  intro p
  induction p with
  | zero => intro q hq x hx _; rwa [hB q (by simpa using hq), Submodule.mem_bot] at hx
  | succ p ih =>
    intro q hq x hx h
    have hz : ∀ n, q ≤ n → (F ^ n) x = 0 := fun n hn => by
      rw [← Nat.sub_add_cancel hn, pow_add, Module.End.mul_apply, h, map_zero]
    have hEx : E x = 0 := by
      refine ih (q + 2) (by push_cast at hq ⊢; omega) _ (by exact_mod_cast hE _ _ hx) ?_
      have h1 := hEpow (q + 1) q x hx
      rw [hz _ (by omega), hz _ (by omega), map_zero, smul_zero, add_zero] at h1
      exact h1.symm
    have hzero : ∀ n ≤ q, (F ^ n) x = 0 → x = 0 := by
      intro n
      induction n with
      | zero => intro _ h; simpa using h
      | succ n ihn =>
        intro hn h
        refine ihn (by omega) ?_
        have h3 := hEpow n q x hx
        rw [h, map_zero, hEx, map_zero, zero_add, eq_comm, smul_eq_zero] at h3
        refine h3.resolve_left ?_
        rw [Int.cast_eq_zero, mul_eq_zero]
        omega
    exact hzero q le_rfl h

/-- **The sum of two commuting operators of Lefschetz type.** The power `q` of `f + f'` is injective
on the weights where `c + c'` has the value `q`. -/
theorem eq_zero_of_add_pow [CharZero k] (hf : IsLefschetz wt c α f) (hf' : IsLefschetz wt c' α' f')
    (h1 : c α' = 0) (h2 : c' α = 0) (hff' : ∀ x, f (f' x) = f' (f x)) (q : ℕ) {x : V}
    (hx : x ∈ ⨆ (μ) (_ : c μ + c' μ = q), wt μ) (h : ((f + f') ^ q) x = 0) : x = 0 := by
  obtain ⟨e, he, hef⟩ := hf.exists_raising
  obtain ⟨e', he', hef'⟩ := hf'.exists_raising
  have h3 := raising_commute hf he hef h1 hf'.f_mem hff'
  have h4 := raising_commute hf' he' hef' h2 hf.f_mem fun x => (hff' x).symm
  set T : ℤ → Submodule k V := fun m => ⨆ (μ) (_ : c μ + c' μ = m), wt μ with hT
  have hTmem : ∀ {m μ x}, c μ + c' μ = m → x ∈ wt μ → x ∈ T m := fun {m μ x} hμ hx =>
    Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hx)
  have hTle : ∀ {m} {S : Submodule k V}, (∀ μ, c μ + c' μ = m → wt μ ≤ S) → T m ≤ S :=
    fun h => iSup_le fun μ => iSup_le fun hμ => h μ hμ
  obtain ⟨B, hB⟩ := hf.exists_bound
  obtain ⟨B', hB'⟩ := hf'.exists_bound
  refine eq_zero_of_sl2_pow (T := T) (E := e + e') (F := f + f') (B := B + B') (fun m hm => ?_)
    (fun m x hx => ?_) (fun m x hx => ?_) (fun m x hx => ?_) q hx h
  · refine le_bot_iff.1 (hTle fun μ hμ => ?_)
    rcases le_or_gt (B : ℤ) (c μ) with h0 | h0
    · rw [hB μ (by omega)]
    · rw [hB' μ (by omega)]
  · refine hTle (S := (T (m + 2)).comap (e + e')) (fun μ hμ x hx => ?_) hx
    exact (T (m + 2)).add_mem (hTmem (by rw [hf.c_add, map_add, h2, ← hμ]; ring) (he _ _ hx))
      (hTmem (by rw [hf'.c_add, map_add, h1, ← hμ]; ring) (he' _ _ hx))
  · refine hTle (S := (T (m - 2)).comap (f + f')) (fun μ hμ x hx => ?_) hx
    exact (T (m - 2)).add_mem (hTmem (by rw [hf.c_sub, map_sub, h2, ← hμ]; ring) (hf.f_mem _ _ hx))
      (hTmem (by rw [hf'.c_sub, map_sub, h1, ← hμ]; ring) (hf'.f_mem _ _ hx))
  · refine hTle (S := LinearMap.eqLocus ((e + e') * (f + f') - (f + f') * (e + e'))
      ((m : k) • LinearMap.id)) (fun μ hμ x hx => ?_) hx
    change (e + e') ((f + f') x) - (f + f') ((e + e') x) = (m : k) • x
    simp only [LinearMap.add_apply, map_add, h3, h4]
    rw [sub_eq_iff_eq_add'.1 (hef _ _ hx), sub_eq_iff_eq_add'.1 (hef' _ _ hx), ← hμ, Int.cast_add,
      add_smul]
    abel

end Published.Links.LefschetzSum
