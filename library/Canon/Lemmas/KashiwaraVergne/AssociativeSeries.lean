import Canon.Lemmas.KashiwaraVergne.CocycleWords
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# Associative Lie series

A Lie series `χ(x, y) = x + y + [x, y] / 2 + ⋯` in two noncommuting variables that is
associative, `χ(x, χ(y, z)) = χ(χ(x, y), z)`, is the Campbell–Hausdorff series
(Alekseev–Torossian, Proposition 2.1).

The proof compares `χ` with the Campbell–Hausdorff series `ch` degree by degree. If the
difference `e = χ - ch` starts in degree `n ≥ 3` and `eₙ` is its term of degree `n`, then
modulo terms of degree above `n`

* `χ(x, χ(y, z)) = ch(x, ch(y, z)) + eₙ(y, z) + eₙ(x, y + z)` and
* `χ(χ(x, y), z) = ch(ch(x, y), z) + eₙ(x, y) + eₙ(x + y, z)`

(`KV.Ass.subst_sub_subst_sub_homComp_mem_degreeGE`), so that the associativity of `χ` and of
`ch` gives `eₙ(y, z) - eₙ(x + y, z) + eₙ(x, y + z) - eₙ(x, y) = 0`, and such a homogeneous Lie
series of degree `n ≥ 3` vanishes (`KV.eq_zero_of_delta_eq_zero`).

## Main results

* `KV.Ass.subst_ch_gen`: substituting `a`, `b` in the Campbell–Hausdorff series `ch(x, y)` gives
  `ch(a, b)`.
* `KV.eq_ch_of_assoc`: an associative Lie series `x + y + [x, y] / 2 + ⋯` is the
  Campbell–Hausdorff series.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {Y : Type*}

/-- The generators have no constant term. -/
private theorem Ass.coeff_nil_gen (y : Y) : coeff [] (gen y : Ass K Y) = 0 :=
  mem_degreeGE_one_iff.mp (gen_mem_degreeGE_one y)

/-- Substituting the series `a`, `b` without constant term for the two variables of the
Campbell–Hausdorff series `ch(x, y)` gives `ch(a, b)`. -/
theorem Ass.subst_ch_gen [CharZero K] {a b : Ass K Y} (ha : coeff [] a = 0)
    (hb : coeff [] b = 0) : subst ![a, b] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = ch a b := by
  rw [(isFilteredAlgHom_subst ![a, b]).map_ch (coeff_nil_gen 0) (coeff_nil_gen 1),
    subst_gen_of_coeff_nil (b := ![a, b]) (x := 0) ha,
    subst_gen_of_coeff_nil (b := ![a, b]) (x := 1) hb]
  rfl

/-- Perturbation of the arguments of a series `f(x, y) = x + y + ⋯`: if `a₀`, `a₁` agree with
`a₀'`, `a₁'` up to degree `n`, then `f(a₀, a₁) - f(a₀', a₁')` is `(a₀ - a₀') + (a₁ - a₁')` up
to degree `n + 1`. -/
theorem Ass.subst_sub_subst_sub_mem_degreeGE {f : Ass K (Fin 2)}
    (hf : f - (gen 0 + gen 1) ∈ degreeGE (gradedPart K (Fin 2)) 2)
    {a₀ a₁ a₀' a₁' : Ass K Y} (h₀ : coeff [] a₀ = 0) (h₁ : coeff [] a₁ = 0)
    (h₀' : coeff [] a₀' = 0) (h₁' : coeff [] a₁' = 0) {n : ℕ}
    (d₀ : a₀ - a₀' ∈ degreeGE (gradedPart K Y) n)
    (d₁ : a₁ - a₁' ∈ degreeGE (gradedPart K Y) n) :
    subst ![a₀, a₁] f - subst ![a₀', a₁'] f - ((a₀ - a₀') + (a₁ - a₁')) ∈
      degreeGE (gradedPart K Y) (n + 1) := by
  have hb : ∀ i, coeff [] (![a₀, a₁] i) = 0 := Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  have hb' : ∀ i, coeff [] (![a₀', a₁'] i) = 0 := Fin.forall_fin_two.mpr ⟨h₀', h₁'⟩
  have key := Ass.subst_sub_subst_mem_degreeGE hb hb' (Fin.forall_fin_two.mpr ⟨d₀, d₁⟩)
    (d := 1) hf
  rw [map_sub, map_sub, map_add, map_add, subst_gen_of_coeff_nil (hb 0),
    subst_gen_of_coeff_nil (hb 1), subst_gen_of_coeff_nil (hb' 0),
    subst_gen_of_coeff_nil (hb' 1), add_comm 1 n] at key
  convert key using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  abel

/-- The first order comparison behind Proposition 2.1 of Alekseev and Torossian: let `χ` and
`c` be series `x + y + ⋯` in two variables that agree up to degree `n ≥ 1`, and let `eₙ` be the
term of degree `n` of `χ - c`. If `a₀`, `a₁` agree with `a₀'`, `a₁'` up to degree `n` and with
`a₀''`, `a₁''` up to degree `2`, then up to degree `n + 1`
`χ(a₀, a₁) = c(a₀', a₁') + (a₀ - a₀') + (a₁ - a₁') + eₙ(a₀'', a₁'')`. -/
theorem Ass.subst_sub_subst_sub_homComp_mem_degreeGE {χ c : Ass K (Fin 2)} {n : ℕ}
    (hn : 1 ≤ n) (hc : c - (gen 0 + gen 1) ∈ degreeGE (gradedPart K (Fin 2)) 2)
    (he : χ - c ∈ degreeGE (gradedPart K (Fin 2)) n)
    {a₀ a₁ a₀' a₁' a₀'' a₁'' : Ass K Y} (h₀ : coeff [] a₀ = 0) (h₁ : coeff [] a₁ = 0)
    (h₀' : coeff [] a₀' = 0) (h₁' : coeff [] a₁' = 0) (h₀'' : coeff [] a₀'' = 0)
    (h₁'' : coeff [] a₁'' = 0)
    (d₀ : a₀ - a₀' ∈ degreeGE (gradedPart K Y) n)
    (d₁ : a₁ - a₁' ∈ degreeGE (gradedPart K Y) n)
    (e₀ : a₀ - a₀'' ∈ degreeGE (gradedPart K Y) 2)
    (e₁ : a₁ - a₁'' ∈ degreeGE (gradedPart K Y) 2) :
    subst ![a₀, a₁] χ - subst ![a₀', a₁'] c - ((a₀ - a₀') + (a₁ - a₁')) -
        subst ![a₀'', a₁''] (homComp n (χ - c)) ∈ degreeGE (gradedPart K Y) (n + 1) := by
  have h1 := Ass.subst_sub_subst_sub_mem_degreeGE hc h₀ h₁ h₀' h₁' d₀ d₁
  have hb : ∀ i, coeff [] (![a₀, a₁] i) = 0 := Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  have hb'' : ∀ i, coeff [] (![a₀'', a₁''] i) = 0 := Fin.forall_fin_two.mpr ⟨h₀'', h₁''⟩
  have hbb : ∀ i, ![a₀, a₁] i - ![a₀'', a₁''] i ∈ degreeGE (gradedPart K Y) 2 :=
    Fin.forall_fin_two.mpr ⟨e₀, e₁⟩
  have he' : χ - c ∈ degreeGE (gradedPart K (Fin 2)) (n - 1 + 1) := by
    rwa [Nat.sub_add_cancel hn]
  have h2 := Ass.subst_sub_subst_mem_degreeGE hb hb'' hbb he'
  have h3 : subst ![a₀'', a₁''] (χ - c - homComp n (χ - c)) ∈
      degreeGE (gradedPart K Y) (n + 1) :=
    subst_mem_degreeGE _ (Ass.sub_homComp_mem_degreeGE he)
  have e : n - 1 + 2 = n + 1 := by omega
  rw [e] at h2
  have h4 := add_mem (add_mem h1 h2) h3
  convert h4 using 1
  simp only [map_sub]
  abel

variable [CharZero K]

/-- Proposition 2.1 of Alekseev and Torossian: an associative Lie series
`χ = x + y + [x, y] / 2 + ⋯` is the Campbell–Hausdorff series. -/
theorem eq_ch_of_assoc {χ : Ass K (Fin 2)} (hχ : χ ∈ lie K (Fin 2))
    (h2 : χ - (gen 0 + gen 1 + (2 : K)⁻¹ • (gen 0 * gen 1 - gen 1 * gen 0)) ∈
      degreeGE (gradedPart K (Fin 2)) 3)
    (h : subst ![gen 0, subst ![gen 1, gen 2] χ] χ =
      (subst ![subst ![gen 0, gen 1] χ, gen 2] χ : Ass K (Fin 3))) :
    χ = ch (gen 0) (gen 1) := by
  set c : Ass K (Fin 2) := ch (gen 0) (gen 1) with hcdef
  have hclie : c ∈ lie K (Fin 2) := ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)
  have hc3 : c - (gen 0 + gen 1 + (2 : K)⁻¹ • (gen 0 * gen 1 - gen 1 * gen 0)) ∈
      degreeGE (gradedPart K (Fin 2)) 3 :=
    ch_sub_mem_degreeGE_three (coeff_nil_gen 0) (coeff_nil_gen 1)
  have hbr : (2 : K)⁻¹ • (gen 0 * gen 1 - gen 1 * gen 0 : Ass K (Fin 2)) ∈
      degreeGE (gradedPart K (Fin 2)) 2 :=
    Submodule.smul_mem _ _ (sub_mem
      (Ass.mul_mem_degreeGE (m := 1) (n := 1) (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1))
      (Ass.mul_mem_degreeGE (m := 1) (n := 1) (gen_mem_degreeGE_one 1) (gen_mem_degreeGE_one 0)))
  have hc2 : c - (gen 0 + gen 1) ∈ degreeGE (gradedPart K (Fin 2)) 2 := by
    have := add_mem (degreeGE_antitone (by norm_num : 2 ≤ 3) hc3) hbr
    convert this using 1
    abel
  have hχ2 : χ - (gen 0 + gen 1) ∈ degreeGE (gradedPart K (Fin 2)) 2 := by
    have := add_mem (degreeGE_antitone (by norm_num : 2 ≤ 3) h2) hbr
    convert this using 1
    abel
  have hχ0 : coeff [] χ = 0 := coeff_nil_of_mem_lie hχ
  have hc0 : coeff [] c = 0 := coeff_nil_of_mem_lie hclie
  have key : ∀ n, 3 ≤ n → χ - c ∈ degreeGE (gradedPart K (Fin 2)) n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have := sub_mem h2 hc3
      convert this using 1
      abel
    | succ n hn ih =>
      rw [← Ass.homComp_mem_degreeGE_iff ih]
      refine eq_zero_of_delta_eq_zero hn (Ass.homComp_mem_lie (sub_mem hχ hclie) n)
        (Ass.homComp_mem_homPart n _) ?_
      refine Ass.eq_zero_of_mem_homPart_of_mem_degreeGE (d := n) ?_ ?_
      · have hg : ∀ i : Fin 3, (gen i : Ass K (Fin 3)) ∈ homPart K (Fin 3) 1 :=
          fun i => Ass.gen_mem_homPart i
        refine sub_mem (add_mem (sub_mem ?_ ?_) ?_) ?_ <;>
          refine Ass.subst_mem_homPart (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
            (Ass.homComp_mem_homPart n _)
        exacts [hg 1, hg 2, add_mem (hg 0) (hg 1), hg 2, hg 0, add_mem (hg 1) (hg 2), hg 0,
          hg 1]
      · have hn1 : 1 ≤ n := by omega
        have hg0 : ∀ i : Fin 3, coeff [] (gen i : Ass K (Fin 3)) = 0 := fun i => coeff_nil_gen i
        have hz : ∀ (a : Ass K (Fin 3)) (m : ℕ), a - a ∈ degreeGE (gradedPart K (Fin 3)) m :=
          fun a m => by rw [sub_self]; exact Submodule.zero_mem _
        have hs : ∀ b : Fin 2 → Ass K (Fin 3), coeff [] (subst b χ) = 0 :=
          fun b => (isFilteredAlgHom_subst b).coeff_nil hχ0
        have hsc : ∀ b : Fin 2 → Ass K (Fin 3), coeff [] (subst b c) = 0 :=
          fun b => (isFilteredAlgHom_subst b).coeff_nil hc0
        have hd : ∀ b : Fin 2 → Ass K (Fin 3),
            subst b χ - subst b c ∈ degreeGE (gradedPart K (Fin 3)) n := fun b => by
          rw [← map_sub]
          exact subst_mem_degreeGE b ih
        have hd2 : ∀ i j : Fin 3, subst ![gen i, gen j] χ - (gen i + gen j) ∈
            degreeGE (gradedPart K (Fin 3)) 2 := fun i j => by
          have := subst_mem_degreeGE ![(gen i : Ass K (Fin 3)), gen j] hχ2
          rwa [map_sub, map_add, subst_gen_of_coeff_nil (b := ![gen i, gen j]) (x := 0) (hg0 i),
            subst_gen_of_coeff_nil (b := ![gen i, gen j]) (x := 1) (hg0 j)] at this
        have hdn : ∀ b : Fin 2 → Ass K (Fin 3),
            subst b χ - subst b c - subst b (homComp n (χ - c)) ∈
              degreeGE (gradedPart K (Fin 3)) (n + 1) := fun b => by
          have := subst_mem_degreeGE b (Ass.sub_homComp_mem_degreeGE ih)
          rwa [map_sub, map_sub] at this
        have hL := Ass.subst_sub_subst_sub_homComp_mem_degreeGE hn1 hc2 ih
          (a₀ := gen 0) (a₁ := subst ![gen 1, gen 2] χ) (a₀' := gen 0)
          (a₁' := subst ![gen 1, gen 2] c) (a₀'' := gen 0) (a₁'' := gen 1 + gen 2)
          (hg0 0) (hs _) (hg0 0) (hsc _) (hg0 0) (by rw [map_add, hg0, hg0, add_zero])
          (hz _ _) (hd _) (hz _ _) (hd2 1 2)
        have hR := Ass.subst_sub_subst_sub_homComp_mem_degreeGE hn1 hc2 ih
          (a₀ := subst ![gen 0, gen 1] χ) (a₁ := gen 2) (a₀' := subst ![gen 0, gen 1] c)
          (a₁' := gen 2) (a₀'' := gen 0 + gen 1) (a₁'' := gen 2)
          (hs _) (hg0 2) (hsc _) (hg0 2) (by rw [map_add, hg0, hg0, add_zero]) (hg0 2)
          (hd _) (hz _ _) (hd2 0 1) (hz _ _)
        have hLc : subst ![gen 0, subst ![gen 1, gen 2] c] c =
            (ch (gen 0) (ch (gen 1) (gen 2)) : Ass K (Fin 3)) := by
          rw [hcdef, Ass.subst_ch_gen (hg0 1) (hg0 2)]
          exact Ass.subst_ch_gen (hg0 0) (coeff_nil_ch _ _)
        have hRc : subst ![subst ![gen 0, gen 1] c, gen 2] c =
            (ch (ch (gen 0) (gen 1)) (gen 2) : Ass K (Fin 3)) := by
          rw [hcdef, Ass.subst_ch_gen (hg0 0) (hg0 1)]
          exact Ass.subst_ch_gen (coeff_nil_ch _ _) (hg0 2)
        have hfin := neg_mem (sub_mem (add_mem hL (hdn ![gen 1, gen 2]))
          (add_mem hR (hdn ![gen 0, gen 1])))
        rw [hLc, hRc, h, ch_assoc] at hfin
        convert hfin using 1
        abel
  exact eq_of_forall_sub_mem_degreeGE fun n =>
    degreeGE_antitone (le_max_left n 3) (key (max n 3) (le_max_right n 3))

end KV
