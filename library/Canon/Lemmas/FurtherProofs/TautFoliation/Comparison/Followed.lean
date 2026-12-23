/-
A generator that a filtered equivalence follows.
-/
import Canon.FloerAnalysis.FilteredEquivalence

/-!
# Generators followed by an equivalence

The levels of a Floer complex are fixed only up to a shift on each part, so an equivalence of two
filtered complexes need not carry a given generator to its counterpart.  It does when the levels,
modulo a large number, are the heights of the generators on both sides, and the generator and
another one of its part are alone at the top and at the bottom.

## Main result

* `FurtherProofs.TautFoliation.exists_followed`: the equivalence follows the generator.
-/

open Finsupp

namespace FurtherProofs.TautFoliation

open FloerAnalysis

/-- The entries of a composite. -/
theorem apply_apply_eq_sum {G H K : Type*} (u : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2))
    (v : (H →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2)) (c : G →₀ ZMod 2) (k : K) :
    v (u c) k = ∑ y ∈ (u c).support, u c y * v (single y 1) k := by
  conv_lhs => rw [← Finsupp.sum_single (u c)]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (single y (u c y) : H →₀ ZMod 2) = u c y • single y 1 by simp,
    map_smul, Finsupp.smul_apply, smul_eq_mul]

variable {G G' : Type*} {d h : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {A : G → ℤ} {A' : G' → ℤ} {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- A generator that is alone at its level in its part has an image with a term of this level, if
the map has a homotopy inverse and nothing raises the level. -/
theorem exists_mem_support_level_eq
    (hd : ∀ x, ∀ y ∈ (d (single x 1)).support, deg x y 1 ∧ A y ≤ A x)
    (hh : ∀ x, ∀ y ∈ (h (single x 1)).support, deg y x 1 ∧ A y ≤ A x)
    (hf : ∀ x, ∀ x' ∈ (f (single x 1)).support, A' x' ≤ A x)
    (hg : ∀ x', ∀ x ∈ (g (single x' 1)).support, A x ≤ A' x')
    (hom : d ∘ₗ h + h ∘ₗ d = g ∘ₗ f - LinearMap.id) {x : G}
    (hx : ∀ y m, deg x y m ∨ deg y x m → A y = A x → y = x) :
    ∃ x' ∈ (f (single x 1)).support, A' x' = A x := by
  by_contra! hne
  -- only `x` itself can return to `x`
  have one : ∀ {u v : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)},
      (∀ y ∈ (u (single x 1)).support, v (single y 1) x ≠ 0 → y = x) →
      v (u (single x 1)) x = u (single x 1) x * v (single x 1) x := by
    intro u v huv
    rw [apply_apply_eq_sum, Finset.sum_eq_single x]
    · intro y hy hyx
      by_contra h0
      exact hyx (huv y hy (right_ne_zero_of_mul h0))
    · intro hy
      rw [notMem_support_iff.1 hy, zero_mul]
  have hdh : d (h (single x 1)) x = h (single x 1) x * d (single x 1) x := one fun y hy h0 =>
    hx y 1 (.inr (hh x y hy).1) ((hh x y hy).2.antisymm (hd y x (mem_support_iff.2 h0)).2)
  have hhd : h (d (single x 1)) x = d (single x 1) x * h (single x 1) x := one fun y hy h0 =>
    hx y 1 (.inl (hd x y hy).1) ((hd x y hy).2.antisymm (hh y x (mem_support_iff.2 h0)).2)
  have hgf : g (f (single x 1)) x = 0 := by
    rw [apply_apply_eq_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [notMem_support_iff.1 fun h0 => hne y hy ((hf x y hy).antisymm (hg y x h0)), mul_zero]
  have := DFunLike.congr_fun (LinearMap.congr_fun hom (single x 1)) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Finsupp.add_apply, Finsupp.sub_apply, hdh, hhd, hgf, single_eq_same] at this
  generalize d (single x 1) x = a, h (single x 1) x = b at this
  revert a b
  decide

/-- **Generators at the top and at the bottom are followed.**  Let the levels of two equivalent
filtered complexes be, in each part and modulo `M`, heights between `-K` and `K` with `4 K < M`.
Let `x` and `u` lie in one part and be alone at the top and at the bottom, as `x'` and `u'` are on
the other side.  Then a chain map carries `x` to the sum of `x'` and of terms of the same degree
and of no higher level. -/
theorem exists_followed {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop}
    (H : AreFilteredHomotopyEquivalent d deg A d' deg' A') {M K : ℤ} (hM : 4 * K < M)
    {η : G → ℤ} {η' : G' → ℤ} (hA : ∀ y v m, deg y v m → A y - A v ≡ η y - η v [ZMOD M])
    (hA' : ∀ y v m, deg' y v m → A' y - A' v ≡ η' y - η' v [ZMOD M])
    {x u : G} {x' u' : G'} (hx : η x = K) (hu : η u = -K)
    (htop : ∀ y, η y ≤ K ∧ (η y = K → y = x)) (hbot : ∀ y, -K ≤ η y ∧ (η y = -K → y = u))
    (htop' : ∀ y, η' y ≤ K ∧ (η' y = K → y = x')) (hbot' : ∀ y, -K ≤ η' y ∧ (η' y = -K → y = u'))
    {m : ℤ} (hxu : deg x u m) :
    ∃ f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2), f ∘ₗ d = d' ∘ₗ f ∧ f (single x 1) x' = 1 ∧
      ∀ y ∈ (f (single x 1)).support, deg' x' y 0 ∧ A' y ≤ A' x' := by
  obtain ⟨hC, -, f, g, s, -, R, hf, hg, hR, hs, -, hfd, -, hom, -⟩ := H
  -- heights that agree modulo `M` agree
  have eqOf : ∀ {a b : ℤ}, |a - b| < M → a ≡ b [ZMOD M] → a = b := fun {a b} hab he => by
    have := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.1 he.symm) hab
    omega
  have level : ∀ v : G, (∀ y, η y = η v → y = v) →
      ∃ v' ∈ (f (single v 1)).support, A' v' = A v := fun v hv =>
    exists_mem_support_level_eq
      (fun a b hb => ⟨hC.deg_of_mem_support a b hb, hC.level_le_of_mem_support a b hb⟩) hs
      (fun a b hb => (hf a b hb).2) (fun a b hb => (hg a b hb).2) hom fun y m hy hAy => by
        have h1 := (htop y).1
        have h2 := (hbot y).1
        have h3 := (htop v).1
        have h4 := (hbot v).1
        have h5 : η y - η v ≡ 0 [ZMOD M] := by
          rcases hy with hy | hy
          · exact (hA y v (-m) (hC.deg_symm v y m hy)).symm.trans (by rw [hAy, sub_self])
          · exact (hA y v m hy).symm.trans (by rw [hAy, sub_self])
        have := eqOf (by rw [abs_lt]; constructor <;> omega) h5
        exact hv y (by omega)
  obtain ⟨y, hy, hAy⟩ := level x fun y hy => (htop y).2 (hy.trans hx)
  obtain ⟨v, hv, hAv⟩ := level u fun y hy => (hbot y).2 (hy.trans hu)
  have h1 := (htop' y).1
  have h2 := (hbot' y).1
  have h3 := (htop' v).1
  have h4 := (hbot' v).1
  have e : η' y - η' v = η x - η u := by
    refine eqOf (by rw [abs_lt]; constructor <;> omega) ?_
    refine (hA' y v m ((hR x y u v m (hf x y hy).1 (hf u v hv).1).1 hxu)).symm.trans ?_
    rw [hAy, hAv]
    exact hA x u m hxu
  obtain rfl : y = x' := (htop' y).2 (by omega)
  refine ⟨f, hfd, ?_, fun w hw => ⟨?_, hAy.symm ▸ (hf x w hw).2⟩⟩
  · have h1 := mem_support_iff.1 hy
    generalize f (single x 1) y = a at h1
    revert a
    decide
  · exact (hR x y x w 0 (hf x y hy).1 (hf x w hw).1).1 (hC.deg_self x)

end FurtherProofs.TautFoliation
