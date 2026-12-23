/-
A quadratic term beside the weight can be contracted endlessly often.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Pushforward

/-!
# Endless Wick contractions

Let `g` be a multiple of `exp F` for an even quadratic functional `F`, and `t` the coordinate on
one line of degree zero.  When `F` has a term in `t ^ 2`, the function `g` can be contracted in `t`
as often as one likes.  So the weight of a fibre integral over a line with finitely many
contractions is determined by its function.

## Main results

* `FurtherNotions.EndlessContraction.infinite_contraction`
* `FurtherNotions.EndlessContraction.eq_of_isPushforward`
-/

open BVBFV Module

noncomputable section

namespace FurtherNotions.EndlessContraction

variable {W : GradedSpace.{0}}

/-- The product of a linear functional with another, at equal arguments of degree zero. -/
theorem mul_replicate {p : W.Point} (hp : W.degree p.1 = 0) {g : List W.Point → ℂ}
    (hg : ∀ l, l.length ≠ 1 → g l = 0) (h : List W.Point → ℂ) (n : ℕ) :
    mul g h (List.replicate (n + 1) p) = (n + 1) * (g [p] * h (List.replicate n p)) := by
  have h1 : insertion p g = g [p] • one := by
    funext l
    rcases l with _ | ⟨x, l⟩
    · simp [insertion, one]
    · simp [insertion, one, hg]
  induction n generalizing h with
  | zero =>
    simp [mul_cons, h1, hp, twist_zero, mul_nil, hg, one]
  | succ n ih =>
    rw [List.replicate_succ, mul_cons, h1, BVBFV.smul_mul', one_mul', hp, twist_zero, ih]
    simp only [Pi.smul_apply, smul_eq_mul, insertion, ← List.replicate_succ]
    push_cast
    ring

/-- The even derivatives of the exponential of a quadratic functional in a direction in which it
does not vanish. -/
theorem exp_replicate_ne_zero {p : W.Point} (hp : W.degree p.1 = 0) {F : List W.Point → ℂ}
    (hF : ∀ b, twist b F = F) (h2 : ∀ l, l.length ≠ 2 → F l = 0) (hFp : F [p, p] ≠ 0) (k : ℕ) :
    exp F (List.replicate (2 * k) p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.replicate_succ, exp_cons hF,
      mul_replicate hp (g := insertion p F) fun l hl => h2 _ (by simpa using hl)]
    exact mul_ne_zero (by exact_mod_cast (2 * k).succ_ne_zero) (mul_ne_zero hFp ih)

/-- An iterated contraction in one coordinate. -/
theorem iterate_contraction_apply (deg : Fin 1 → ℤ) (q : Matrix (Fin 1) (Fin 1) ℝ)
    (g : List (W.prod (lineSpace deg)).Point → ℂ) (k : ℕ)
    (l : List (W.prod (lineSpace deg)).Point) :
    (contraction deg q W)^[k] g l =
      (q⁻¹ 0 0 : ℂ) ^ k * g (List.replicate (2 * k) (linePoint deg W 0) ++ l) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [contraction, Fintype.sum_unique, Fin.default_eq_zero]
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, List.replicate_add, pow_succ]
    simp [linePoint, List.replicate, mul_assoc]

/-- **A quadratic term in the coordinate is contracted endlessly.** -/
theorem infinite_contraction {deg : Fin 1 → ℤ} (hdeg : deg 0 = 0) {q : Matrix (Fin 1) (Fin 1) ℝ}
    (hq : q.det ≠ 0) {F : List (W.prod (lineSpace deg)).Point → ℂ} (hF : ∀ b, twist b F = F)
    (h2 : ∀ l, l.length ≠ 2 → F l = 0) (hFp : F [linePoint deg W 0, linePoint deg W 0] ≠ 0) :
    {k : ℕ | (contraction deg q W)^[k] (exp F) [] ≠ 0}.Infinite := by
  refine Set.infinite_univ.mono fun k _ => ?_
  rw [Set.mem_ofPred_eq, iterate_contraction_apply, List.append_nil]
  refine mul_ne_zero (pow_ne_zero _ ?_) (exp_replicate_ne_zero hdeg hF h2 hFp k)
  rw [Matrix.det_fin_one] at hq
  simp [Matrix.inv_subsingleton, hq]

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {ħ : ℝ}

/-- A family in a line that has a dual family has one member, a multiple of the given vector. -/
theorem exists_eq_smul_of_dual {x : V 0} (hx : x ≠ 0) (hL0 : L 0 = Submodule.span ℝ {x})
    (hL : ∀ g, g ≠ 0 → L g = ⊥) {m : ℕ} {e f : Fin m → Σ g, V g}
    (he : ∀ r, (e r).2 ∈ L (e r).1)
    (hspan : ∀ k, Submodule.span ℝ {y : V k | ∃ r, e r = ⟨k, y⟩} = L k)
    (hdual : ∀ r s, b (e r).1 (f s).1 (e r).2 (f s).2 = if r = s then 1 else 0) :
    m = 1 ∧ ∀ r, ∃ c : ℝ, c ≠ 0 ∧ e r = ⟨0, c • x⟩ := by
  have h1 : ∀ r, ∃ c : ℝ, c ≠ 0 ∧ e r = ⟨0, c • x⟩ := fun r => by
    have hne : (e r).2 ≠ 0 := fun h0 => by simpa [h0] using hdual r r
    have hr := he r
    generalize e r = p at hne hr
    obtain ⟨g, y⟩ := p
    by_cases hg : g = 0
    · subst hg
      rw [hL0] at hr
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hr
      exact ⟨c, fun h => hne (hc.symm.trans (by rw [h, zero_smul])), congrArg (Sigma.mk 0) hc.symm⟩
    · exact absurd ((Submodule.mem_bot ℝ).1 (hL g hg ▸ hr)) hne
  have hsub : Subsingleton (Fin m) := ⟨fun r s => by
    by_contra hrs
    obtain ⟨c, -, hc⟩ := h1 r
    obtain ⟨d, hd, hd'⟩ := h1 s
    have hr := hdual r r
    have hs := hdual s r
    rw [hc, if_pos rfl] at hr
    rw [hd', if_neg (Ne.symm hrs)] at hs
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hr hs
    rcases mul_eq_zero.1 hs with h | h
    · exact hd h
    · simp [h] at hr⟩
  have hm : m ≠ 0 := fun h0 => by
    subst h0
    have := hspan 0
    rw [hL0, show {y : V 0 | ∃ r, e r = ⟨0, y⟩} = ∅ from
      Set.eq_empty_of_forall_notMem fun y ⟨r, _⟩ => r.elim0, Submodule.span_empty, eq_comm,
      Submodule.span_singleton_eq_bot] at this
    exact hx this
  exact ⟨by have := Fin.subsingleton_iff_le_one.1 hsub; omega, h1⟩

/-- **The weight of a fibre integral over a line is that of the function**, when the function
beside the weight has only finitely many contractions. -/
theorem eq_of_isPushforward {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hS : S ∈ formalFunctionals _ ℂ) (hev : ∀ b, twist b S = S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    {T : GradedBasis V → ℂ} (hT : ∀ v, T v ≠ 0) {x : V 0} (hx : x ≠ 0)
    (hL0 : L 0 = Submodule.span ℝ {x}) (hL : ∀ g, g ≠ 0 → L g = ⊥) (u : GradedBasis V₀)
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}
    (h : IsPushforward b Φ L (fun g k x y => Q g k x y) ħ (fun v => T v • exp S) Ψ₀)
    (hfin : ∀ e : Fin 1 → Σ g, V g, (∀ r, (e r).2 ∈ L (e r).1) → ∀ (v : GradedBasis V)
      (g : List (((GradedSpace.ofDegrees V₀).prod B).prod
        (lineSpace fun r => (e r).1)).Point → ℂ),
      comap (fibreInclusion Φ e) (T v • exp S) =
        mul (exp (lineQuadratic (fun r => (e r).1)
          (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) (Complex.I / ħ)
          ((GradedSpace.ofDegrees V₀).prod B))) g →
      {k : ℕ | (contraction (fun r => (e r).1) (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2)
        ((GradedSpace.ofDegrees V₀).prod B))^[k] g [] ≠ 0}.Finite) :
    S [leftPoint B x, leftPoint B x] = Complex.I / ħ * (Q 0 0 x x : ℂ) := by
  obtain ⟨m, e, f, v, g, he, hspan, -, hdual, -, hdet, -, hg, -⟩ := h.2.2.2.2.2.2 u
  obtain ⟨rfl, he'⟩ := exists_eq_smul_of_dual hx hL0 hL he hspan hdual
  obtain ⟨c, hc, hec⟩ := he' 0
  set q : Matrix (Fin 1) (Fin 1) ℝ := fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2 with hq
  have hdeg : ∀ r, (e r).1 = 0 := fun r => by rw [Subsingleton.elim r 0, hec]
  set w := lineQuadratic (fun r => (e r).1) q (Complex.I / ħ)
    ((GradedSpace.ofDegrees V₀).prod B) with hw
  have hwev : ∀ b, twist b w = w := twist_lineQuadratic
    (fun r s _ => by rw [hdeg, hdeg]; exact Even.zero) _
  have hF : ∀ b, twist b (comap (fibreInclusion Φ e) S) = comap (fibreInclusion Φ e) S :=
    fun b => by rw [← comap_twist, hev]
  set F := comap (fibreInclusion Φ e) S - w with hFdef
  have hFev : ∀ b, twist b F = F := fun b => by
    rw [hFdef, sub_eq_add_neg, twist_add, hF, ← neg_one_smul ℂ w, twist_smul, hwev]
  have hFlen : ∀ l, l.length ≠ 2 → F l = 0 := fun l hl => by
    rw [hFdef, Pi.sub_apply, comap_of_length_ne _ h2 l hl,
      show w l = 0 from lineQuadratic_of_length_ne _ l hl, sub_zero]
  have hgF : g = T v • exp F := eq_of_exp_mul_eq hwev (hg.symm.trans (by
    rw [comap_smul, comap_exp _ hev, BVBFV.mul_smul', ← exp_add hwev hFev, hFdef, add_sub_cancel]))
  by_contra hne
  refine infinite_contraction (hdeg 0) hdet hFev hFlen ?_
    ((hfin e he v g hg).subset fun k hk => ?_)
  · have h1 : ∀ y, S [leftPoint B (c • x), y] = (c : ℂ) * S [leftPoint B x, y] := fun y =>
      (hS.2.1 [] [y] (Sum.inl ⟨0⟩) c x).trans (Complex.real_smul ..)
    have h3 : ∀ y, S [y, leftPoint B (c • x)] = (c : ℂ) * S [y, leftPoint B x] := fun y =>
      (hS.2.1 [y] [] (Sum.inl ⟨0⟩) c x).trans (Complex.real_smul ..)
    have key : ∀ p : Σ g, V g, p = ⟨0, c • x⟩ →
        S [leftPoint B p.2, leftPoint B p.2] - Complex.I / ħ * (Q p.1 p.1 p.2 p.2 : ℂ) =
          (c : ℂ) ^ 2 *
            (S [leftPoint B x, leftPoint B x] - Complex.I / ħ * (Q 0 0 x x : ℂ)) := by
      rintro _ rfl
      simp only [h1, h3, map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hval : F [linePoint _ _ 0, linePoint _ _ 0] =
        S [leftPoint B (e 0).2, leftPoint B (e 0).2] -
          Complex.I / ħ * (Q (e 0).1 (e 0).1 (e 0).2 (e 0).2 : ℂ) := by
      rw [hFdef, Pi.sub_apply, comap_cons, fibreInclusion_apply_linePoint]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_cons,
        fibreInclusion_apply_linePoint, comap_nil]
      refine congrArg (S [leftPoint B (e 0).2, leftPoint B (e 0).2] - ·) ?_
      show Complex.I / ħ * (((1 : ℝ) * 1 * q 0 0 : ℝ) : ℂ) = _
      rw [one_mul, one_mul]
    rw [hval, key _ hec]
    exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hc)) (sub_ne_zero.2 hne)
  · show (contraction (fun r => (e r).1) q _)^[k] g [] ≠ 0
    rw [hgF, iterate_contraction_smul]
    exact mul_ne_zero (hT v) hk

end FurtherNotions.EndlessContraction
