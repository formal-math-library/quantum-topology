/-
Passages of a rotational Gauss code.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Passages of a rotational Gauss code

The rotational Gauss code of a plane diagram (`Hennings.IsRotationalGaussCode`) numbers the
crossings and lists, for every component, its passages through them in the order of the
parameter.  This file proves the combinatorial fact behind it from these data alone, so that it
can be used where the notion is tested.

* `Hennings.sum_countP_passages`: if the crossings of a plane diagram are numbered and the
  passages of every component are listed along one turn, every crossing is passed exactly once
  over and exactly once under.
-/

namespace Hennings

open Real Diagram

/-! ### Lists related entrywise -/

/-- Two lists related entrywise to the same list by relations that determine the second entry
as a function of the first are images of each other. -/
theorem forall₂_eq_map {α β γ : Type*} {R : α → β → Prop} {R' : α → γ → Prop} {g : β → γ}
    (hg : ∀ a b c, R a b → R' a c → c = g b) {l : List α} {l₁ : List β} {l₂ : List γ}
    (h : List.Forall₂ R l l₁) (h' : List.Forall₂ R' l l₂) : l₂ = l₁.map g := by
  induction h generalizing l₂ with
  | nil =>
    cases h'
    rfl
  | cons hab _ ih =>
    cases h' with
    | cons hac htl =>
      rw [List.map_cons, hg _ _ _ hab hac, ih htl]

/-- Two lists related entrywise have the same number of entries with a property that the
relation respects. -/
theorem countP_eq_of_forall₂ {α β : Type*} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → (p a = true ↔ q b = true)) {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : l₁.countP p = l₂.countP q := by
  induction h with
  | nil => rfl
  | @cons a c _ _ hab _ ih =>
    rw [List.countP_cons, List.countP_cons, ih]
    congr 1
    by_cases hp : p a = true
    · rw [if_pos hp, if_pos ((hpq a c hab).1 hp)]
    · rw [if_neg hp, if_neg fun hq => hp ((hpq a c hab).2 hq)]

/-! ### Passages along one turn -/

section Passages

variable {n m : ℕ} {D : PlaneDiagram n} {b : Fin n → ℝ} {code : Fin n → List (Fin m × Bool × ℤ)}

/-- Let the crossings of a plane diagram be numbered by `pt`, let `par i` list in increasing
order the parameters between `b i` and `b i + 2π` at which the component `i` passes through a
crossing, and let `code i` list, for each of them, the number of the crossing, whether the
branch passes over, and the integer part of `θ i u / π`.  Then every crossing is passed exactly
once over and exactly once under: for a crossing `c` and each of the two kinds, the lists
`code i` contain exactly one passage through `c` of that kind. -/
theorem sum_countP_passages {θ : Fin n → ℝ → ℝ} {pt : Fin m → EuclideanSpace ℝ (Fin 2)}
    {par : Fin n → List ℝ} (hinj : Function.Injective pt) (hrange : Set.range pt = D.crossings)
    (hpar : ∀ i, (par i).Pairwise (· < ·) ∧
      (∀ u, u ∈ par i ↔ b i ≤ u ∧ u < b i + 2 * π ∧ D i u ∈ D.crossings) ∧
      List.Forall₂ (fun u p => D i u = pt p.1 ∧ (p.2.1 = true ↔ D.IsOver i u) ∧
        p.2.2 = ⌊θ i u / π⌋) (par i) (code i))
    (c : Fin m) (o : Bool) :
    ∑ i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = o) = 1 := by
  classical
  have hpi : (0 : ℝ) < 2 * π := by positivity
  -- the branches of the given kind through the crossing, as a finite set of points of the circles
  set A : Finset (Σ _ : Fin n, ℝ) := Finset.univ.sigma fun i =>
    ((par i).filter fun u => decide (D i u = pt c ∧ (D.IsOver i u ↔ o = true))).toFinset with hA
  have hmemA : ∀ x : Σ _ : Fin n, ℝ, x ∈ A ↔ (b x.1 ≤ x.2 ∧ x.2 < b x.1 + 2 * π ∧
      D x.1 x.2 ∈ D.crossings) ∧ D x.1 x.2 = pt c ∧ (D.IsOver x.1 x.2 ↔ o = true) := by
    rintro ⟨i, u⟩
    simp only [hA, Finset.mem_sigma, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq, (hpar i).2.1 u]
  -- the code and the parameters count the same branches
  have hcount : ∀ i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = o) =
      ((par i).filter fun u =>
        decide (D i u = pt c ∧ (D.IsOver i u ↔ o = true))).toFinset.card := by
    intro i
    have hnd : (par i).Nodup := (hpar i).1.imp ne_of_lt
    rw [List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter]
    refine (countP_eq_of_forall₂ (fun u p hup => ?_) (hpar i).2.2).symm
    obtain ⟨hpt, hov, -⟩ := hup
    simp only [decide_eq_true_eq]
    rw [hpt, hinj.eq_iff, ← hov]
    cases o <;> cases p.2.1 <;> simp
  rw [Finset.sum_congr rfl fun i _ => hcount i, ← Finset.card_sigma, Finset.card_eq_one]
  -- there is such a branch
  have hc : pt c ∈ D.crossings := hrange ▸ Set.mem_range_self c
  obtain ⟨i, j, s, t, h1, h2, hne, ho, hu⟩ := D.exists_over_of_mem_crossings hc
  have key : ∀ (i : Fin n) (s : ℝ), D i s = pt c → (D.IsOver i s ↔ o = true) →
      ∃ x : Σ _ : Fin n, ℝ, x ∈ A := by
    intro i s hs hos
    have hsame : SameParam i i (toIcoMod hpi (b i) s) s :=
      ⟨rfl, -toIcoDiv hpi (b i) s, by rw [toIcoMod]; simp⟩
    have hval : D i (toIcoMod hpi (b i) s) = pt c := by
      rw [toIcoMod, (D.periodic i).sub_zsmul_eq, hs]
    refine ⟨⟨i, toIcoMod hpi (b i) s⟩, (hmemA _).2 ⟨⟨(toIcoMod_mem_Ico hpi (b i) s).1,
      (toIcoMod_mem_Ico hpi (b i) s).2, hval ▸ hc⟩, hval, ?_⟩⟩
    rw [D.over_iff_of_sameParam hsame]
    exact hos
  obtain ⟨x, hx⟩ : ∃ x : Σ _ : Fin n, ℝ, x ∈ A := by
    cases o
    · exact key j t h2 (by simp [hu])
    · exact key i s h1 (by simp [ho])
  -- and only one
  refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
  obtain ⟨⟨hy0, hy1, -⟩, hyc, hyo⟩ := (hmemA y).1 hy
  obtain ⟨⟨hx0, hx1, -⟩, hxc, hxo⟩ := (hmemA x).1 hx
  have heq : D x.1 x.2 = D y.1 y.2 := hxc.trans hyc.symm
  have hsame : SameParam x.1 y.1 x.2 y.2 := by
    by_contra hne
    have := D.isOver_xor heq hne
    rw [hxo, hyo] at this
    exact this.1 (this.2 fun h => (this.1 h) h) (this.2 fun h => (this.1 h) h) |>.elim
  obtain ⟨h1, k, hk⟩ := hsame
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, w⟩
  simp only at h1 hk hx0 hx1 hy0 hy1
  subst h1
  have hk0 : k = 0 := by
    have h3 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith
    have h4 : (-1 : ℝ) * (2 * π) < k * (2 * π) := by linarith
    have h5 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h3 hpi.le
    have h6 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h4 hpi.le
    have h7 : k < 1 := by exact_mod_cast h5
    have h8 : -1 < k := by exact_mod_cast h6
    omega
  rw [hk0] at hk
  have : u = w := by simpa [sub_eq_zero] using hk
  rw [this]

end Passages

end Hennings
