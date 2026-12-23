/-
The torus of a weighted blow-up.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Stage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The torus of a weighted blow-up

A weighted blow-up is the quotient by a torus with one more factor.  The new factor acts with weight
`-1` on the equation `s` of the exceptional divisor, and with positive weights on the quotients of
functions by powers of `s`.

## Main definitions

* `FurtherNotions.WeightFiltration.TorusSpace.blowUp`: the affine space of a weighted blow-up with its
  torus.

## Main results

* `FurtherNotions.WeightFiltration.TorusSpace.IsBounded.blowUp`: if the quotient of a set is compact,
  then so is the quotient of its weighted blow-up.
-/

open MvPolynomial

namespace FurtherNotions.WeightFiltration

variable {κ Λ : Type} [Fintype Λ]

namespace TorusSpace

/-- The affine space of a weighted blow-up: there are a new coordinate `s` and a new block of
coordinates. -/
abbrev blowUp (S : TorusSpace κ) (χ : Λ → Fin S.rank → ℤ) (m : Λ → ℕ) (hm : ∀ l, 0 < m l) :
    TorusSpace κ where
  ι := S.ι ⊕ Option Λ
  rank := S.rank + 1
  weight := Sum.elim (fun i => Fin.snoc (α := fun _ => ℤ) (S.weight i) 0) fun o =>
    o.elim (Fin.snoc (α := fun _ => ℤ) 0 (-1)) fun l => Fin.snoc (α := fun _ => ℤ) (χ l) (m l)
  block := Fin.snoc (α := fun _ => Set (S.ι ⊕ Option Λ)) (fun j => Sum.inl '' S.block j)
    (Set.range fun l => Sum.inr (some l))
  weight_pos := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp [hm]
    · simpa using S.weight_pos j
  weight_eq_zero := by
    refine Fin.lastCases (fun i _ j' hj' => absurd hj' (Fin.le_last j').not_gt) fun j i hi => ?_
    rw [Fin.snoc_castSucc] at hi
    obtain ⟨i, hi, rfl⟩ := hi
    refine Fin.lastCases (fun _ => by simp) fun j' hj' => ?_
    simpa using S.weight_eq_zero j i hi j' (Fin.castSucc_lt_castSucc_iff.1 hj')
  base k := Sum.inl (S.base k)
  weight_base k k' := by simp [S.weight_base k k']
  exists_block_eq := by
    obtain ⟨j, hj⟩ := S.exists_block_eq
    exact ⟨j.castSucc, by simp [hj, ← Set.range_comp, Function.comp_def]⟩

variable {S : TorusSpace κ} {χ : Λ → Fin S.rank → ℤ} {m : Λ → ℕ} {hm : ∀ l, 0 < m l}

/-- The old blocks of coordinates of a weighted blow-up are those of the given space. -/
theorem block_blowUp_castSucc (j : Fin S.rank) :
    (S.blowUp χ m hm).block j.castSucc = Sum.inl '' S.block j := by
  simp [blowUp]

/-- The last block of coordinates of a weighted blow-up consists of the coordinates of the
quotients. -/
theorem block_blowUp_last :
    (S.blowUp χ m hm).block (Fin.last S.rank) = Set.range fun l => Sum.inr (some l) := by
  simp [blowUp]

/-- The points at which no block of coordinates vanishes. -/
theorem mem_stable_blowUp {y : (S.blowUp χ m hm).ι → ℂ} : y ∈ (S.blowUp χ m hm).stable ↔
    (fun i => y (.inl i)) ∈ S.stable ∧ ∃ l, y (.inr (some l)) ≠ 0 := by
  refine ⟨fun h => ⟨fun j => ?_, ?_⟩, fun ⟨h, l, hl⟩ => Fin.lastCases ?_ fun j => ?_⟩
  · obtain ⟨i, hi, hy⟩ := h j.castSucc
    rw [block_blowUp_castSucc] at hi
    obtain ⟨i, hi, rfl⟩ := hi
    exact ⟨i, hi, hy⟩
  · obtain ⟨i, hi, hy⟩ := h (Fin.last S.rank)
    rw [block_blowUp_last] at hi
    obtain ⟨l, rfl⟩ := hi
    exact ⟨l, hy⟩
  · exact ⟨_, block_blowUp_last.ge ⟨l, rfl⟩, hl⟩
  · obtain ⟨i, hi, hy⟩ := h j
    exact ⟨_, (block_blowUp_castSucc j).ge ⟨i, hi, rfl⟩, hy⟩

/-- The characters with which the torus acts on the coordinates of a weighted blow-up. -/
theorem prod_zpow_weight_blowUp (t : Fin (S.blowUp χ m hm).rank → ℂˣ) (i : (S.blowUp χ m hm).ι) :
    ∏ j, t j ^ (S.blowUp χ m hm).weight i j =
      Sum.elim (fun i => ∏ j : Fin S.rank, t j.castSucc ^ S.weight i j)
        (fun o => o.elim (t (Fin.last S.rank))⁻¹ fun l =>
          (∏ j : Fin S.rank, t j.castSucc ^ χ l j) * t (Fin.last S.rank) ^ m l) i := by
  rcases i with i | _ | l <;> simp [blowUp, Fin.prod_univ_castSucc]

/-- **The quotient of a weighted blow-up is compact.**  Let `P l` be semi-invariant functions on a
set `Y` with a compact quotient.  On the blow-up the new coordinates are `s` and `P l / s ^ m l`. -/
theorem IsBounded.blowUp {Y : Set (S.ι → ℂ)} (hY : S.IsBounded Y) (P : Λ → MvPolynomial S.ι ℂ)
    (hP : ∀ l t, ∀ y ∈ Y,
      eval (torusAct S.weight t y) (P l) = ((∏ j, t j ^ χ l j : ℂˣ) : ℂ) * eval y (P l))
    {Y' : Set ((S.blowUp χ m hm).ι → ℂ)}
    (hY' : ∀ y ∈ Y', (fun i => y (.inl i)) ∈ Y ∧ (∃ l, y (.inr (some l)) ≠ 0) ∧
      ∀ l, y (.inr none) ^ m l * y (.inr (some l)) = eval (fun i => y (.inl i)) (P l)) :
    (S.blowUp χ m hm).IsBounded Y' := by
  obtain ⟨C, hC⟩ := hY
  -- the functions are bounded on bounded sets
  have hcomp : IsCompact (Set.univ.pi fun _ : S.ι => Metric.closedBall (0 : ℂ) C) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 C
  choose B hB using fun l => hcomp.exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval (P l)).continuousOn
  obtain ⟨C', hC'⟩ := (Set.finite_range B).bddAbove
  set M := max 1 (max C C') with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hCM : C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCM' : C' ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, fun y hy => ?_⟩
  obtain ⟨hyY, ⟨l₁, hl₁⟩, hrel⟩ := hY' y hy
  obtain ⟨t, ht, ht'⟩ := hC _ hyY
  -- the new factor of the torus makes the greatest new coordinate a unit
  set v : Λ → ℂ := fun l => ((∏ j, t j ^ χ l j : ℂˣ) : ℂ) * y (.inr (some l)) with hv
  have hvl₁ : v l₁ ≠ 0 := mul_ne_zero (Units.ne_zero _) hl₁
  clear_value v
  obtain ⟨l₀, hl₀, hmin⟩ := (Finset.univ.filter fun l => v l ≠ 0).exists_min_image
    (fun l => (‖v l‖⁻¹) ^ ((m l : ℝ)⁻¹)) ⟨l₁, by simpa using hvl₁⟩
  set c : ℝ := (‖v l₀‖⁻¹) ^ ((m l₀ : ℝ)⁻¹) with hc
  have hvl₀ : 0 < ‖v l₀‖⁻¹ := by simpa using hl₀
  have hc0 : 0 < c := Real.rpow_pos_of_pos hvl₀ _
  have hcv₀ : c ^ m l₀ * ‖v l₀‖ = 1 := by
    rw [hc, Real.rpow_inv_natCast_pow hvl₀.le (hm l₀).ne', inv_mul_cancel₀ (inv_pos.1 hvl₀).ne']
  have hcv : ∀ l, c ^ m l * ‖v l‖ ≤ 1 := by
    intro l
    by_cases hvl : v l = 0
    · simp [hvl]
    · have := pow_le_pow_left₀ hc0.le (hmin l (by simpa using hvl)) (m l)
      rw [Real.rpow_inv_natCast_pow (by positivity) (hm l).ne'] at this
      rwa [← le_inv_mul_iff₀' (norm_pos_iff.2 hvl), mul_one]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  obtain ⟨t', htt', htc⟩ : ∃ t' : Fin (S.blowUp χ m hm).rank → ℂˣ,
      (∀ j : Fin S.rank, t' j.castSucc = t j) ∧ (t' (Fin.last S.rank) : ℂ) = c :=
    ⟨Fin.snoc (α := fun _ => ℂˣ) t (Units.mk0 (c : ℂ) hcC), by simp, by simp⟩
  have hact : ∀ i, torusAct (S.blowUp χ m hm).weight t' y i =
      Sum.elim (torusAct S.weight t fun i => y (.inl i))
        (fun o => o.elim ((c : ℂ)⁻¹ * y (.inr none)) fun l => c ^ m l * v l) i := by
    intro i
    rw [torusAct, prod_zpow_weight_blowUp]
    rcases i with i | _ | l
    · simp [htt', torusAct]
    · simp [htc]
    · simp [hv, htt', htc]
      ring
  -- the coordinate `s` is bounded, as its power is a bounded function
  have hs : ‖(c : ℂ)⁻¹ * y (.inr none)‖ ≤ M := by
    by_contra! h
    have h₁ : ‖(c : ℂ)⁻¹ * y (.inr none)‖ ^ m l₀ =
        ‖eval (torusAct S.weight t fun i => y (.inl i)) (P l₀)‖ := calc
      _ = ‖((c : ℂ)⁻¹ * y (.inr none)) ^ m l₀‖ * (c ^ m l₀ * ‖v l₀‖) := by
        rw [hcv₀, mul_one, norm_pow]
      _ = ‖((c : ℂ)⁻¹ * y (.inr none)) ^ m l₀ * ((c : ℂ) ^ m l₀ * v l₀)‖ := by
        rw [norm_mul, norm_mul, norm_pow (c : ℂ), Complex.norm_real,
          Real.norm_of_nonneg hc0.le]
      _ = _ := by
        rw [hP l₀ t _ hyY, ← hrel, mul_pow, inv_pow]
        congr 1
        simp only [hv]
        field_simp
    have h₂ := hB l₀ (torusAct S.weight t fun i => y (.inl i)) (by simpa using ht)
    have h₃ := le_self_pow₀ (hM1.trans h.le) (hm l₀).ne'
    exact absurd (h₃.trans (h₁.trans_le (h₂.trans ((hC' ⟨l₀, rfl⟩).trans hCM')))) h.not_ge
  refine ⟨t', fun i => ?_, Fin.lastCases ?_ fun j => ?_⟩
  · rw [hact]
    rcases i with i | _ | l
    · exact (ht i).trans hCM
    · exact hs
    · simpa [abs_of_pos hc0] using (hcv l).trans hM1
  · refine ⟨.inr (some l₀), block_blowUp_last.ge ⟨l₀, rfl⟩, ?_⟩
    rw [hact]
    simpa [abs_of_pos hc0, hcv₀] using hM1
  · obtain ⟨i, hi, hyi⟩ := ht' j
    refine ⟨.inl i, (block_blowUp_castSucc j).ge ⟨i, hi, rfl⟩, ?_⟩
    rw [hact]
    exact hyi.trans (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))

end TorusSpace

end FurtherNotions.WeightFiltration
