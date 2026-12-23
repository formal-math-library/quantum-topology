/-
A representation with singular value gaps splits the flat bundle into lines.
-/
import Canon.Lemmas.FurtherNotions.Anosov.Contraction

/-!
# The splitting into lines

When the singular values of a representation separate exponentially along the flow, the flat bundle
splits into continuous, parallel lines, and the flow contracts the quotients of the lengths in an
earlier and a later line exponentially.

## Main definitions

* `FurtherNotions.Anosov.GappedFlow.line i x`: the projection to the `i`-th line.

## Main results

* `FurtherNotions.Anosov.GappedFlow.exists_contraction`
-/

open Matrix Module FockGoncharov Filter Topology
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ}

/-- The form of a vector at a point, seen from a translate. -/
theorem CodedFlow.form_eq (D : CodedFlow Γ X m) {S : X → Matrix (Fin m) (Fin m) ℝ}
    (hS : ∀ γ x, (D.mat γ).valᵀ * S (D.hol γ x) * (D.mat γ).val = S x) (γ : Γ) (x : X)
    (v : EuclideanSpace ℝ (Fin m)) :
    v.ofLp ⬝ᵥ S x *ᵥ v.ofLp = (toEuclideanLin (D.mat γ)⁻¹.val v).ofLp ⬝ᵥ
      S ((D.hol γ).symm x) *ᵥ (toEuclideanLin (D.mat γ)⁻¹.val v).ofLp := by
  have h := hS γ⁻¹ x
  rw [map_inv, map_inv] at h
  rw [← h]
  show _ = ((D.mat γ)⁻¹.val *ᵥ v.ofLp) ⬝ᵥ S ((D.hol γ)⁻¹ x) *ᵥ ((D.mat γ)⁻¹.val *ᵥ v.ofLp)
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

namespace GappedFlow

variable (D : GappedFlow Γ X m)

/-- The projection to the `i`-th line of the splitting. -/
noncomputable def line (i : Fin m) (x : X) : Matrix (Fin m) (Fin m) ℝ :=
  D.split (i + 1) x - D.split i x

theorem split_mul_line {p : ℕ} (hp : p ≤ m) (i : Fin m) (x : X) :
    D.split p x * D.line i x = if (i : ℕ) < p then D.line i x else 0 := by
  rw [line, mul_sub]
  split_ifs with h
  · rw [(D.split_mul_split_of_le h hp x).1, (D.split_mul_split_of_le h.le hp x).1]
  · rw [(D.split_mul_split_of_le ((not_lt.1 h).trans (Nat.le_succ i)) i.2 x).2,
      (D.split_mul_split_of_le (not_lt.1 h) i.2.le x).2, sub_self]

theorem line_mul_line (i j : Fin m) (x : X) :
    D.line i x * D.line j x = if i = j then D.line i x else 0 := by
  conv_lhs => rw [line, sub_mul, D.split_mul_line i.2, D.split_mul_line i.2.le]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h]
    have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    split_ifs <;> first | omega | simp

theorem sum_line (x : X) : ∑ i, D.line i x = 1 := by
  have h := Finset.sum_range_sub (fun p => D.split p x) m
  rw [D.split_zero, D.split_self, sub_zero, ← Fin.sum_univ_eq_sum_range
    (fun p => D.split (p + 1) x - D.split p x)] at h
  exact h

theorem trace_line (i : Fin m) (x : X) : (D.line i x).trace = 1 := by
  rw [line, trace_sub, D.trace_split i.2, D.trace_split i.2.le]
  push_cast
  ring

theorem continuous_line (i : Fin m) : Continuous (D.line i) :=
  (D.continuous_split i.2).sub (D.continuous_split i.2.le)

theorem line_flow (i : Fin m) (t : ℝ) (x : X) : D.line i (D.flow t x) = D.line i x := by
  rw [line, D.split_flow, D.split_flow, line]

theorem line_hol (i : Fin m) (γ : Γ) (x : X) :
    D.line i (D.hol γ x) = (D.mat γ).val * D.line i x * (D.mat γ)⁻¹.val := by
  rw [line, D.split_hol i.2, D.split_hol i.2.le, line, mul_sub, sub_mul]

/-- **The splitting into lines.**  When the singular values separate exponentially along the flow,
the flat bundle splits into lines, and for every invariant metric the flow contracts the quotients
of the lengths in an earlier and a later line exponentially. -/
theorem exists_contraction {S : X → Matrix (Fin m) (Fin m) ℝ} (hSc : Continuous S)
    (hSp : ∀ x, (S x).PosDef)
    (hS : ∀ γ x, (D.mat γ).valᵀ * S (D.hol γ x) * (D.mat γ).val = S x) :
    ∃ C, ∀ x t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ, D.line i x *ᵥ v = v →
      D.line j x *ᵥ w = w →
        (v ⬝ᵥ S (D.flow t x) *ᵥ v) * (w ⬝ᵥ S x *ᵥ w) ≤
          C * Real.exp (-D.rate * t) * ((v ⬝ᵥ S x *ᵥ v) * (w ⬝ᵥ S (D.flow t x) *ᵥ w)) := by
  obtain ⟨a, ha0, ha⟩ := exists_form_bounds hSc hSp D.isCompact_core
  have hex : ∀ i : Fin m, ∃ C, 0 ≤ C ∧ ∀ x ∈ D.core, ∀ t, 0 ≤ t → ∀ γ,
      D.flow t x ∈ D.tile γ → ∀ j, i < j → ∀ v w : EuclideanSpace ℝ (Fin m),
      toEuclideanLin (D.line i x) v = v → toEuclideanLin (D.line j x) w = w →
        ‖toEuclideanLin (D.mat γ)⁻¹.val v‖ * ‖w‖ ≤
          C * Real.exp (-D.rate * t) * (‖v‖ * ‖toEuclideanLin (D.mat γ)⁻¹.val w‖) := fun i => by
    by_cases hi : (i : ℕ) + 1 < m
    · obtain ⟨C, hC, H⟩ := D.exists_norm_mul_norm_le hi
      refine ⟨C, hC, fun x hx t ht γ hγ j hij v w hv hw => H x hx t ht γ hγ v w ?_ ?_⟩
      · rw [← hv, ← toEuclideanLin_mul_apply, D.split_mul_line hi.le, if_pos (Nat.lt_succ_self _)]
      · rw [← hw, ← toEuclideanLin_mul_apply, D.split_mul_line hi.le, if_neg (by omega), map_zero,
          LinearMap.zero_apply]
    · exact ⟨0, le_rfl, fun x hx t ht γ hγ j hij => by omega⟩
  choose C hC H using hex
  refine ⟨a ^ 4 * (∑ i, C i) ^ 2, fun x t ht i j hij v w hv hw => ?_⟩
  obtain ⟨δ, hδ⟩ := D.exists_mem_interior x
  obtain ⟨γ, hγ⟩ := D.exists_mem_interior (D.flow t x)
  set v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  set w' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 w
  set B := D.mat δ
  set v₁ := toEuclideanLin B⁻¹.val v' with hv₁
  set w₁ := toEuclideanLin B⁻¹.val w' with hw₁
  have hline : ∀ (k : Fin m) (u : EuclideanSpace ℝ (Fin m)), D.line k x *ᵥ u.ofLp = u.ofLp →
      toEuclideanLin (D.line k ((D.hol δ).symm x)) (toEuclideanLin B⁻¹.val u) =
        toEuclideanLin B⁻¹.val u := fun k u hu => by
    have h1 : D.line k ((D.hol δ).symm x) = B⁻¹.val * D.line k x * B.val := by
      have h2 := D.line_hol k δ⁻¹ x
      rwa [map_inv, map_inv, _root_.inv_inv] at h2
    have h2 : toEuclideanLin (D.line k x) u = u := WithLp.ofLp_injective 2 hu
    rw [← toEuclideanLin_mul_apply, h1, mul_assoc, Units.mul_inv, mul_one, toEuclideanLin_mul_apply,
      h2]
  have hA : ∀ u, toEuclideanLin (D.mat (δ⁻¹ * γ))⁻¹.val (toEuclideanLin B⁻¹.val u) =
      toEuclideanLin (D.mat γ)⁻¹.val u := fun u => by
    rw [← toEuclideanLin_mul_apply, ← Units.val_mul, ← _root_.mul_inv_rev, ← map_mul,
      mul_inv_cancel_left]
  have h1 := H i _ (interior_subset hδ) t ht (δ⁻¹ * γ) (by
    rw [← D.symm_flow, D.symm_mem_tile]
    exact interior_subset (s := D.core) hγ) j hij v₁ w₁ (hline i v' hv) (hline j w' hw)
  rw [hv₁, hw₁, hA, hA] at h1
  have e1 := D.form_eq hS δ x v'
  have e2 := D.form_eq hS δ x w'
  have e3 := D.form_eq hS γ (D.flow t x) v'
  have e4 := D.form_eq hS γ (D.flow t x) w'
  have b1 := ha _ (interior_subset hδ) v₁
  have b2 := ha _ (interior_subset hδ) w₁
  have b3 := ha _ (interior_subset hγ) (toEuclideanLin (D.mat γ)⁻¹.val v')
  have b4 := ha _ (interior_subset hγ) (toEuclideanLin (D.mat γ)⁻¹.val w')
  rw [hv₁, ← e1] at b1
  rw [hw₁, ← e2] at b2
  rw [← e3] at b3
  rw [← e4] at b4
  show (v'.ofLp ⬝ᵥ S (D.flow t x) *ᵥ v'.ofLp) * (w'.ofLp ⬝ᵥ S x *ᵥ w'.ofLp) ≤
    _ * ((v'.ofLp ⬝ᵥ S x *ᵥ v'.ofLp) * (w'.ofLp ⬝ᵥ S (D.flow t x) *ᵥ w'.ofLp))
  set E := Real.exp (-D.rate * t)
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [D.rate_pos])
  have hCi : C i ≤ ∑ i, C i := Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ i)
  have hq : ∀ (y : X) (u : EuclideanSpace ℝ (Fin m)), 0 ≤ u.ofLp ⬝ᵥ S y *ᵥ u.ofLp := fun y u => by
    simpa using (hSp y).posSemidef.dotProduct_mulVec_nonneg u.ofLp
  calc _ ≤ (a * ‖toEuclideanLin (D.mat γ)⁻¹.val v'‖ ^ 2) * (a * ‖toEuclideanLin B⁻¹.val w'‖ ^ 2) :=
        mul_le_mul b3.2 b2.2 (hq _ _) (by positivity)
    _ = a ^ 2 * (‖toEuclideanLin (D.mat γ)⁻¹.val v'‖ * ‖toEuclideanLin B⁻¹.val w'‖) ^ 2 := by ring
    _ ≤ a ^ 2 * (C i * E * (‖toEuclideanLin B⁻¹.val v'‖ *
          ‖toEuclideanLin (D.mat γ)⁻¹.val w'‖)) ^ 2 := by gcongr
    _ = a ^ 2 * (C i ^ 2 * (E * E)) * (‖toEuclideanLin B⁻¹.val v'‖ ^ 2 *
          ‖toEuclideanLin (D.mat γ)⁻¹.val w'‖ ^ 2) := by ring
    _ ≤ a ^ 2 * ((∑ i, C i) ^ 2 * (E * 1)) * ((a * (v'.ofLp ⬝ᵥ S x *ᵥ v'.ofLp)) *
          (a * (w'.ofLp ⬝ᵥ S (D.flow t x) *ᵥ w'.ofLp))) := by
        have hCi0 := hC i
        have := hq x v'
        gcongr
        exacts [b1.1, b4.1]
    _ = _ := by ring

end GappedFlow

end FurtherNotions.Anosov
