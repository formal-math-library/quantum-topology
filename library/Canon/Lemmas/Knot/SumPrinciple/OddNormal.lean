/-
A cut of a knot in sum position, normalised at a level curve of the sphere around one of the two
points of the knot on the plane.
-/
import Canon.Lemmas.Knot.SumPrinciple.EvenSurgery
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong

/-!
# Normalising a cut at a threaded level curve

Let a sphere `S` cut a knot `k` in sum position at two parameters into the types `X` and `Y`,
and let `J` be a curve of the cut of `S` by the plane `x = 0` with exactly one of the two points
`(0, ±1, 0)` of the knot inside.  This file brings the cut to the form in which the odd step of
the refinement lemma uses it: after exchanging the two arcs if necessary, the point of the knot
inside `J` lies on the arc `[a, b]`; in the parameter of a framed chart it is the point with a
parameter `ta` between `π / 2` and `3π / 2`, the knot meets the closed disc of `J` only there,
and it crosses the plane there.

## Main statements

* `Knot.SplitsAlong.of_comp`: a cut of a reparametrised knot is a cut of the knot.
* `Knot.SplitsAlong.exists_normalised_of_mem_inside`: the normalised witness of a cut.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Change of parameter.**  If the set `S` cuts the knot `j` at `a` and `b` into the types `X`
and `Y`, and `j` is the knot `k` after a change of parameter `φ`, then `S` cuts `k` at `φ a` and
`φ b` into the same types. -/
theorem SplitsAlong.of_comp {j k X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {φ : ℝ → ℝ}
    {a b : ℝ} (h : SplitsAlong S j a b X Y) (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t)
    (hφs : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) (hj : ∀ t, j 0 t = k 0 (φ t)) :
    SplitsAlong S k (φ a) (φ b) X Y := by
  obtain ⟨θ, j', κ₁, κ₂, τ, hθ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  refine ⟨fun t => φ (θ t), j', κ₁, κ₂, τ, ⟨hφ.comp hθ.contDiff, fun t => ?_, fun t => ?_, ?_, ?_⟩,
    fun t => ?_, hτ, h₁, h₂, hκ₁, hκ₂⟩
  · have hd : HasDerivAt (fun s => φ (θ s)) (deriv φ (θ t) * deriv θ t) t :=
      ((hφ.differentiable (by simp) (θ t)).hasDerivAt).comp t
        ((hθ.contDiff.differentiable (by simp) t).hasDerivAt)
    rw [hd.deriv]
    exact mul_pos (hφ' _) (hθ.deriv_pos t)
  · rw [hθ.add_two_pi, hφs]
  · rw [hθ.apply_left]
  · rw [hθ.apply_right]
  · rw [hj', hj]

/-- **The normalised witness of a cut at a threaded level curve.**  Let the knots `k₁`, `k₂`,
`k` be in sum position, let the set `S` miss the two points `(0, ±1, 0)` of `k` on the plane
`x = 0` and cut `k` at `a` and `b` into the types `X` and `Y`, and let `J` be a set of the plane
whose points lie on `S`, with exactly one of the two points inside.  Then, for `(X', Y')` equal
to `(X, Y)` or to `(Y, X)`, there are a change of parameter `φ`, the knot `j = k ∘ φ`, a framed
chart `τ` of `j` at `S` and closures `κ₁`, `κ₂` of the two arcs of `j` of the types `X'` and
`Y'`, such that the point of the knot inside `J` is `j ta` for a parameter `ta` between `π / 2`
and `3π / 2`; the knot `j` meets the closed disc of `J` only at `ta` and its translates by
multiples of `2π`, and it crosses the plane `x = 0` at `ta`. -/
theorem SplitsAlong.exists_normalised_of_mem_inside
    {k₁ k₂ k X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}
    (hk : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) (h₁ : levelPoint 0 1 ∉ S)
    (h₂ : levelPoint 0 (-1) ∉ S) {J : Set ℂ} (hJS : ∀ z ∈ J, levelPoint 0 z ∈ S)
    (hone : (1 : ℂ) ∈ Jordan.inside J ∨ (-1 : ℂ) ∈ Jordan.inside J)
    (hnot : ¬((1 : ℂ) ∈ Jordan.inside J ∧ (-1 : ℂ) ∈ Jordan.inside J))
    (h : SplitsAlong S k a b X Y) :
    ∃ (X' Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (φ : ℝ → ℝ)
      (j κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ta : ℝ),
      ((X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X)) ∧ ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ (∀ t, j 0 t = k 0 (φ t)) ∧
      IsFramedChart S (j 0) τ ∧
      (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else τ (unknotCurve t)) ∧
      (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j 0 t) ∧
      κ₁.IsotopicB X' ∧ κ₂.IsotopicB Y' ∧ ta ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) ∧
      j 0 ta ∈ levelPoint 0 '' Jordan.inside J ∧
      (∀ t, j 0 t ∈ levelPoint 0 '' Jordan.cell J → ∃ n : ℤ, t = ta + n * (2 * Real.pi)) ∧
      deriv (fun t => j 0 t 0) ta ≠ 0 := by
  -- the point `z` of the knot inside the curve, and its parameter `te` on the knot
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.sin_add_pi, Real.sin_pi_div_two]
  obtain ⟨z, te, hzin, hznot, hzS, hznS, hz, hcos, hte⟩ : ∃ (z : ℂ) (te : ℝ),
      z ∈ Jordan.inside J ∧ -z ∉ Jordan.inside J ∧ levelPoint 0 z ∉ S ∧ levelPoint 0 (-z) ∉ S ∧
      (z = 1 ∨ z = -1) ∧ Real.cos te = 0 ∧ levelPoint 0 z = unknotCurve te := by
    rcases hone with h1 | h1
    · refine ⟨1, Real.pi / 2, h1, fun h => hnot ⟨h1, h⟩, h₁, h₂, Or.inl rfl,
        Real.cos_pi_div_two, ?_⟩
      rw [unknotCurve, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [levelPoint]
    · refine ⟨-1, 3 * Real.pi / 2, h1, fun h => hnot ⟨by simpa using h, h1⟩, h₂,
        by simpa using h₁, Or.inr rfl, hcos3, ?_⟩
      rw [unknotCurve, hcos3, hsin3]
      simp [levelPoint]
  have hkte : k 0 te = levelPoint 0 z := by
    rw [hte]
    exact hk.eq_circle hcos
  -- the translate of `te` in the period that starts at `a`
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos te a
  simp only [zsmul_eq_mul] at hn
  have hkte' : k 0 (te + n * (2 * Real.pi)) = levelPoint 0 z := by
    rw [(k.periodic 0).int_mul n te, hkte]
  have hneb : te + n * (2 * Real.pi) ≠ b := fun hb => hzS (by
    rw [← hkte', hb]
    exact h.mem_right)
  have hnea : te + n * (2 * Real.pi) ≠ a + 2 * Real.pi := fun ha => hzS (by
    rw [← hkte', ha, k.periodic 0 a]
    exact h.mem_left)
  -- exchange the two arcs if the point is on the second one
  obtain ⟨a', b', X', Y', hXY, h', hmem⟩ : ∃ (a' b' : ℝ)
      (X' Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      ((X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X)) ∧ SplitsAlong S k a' b' X' Y' ∧
      te + n * (2 * Real.pi) ∈ Ioo a' b' := by
    rcases lt_or_gt_of_ne hneb with hlt | hgt
    · exact ⟨a, b, X, Y, Or.inl ⟨rfl, rfl⟩, h, hn.1, hlt⟩
    · exact ⟨b, a + 2 * Real.pi, Y, X, Or.inr ⟨rfl, rfl⟩, h.swap, hgt,
        lt_of_le_of_ne hn.2 hnea⟩
  obtain ⟨φ, j, κ₁, κ₂, τ, hφ, hj, hτ, e₁, e₂, hκ₁, hκ₂⟩ := h'
  obtain ⟨ta, hta⟩ := hφ.bijective.2 (te + n * (2 * Real.pi))
  refine ⟨X', Y', φ, j, κ₁, κ₂, τ, ta, hXY, hφ.contDiff, hφ.deriv_pos, hφ.add_two_pi, hj, hτ, e₁,
    e₂, hκ₁, hκ₂, ⟨?_, ?_⟩, ⟨z, hzin, by rw [hj, hta, hkte']⟩, ?_, ?_⟩
  · exact hφ.strictMono.lt_iff_lt.1 (by rw [hφ.apply_left, hta]; exact hmem.1)
  · exact hφ.strictMono.lt_iff_lt.1 (by rw [hφ.apply_right, hta]; exact hmem.2)
  · -- the knot meets the closed disc only at the point `z`
    rintro t ⟨w, hw, hwt⟩
    have h0 : (k 0 (φ t)) 0 = 0 := by
      rw [← hj, ← hwt]
      rfl
    have hw1 : w = 1 ∨ w = -1 := by
      rcases hk.eq_levelPoint_of_apply_zero h0 with h' | h'
      · left
        have := congrArg planeCoord (hwt.trans ((hj t).trans h'))
        simpa using this
      · right
        have := congrArg planeCoord (hwt.trans ((hj t).trans h'))
        simpa using this
    have hwnot : w ≠ -z := by
      rintro rfl
      rcases hw with hw | hw
      · exact hznot hw
      · exact hznS (hJS _ hw)
    have hwz : w = z := by
      rcases hz with rfl | rfl <;> rcases hw1 with rfl | rfl
      · rfl
      · exact absurd rfl hwnot
      · exact absurd (by simp) hwnot
      · rfl
    have heq : k 0 (φ t) = k 0 te := by rw [← hj, ← hwt, hwz, hkte]
    obtain ⟨m, hm⟩ := (k.injective heq).2
    refine ⟨m - n, hφ.strictMono.injective ?_⟩
    rw [hφ.add_int_mul, hta]
    push_cast
    linarith
  · -- the knot is the unit circle near the point, so it crosses the plane there
    obtain ⟨⟨c₁, hc₁, hcap₁, -⟩, ⟨c₂, hc₂, hcap₂, -⟩, hk₂, hk₁⟩ := hk
    have hcos' : Real.cos (φ ta) = 0 := by rw [hta, Real.cos_add_int_mul_two_pi, hcos]
    have hopen : IsOpen {s : ℝ | c₁ < Real.cos s ∧ Real.cos s < c₂} :=
      (isOpen_lt continuous_const Real.continuous_cos).inter
        (isOpen_lt Real.continuous_cos continuous_const)
    have hev : (fun t => j 0 t 0) =ᶠ[𝓝 ta] fun t => Real.cos (φ t) := by
      have hmem' : φ ta ∈ {s : ℝ | c₁ < Real.cos s ∧ Real.cos s < c₂} := by
        change c₁ < Real.cos (φ ta) ∧ Real.cos (φ ta) < c₂
        rw [hcos']
        exact ⟨hc₁, hc₂⟩
      filter_upwards [hφ.contDiff.continuous.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hmem')] with t ht
      change j 0 t 0 = Real.cos (φ t)
      rw [hj]
      rcases le_total 0 (Real.cos (φ t)) with hc | hc
      · rw [hk₂ _ hc, hcap₂ _ ht.2]
        rfl
      · rw [hk₁ _ hc, hcap₁ _ ht.1]
        rfl
    have hd : HasDerivAt (fun t => Real.cos (φ t)) (-Real.sin (φ ta) * deriv φ ta) ta :=
      (Real.hasDerivAt_cos (φ ta)).comp ta (hφ.contDiff.differentiable (by simp) ta).hasDerivAt
    rw [hev.deriv_eq, hd.deriv]
    have hsin : Real.sin (φ ta) ≠ 0 := by
      intro h0
      have h1 := Real.sin_sq_add_cos_sq (φ ta)
      rw [h0, hcos'] at h1
      norm_num at h1
    exact mul_ne_zero (neg_ne_zero.2 hsin) (hφ.deriv_pos ta).ne'

end Knot
