/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusFrames
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.LineClass

/-!
# The lines of theta functions in a Hilbert space

Unitary theta functions of type `M` on a product of tori, applied to a vector, give a family of
lines.  Its class is that of the matrix `M`.

## Main results

* `KTheory.ofUnital_thetaClass`: the class of the lines.
-/

noncomputable section

open Topology InnerProductSpace Matrix
open scoped ComplexConjugate InnerProductSpace

namespace KTheory

/-- The eigenvalue of a unitary operator at a continuous family of eigenvectors does not change. -/
theorem apply_eq_smul_of_preconnected {Y H : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : unitary (H →L[ℂ] H)}
    {u : Y → H} (hu : Continuous u) (hu₀ : ∀ y, u y ≠ 0)
    (hU : ∀ y, ∃ c : ℂ, (U : H →L[ℂ] H) (u y) = c • u y) {y₀ : Y} {c : ℂ}
    (hc : (U : H →L[ℂ] H) (u y₀) = c • u y₀) (y : Y) : (U : H →L[ℂ] H) (u y) = c • u y := by
  choose l hl using hU
  have hn : ∀ y, conj (l y) * l y = 1 := fun y => by
    have h := Unitary.inner_map_map U (u y) (u y)
    rw [hl, inner_smul_left, inner_smul_right, ← mul_assoc] at h
    exact mul_right_cancel₀ (inner_self_ne_zero.2 (hu₀ y)) (h.trans (one_mul _).symm)
  have h : IsLocallyConstant l := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [(isOpen_ne_fun ((continuous_const (y := u y)).inner (𝕜 := ℂ) hu)
      continuous_const).mem_nhds (inner_self_ne_zero.2 (hu₀ y))] with z hz
    have h := Unitary.inner_map_map U (u y) (u z)
    rw [hl, hl, inner_smul_left, inner_smul_right, ← mul_assoc] at h
    have h' : conj (l y) * l z = 1 := mul_right_cancel₀ hz (h.trans (one_mul _).symm)
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hn y)) (h'.trans (hn y).symm)
  have hly : l y₀ = c := smul_left_injective ℂ (hu₀ y₀) ((hl y₀).symm.trans hc)
  rw [hl, h.apply_eq_of_preconnectedSpace y y₀, hly]

namespace SpaceK

/-- The pull-back of the class of an idempotent matrix. -/
theorem pull_ofIdem {G X Y ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace Y] [Fintype ι] [DecidableEq ι] (f : C(X, Y)) {e : Matrix ι ι C(Y, ℂ)}
    (he : IsIdempotentElem e) {e' : Matrix ι ι C(X, ℂ)} (he' : IsIdempotentElem e')
    (h : ∀ i j x, e' i j x = e i j (f x)) : pull f (ofIdem (G := G) e he) = ofIdem e' he' := by
  obtain rfl : e' = e.map (ContinuousMap.compRightAlgHom ℂ ℂ f) :=
    Matrix.ext fun i j => ContinuousMap.ext fun x => h i j x
  exact map_idemClass _ _ _ _ _

end SpaceK

variable {K κ H : Type} [Group K] [TopologicalSpace K] [Fintype κ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (ε : Fin n ≃ κ)

variable (K) in
/-- The product of the tori with numbered factors. -/
def torusCoordinates : C(TorusPair K κ, SpaceK.Torus n) :=
  ⟨fun p => (fun i => p.out.1 (ε i), fun i => p.out.2 (ε i)),
    show Continuous fun p : (κ → Circle) × (κ → Circle) =>
      ((fun i => p.1 (ε i), fun i => p.2 (ε i)) : SpaceK.Torus n) by fun_prop⟩

variable (K κ) in
omit [Group K] [TopologicalSpace K] [Fintype κ] in
/-- Every point of the tori has coordinates. -/
theorem exists_torusPoint_eq (x : TorusPair K κ) : ∃ a b, torusPoint K κ a b = x := by
  have h : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z := fun z =>
    ⟨Complex.arg z / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  choose t ht using h
  exact ⟨fun i => t (x.out.1 i), fun i => t (x.out.2 i), by
    simp only [torusPoint, ht]
    rfl⟩

open AlgAction

/-- **The class of the lines of theta functions** of type `M`. -/
theorem ofUnital_thetaClass {ℓ : SpaceK K (Circle × Circle)} (hℓ : SpaceK.IsTorusLine ℓ)
    {π : K → unitary (H →L[ℂ] H)} {v₀ : H} {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1)
    (hν : ∀ k, (π k : H →L[ℂ] H) v₀ = ν k • v₀) {M : Matrix κ κ ℤ}
    {θ : (κ → ℝ) → (κ → ℝ) → unitary (H →L[ℂ] H)}
    (hθ : Continuous fun q : (κ → ℝ) × (κ → ℝ) => (θ q.1 q.2 : H →L[ℂ] H) v₀)
    (hadd : ∀ a b (m m' : κ → ℤ),
      (θ (a + fun i => (m i : ℝ)) (b + fun i => (m' i : ℝ)) : H →L[ℂ] H) =
        (Circle.exp (2 * Real.pi * ∑ i, ∑ j, a i * M i j * m' j) : ℂ) • (θ a b : H →L[ℂ] H))
    (h0 : ∃ c : ℂ, (θ 0 0 : H →L[ℂ] H) v₀ = c • v₀) {p : CommutingFields (TorusPair K κ) π}
    (hp : p * p = p) (hpθ : ∀ a b, CommutingFields.eval (torusPoint K κ a b) p =
      rankOne ℂ ((θ a b : H →L[ℂ] H) v₀) ((θ a b : H →L[ℂ] H) v₀)) :
    ofUnital (α := trivialAction K _) (lineField (TorusPair K κ) hv₀ hν) (apply_trivialAction _)
        (SpaceK.pull (torusCoordinates K ε) (SpaceK.thetaClass ℓ (M.submatrix ε ε))) =
      ofUnital (α := trivialAction K _) (smulHom p hp) (apply_trivialAction _) (repOne K) := by
  let u : (κ → ℝ) × (κ → ℝ) → H := fun q => (θ q.1 q.2 : H →L[ℂ] H) v₀
  have hu₁ : ∀ q, ‖u q‖ = 1 := fun q => (Unitary.norm_map (θ q.1 q.2) v₀).trans hv₀
  have hu₀ : ∀ q, u q ≠ 0 := fun q => norm_ne_zero_iff.1 (hu₁ q ▸ one_ne_zero)
  have huν : ∀ k q, (π k : H →L[ℂ] H) (u q) = ν k • u q := fun k => by
    refine apply_eq_smul_of_preconnected hθ hu₀ (fun q => ?_) (y₀ := 0) ?_
    · have h := DFunLike.congr_fun (CommutingFields.mul_eval p (torusPoint K κ q.1 q.2) k) (u q)
      rw [hpθ] at h
      simp only [mul_apply_eq_comp, rankOne_apply, map_smul] at h
      rw [inner_self_eq_norm_sq_to_K, hu₁] at h
      exact ⟨_, (by simpa using h)⟩
    · obtain ⟨c, hc⟩ := h0
      change (π k : H →L[ℂ] H) ((θ 0 0 : H →L[ℂ] H) v₀) = ν k • (θ 0 0 : H →L[ℂ] H) v₀
      rw [hc, map_smul, hν, smul_comm]
  obtain ⟨ι, _, _, h, e, he, hs, heq⟩ := exists_ofIdem_eq_line hv₀ hν hp fun x => by
    obtain ⟨a, b, rfl⟩ := exists_torusPoint_eq K κ x
    exact ⟨u (a, b), hu₁ _, fun k => huν k _, hpθ a b⟩
  rw [← heq]
  congr 1
  -- in the coordinates of the vectors the lines have theta functions of type `M`
  let f : C(SpaceK.Torus n, TorusPair K κ) :=
    ⟨fun x => WithTrivialAction.mk (fun i => x.1 (ε.symm i), fun i => x.2 (ε.symm i)),
      show Continuous fun x : SpaceK.Torus n =>
        ((fun i => x.1 (ε.symm i), fun i => x.2 (ε.symm i)) : (κ → Circle) × (κ → Circle))
          by fun_prop⟩
  have he' : IsIdempotentElem (e.map (ContinuousMap.compRightAlgHom ℂ ℂ f)) :=
    isIdempotentElem_map_algHom he _
  rw [← hℓ.ofIdem_eq (M.submatrix ε ε) _ he'
    (fun q j => ⟪h j, u (fun i => q.1 (ε.symm i), fun i => q.2 (ε.symm i))⟫_ℂ)]
  · refine SpaceK.pull_ofIdem _ _ _ fun i j x => congrArg (e i j) ?_
    change x = WithTrivialAction.mk
      (fun i => x.out.1 (ε (ε.symm i)), fun i => x.out.2 (ε (ε.symm i)))
    simp
    rfl
  · exact continuous_pi fun j => continuous_const.inner (hθ.comp (by fun_prop))
  · exact fun q => (hs _ _ (hpθ _ _) (hu₀ (_, _))).1
  · exact fun q v => (hs _ _ (hpθ _ _) (hu₀ (_, _))).2 v
  · intro q a b
    funext j
    have h₁ := hadd (fun i => q.1 (ε.symm i)) (fun i => q.2 (ε.symm i)) (fun i => a (ε.symm i))
      fun i => b (ε.symm i)
    change ⟪h j, (θ ((fun i => q.1 (ε.symm i)) + fun i => ((a (ε.symm i) : ℤ) : ℝ))
      ((fun i => q.2 (ε.symm i)) + fun i => ((b (ε.symm i) : ℤ) : ℝ)) : H →L[ℂ] H) v₀⟫_ℂ =
        _ * ⟪h j, (θ (fun i => q.1 (ε.symm i)) fun i => q.2 (ε.symm i) : H →L[ℂ] H) v₀⟫_ℂ
    have h₂ : ∑ i, ∑ j, q.1 (ε.symm i) * M i j * b (ε.symm j) =
        ∑ i, ∑ j, q.1 i * M.submatrix ε ε i j * b j :=
      (ε.sum_comp _).symm.trans (Finset.sum_congr rfl fun i _ => (ε.sum_comp _).symm.trans
        (Finset.sum_congr rfl fun j _ => by simp))
    rw [h₁, _root_.smul_apply, inner_smul_right, Circle.coe_exp, h₂]
    congr 2
    push_cast
    ring

end KTheory

end
