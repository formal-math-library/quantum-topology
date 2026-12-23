/-
The Euler classes of the deformations and the obstructions of the maps with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredBundle
import Canon.Lemmas.GromovWitten.FixedMaps.CentredEuler
import Canon.Lemmas.GromovWitten.FixedMaps.DiscSections
import Canon.Lemmas.GromovWitten.FixedMaps.JoinBundle
import Canon.Lemmas.GromovWitten.FixedMaps.JoinObstructions

/-!
# The Euler classes of the maps with discs

Let `u : (Σ, ∂Σ) → (X, L)` be a map to the resolved conifold and the brane of a torus knot that
consists of a closed stable map `f : C → X` and of invariant discs.  The obstructions `H¹(Σ)` and
the part of the deformations `H⁰(Σ)` that the circle moves form torus bundles.  We compare the Euler
classes of these bundles with those of the deformations and obstructions of `f`.

## Main result

* `GromovWitten.FixedMaps.exists_joinBundles`
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)

variable (Γ m) in
/-- **The deformations and the obstructions of the maps with discs** form torus bundles.  Their
Euler classes are given by those of the deformations and the obstructions of the closed parts: on
the tangent space of `X` at the centre of a disc, modulo the line along which the centre can move,
the circle has the weights `max P Q` and `-(P + Q)`. -/
theorem exists_joinBundles [Nonempty (AssembledMap Γ m)] (h0 : 0 < h) :
    ∃ S W : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m),
      (S.moving.sum (discDeformationLines Γ m μ P Q)).HasRealFibres
        (NaturalRealRepresentation.joinSections hP hQ hμ ε).moving ∧
      (W.sum (discObstructionLines Γ m μ P Q)).HasRealFibres (.joinObstructions hP hQ hμ ε) ∧
      (conifoldSections Γ m (-(P + Q)) (braneWeights P Q 1)).moving.eulerClass
          (two_lt_numPoints Γ m) * W.moving.eulerClass (two_lt_numPoints Γ m) =
        (∏ _j : Fin h, (-(P + Q) * max P Q : ℂ)) • (S.moving.eulerClass (two_lt_numPoints Γ m) *
          (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).moving.eulerClass
            (two_lt_numPoints Γ m)) ∧
      W.fixed.eulerClass (two_lt_numPoints Γ m) =
        (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).fixed.eulerClass
          (two_lt_numPoints Γ m) := by
  let v : Fin 3 → ℂ := ![if Q ≤ P then (Q : ℂ) else 0, if P ≤ Q then (P : ℂ) else 0, 0]
  have hw (i : Fin 3) : braneWeights P Q 1 i.rev * v i = (min P Q : ℕ) * v i := by
    fin_cases i
    · change (Q : ℂ) * 1 * (if Q ≤ P then (Q : ℂ) else 0) = _ * (if Q ≤ P then (Q : ℂ) else 0)
      split_ifs with h
      · rw [min_eq_right h, mul_one]
      · rw [mul_zero, mul_zero]
    · change (P : ℂ) * 1 * (if P ≤ Q then (P : ℂ) else 0) = _ * (if P ≤ Q then (P : ℂ) else 0)
      split_ifs with h
      · rw [min_eq_left h, mul_one]
      · rw [mul_zero, mul_zero]
    · exact (mul_zero _).trans (mul_zero _).symm
  have hv : v ≠ 0 := fun h => by
    obtain h1 | h1 := le_total Q P
    · exact hQ.ne' (Nat.cast_eq_zero.1 ((if_pos h1).symm.trans (congrFun h 0)))
    · exact hP.ne' (Nat.cast_eq_zero.1 ((if_pos h1).symm.trans (congrFun h 1)))
  have hV : ∀ u ∈ ℂ ∙ v, (fun i => braneWeights P Q 1 i.rev * u i) ∈ ℂ ∙ v := fun u hu => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    refine Submodule.mem_span_singleton.2 ⟨c * (min P Q : ℕ), funext fun i => ?_⟩
    change c * (min P Q : ℕ) * v i = _ * (c * v i)
    linear_combination -c * hw i
  have ht : (-(P + Q) : ℂ).im = 0 := by simp
  have hα (i : Fin 3) : (braneWeights P Q 1 i).im = 0 := by fin_cases i <;> simp [braneWeights]
  obtain ⟨S, hS, hS'⟩ := exists_hasFibres_centredSections Γ m h0 (t := -(P + Q)) hv rfl hw hV
  obtain ⟨W, hW, hW'⟩ := exists_hasFibres_centredObstructions Γ m (t := -(P + Q)) (mul_one _) hv rfl
    hw hV
  exact ⟨S, W, hasRealFibres_joinSections hP hQ hμ ε hS' (hS ht hα),
    hasRealFibres_joinObstructions hP hQ hμ ε hW' (hW hα),
    eulerClass_moving_centreLine hP hQ hS' hW', eulerClass_fixed_centreLine hP hQ hW'⟩

end GromovWitten.FixedMaps
