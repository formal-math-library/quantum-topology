/-
Signs of the linearised equation of a map, oriented by solutions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RelativeSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarSign

/-!
# Signs of linearised equations

The linearised equation of a map, oriented by a basis of its solutions, has exactly one sign for
operators glued in at its punctures: framings that do not see the variations at the punctures are
compared by their values on the solutions.  Another basis changes the sign by that of the
determinant.

## Main results

* `KnotContact.FramedTarget.existsUnique_hasSign`: exactly one sign.
* `KnotContact.FramedTarget.HasSign.of_det`: change of the solutions.
-/

open SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The forms of a framing with one of them reversed. -/
theorem DiscProblem.IsFramedBy.neg {P : DiscProblem} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    (h : P.IsFramedBy Q) (i : Fin n) : P.IsFramedBy (Function.update Q i (-Q i)) := by
  have h1 := h.negRow (fun q hq => Submodule.neg_mem (Submodule.span ℝ _) hq) i
  refine cast (congrArg₂ (fun Q M => Border.IsFraming (⟨P.unknowns, n, P.image, Q, M⟩ :
    Border (ℂ → Vec) (ℂ → Vec)) P.operator P.sections (discTargets P.puncture)
      (discForms P.puncture)) (funext₂ fun ξ l => ?_) (Matrix.ext fun l j => ?_)) h1
  · change Function.update (fun l => Q l ξ) i (-Q i ξ) l = Function.update Q i (-Q i) l ξ
    by_cases hl : l = i
    · rw [hl]
      simp
    · simp [hl]
  · change (0 : Matrix (Fin n) (Fin P.unknowns) ℝ).updateRow i
      (-(0 : Matrix (Fin n) (Fin P.unknowns) ℝ) i) l j = 0
    simp [Matrix.updateRow_apply]

variable {k n : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {v : Fin n → ℂ → Vec} {top : EndOperator}
  {E : Fin k → EndOperator}

namespace FramedTarget

variable {T : FramedTarget} {r : Vec} {s : Fin k → Vec} {Q Q' : Fin n → (ℂ → Vec) → ℝ}

/-- Framings that do not see the variations at the punctures are compared by their values on
solutions. -/
theorem relSign_mul_sign (he : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hQ : (T.problem x u r).IsFramedBy Q) (hQ0 : ∀ i j, Q i (T.endVariation x u j) = 0)
    (hQ' : (T.problem x u r).IsFramedBy Q') (hQ0' : ∀ i j, Q' i (T.endVariation x u j) = 0)
    (hv : ∀ i, T.IsSolution x u r (v i)) :
    relSign (T.problem x u r).operator (T.problem x u r).sections (discTargets x) (discForms x)
        ⟨k * 2, n, (T.problem x u r).image, fun ξ i => Q' i ξ, 0⟩
        ⟨k * 2, n, (T.problem x u r).image, fun ξ i => Q i ξ, 0⟩ *
          (SignType.sign (Matrix.of fun i j => Q i (v j)).det : ℤ) =
      (SignType.sign (Matrix.of fun i j => Q' i (v j)).det : ℤ) := by
  choose w hw c hc hwc using fun i => (hv i).exists_section he
  have hval {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : (T.problem x u r).IsFramedBy Q)
      (hQ0 : ∀ i j, Q i (T.endVariation x u j) = 0) (i j : Fin n) : Q i (v j) = Q i (w j) := by
    have hl : IsLinearMap ℝ (Q i) := isLinearMap_discForm (hQ.2.1 i)
    rw [hc, ← hl.mk'_apply, map_add, map_sum]
    refine (add_eq_left.2 (Finset.sum_eq_zero fun l _ => ?_))
    rw [map_smul, hl.mk'_apply]
    exact (congrArg _ (hQ0 i l)).trans (smul_zero _)
  simp only [hval hQ hQ0, hval hQ' hQ0']
  have key := relSign_mul_sign_det (U0 := discSectionSpace x (T.boundaryFrame u) r)
    (T0 := discTargetSpace x) ⟨fun ξ η => dbarOperator_add ξ.2.2.1 η.2.2.1,
      fun a ξ => dbarOperator_smul ξ.2.2.1 a⟩ hQ' hQ (P := 1) (h := 0)
      (fun j => by simp [Matrix.one_apply, dbarOperator_zero]) (k := fun i => ⟨w i, hw i⟩)
      (p := Matrix.of fun j b => c b j) hwc
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero, Matrix.zero_mul,
    Matrix.det_one, sign_one, SignType.coe_one, one_mul] at key
  exact key

/-- The sign changes by that of the determinant of the forms on the solutions. -/
theorem IsPositiveFraming.hasSign
    (he : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hP : (T.problem x u r).HasIndex n) (htop : top.IsCap r) (hE : ∀ i, (E i).IsCap (s i))
    (hends : (T.problem x u r).HasEnds top E) (hv : ∀ i, T.IsSolution x u r (v i))
    (hQ : T.IsPositiveFraming x u r v Q) {σ τ : ℤˣ} (h : (T.problem x u r).HasSign top E Q σ)
    (hQ' : (T.problem x u r).IsFramedBy Q') (hQ0' : ∀ i j, Q' i (T.endVariation x u j) = 0)
    (hdet : 0 < ((τ : ℤ) : ℝ) * (Matrix.of fun i j => Q' i (v j)).det) :
    (T.problem x u r).HasSign top E Q' (τ * σ) := by
  refine h.mul_relSign (P := T.problem x u r) hP htop hE hends hQ.2.1 (even_two.mul_left k)
    (even_two.mul_left k) hends hQ' ?_
  have h1 := relSign_mul_sign he hQ.2.1 hQ.1 hQ' hQ0' hv
  rw [sign_pos hQ.2.2] at h1
  refine (mul_one _).symm.trans (h1.trans ?_)
  rcases Int.units_eq_one_or τ with rfl | rfl
  · rw [sign_pos (by simpa using hdet)]
    rfl
  · rw [sign_neg (by simpa using hdet)]
    rfl

/-- **Exactly one sign.**  The linearised equation, oriented by solutions on which some framing is
positive, has exactly one sign. -/
theorem existsUnique_hasSign
    (he : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hP : (T.problem x u r).HasIndex n) (htop : top.IsCap r)
    (hE : ∀ i, (E i).IsCap (s i)) (hends : (T.problem x u r).HasEnds top E)
    (hn : n + ∑ i, (E i).index = k * 2 + top.index) (hv : ∀ i, T.IsSolution x u r (v i))
    (hQ : ∃ Q, T.IsPositiveFraming x u r v Q) : ∃! σ : ℤˣ, T.HasSign x u r v top E σ := by
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨σ, hσ, hu⟩ := DiscProblem.existsUnique_hasSign (P := T.problem x u r) hP htop hE hends
    hQ.2.1 hn
  refine ⟨σ, ⟨⟨Q, hQ⟩, fun Q' hQ' => ?_⟩, fun τ hτ => hu τ (hτ.2 Q hQ)⟩
  simpa using hQ.hasSign he hP htop hE hends hv hσ hQ'.2.1 hQ'.1 (τ := 1) (by simpa using hQ'.2.2)

/-- **Change of the solutions.**  The sign changes by that of the determinant. -/
theorem HasSign.of_det
    (he : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hP : (T.problem x u r).HasIndex n) (htop : top.IsCap r)
    (hE : ∀ i, (E i).IsCap (s i)) (hends : (T.problem x u r).HasEnds top E)
    (hv : ∀ i, T.IsSolution x u r (v i)) {σ τ : ℤˣ} (h : T.HasSign x u r v top E σ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < ((τ : ℤ) : ℝ) * A.det) :
    T.HasSign x u r (fun i => ∑ j, A i j • v j) top E (τ * σ) := by
  obtain ⟨⟨Q, hQ⟩, h⟩ := h
  have hdet : ∀ {Q : Fin n → (ℂ → Vec) → ℝ}, (∀ i, IsLinearMap ℝ (Q i)) →
      (Matrix.of fun i l => Q i (∑ j, A l j • v j)).det =
        (Matrix.of fun i j => Q i (v j)).det * A.det := fun hl => by
    rw [← Matrix.det_transpose A, ← Matrix.det_mul]
    refine congrArg _ (Matrix.ext fun i l => ?_)
    rw [Matrix.of_apply, ← (hl i).mk'_apply, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, (hl i).mk'_apply, smul_eq_mul, mul_comm]
      rfl
  refine ⟨?_, fun Q' hQ' => hQ.hasSign he hP htop hE hends hv (h Q hQ) hQ'.2.1 hQ'.1 ?_⟩
  · rcases Int.units_eq_one_or τ with rfl | rfl
    · refine ⟨Q, hQ.1, hQ.2.1, ?_⟩
      rw [hdet hQ.isLinearMap]
      exact mul_pos hQ.2.2 (by simpa using hA)
    · have hA' : A.det < 0 := by simpa using hA
      obtain ⟨i⟩ : Nonempty (Fin n) := by
        by_contra hn
        rw [not_nonempty_iff] at hn
        rw [Matrix.det_isEmpty] at hA'
        linarith
      refine ⟨Function.update Q i (-Q i), fun l j => ?_, hQ.2.1.neg i, ?_⟩
      · rcases eq_or_ne l i with rfl | hl
        · simp [hQ.1]
        · simp [hl, hQ.1]
      · have h1 : (Matrix.of fun l j => Function.update Q i (-Q i) l (∑ m, A j m • v m)) =
            (Matrix.of fun i l => Q i (∑ j, A l j • v j)).updateRow i
              ((-1 : ℝ) • (Matrix.of fun i l => Q i (∑ j, A l j • v j)) i) := by
          refine Matrix.ext fun l j => ?_
          rcases eq_or_ne l i with rfl | hl
          · simp
          · simp [hl]
        rw [h1, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hdet hQ.isLinearMap]
        nlinarith [mul_neg_of_pos_of_neg hQ.2.2 hA']
  · have h1 := hQ'.2.2
    rw [hdet hQ'.isLinearMap] at h1
    have h2 : A.det ≠ 0 := fun h => by simp [h] at hA
    refine (mul_pos_iff_of_pos_right (show 0 < A.det ^ 2 by positivity)).1 ?_
    convert mul_pos h1 hA using 1
    ring

end FramedTarget

end KnotContact

end
