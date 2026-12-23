/-
Equations of the pictures in the balls of a cube and of their changes.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Regular
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.Manifold.EquationTime
import Canon.Lemmas.FurtherProofs.SingularCube.Changes

/-!
# Equations of the pictures of a cube

The three pictures in the balls of a cube and the changes from one to the next have equations which
agree, up to factors and conjugation, wherever nothing changes.

## Main results

* `FurtherProofs.SingularCube.isEquation_first`,
  `FurtherProofs.SingularCube.isEquation_turnEquation`: the turned equations.
* `FurtherProofs.SingularCube.nonempty_saddleEquations`
-/

open Set Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The turned equation at the time zero is an equation of a picture. -/
theorem isEquation_first (j : ZMod 3) : IsEquation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    {q | turnEquation j (0, q) = 0} fun q => turnEquation j (0, q) where
  contMDiff := ((contDiff_turnEquation j).comp (contDiff_prodMk_right 0)).contMDiff
  eq_zero_iff _ := Iff.rfl
  surjective q hq c := by
    have h0 : q ≠ 0 := by
      rintro rfl
      have h1 := ((saddleEquation_eq_zero_iff_first (by norm_num) _).1 hq).1
      simp [radSq, bend_of_ge (show (1 / 2 : ℝ) ≤ 2 by norm_num)] at h1
    obtain ⟨v, hv⟩ := surjective_fderiv_turnEquation_space j (x := (0, q)) hq h0 c
    have h1 := ((contDiff_turnEquation j).differentiable (by simp) (0, q)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right 0 q)
    refine ⟨v, ?_⟩
    rw [mfderiv_eq_fderiv]
    exact (congrArg (fun L => L v) h1.fderiv).trans hv

/-- The turned equation is an equation of the change. -/
theorem isEquation_turnEquation (j : ZMod 3) :
    IsEquation 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) {x | turnEquation j x = 0} (turnEquation j) where
  contMDiff := (contDiff_turnEquation j).contMDiff
  eq_zero_iff _ := Iff.rfl
  surjective x hx := by
    rw [mfderiv_eq_fderiv]
    exact surjective_fderiv_turnEquation j hx

/-- Equations of the pictures which agree near the unit sphere and outside. -/
private theorem exists_still : ∃ f : ZMod 3 → EuclideanSpace ℝ (Fin 3) → ℂ,
    (∀ j, IsEquation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) {q | turnEquation j (0, q) = 0} (f j)) ∧
      ∀ j k q, 15 / 16 ≤ ‖q‖ ^ 2 →
        IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (f j) (f k) q := by
  have h1 (j : ZMod 3) {q : EuclideanSpace ℝ (Fin 3)} (hq : 7 / 8 < ‖q‖ ^ 2) :
      turnEquation 2 (0, q) = 0 ↔ turnEquation j (0, q) = 0 :=
    (turnEquation_eq_zero_iff_ray 2 (x := (0, q)) hq.le).trans
      (turnEquation_eq_zero_iff_ray j (x := (0, q)) hq.le).symm
  have h2 (j : ZMod 3) : IsEquationSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {q | turnEquation j (0, q) = 0} (fun _ : Unit => {q | 7 / 8 < ‖q‖ ^ 2})
      fun _ q => turnEquation 2 (0, q) :=
    { isOpen := fun _ => isOpen_lt continuous_const (by fun_prop)
      contMDiffOn := fun _ => (isEquation_first 2).contMDiff.contMDiffOn
      eq_zero_iff := fun hq => h1 j hq
      surjective := fun hq hq' => (isEquation_first 2).surjective _ ((h1 j hq).2 hq')
      isConformalAt := fun _ _ => .refl _ _ }
  have h3 {q : EuclideanSpace ℝ (Fin 3)} (hq : 15 / 16 ≤ ‖q‖ ^ 2) : 7 / 8 < ‖q‖ ^ 2 := by linarith
  choose f hf hf' using fun j => (isEquation_first j).exists_isConformalAt
    (C := {q | 15 / 16 ≤ ‖q‖ ^ 2}) (isClosed_le continuous_const (by fun_prop)) (h2 j)
    fun q hq => mem_iUnion.2 ⟨(), h3 hq.2⟩
  exact ⟨f, hf, fun j k q hq => (hf' j () q ⟨h3 hq, hq⟩).trans (hf' k () q ⟨h3 hq, hq⟩).symm⟩

private theorem surjective_comp_snd {S : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IsEquation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) S f)
    {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : x.2 ∈ S) :
    Surjective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) (f ∘ Prod.snd) x) := fun c => by
  obtain ⟨v, hv⟩ := hf.surjective x.2 hx c
  have h1 := (hf.contMDiff.contDiff.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd
  refine ⟨(0, v), ?_⟩
  rw [mfderiv_eq_fderiv] at hv ⊢
  exact (congrArg (fun L => L (0, v)) h1.fderiv).trans hv

/-- The changes begin and end with the pictures. -/
private theorem turnEquation_eq_zero_iff (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} :
    (x.1 ≤ 1 / 8 → (turnEquation j (0, x.2) = 0 ↔ turnEquation j x = 0)) ∧
      (7 / 8 ≤ x.1 → (turnEquation (j - 1) (0, x.2) = 0 ↔ turnEquation j x = 0)) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [turnEquation, turnEquation, ballEquation_of_le hx]
  · have h1 : Knot.thirdTurn.symm ((Knot.saddleTurn j).symm x.2) =
        (Knot.saddleTurn (j - 1)).symm x.2 := by
      apply (Knot.saddleTurn (j - 1)).injective
      rw [← saddleTurn_thirdTurn]
      simp
    rw [turnEquation, turnEquation, ballEquation_of_ge hx, h1]

/-- **Equations of the pictures and of their changes** exist. -/
theorem nonempty_saddleEquations : Nonempty SaddleEquations := by
  obtain ⟨f, hf, hf'⟩ := exists_still
  -- where nothing changes
  let W : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {x | 15 / 16 < ‖x.2‖ ^ 2}
  let U : Fin 2 → Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    ![{x | x.1 < 1 / 8} ∪ W, {x | 7 / 8 < x.1} ∪ W]
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have h0 (j k : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 15 / 16 < ‖x.2‖ ^ 2) :
      turnEquation k (0, x.2) = 0 ↔ turnEquation j x = 0 := by
    have h1 : 7 / 8 ≤ ‖x.2‖ ^ 2 := by linarith
    exact (turnEquation_eq_zero_iff_ray k (x := (0, x.2)) h1).trans
      (turnEquation_eq_zero_iff_ray j h1).symm
  have h1 (j : ZMod 3) : ∀ k : Fin 2, ∀ x ∈ U k,
      turnEquation (j - (k : ℕ)) (0, x.2) = 0 ↔ turnEquation j x = 0 := by
    refine Fin.forall_fin_two.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [Fin.val_zero, Nat.cast_zero, sub_zero]
      exact hx.elim (fun hx => (turnEquation_eq_zero_iff j).1 hx.le) (h0 j j)
    · rw [Fin.val_one, Nat.cast_one]
      exact hx.elim (fun hx => (turnEquation_eq_zero_iff j).2 hx.le) (h0 j (j - 1))
  have h2 (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 15 / 16 < ‖x.2‖ ^ 2)
      (k l : Fin 2) : IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (f (j - (k : ℕ)) ∘ Prod.snd) (f (j - (l : ℕ)) ∘ Prod.snd) x :=
    (hf' _ _ _ hx.le).comp contDiff_snd.contMDiff
  have h3 (j : ZMod 3) : IsEquationSystem 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      {x | turnEquation j x = 0} U fun k => f (j - (k : ℕ)) ∘ Prod.snd :=
    { isOpen := Fin.forall_fin_two.2 ⟨(isOpen_lt continuous_fst continuous_const).union hW,
        (isOpen_lt continuous_const continuous_fst).union hW⟩
      contMDiffOn := fun k => ((hf _).contMDiff.comp contDiff_snd.contMDiff).contMDiffOn
      eq_zero_iff := fun {k x} hx => ((hf _).eq_zero_iff x.2).trans (h1 j k x hx)
      surjective := fun {k x} hx hx' => surjective_comp_snd (hf _) ((h1 j k x hx).2 hx')
      isConformalAt := fun {k l x} => by
        have h3 : x.1 < 1 / 8 → ¬7 / 8 < x.1 := fun h h' => by linarith
        fin_cases k <;> fin_cases l
        · exact fun _ _ => .refl _ _
        · rintro (hx | hx) (hx' | hx')
          exacts [(h3 hx hx').elim, h2 j hx' _ _, h2 j hx _ _, h2 j hx _ _]
        · rintro (hx | hx) (hx' | hx')
          exacts [(h3 hx' hx).elim, h2 j hx' _ _, h2 j hx _ _, h2 j hx _ _]
        · exact fun _ _ => .refl _ _ }
  have h4 {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 1 ≤ ‖x.2‖) : 15 / 16 < ‖x.2‖ ^ 2 := by nlinarith
  have h5 {t : ℝ} (ht : t ≤ 0) : t < 1 / 8 := by linarith
  have h6 {t : ℝ} (ht : 1 ≤ t) : 7 / 8 < t := by linarith
  choose m hm hm' using fun j => (isEquation_turnEquation j).exists_isConformalAt
    (C := {x | x.1 ≤ 0} ∪ ({x | 1 ≤ x.1} ∪ {x | 1 ≤ ‖x.2‖}))
    ((isClosed_le continuous_fst continuous_const).union ((isClosed_le continuous_const
      continuous_fst).union (isClosed_le continuous_const continuous_snd.norm))) (h3 j) (by
        rintro x ⟨-, hx | hx | hx⟩
        exacts [mem_iUnion.2 ⟨0, .inl (h5 hx)⟩, mem_iUnion.2 ⟨1, .inl (h6 hx)⟩,
          mem_iUnion.2 ⟨0, .inr (h4 hx)⟩])
  exact ⟨{
    still := f
    moving := m
    isEquation_still := hf
    isEquation_moving := hm
    isConformalAt_still := fun j k q hq => hf' j k q (by nlinarith)
    isConformalAt_early := fun j x hx => by
      have h7 := hm' j 0 x ⟨hx.imp h5 h4, hx.imp_right .inr⟩
      rwa [Fin.val_zero, Nat.cast_zero, sub_zero] at h7
    isConformalAt_late := fun j x hx => by
      have h7 := hm' j 1 x ⟨hx.imp h6 h4, .inr hx⟩
      rwa [Fin.val_one, Nat.cast_one] at h7 }⟩

end FurtherProofs.SingularCube
