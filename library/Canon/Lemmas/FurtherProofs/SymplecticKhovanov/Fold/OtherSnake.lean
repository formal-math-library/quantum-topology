import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.FloerShift
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Snake

/-!
# The other snake

A small arc on the left of a point and one on its right cancel too: half a turn of the three points
exchanges the two sides.

## Main result

* `SeidelSmith.sameMarked_snake_symm`
-/

open EmbeddedKahler Function SymplecticKhovanov Braid KhovanovStudies.SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

/-- An integer may be added to the grading of a submanifold. -/
theorem _root_.EmbeddedKahler.IsGradedLagrangian.add_int {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y L : Set E} {θ : E → ℝ}
    (h : IsGradedLagrangian Y η L θ) (m : ℤ) : IsGradedLagrangian Y η L fun y => θ y + m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, isGrading_add_intCast h.2.2.2.2 m⟩

/-- An integer may be added to both gradings of a regular pair. -/
theorem IsPairOf.add_int {T E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d n : ℕ}
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y A B : Set E} {a b : E → ℝ} {v : E → T} {P : MarkedPair T}
    (h : IsPairOf n η Y A a B b v P) (m : ℤ) :
    IsPairOf n η Y A (fun y => a y + m) B (fun y => b y + m) v P := by
  obtain ⟨hY, hB, h⟩ := h
  refine .mk (b' := fun y => _ + m) hY ?_ { h with
    hasMaslovDegree := fun x h₀ h₁ => ?_
    isGradedLagrangian_fst := h.isGradedLagrangian_fst.add_int m
    isGradedLagrangian_snd := h.isGradedLagrangian_snd.add_int m }
  · obtain ⟨f, θ, hf, h0, h1, h2⟩ := hB
    exact ⟨f, fun y r => θ y r + m, ⟨hf.toIsExactPath, hf.continuousOn.add continuousOn_const,
      fun y hy r hr => by
        rw [exp_two_pi_add_intCast]
        exact hf.hasSquaredPhase y hy r hr⟩, fun y hy => congrArg (· + _) (h0 y hy), h1,
      fun y hy => congrArg (· + _) (h2 y hy)⟩
  · have := h.hasMaslovDegree x h₀ h₁
    simpa only [HasMaslovDegree, add_sub_add_right_eq_sub] using this

variable {n : ℕ} {A B : GradedSubmanifold n} {L M : GradedSubmanifold (n + 1)} {i : ℕ}

/-- An integer may be added to the gradings of both submanifolds. -/
theorem sameMarked_shift (hn : 1 ≤ n) (A B : GradedSubmanifold n) (m : ℤ) :
    SameMarked A B (A.shift m) (B.shift m) id 0 := fun P P' hP hP' =>
  sameMarked_of_carries hn (carries_one (A.shift m)) (carries_one (B.shift m)) P P'
    (by rw [map_one]; exact hP.add_int m) hP'

/-- Half a turn of the three points of a snake. -/
theorem snakeValue_comp_turn (hi : i < 2 * n) (v : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ) :
    snakeValue ⟨i, hi⟩ v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 2, by omega⟩ = snakeValue ⟨i, hi⟩ v := by
  funext k
  have h : (Equiv.swap (⟨i, by omega⟩ : Fin (2 * (n + 1))) ⟨i + 2, by omega⟩ k).val =
      if k.val = i then i + 2 else if k.val = i + 2 then i else k.val := by
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl
  unfold snakeValue
  simp only [comp_apply, h]
  split_ifs <;> first
    | rfl
    | omega

/-- **The other snake.**  A small arc on the left of a point and one on its right cancel. -/
theorem sameMarked_snake_symm (hi : i < 2 * n) (h : IsArc i A L) (h' : IsArc (i + 1) B M) :
    SameMarked A B L M (snakeValue ⟨i, hi⟩) 1 := by
  have hn : 1 ≤ n := by omega
  obtain ⟨L', hL⟩ := exists_isArc hn (show i + 1 ≤ 2 * n by omega) A
  obtain ⟨M', hM⟩ := exists_isArc hn hi.le B
  let s : Bool → BraidGroup (2 * (n + 1)) := fun b => BraidGroup.σ ⟨if b then i else i + 1, by
    split_ifs <;> omega⟩
  have h1 : Carries (s true * s false * s true) L (L'.shift (-1)) :=
    (h.carries_turn hn hi.le).mul ((h.carries_pass hn hi hL true).shift (-1))
  have h2 : Carries (s true * s false * s true) M (M'.shift (-1)) := by
    have h3 := (h'.carries_turn hn (by omega)).mul
      ((hM.carries_pass hn hi h' false).inv.shift (-1))
    rw [← map_inv, FreeGroup.inv_mk] at h3
    rw [show s true * s false * s true = s false * s true * s false from
      BraidGroup.σ_braid (by simp)]
    exact h3
  have h3 : BraidGroup.toPerm (2 * (n + 1)) (s true * s false * s true) =
      Equiv.swap ⟨i, by omega⟩ ⟨i + 2, by omega⟩ := by
    have h4 : ∀ a b c : Fin (2 * (n + 1)), c ≠ b → c ≠ a →
        Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := fun a b c hb ha => by
      rw [Equiv.swap_comm a b, Equiv.swap_comm b c, Equiv.swap_mul_swap_mul_swap hb ha]
    rw [map_mul, map_mul, BraidGroup.toPerm_σ_eq_swap, BraidGroup.toPerm_σ_eq_swap]
    exact h4 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (by simp) (by simp)
  convert ((sameMarked_shift hn A B (-1)).trans hn (sameMarked_snake hi (hL.shift (-1))
    (hM.shift (-1))) (contDiff_snakeValue _) fun v hv => snakeValue_mem hv).trans (by omega)
      (sameMarked_of_carries (by omega) h1 h2).symm (contDiff_comp_perm _) (mapsTo_comp_perm _)
        using 1
  · funext v
    rw [h3]
    exact (snakeValue_comp_turn hi v).symm
  · norm_num

end SeidelSmith
