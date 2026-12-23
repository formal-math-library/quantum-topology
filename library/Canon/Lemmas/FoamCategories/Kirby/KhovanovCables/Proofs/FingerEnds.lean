/-
Fingers that have closed up to a pair of parallels.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Storeys
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerFamily

/-!
# Fingers that have closed up

A finger of constant positive half width round the core of a component consists of two parallels, so
the link is a cable with a pair of parallels more.

## Main results

* `FoamCat.KirbyColour.IsFinger.isLevelLink_of_pos`.
-/

open scoped Manifold
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} {m : Fin n → ℕ} {D : Set Q}
  {i : Fin n} {y : Q → Parallel m → ℝ} {V : Q × ℝ → ℝ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Where `V` is the square of a positive number `r` the link is the cable with two parallels more,
at the places `-tan r` and `tan r`. -/
theorem IsFinger.isLevelLink_of_pos (h : IsFinger D i y V) (T : Knot.Tube L) {q : Q} (hq : q ∈ D)
    {r : ℝ} (hr : 0 < r) (hV : ∀ θ, V (q, θ) = r ^ 2) {j : ℕ} (hj : j ≤ m i)
    (hside : ∀ l : Fin (m i), if (l : ℕ) < j then y q ⟨i, l⟩ < 0 else 0 < y q ⟨i, l⟩)
    {x : Parallel (addPair m i) → ℝ} (hx : ArePlaces x) (hxy : ∀ a, x (newParallel i j a) = y q a)
    (hxr : ∀ b, x (pairParallel hj b) = if b then Real.tan r else -Real.tan r) :
    (h.family T).IsLevelLink q ⟨_, placedCable T hx⟩ := by
  have hr2 : r < Real.pi / 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (hV 0 ▸ h.lt q hq 0)
  have ht : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr hr2
  have hat : Real.arctan (Real.tan r) = r := Real.arctan_tan (by linarith) hr2
  have harc : ∀ s, Real.arctan s ^ 2 = r ^ 2 ↔
      ∃ b : Bool, s = if b then Real.tan r else -Real.tan r := fun s => by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (e | e)
      · exact ⟨true, by rw [if_pos rfl, ← e, Real.tan_arctan]⟩
      · exact ⟨false, by rw [if_neg (by simp), ← Real.tan_neg, ← e, Real.tan_arctan]⟩
    · rintro ⟨b, rfl⟩
      cases b <;> simp [hat, Real.arctan_neg]
  refine h.isRibbonFamily.isTubeFamily.isLevelLink T (isZeroLink_placedCable T h.contDiff_fingerFun
    hx (fun c θ s => ?_) fun a θ => ?_)
  · rw [fingerFun_eq_zero_iff, hV, harc]
    constructor
    · rintro (⟨l, rfl⟩ | ⟨rfl, b, rfl⟩)
      · exact ⟨(newParallel i j ⟨c, l⟩).2, (hxy ⟨c, l⟩).symm⟩
      · exact ⟨(pairParallel hj b).2, (hxr b).symm⟩
    · rintro ⟨l, rfl⟩
      rcases exists_old_or_pair hj ⟨c, l⟩ with ⟨⟨c', l'⟩, e⟩ | ⟨b, e⟩
      · obtain rfl : c' = c := congrArg Sigma.fst e
        exact .inl ⟨l', e ▸ hxy ⟨c', l'⟩⟩
      · exact .inr ⟨(congrArg Sigma.fst e).symm, b, e ▸ hxr b⟩
  · rcases exists_old_or_pair hj a with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hxy, show parallelSign (newParallel i j b).2 = parallelSign b.2 from
        parallelSign_newNumber i j b]
      exact h.parallelSign_mul_fderiv_pos hq θ b.2
    · have hl : ∀ l, Real.tan r < |y q ⟨i, l⟩| := fun l => by
        by_contra! hle
        obtain ⟨h1, h2⟩ := abs_le.1 hle
        have h3 := Real.arctan_strictMono.monotone h1
        have h4 := Real.arctan_strictMono.monotone h2
        rw [Real.arctan_neg, hat] at h3
        rw [hat] at h4
        exact (h.apart q hq 0 l).not_ge (hV 0 ▸ sq_le_sq' h3 h4)
      have hs : ∀ s, |s| ≤ Real.tan r → parallelSign j * placeFun (fun l => y q ⟨i, l⟩) s < 0 :=
        fun s hs => parallelSign_mul_placeFun_neg hj (fun l hlj => by
          have h1 := hside l
          rw [if_pos hlj] at h1
          linarith [hl l, abs_of_neg h1, neg_abs_le s]) fun l hlj => by
          have h1 := hside l
          rw [if_neg hlj.not_gt] at h1
          linarith [hl l, abs_of_pos h1, le_abs_self s]
      have e := h.fderiv_finger (((harc _).2 ⟨b, rfl⟩).trans (hV θ).symm) (0, 0, 1)
      rw [show ((0, 0) : Q × ℝ) = 0 from rfl, map_zero, sub_zero, mul_one] at e
      rw [hxr, pairParallel_val, show (pairParallel hj b).1 = i from rfl, e, ← mul_assoc]
      cases b
      · refine mul_pos_of_neg_of_neg (hs _ (by simp [abs_of_pos ht])) (div_neg_of_neg_of_pos ?_
          (by positivity))
        simp [Real.arctan_neg, hat, hr]
      · refine mul_pos ?_ (div_pos ?_ (by positivity))
        · simpa [parallelSign, pow_succ] using hs _ (abs_of_pos ht).le
        · simp [hat, hr]

end FoamCat.KirbyColour

end
