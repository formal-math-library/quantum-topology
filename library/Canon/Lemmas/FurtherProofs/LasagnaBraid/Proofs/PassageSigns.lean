/-
The signs of the crossings at a passage of a pair that runs alike.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.EventOrders

/-!
# Signs at a passage

When the two parallels of the pair run alike they cross a third parallel at a passage in one
sense: in a window the offsets do not change the sign of the slope.

## Main results

* `FurtherProofs.LasagnaBraid.planeDet_mul_pos_of_isPassage`: **one sense.**
-/

noncomputable section

open Lasagna.CableBraid
open Diagram (vertProj planeDet)

namespace FurtherProofs.LasagnaBraid

variable {m n : ℕ} {W : Winding m}

/-- In a window two parallels of one component that run alike cross a third in one sense. -/
theorem slope_mul_slope_pos {P : Parallels W n} {η σ γ : ℝ} (hP : P.IsSmall η σ γ)
    (hW : W.IsWindows η σ γ) {a b c : Fin n} (hc : P.comp b = P.comp a)
    (hd : P.sign b = P.sign a) {s t : ℝ}
    (h : W.NearMeet η (P.comp a) (P.comp c) (P.sign a * s) (P.sign c * t)) :
    0 < P.winding.slope a c s t * P.winding.slope b c s t := by
  obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := h
  have hq : P.sign a * P.sign c * (P.sign a * P.sign c) = 1 := by
    linear_combination P.sign c * P.sign c * P.sign_mul_self a + P.sign_mul_self c
  rw [P.slope_eq, P.slope_eq, hc, hd, mul_mul_mul_comm, hq, one_mul]
  have h1 := hP.deriv_lt a _ _ _ hm _ hs.le (P.comp c)
  have h2 := hP.deriv_lt b _ _ _ (hc ▸ hm) _ hs.le (P.comp c)
  have h3 := hP.deriv_lt c _ _ _ hm.symm _ ht.le (P.comp a)
  rw [← abs_mul] at h1 h2 h3
  obtain ⟨h1, h1'⟩ := abs_lt.1 h1
  obtain ⟨h2, h2'⟩ := abs_lt.1 h2
  obtain ⟨h3, h3'⟩ := abs_lt.1 h3
  rcases hW.slope _ _ _ _ hm _ _ hs.le ht.le with h | h
  · exact mul_pos (by linarith [h.1]) (by linarith [h.1])
  · exact mul_pos_of_neg_of_neg (by linarith [h.1]) (by linarith [h.1])

variable {X : Exchange W n} {S : X.Sweep} {η σ γ d : ℝ}

/-- **One sense.**  At a passage a pair that runs alike crosses the third parallel in one sense. -/
theorem planeDet_mul_pos_of_isPassage (h : S.IsFine η σ γ d) (hdir : X.dir X.fst = X.dir X.snd)
    {u : ℝ} {k : Fin n} {υ : ℝ} (hk : S.IsPassage η u k υ) :
    let v := fun a x => deriv (fun θ => vertProj ((S.winding u).curve a θ))
      ((S.state u).parallels.sign a * x)
    0 < planeDet (v X.fst (S.profile.movingEnd u)) (v k υ) *
      planeDet (v X.snd (S.profile.movingEnd u)) (v k υ) := by
  intro v
  set P := (S.state u).parallels
  set τ := S.profile.movingEnd u
  have h3 := Exchange.Sweep.isTripleTime h hk
  have hd : P.sign X.snd = P.sign X.fst := congrArg (fun z : ℤˣ => ((z : ℤ) : ℝ)) hdir.symm
  obtain ⟨hr₁, hf₁⟩ := Winding.vertProj_curve_eq_iff.1 (h3.eq₁₂.trans h3.eq₂₃)
  obtain ⟨hr₂, hf₂⟩ := Winding.vertProj_curve_eq_iff.1 h3.eq₂₃
  simp only [v]
  rw [Winding.planeDet_deriv hf₁ hr₁, Winding.planeDet_deriv hf₂ hr₂, mul_mul_mul_comm]
  refine mul_pos (mul_pos ((S.winding u).radius_pos _ _) ((S.winding u).radius_pos _ _)) ?_
  rw [hd]
  refine slope_mul_slope_pos (h.isSmall u) h.windows X.comp_snd hd ?_
  rw [P.sign_mul_sign_mul, P.sign_mul_sign_mul]
  exact hk.2.2

end FurtherProofs.LasagnaBraid

end
