/-
Turns of maps to the circle between vertices on the two sides of a growing neck.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.CoreTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.NeckTurns

/-!
# Turns across a neck

Maps `f n` of the disc converge to `U` in the open disc off finitely many points and, read from the
upper end of a neck, maps `g n` converge so to `U'`.  Then at a vertex of the one part and a vertex
of the other the differences of the angles from those of the limits, after the increases along the
chains of discs, differ by what the angles of the limits and the discs in the neck add.

## Main results

* `FloerAnalysis.Bubble.HasNeckTurns.eventually_cross_eq`: the relation between the vertices.
-/

open Complex Filter Set Metric Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

open _root_.FloerAnalysis _root_.FloerAnalysis.Bubble
open FurtherProofs.RationalSurgery

variable {X : Type*} [TopologicalSpace X] {κ : Type*} {h : κ → C(X, Circle)} {H : ℕ → ℝ}
  {f g : ℕ → C(closedBall (0 : ℂ) 1, X)} {U U' : C(closedBall (0 : ℂ) 1, X)}
  {r r' rg : ℂ} {σ σ' : ℝ} {m m' l : ℕ} {v : Fin m → C(closedBall (0 : ℂ) 1, X)}
  {v' : Fin m' → C(closedBall (0 : ℂ) 1, X)} {w : Fin l → C(closedBall (0 : ℂ) 1, X)}
  {p : Fin (m + 1) → X} {p' : Fin (m' + 1) → X} {q : Fin (l + 1) → X} {F F' : Set ℂ}

/-- **Across the neck.**  For angles of `f n` and `g n` that agree on the neck, the difference at a
vertex of the first part less the increases along its chain, plus the angle of `U` at the neck and
the increases along the neck, is eventually that at a vertex of the second part plus the angle of
`U'` at the neck. -/
theorem HasNeckTurns.eventually_cross_eq [CompactSpace X] {W : Type*} [MetricSpace W] {e : X → W}
    (he : IsEmbedding e) [Finite κ] (hn : HasNeckTurns h H f (U StripPath.topPoint) w)
    (hv : HasEndTurns h r σ f v) (hv' : HasEndTurns h r' σ' g v')
    (hr : ‖r‖ = 1) (hr' : ‖r'‖ = 1) (hrg : ‖rg‖ = 1) (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1)
    (hp : ∀ j, v j StripPath.bottomPoint = p j.castSucc ∧ v j StripPath.topPoint = p j.succ)
    (hp' : ∀ j, v' j StripPath.bottomPoint = p' j.castSucc ∧ v' j StripPath.topPoint = p' j.succ)
    (hq : ∀ j, w j StripPath.bottomPoint = q j.castSucc ∧ w j StripPath.topPoint = q j.succ)
    (hq₀ : q 0 = U StripPath.topPoint)
    (hq₁ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = rg * -I → q (Fin.last l) = U' V)
    (hV : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) →
      σ = 1 ∧ U V = p 0 ∧ (∀ n, f n V = p (Fin.last m)) ∨
        σ = -1 ∧ U V = p (Fin.last m) ∧ ∀ n, f n V = p 0)
    (hV' : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r' * (σ' * I) →
      σ' = 1 ∧ U' V = p' 0 ∧ (∀ n, g n V = p' (Fin.last m')) ∨
        σ' = -1 ∧ U' V = p' (Fin.last m') ∧ ∀ n, g n V = p' 0)
    (hF : F.Finite) (hF' : F'.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (diskExtension (f n) z))
      (fun z => e (diskExtension U z)) atTop (ball 0 1 \ F))
    (hlim' : TendstoLocallyUniformlyOn (fun n z => e (diskExtension (g n) z))
      (fun z => e (diskExtension U' z)) atTop (ball 0 1 \ F')) (i : κ) :
    ∀ᶠ n in atTop, ∀ Θ Θg ΘU ΘU' : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = h i (f n z)) → (∀ z, Circle.exp (Θg z) = h i (g n z)) →
      (∀ (z z' : closedBall (0 : ℂ) 1), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        (z : ℂ) = discChart 1 (s + (t : ℝ) * I) →
        (z' : ℂ) = discChart rg (s + (t - H n : ℝ) * I) → Θ z = Θg z') →
      (∀ z, Circle.exp (ΘU z) = h i (U z)) → (∀ z, Circle.exp (ΘU' z) = h i (U' z)) →
      ∀ Θ₁ : Fin m → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θ₁ j z) = h i (v j z)) →
      ∀ Θ₂ : Fin m' → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θ₂ j z) = h i (v' j z)) →
      ∀ Θw : Fin l → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θw j z) = h i (w j z)) →
      ∀ V V' N : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → (V' : ℂ) = r' * (σ' * I) →
        (N : ℂ) = rg * -I →
        Θ V - ΘU V - σ * ∑ j, (Θ₁ j StripPath.topPoint - Θ₁ j StripPath.bottomPoint) +
            ΘU StripPath.topPoint +
            ∑ j, (Θw j StripPath.topPoint - Θw j StripPath.bottomPoint) =
          Θg V' - ΘU' V' - σ' * ∑ j, (Θ₂ j StripPath.topPoint - Θ₂ j StripPath.bottomPoint) +
            ΘU' N := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨L, hL⟩ := exists_angle_closedBall ((h i).comp U)
  obtain ⟨L', hL'⟩ := exists_angle_closedBall ((h i).comp U')
  obtain ⟨R₀, hR₀⟩ := hn
  -- points far out in the middle of the neck, seen from the two parts
  obtain ⟨R, hR, ⟨a', ha', haF', haL'⟩, ⟨b', hb', hbF', hbL'⟩⟩ := ((eventually_ge_atTop R₀).and
    ((eventually_exists_far_point L (r := 1) (σ := 1) norm_one (Or.inl rfl) hF).and
      (eventually_exists_far_point L' (r := rg) (σ := -1) hrg (Or.inr rfl) hF'))).exists
  obtain ⟨a, ha, hna⟩ := hv.exists_deep_point (U := U) hr hσ hp hV hF i
  obtain ⟨b, hb, hnb⟩ := hv'.exists_deep_point (U := U') hr' hσ' hp' hV' hF' i
  filter_upwards [hna, hnb, hR₀ i R hR,
    eventually_abs_angle_sub_lt he (h := h) (tendsto_const_nhds (x := a))
      (tendsto_const_nhds (x := a')) ha haF' hF hlim i,
    eventually_abs_angle_sub_lt he (h := h) (tendsto_const_nhds (x := b))
      (tendsto_const_nhds (x := b')) hb hbF' hF' hlim' i]
    with n hka hkb hneck hstep hstep' Θ Θg ΘU ΘU' hΘ hΘg hglue hΘU hΘU' Θ₁ hΘ₁ Θ₂ hΘ₂ Θw hΘw
      V V' N hVV hVV' hN
  obtain ⟨k, hk, hka⟩ := hka Θ ΘU hΘ hΘU Θ₁ hΘ₁ V hVV
  obtain ⟨k', hk', hkb⟩ := hkb Θg ΘU' hΘg hΘU' Θ₂ hΘ₂ V' hVV'
  have hA := hstep Θ ΘU hΘ hΘU k (hka.trans (by linarith [Real.pi_pos]))
  have hB := hstep' Θg ΘU' hΘg hΘU' k' (hkb.trans (by linarith [Real.pi_pos]))
  have hA' := haL' StripPath.topPoint (by simp [StripPath.topPoint])
  have hB' := hbL' N (by simp [hN])
  have e₁ := sub_eq_sub_of_exp_eq ΘU.continuous L.continuous
    (fun z => (hΘU z).trans (hL z).symm) a' StripPath.topPoint
  have e₂ := sub_eq_sub_of_exp_eq ΘU'.continuous L'.continuous
    (fun z => (hΘU' z).trans (hL' z).symm) b' N
  let c : closedBall (0 : ℂ) 1 := ⟨discChart 1 (((1 / 2 : ℝ) : ℂ) + (H n - R : ℝ) * I),
    mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (by simp; norm_num))⟩
  have hc : Θ c = Θg b' := hglue c b' (1 / 2) ⟨by norm_num, by norm_num⟩ (H n - R) rfl
    (hb'.trans (by norm_num))
  -- the neck, from the lift at the end of the first part
  have hC := hneck Θ hΘ Θw hΘw a' c (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
    ⟨by norm_num, by norm_num⟩ (by simpa using ha') rfl
    (ΘU StripPath.topPoint + k * (2 * π))
    (by rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hΘU])
    (by
      rw [abs_lt] at hA hA' ⊢
      constructor <;> linarith)
  rw [hc] at hC
  -- both sides lift one value
  obtain ⟨C, -, hCe, -, hlast⟩ := exists_gap_lifts (z := fun j => h i (q j))
    (fun j => by rw [hΘw, (hq j).1]) (fun j => by rw [hΘw, (hq j).2])
    (L := ΘU StripPath.topPoint + k * (2 * π))
    (by rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hΘU, hq₀])
  have hend : ΘU StripPath.topPoint + k * (2 * π) +
      ∑ j, (Θw j StripPath.topPoint - Θw j StripPath.bottomPoint) = ΘU' N + k' * (2 * π) := by
    refine eq_of_exp_eq_of_abs_sub_lt ?_ ?_
    · rw [← hlast, hCe, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hΘU', hq₁ N hN]
    · rw [abs_lt] at hB hB' hC ⊢
      constructor <;> linarith
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Bubble
