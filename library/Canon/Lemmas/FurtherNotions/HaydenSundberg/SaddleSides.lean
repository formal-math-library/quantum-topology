/-
The sides of the window of a saddle stand still.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Canon.Lemmas.FurtherNotions.HaydenSundberg.SaddleAt

/-!
# The sides of the window of a saddle

The curve over the window of a saddle ends on the lower and the upper side of the square.  The link
goes on there outside the window, where the surface stands still, so these points do not move.

## Main results

* `FurtherNotions.HaydenSundberg.IsSaddleAt.side_eq`.
-/

open Diagram Filter Knot Set Topology
open Knot.SeifertAlgorithm (lift vertProj_lift lift_apply_two lift_vertProj)
open scoped Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

/-- An injective continuous function on an interval has no largest value inside. -/
theorem not_forall_le_of_injOn {f : ℝ → ℝ} {a η : ℝ} (hη : 0 < η)
    (hf : ContinuousOn f (Icc (a - η) (a + η))) (hi : InjOn f (Icc (a - η) (a + η))) :
    ¬∀ x ∈ Icc (a - η) (a + η), f x ≤ f a := by
  intro hm
  have ha : a ∈ Icc (a - η) (a + η) := ⟨by linarith, by linarith⟩
  rcases hf.strictMonoOn_of_injOn_Icc' (by linarith) hi with h | h
  · exact (h ha (right_mem_Icc.2 (by linarith)) (by linarith)).not_ge
      (hm _ (right_mem_Icc.2 (by linarith)))
  · exact (h (left_mem_Icc.2 (by linarith)) ha (by linarith)).not_ge
      (hm _ (left_mem_Icc.2 (by linarith)))

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {h τ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- On the lower and the upper side the curve has points at the time zero. -/
theorem IsSaddleAt.side_pos (hs : IsSaddleAt E e h τ γ) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    0 < γ δ 0 := by
  obtain ⟨hτ, -, -, -, -, hp⟩ := hs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ' : δ ∈ Icc (-1 : ℝ) 1 := by rcases hδ with rfl | rfl <;> norm_num
  rcases hp with hp | hp
  · exact (hp 0 h0).1 hτ δ hδ'
  · obtain ⟨q₁, q₂, h1, h12, h2, hq⟩ := (hp 0 h0).1 hτ
    refine (not_lt.1 fun h' => ?_).lt_of_ne fun h' => ?_
    · have := (hq δ hδ').1.1 h'
      rcases hδ with rfl | rfl <;> linarith [this.1, this.2]
    · rcases (hq δ hδ').2.1 h'.symm with rfl | rfl <;> rcases hδ with hδ | hδ <;> linarith

/-- **The points of the curve on the two sides do not move.** -/
theorem IsSaddleAt.side_eq (hs : IsSaddleAt E e h τ γ) {δ t : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (ht : t ∈ Icc (0 : ℝ) 1) : γ δ t = γ δ 0 := by
  have hpos := hs.side_pos hδ
  obtain ⟨-, -, hout, hin, hlt, -⟩ := hs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ' : δ ∈ Icc (-1 : ℝ) 1 := by rcases hδ with rfl | rfl <;> norm_num
  have he : Continuous e.symm := e.symm.toAffineMap.continuous_of_finiteDimensional
  have hbot : ∀ x, (x, (0 : ℝ)) ∈ E.carrier ↔ x ∈ F.link.carrier := fun x => by
    obtain ⟨ε, hε, hb⟩ := E.bottom'
    exact (hb 0 hε).1 x
  set z₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt (γ δ 0), δ] with hz₀
  have hz : z₀ ∈ unitSquare := by
    refine ⟨?_, abs_le.2 hδ'⟩
    show |Real.sqrt (γ δ 0)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (hlt 0 h0 δ hδ').le
  set x₀ := lift (e z₀) h with hx₀
  have hx : x₀ ∈ vertCylinder (e '' unitSquare) := ⟨z₀, hz, (vertProj_lift _ _).symm⟩
  have hsq : z₀ 0 ^ 2 = γ (z₀ 1) 0 := Real.sq_sqrt hpos.le
  -- the point moves on as soon as there are points of the link next to it outside the window
  suffices hfr : ∃ᶠ y in 𝓝 x₀, y ∈ F.link.carrier ∧ y ∉ vertCylinder (e '' unitSquare) by
    have hcl : (x₀, t) ∈ E.surface := by
      have hE : IsClosed E.surface := E.isCompact'.isClosed
      rw [← hE.closure_eq, mem_closure_iff_frequently]
      exact ((continuous_id.prodMk continuous_const).tendsto' x₀ (x₀, t) rfl).frequently
        (hfr.mono fun y hy => ⟨(hout t ht y hy.2).2 hy.1, ht⟩)
    obtain ⟨-, z, hz', hzt⟩ := (hin t ht x₀ hx).1 hcl.1
    obtain rfl : z = z₀ := e.injective (hz'.trans (vertProj_lift _ _))
    exact hzt.symm.trans hsq
  obtain ⟨i, θ₀, hθ₀⟩ := mem_iUnion.1 ((hbot x₀).1 ((hin 0 h0 x₀ hx).2
    ⟨lift_apply_two _ _, z₀, (vertProj_lift _ _).symm, hsq⟩))
  by_contra hnot
  rw [not_frequently] at hnot
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => e.symm (vertProj (F.link i θ))
  have hL : Continuous (F.link i) := (F.link.contMDiff i).continuous
  have hv : Continuous vertProj := by
    unfold vertProj
    fun_prop
  have hc : Continuous c := he.comp (hv.comp hL)
  have hc₀ : c θ₀ = z₀ := by simp only [c, hθ₀, hx₀, vertProj_lift, e.symm_apply_apply]
  have hmem : ∀ θ, F.link i θ ∈ vertCylinder (e '' unitSquare) →
      c θ ∈ unitSquare ∧ F.link i θ 2 = h ∧ c θ 0 ^ 2 = γ (c θ 1) 0 := by
    rintro θ hθ
    obtain ⟨hh, z, hz, hzγ⟩ := (hin 0 h0 _ hθ).1 ((hbot _).2 (mem_iUnion.2 ⟨i, θ, rfl⟩))
    obtain ⟨w, hw, hwθ⟩ := hθ
    have hcz : c θ = z := by simp only [c, ← hz, e.symm_apply_apply]
    have hcw : c θ = w := by simp only [c, ← hwθ, e.symm_apply_apply]
    exact ⟨hcw ▸ hw, hh, hcz ▸ hzγ⟩
  have hev : ∀ᶠ θ in 𝓝 θ₀, F.link i θ ∈ vertCylinder (e '' unitSquare) ∧ 0 < c θ 0 ∧
      |θ - θ₀| < 1 := by
    refine ((hθ₀ ▸ hL.tendsto θ₀).eventually hnot |>.mono fun θ hθ => not_not.1 fun h' =>
      hθ ⟨mem_iUnion.2 ⟨i, θ, rfl⟩, h'⟩).and (.and ?_ ?_)
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc).continuousAt.eventually
        (lt_mem_nhds ?_)
      show 0 < c θ₀ 0
      rw [hc₀]
      exact Real.sqrt_pos.2 hpos
    · exact (continuous_abs.comp (continuous_sub_right θ₀)).continuousAt.eventually
        (gt_mem_nhds (by simp))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hI : ∀ θ ∈ Icc (θ₀ - η / 2) (θ₀ + η / 2), θ ∈ Metric.ball θ₀ η := fun θ hθ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  refine not_forall_le_of_injOn (f := fun θ => δ * c θ 1) (a := θ₀) (half_pos hη)
    (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      hc)).continuousOn (fun θ hθ θ' hθ' he' => ?_) fun θ hθ => ?_
  · obtain ⟨h1, h2, h3⟩ := hball θ (hI θ hθ)
    obtain ⟨h1', h2', h3'⟩ := hball θ' (hI θ' hθ')
    obtain ⟨-, hh, hq⟩ := hmem θ h1
    obtain ⟨-, hh', hq'⟩ := hmem θ' h1'
    have e1 : c θ 1 = c θ' 1 := mul_left_cancel₀ (fun h' => by simp [h'] at hδ2) he'
    have e0 : c θ 0 = c θ' 0 := (sq_eq_sq₀ h2.le h2'.le).1 (by rw [hq, hq', e1])
    have ec : c θ = c θ' := by
      ext k
      fin_cases k
      · exact e0
      · exact e1
    have hLL : F.link i θ = F.link i θ' := by
      rw [← lift_vertProj (F.link i θ), ← lift_vertProj (F.link i θ'), hh, hh',
        e.symm.injective ec]
    obtain ⟨-, k, hk⟩ := F.link.injective hLL
    have hlt' : |(k : ℝ)| * (2 * Real.pi) < 2 := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk, show θ - θ' = (θ - θ₀) - (θ' - θ₀) by ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    have hk0 : k = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [Real.pi_pos, Real.two_le_pi]
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact hk
  · have h1 := (hmem θ (hball θ (hI θ hθ)).1).1.2
    show δ * c θ 1 ≤ δ * c θ₀ 1
    rw [hc₀, show z₀ 1 = δ from rfl, hδ2]
    rcases hδ with rfl | rfl <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]

end FurtherNotions.HaydenSundberg

end
