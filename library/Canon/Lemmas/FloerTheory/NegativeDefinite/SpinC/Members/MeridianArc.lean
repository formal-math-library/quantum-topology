/-
The arc of a lower circle from the meridian across the annulus of a push.
-/
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Push

/-!
# Lower circles across the annulus

In the strip where the slope of the lower circles over the meridian coordinate is bounded, that
coordinate is strictly monotone along a circle.  As the circle is periodic it leaves the strip, so
from a crossing with the meridian one of its arcs runs in the strip to the other side of the
annulus, and has there continuous coordinates.

## Main result

* `FloerTheory.NegativeDefinite.exists_meridian_arc`: the arc and its coordinates.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Winding
open scoped Manifold ContDiff Real

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {t : ℕ}
  {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- **The arc across the annulus.**  From a crossing with the meridian a lower circle runs, on the
side `θ₂` of its parameter and within one turn, with continuous coordinates to the line `u = 2 w`,
and leaves the meridian in that direction with growing first coordinate. -/
theorem exists_meridian_arc (h : IsPush F a w) (k : Fin (t + 1)) {α v₀ : ℝ}
    (e₀ : F.lower k (Circle.exp α) = F.torus (0, v₀)) :
    ∃ (θ₂ : ℝ) (q : ℝ → ℝ × ℝ), |θ₂ - α| < 2 * π ∧ ContinuousOn q (uIcc α θ₂) ∧ q α = (0, v₀) ∧
      (q θ₂).1 = 2 * w ∧
      (∀ θ ∈ uIcc α θ₂, (q θ).1 ∈ Icc (0 : ℝ) (2 * w) ∧
        F.lower k (Circle.exp θ) = F.torus (q θ) ∧ (θ ≠ α → 0 < (q θ).1)) ∧
      ∃ (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), Q α = (0, v₀) ∧ HasDerivAt Q v α ∧
        (fun θ => F.lower k (Circle.exp θ)) =ᶠ[𝓝 α] F.torus ∘ Q ∧ 0 < v.1 * (θ₂ - α) := by
  classical
  obtain ⟨L, hslope, -⟩ := h.steep
  have hw := h.pos
  have hle := h.le_radius
  have hR := F.radius_lt
  set R := F.radius
  set c : ℝ → S := fun θ => F.lower k (Circle.exp θ) with hc
  have hcc : Continuous c :=
    (((F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp).continuous)
  have hcr : ∀ x : ℝ × ℝ, |x.1| < R → x ∈ cross R := fun x hx =>
    mem_cross.2 (Or.inl ⟨0, by simpa using hx⟩)
  have huniq : ∀ x y : ℝ × ℝ, |x.1| < R → |y.1| < R → F.torus x = F.torus y →
      x.1 = y.1 ∧ Circle.exp (2 * π * x.2) = Circle.exp (2 * π * y.2) := fun x y hx hy e => by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective x (hcr x hx) y (hcr y hy) e
    have h1 : |(m : ℝ)| < 1 := by
      rw [← hm]
      refine (abs_sub _ _).trans_lt ?_
      linarith
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |m| < 1), Int.cast_zero, sub_eq_zero] at hm
    refine ⟨hm, Circle.exp_eq_exp.2 ⟨n, ?_⟩⟩
    linear_combination (2 * π) * hn
  -- the two coordinates as functions of the parameter
  set P : ℝ → Prop := fun θ => ∃ x : ℝ × ℝ, |x.1| < R ∧ c θ = F.torus x with hP
  set uf : ℝ → ℝ := fun θ => if hθ : P θ then hθ.choose.1 else 0 with huf
  set zf : ℝ → Circle := fun θ => if hθ : P θ then Circle.exp (2 * π * hθ.choose.2) else 1 with hzf
  have hval : ∀ θ x, |x.1| < R → c θ = F.torus x →
      uf θ = x.1 ∧ zf θ = Circle.exp (2 * π * x.2) := fun θ x hx e => by
    have hθ : P θ := ⟨x, hx, e⟩
    obtain ⟨e₁, e₂⟩ := huniq _ x hθ.choose_spec.1 hx (hθ.choose_spec.2.symm.trans e)
    simp only [huf, hzf, dif_pos hθ]
    exact ⟨e₁, e₂⟩
  set A : Set ℝ := {θ | ∃ x : ℝ × ℝ, |x.1| ≤ 3 * w ∧ c θ = F.torus x} with hA
  have hA3 : ∀ θ ∈ A, |uf θ| ≤ 3 * w := fun θ ⟨x, hx, e⟩ => by
    rw [(hval θ x (by linarith) e).1]
    exact hx
  -- in the strip the first coordinate has a nonzero derivative
  have hder : ∀ θ ∈ A, ContinuousAt zf θ ∧ (∃ d, d ≠ 0 ∧ HasDerivAt uf d θ) ∧
      (|uf θ| < 3 * w → A ∈ 𝓝 θ) := by
    rintro θ ⟨x, hx, e⟩
    obtain ⟨Q, v, hQ, hv, hcQ, hv1, -⟩ := hslope k θ x hx e
    have hQ1 : HasDerivAt (fun φ => (Q φ).1) v.1 θ :=
      (hasFDerivAt_fst (p := Q θ)).comp_hasDerivAt θ hv
    have hev : ∀ᶠ φ in 𝓝 θ, |(Q φ).1| < R :=
      (continuous_abs.continuousAt.comp hQ1.continuousAt).eventually
        (eventually_lt_nhds (show |(Q θ).1| < R by rw [hQ]; linarith))
    have huQ : uf =ᶠ[𝓝 θ] fun φ => (Q φ).1 := by
      filter_upwards [hev, hcQ] with φ h1 h2 using (hval φ _ h1 h2).1
    refine ⟨?_, ⟨v.1, hv1, hQ1.congr_of_eventuallyEq huQ⟩, fun hlt => ?_⟩
    · refine (Circle.exp.continuous.continuousAt.comp
        ((continuous_snd.continuousAt.comp hv.continuousAt).const_mul
          (2 * π))).congr_of_eventuallyEq ?_
      filter_upwards [hev, hcQ] with φ h1 h2 using (hval φ _ h1 h2).2
    · have h3 : ∀ᶠ φ in 𝓝 θ, |(Q φ).1| < 3 * w :=
        (continuous_abs.continuousAt.comp hQ1.continuousAt).eventually
          (eventually_lt_nhds (show |(Q θ).1| < 3 * w from
            by rwa [show uf θ = (Q θ).1 from huQ.self_of_nhds] at hlt))
      filter_upwards [h3, hcQ] with φ h1 h2 using ⟨_, h1.le, h2⟩
  have hAc : IsClosed A := by
    have hK : IsCompact (F.torus '' (Icc (-(3 * w)) (3 * w) ×ˢ Icc (0 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun x hx =>
        (F.torus_isLocalDiffeomorphAt x (hcr x ((abs_le.2 hx.1).trans_lt
          (by linarith)))).contMDiffAt.continuousAt.continuousWithinAt
    convert hK.isClosed.preimage hcc using 1
    ext θ
    symm
    refine ⟨fun ⟨x, hx, e⟩ => ⟨x, abs_le.2 hx.1, e.symm⟩, fun ⟨x, hx, e⟩ =>
      ⟨(x.1, Int.fract x.2), ⟨abs_le.1 hx, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩⟩
    rw [e]
    exact F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-⌊x.2⌋, by rw [Int.fract]; push_cast; ring⟩
  -- the direction
  obtain ⟨Q, v, hQ, hv, hcQ, hv1, -⟩ := hslope k α (0, v₀) (by simpa using by linarith) e₀
  obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < v.1 * s := by
    rcases lt_or_gt_of_ne hv1 with h' | h'
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set g : ℝ → ℝ := fun τ => uf (α + s * τ) with hg
  set A' : Set ℝ := (fun τ => α + s * τ) ⁻¹' A with hA'
  have hlin : ∀ τ, HasDerivAt (fun τ => α + s * τ) s τ := fun τ => by
    simpa using ((hasDerivAt_id τ).const_mul s).const_add α
  have hgd : ∀ τ ∈ A', ∃ d, d ≠ 0 ∧ HasDerivAt g d τ := fun τ hτ => by
    obtain ⟨d, hd, hud⟩ := (hder _ hτ).2.1
    exact ⟨d * s, mul_ne_zero hd fun h0 => by simp [h0] at hs2,
      HasDerivAt.comp (h₂ := uf) τ hud (hlin τ)⟩
  have h0A : (0 : ℝ) ∈ A' := ⟨(0, v₀), by simpa using by linarith, by simpa [hc] using e₀⟩
  have hg0 : g 0 = 0 := by
    simpa [hg] using (hval α (0, v₀) (by simpa using by linarith) e₀).1
  have hgd0 : deriv g 0 = v.1 * s := by
    have hQ1 : HasDerivAt (fun φ => (Q φ).1) v.1 α :=
      (hasFDerivAt_fst (p := Q α)).comp_hasDerivAt α hv
    have hev : ∀ᶠ φ in 𝓝 α, |(Q φ).1| < R :=
      (continuous_abs.continuousAt.comp hQ1.continuousAt).eventually
        (eventually_lt_nhds (show |(Q α).1| < R by rw [hQ]; simpa using by linarith))
    have huQ : uf =ᶠ[𝓝 α] fun φ => (Q φ).1 := by
      filter_upwards [hev, hcQ] with φ h1 h2 using (hval φ _ h1 h2).1
    exact ((hQ1.congr_of_eventuallyEq huQ).comp_of_eq 0 (hlin 0) (by simp)).deriv
  have hmono : ∀ τ, 0 ≤ τ → Icc 0 τ ⊆ A' → StrictMonoOn g (Icc 0 τ) := fun τ hτ hsub => by
    have hd : ∀ x ∈ Icc 0 τ, HasDerivWithinAt g (deriv g x) (Icc 0 τ) x := fun x hx => by
      obtain ⟨d, -, hd⟩ := hgd x (hsub hx)
      exact hd.differentiableAt.hasDerivAt.hasDerivWithinAt
    have hne : ∀ x ∈ Icc 0 τ, deriv g x ≠ 0 := fun x hx => by
      obtain ⟨d, hd0, hd⟩ := hgd x (hsub hx)
      exact hd.deriv.symm ▸ hd0
    have hpos : ∀ x ∈ Icc 0 τ, 0 < deriv g x := by
      rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc 0 τ) hd hne
        with hlt | hgt
      · exact absurd (hlt 0 (left_mem_Icc.2 hτ)) (hgd0 ▸ hsv.le).not_gt
      · exact hgt
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ) (fun x hx => (hd x hx).continuousWithinAt)
      fun x hx => hpos x (interior_subset hx)
  -- it leaves the strip
  set T₀ : Set ℝ := {τ ∈ Icc (0 : ℝ) (2 * π) | Icc 0 τ ⊆ A'} with hT₀
  have hne₀ : T₀.Nonempty :=
    ⟨0, left_mem_Icc.2 Real.two_pi_pos.le, fun x hx => le_antisymm hx.2 hx.1 ▸ h0A⟩
  have hbdd : BddAbove T₀ := ⟨2 * π, fun τ hτ => hτ.1.2⟩
  set T := sSup T₀ with hT
  have hTI : T ∈ Icc (0 : ℝ) (2 * π) :=
    ⟨le_csSup hbdd ⟨left_mem_Icc.2 Real.two_pi_pos.le, fun x hx => le_antisymm hx.2 hx.1 ▸ h0A⟩,
      csSup_le hne₀ fun τ hτ => hτ.1.2⟩
  have hA'c : IsClosed A' := hAc.preimage (by fun_prop)
  have hTsub : Icc 0 T ⊆ A' := by
    have hlt : Ico 0 T ⊆ A' := fun x hx => by
      obtain ⟨τ, hτ, hxτ⟩ := exists_lt_of_lt_csSup hne₀ hx.2
      exact hτ.2 ⟨hx.1, hxτ.le⟩
    rcases hTI.1.eq_or_lt with e | e
    · exact fun x hx => le_antisymm (e ▸ hx.2) hx.1 ▸ h0A
    · exact (closure_Ico e.ne).symm.subset.trans (closure_minimal hlt hA'c)
  have hgT : 3 * w ≤ g T := by
    by_contra hlt
    rw [not_le] at hlt
    have hT2 : T < 2 * π := lt_of_le_of_ne hTI.2 fun e => by
      have h1 := hmono _ Real.two_pi_pos.le (e ▸ hTsub) (left_mem_Icc.2 Real.two_pi_pos.le)
        (right_mem_Icc.2 Real.two_pi_pos.le) Real.two_pi_pos
      rw [hg0, hg] at h1
      dsimp only at h1
      have hper : c (α + s * (2 * π)) = c α := by
        rcases hs with rfl | rfl <;> simp [hc, Circle.exp_add, Circle.exp_neg]
      rw [(hval _ (0, v₀) (by simpa using by linarith) (hper.trans e₀)).1] at h1
      exact lt_irrefl _ h1
    have hge : g 0 ≤ g T := (hmono T hTI.1 hTsub).monotoneOn (left_mem_Icc.2 hTI.1)
      (right_mem_Icc.2 hTI.1) hTI.1
    rw [hg0] at hge
    have hnhds : A' ∈ 𝓝 T :=
      (hlin T).continuousAt.preimage_mem_nhds
        ((hder _ (hTsub (right_mem_Icc.2 hTI.1))).2.2 (by rw [abs_of_nonneg hge]; exact hlt))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    set T' := min (T + δ / 2) (2 * π)
    have hT' : T < T' := lt_min (by linarith) hT2
    refine hT'.not_ge (le_csSup hbdd ⟨⟨hTI.1.trans hT'.le, min_le_right _ _⟩, fun x hx => ?_⟩)
    rcases le_or_gt x T with hxT | hxT
    · exact hTsub ⟨hx.1, hxT⟩
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hx.2.trans (min_le_left (T + δ / 2) (2 * π))]
  have hgc : ∀ τ ∈ A', ContinuousAt g τ := fun τ hτ => by
    obtain ⟨d, -, hd⟩ := hgd τ hτ
    exact hd.continuousAt
  obtain ⟨τ₂, hτ₂, hgτ₂⟩ : ∃ τ ∈ Ioc 0 T, g τ = 2 * w := by
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc hTI.1
      (fun x hx => (hgc x (hTsub hx)).continuousWithinAt)
      (show 2 * w ∈ Icc (g 0) (g T) from ⟨by rw [hg0]; linarith, by linarith⟩)
    refine ⟨τ, ⟨lt_of_le_of_ne hτ.1 fun e' => ?_, hτ.2⟩, e⟩
    rw [← e', hg0] at e
    linarith
  set θ₂ := α + s * τ₂ with hθ₂
  have hback : ∀ θ ∈ uIcc α θ₂, s * (θ - α) ∈ Icc 0 τ₂ ∧ α + s * (s * (θ - α)) = θ :=
    fun θ hθ => by
    refine ⟨?_, by rw [← mul_assoc, hs2]; ring⟩
    rcases hs with rfl | rfl
    · rw [uIcc_of_le (by linarith [hτ₂.1])] at hθ
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · rw [uIcc_of_ge (by linarith [hτ₂.1])] at hθ
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hIA : ∀ θ ∈ uIcc α θ₂, θ ∈ A ∧ uf θ ∈ Icc (0 : ℝ) (2 * w) ∧ (θ ≠ α → 0 < uf θ) :=
    fun θ hθ => by
    obtain ⟨hτ, e⟩ := hback θ hθ
    have hsub := (Icc_subset_Icc_right hτ₂.2).trans hTsub
    have hm := hmono τ₂ hτ₂.1.le hsub
    refine ⟨e ▸ hsub hτ, ⟨e ▸ ?_, e ▸ ?_⟩, fun hne => e ▸ ?_⟩
    · exact hg0 ▸ hm.monotoneOn (left_mem_Icc.2 hτ₂.1.le) hτ hτ.1
    · exact hgτ₂ ▸ hm.monotoneOn hτ (right_mem_Icc.2 hτ₂.1.le) hτ.2
    · refine hg0 ▸ hm (left_mem_Icc.2 hτ₂.1.le) hτ (hτ.1.lt_of_ne fun h0 => hne ?_)
      rw [← h0, mul_zero, add_zero] at e
      exact e.symm
  -- the second coordinate lifts
  have hzc : Continuous fun θ : ℝ => zf (projIcc (min α θ₂) (max α θ₂) min_le_max θ : ℝ) :=
    continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (g := zf)
      (hder _ (hIA _ (projIcc (min α θ₂) (max α θ₂) min_le_max θ).2).1).1
      (continuous_subtype_val.comp continuous_projIcc).continuousAt
  obtain ⟨H, hH, hHe⟩ := exists_continuous_exp_eq hzc
  obtain ⟨n, hn⟩ : ∃ n : ℤ, H α = 2 * π * v₀ + n * (2 * π) := by
    refine Circle.exp_eq_exp.1 ((hHe α).trans ?_)
    rw [projIcc_of_mem _ left_mem_uIcc]
    exact (hval α (0, v₀) (by simpa using by linarith) e₀).2
  have hτπ : τ₂ < 2 * π := lt_of_le_of_ne (hτ₂.2.trans hTI.2) fun e => by
    have hper : c (α + s * (2 * π)) = c α := by
      rcases hs with rfl | rfl <;> simp [hc, Circle.exp_add, Circle.exp_neg]
    rw [e, hg] at hgτ₂
    dsimp only at hgτ₂
    rw [(hval _ (0, v₀) (by simpa using by linarith) (hper.trans e₀)).1] at hgτ₂
    linarith
  refine ⟨θ₂, fun θ => (uf θ, H θ / (2 * π) - n), ?_,
    ContinuousOn.prodMk (fun θ hθ => ?_) (by fun_prop), ?_, ?_, fun θ hθ => ?_, Q, v, hQ, hv, hcQ,
    ?_⟩
  · rw [hθ₂, add_sub_cancel_left, abs_mul]
    rcases hs with rfl | rfl <;> simpa [abs_of_pos hτ₂.1] using hτπ
  · obtain ⟨d, -, hd⟩ := (hder θ (hIA θ hθ).1).2.1
    exact hd.continuousAt.continuousWithinAt
  · refine Prod.ext ((hval α (0, v₀) (by simpa using by linarith) e₀).1) ?_
    dsimp only
    rw [hn]
    field_simp
    ring
  · exact hgτ₂
  · obtain ⟨⟨x, hx, e⟩, hu, hpos⟩ := hIA θ hθ
    obtain ⟨e₁, e₂⟩ := hval θ x (by linarith) e
    refine ⟨hu, e.trans ?_, hpos⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      ((hHe θ).trans ((congrArg zf (congrArg Subtype.val (projIcc_of_mem _ hθ))).trans e₂))
    refine F.torus_eq_of_sub ⟨0, by simp [e₁]⟩ ⟨n - m, ?_⟩
    dsimp only
    rw [hm]
    field_simp
    push_cast
    ring
  · rw [hθ₂, add_sub_cancel_left, ← mul_assoc]
    exact mul_pos hsv hτ₂.1

end FloerTheory.NegativeDefinite

end
