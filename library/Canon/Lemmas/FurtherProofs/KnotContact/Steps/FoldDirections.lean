/-
Coordinates for the directions near a degenerate chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.DirectedLines
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Elimination
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldForm
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.UnitChart

/-!
# The directions near a degenerate chord

When the difference of the support functions of two sheets of a family of cones has a simple fold,
the directions near the chord have coordinates in which it is `k x ± s ^ 2 / 2`.

## Main definitions

* `KnotContact.IsFoldChart`: such coordinates.

## Main results

* `KnotContact.IsSheet.hasFDerivAt_inner`: the derivative of the difference of two support
  functions.
* `KnotContact.exists_isFoldChart`: the coordinates.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {L : ℝ → Set Phase} {t₀ b ρ ϱ : ℝ} {x x' : Phase} {q q' : ℝ × Space → Space}

theorem IsSheet.contDiffAt (hq : IsSheet L t₀ x ρ q) {t : ℝ} (ht : t ∈ ball t₀ ρ) {p : Space}
    (hp : p ∈ ball x.2 ρ) : ContDiffAt ℝ ∞ q (t, p) :=
  hq.contDiffOn.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht, hp⟩)

theorem IsSheet.differentiableAt (hq : IsSheet L t₀ x ρ q) {t : ℝ} (ht : t ∈ ball t₀ ρ) {p : Space}
    (hp : p ∈ ball x.2 ρ) : DifferentiableAt ℝ (fun p => q (t, p)) p :=
  DifferentiableAt.comp (g := q) p ((hq.contDiffAt ht hp).differentiableAt (by simp)) (by fun_prop)

/-- The derivative of the difference of the support functions of two sheets. -/
theorem IsSheet.hasFDerivAt_inner (hq : IsSheet L t₀ x ρ q) (hq' : IsSheet L t₀ x' ρ q')
    (hx : x'.2 = x.2) {t : ℝ} (ht : t ∈ ball t₀ ρ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {E : X → Space} {E' : X →L[ℝ] Space} {u : X} (hE : HasFDerivAt E E' u)
    (hu : E u ∈ ball x.2 ρ) : HasFDerivAt (fun u => ⟪q' (t, E u) - q (t, E u), E u⟫)
      ((innerSL ℝ (q' (t, E u) - q (t, E u))).comp E') u := by
  have h1 : ∀ {x : Phase} {q : ℝ × Space → Space}, IsSheet L t₀ x ρ q → E u ∈ ball x.2 ρ →
      HasFDerivAt (fun u => q (t, E u)) ((fderiv ℝ (fun p => q (t, p)) (E u)).comp E') u :=
    fun hq hu => (hq.differentiableAt ht hu).hasFDerivAt.comp u hE
  refine (((h1 hq' (hx ▸ hu)).sub (h1 hq hu)).inner ℝ hE).congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  have h2 : ⟪fderiv ℝ (fun p => q' (t, p)) (E u) (E' w) - fderiv ℝ (fun p => q (t, p)) (E u) (E' w),
      E u⟫ = 0 := by
    rw [real_inner_comm, inner_sub_right, hq.inner_fderiv t ht _ hu,
      hq'.inner_fderiv t ht _ (hx ▸ hu), sub_zero]
  exact add_eq_left.2 h2

/-- Coordinates for the directions near a chord between the sheets `q` and `q'`, at the times `τ a`:
the difference of their support functions is `k a x + ε * s ^ 2 / 2`. -/
structure IsFoldChart (t₀ ρ ϱ : ℝ) (x : Phase) (q q' : ℝ × Space → Space) (τ : ℝ → ℝ)
    (E : ℝ × ℝ × ℝ → Space) (R : ℝ × ℝ → ℝ) (k : ℝ → ℝ → ℝ) (ε r δ : ℝ) : Prop where
  pos : 0 < δ
  radius_pos : 0 < r
  radius_lt : r < ϱ
  abs_eq_one : |ε| = 1
  contDiffOn_time : ContDiffOn ℝ ∞ τ (Ioo (-δ) δ)
  time_zero : τ 0 = t₀
  apply_zero : E 0 = x.2
  isDirected : IsDirected E (fun y => q (τ y.1, E y)) R δ r
  time_mem : ∀ a ∈ Ioo (-δ) δ, τ a ∈ ball t₀ ρ
  apply_mem : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r, E (a, y) ∈ ball x.2 ρ
  products_sub : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r,
    directionProducts E (a, y) (q' (τ a, E (a, y)) - q (τ a, E (a, y))) =
      (k a y.1 + ε * y.2 ^ 2 / 2, R (a, y.1) * arcHeight ϱ a y.1, ε * y.2)
  hasDerivAt : ∀ a ∈ Ioo (-δ) δ, ∀ x ∈ Ioo (-r) r,
    HasDerivAt (k a) (R (a, x) * arcHeight ϱ a x) x

/-- **The directions near a chord** between two sheets, when the difference of their support
functions has a simple fold. -/
theorem exists_isFoldChart {e : Fin 3 → Space} (he : Orthonormal ℝ e) (hx : e 0 = x.2)
    (hq : IsSheet L t₀ x ρ q) (hq' : IsSheet L t₀ (reebFlow b x) ρ q')
    (hfold : IsFoldPoint
      (fun t u => ⟪q' (t, unitChart e u) - q (t, unitChart e u), unitChart e u⟫) t₀ 0)
    (hϱ : 0 < ϱ) :
    ∃ (σ ε r δ : ℝ) (τ : ℝ → ℝ) (E : ℝ × ℝ × ℝ → Space) (R : ℝ × ℝ → ℝ) (k : ℝ → ℝ → ℝ),
      IsFoldChart t₀ ρ ϱ x q q' τ E R k ε r δ ∧ |σ| = 1 ∧
      StrictMonoOn (fun a => σ * τ a) (Ico 0 δ) ∧
      ∀ᶠ y : ℝ × Phase × ℝ in 𝓝 (t₀, x, b), 0 < σ * (t₀ - y.1) → ‖y.2.1.2‖ = 1 →
        y.2.1 ∈ L y.1 → reebFlow y.2.2 y.2.1 ∉ L y.1 := by
  let O : Set (ℝ × ℝ × ℝ) := {y | y.1 ∈ ball t₀ ρ ∧ unitChart e y.2 ∈ ball x.2 ρ}
  have hE := contDiff_unitChart he
  have hO : IsOpen O := (isOpen_ball.preimage continuous_fst).inter
    (isOpen_ball.preimage (hE.continuous.comp continuous_snd))
  have h0 : (t₀, 0, 0) ∈ O := by
    refine ⟨mem_ball_self hq.pos, ?_⟩
    change unitChart e 0 ∈ _
    rw [unitChart_zero he, hx]
    exact mem_ball_self hq.pos
  have hG : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ =>
      ⟪q' (y.1, unitChart e y.2) - q (y.1, unitChart e y.2), unitChart e y.2⟫) O := by
    have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => (y.1, unitChart e y.2) :=
      contDiff_fst.prodMk (hE.comp contDiff_snd)
    exact ((hq'.contDiffOn.comp h1.contDiffOn fun y hy => hy).sub
      (hq.contDiffOn.comp h1.contDiffOn fun y hy => hy)).inner ℝ (hE.comp contDiff_snd).contDiffOn
  obtain ⟨σ, ε, r, δ, τ, Ψ, R, k, hσ, hε, hr, -, hrϱ, hδ, -, hτ, hτ0, hmono, hΨ, hΨ0, h1, hR, h2,
    h3⟩ := hfold.exists_form hO h0 hG hϱ one_pos
  have hn : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball (0 : ℝ × ℝ) r, Ioo (-δ) δ ×ˢ ball 0 r ∈ 𝓝 (a, y) :=
    fun a ha y hy => (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ha, hy⟩
  have ht : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball (0 : ℝ × ℝ) r, τ a ∈ ball t₀ ρ := fun a ha y hy =>
    ((h1 a ha).2.2 y hy).1.1
  have hu : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r, unitChart e (Ψ (a, y)) ∈ ball x.2 ρ :=
    fun a ha y hy => ((h1 a ha).2.2 y hy).1.2
  have hΨd : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r, DifferentiableAt ℝ (fun y => Ψ (a, y)) y :=
    fun a ha y hy => DifferentiableAt.comp (g := Ψ) y
      ((hΨ.contDiffAt (hn a ha y hy)).differentiableAt (by simp)) (by fun_prop)
  have hEd : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r, HasFDerivAt (fun y => unitChart e (Ψ (a, y)))
      ((fderiv ℝ (unitChart e) (Ψ (a, y))).comp (fderiv ℝ (fun y => Ψ (a, y)) y)) y :=
    fun a ha y hy => (hE.differentiable (by simp) _).hasFDerivAt.comp y (hΨd a ha y hy).hasFDerivAt
  have hQ : ContDiffOn ℝ ∞ (fun y => q (τ y.1, unitChart e (Ψ y))) (Ioo (-δ) δ ×ˢ ball 0 r) :=
    hq.contDiffOn.comp ((hτ.comp contDiffOn_fst fun y hy => hy.1).prodMk
      (hE.comp_contDiffOn hΨ)) fun y hy => ((h1 y.1 hy.1).2.2 y.2 hy.2).1
  have hEs : ContDiffOn ℝ ∞ (fun y => unitChart e (Ψ y)) (Ioo (-δ) δ ×ˢ ball 0 r) :=
    hE.comp_contDiffOn hΨ
  have hEf : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball (0 : ℝ × ℝ) r, ∀ w,
      fderiv ℝ (fun y => unitChart e (Ψ y)) (a, y) (0, w) =
        fderiv ℝ (unitChart e) (Ψ (a, y)) (fderiv ℝ (fun y => Ψ (a, y)) y w) := by
    intro a ha y hy w
    rw [fderiv_zero_prod ((hEs.contDiffAt (hn a ha y hy)).differentiableAt (by simp)),
      (hEd a ha y hy).fderiv]
    rfl
  refine ⟨σ, ε, r, δ, τ, fun y => unitChart e (Ψ y), R, k, ⟨hδ, hr, hrϱ, hε, hτ, hτ0, ?_, ?_,
    fun a ha => ht a ha 0 (mem_ball_self hr), hu, fun a ha y hy => ?_, fun a ha x hx =>
      (h2 a ha x hx).2⟩, hσ, hmono, ?_⟩
  · rw [hΨ0, unitChart_zero he, hx]
  · refine ⟨hEs, hQ, hR, fun a ha x hx => (h2 a ha x hx).1,
      fun a _ y _ => norm_unitChart he _, fun a ha y hy w => ?_,
      fun a ha y hy y' hy' h => (h1 a ha).1 hy hy' (injective_unitChart he h),
      fun a ha y hy w h => ?_⟩
    · rw [fderiv_zero_prod ((hQ.contDiffAt (hn a ha y hy)).differentiableAt (by simp))]
      refine (congrArg (inner ℝ _) (DFunLike.congr_fun (HasFDerivAt.comp
        (g := fun p => q (τ a, p)) y (hq.differentiableAt (ht a ha y hy)
          (hu a ha y hy)).hasFDerivAt (hEd a ha y hy)).fderiv w)).trans
            (hq.inner_fderiv _ (ht a ha y hy) _ (hu a ha y hy) _)
    · rw [hEf a ha y hy] at h
      have h4 := eq_zero_of_fderiv_unitChart he h
      exact ((h1 a ha).2.2 y hy).2.1 (h4.trans (map_zero _).symm)
  · have h4 := hq.hasFDerivAt_inner hq' rfl (ht a ha y hy) (hEd a ha y hy) (hu a ha y hy)
    have hy1 : y.1 ∈ Ioo (-r) r := abs_lt.1 ((norm_fst_le y).trans_lt (mem_ball_zero_iff.1 hy))
    have h5 : HasDerivAt (fun s : ℝ => ε * s ^ 2 / 2) (ε * y.2) y.2 := by
      refine (((hasDerivAt_pow 2 y.2).const_mul ε).div_const 2).congr_deriv ?_
      simp
      ring
    have h6 := h4.unique ((((h2 a ha _ hy1).2.comp_hasFDerivAt y hasFDerivAt_fst).add
      (h5.comp_hasFDerivAt y hasFDerivAt_snd)).congr_of_eventuallyEq ?_)
    · have h7 : ∀ w, ⟪fderiv ℝ (fun y => unitChart e (Ψ y)) (a, y) (0, w),
          q' (τ a, unitChart e (Ψ (a, y))) - q (τ a, unitChart e (Ψ (a, y)))⟫ =
            R (a, y.1) * arcHeight ϱ a y.1 * w.1 + ε * y.2 * w.2 := fun w => by
        rw [hEf a ha y hy, real_inner_comm]
        exact DFunLike.congr_fun h6 w
      rw [directionProducts, innerProducts_apply, h7 (1, 0), h7 (0, 1), real_inner_comm,
        ((h1 a ha).2.2 y hy).2.2]
      simp
    · filter_upwards [isOpen_ball.mem_nhds hy] with y hy
      exact ((h1 a ha).2.2 y hy).2.2
  · have hc (i : Fin 3) : ContinuousAt (fun y : ℝ × Phase × ℝ => ⟪e i, y.2.1.2⟫) (t₀, x, b) := by
      fun_prop
    have h4 : ⟪e 0, x.2⟫ = 1 := by rw [← hx, real_inner_self_eq_norm_sq, he.1, one_pow]
    have h5 (i : Fin 3) (hi : i ≠ 0) : ⟪e i, x.2⟫ = 0 := hx ▸ he.inner_eq_zero hi
    have e1 : ∀ᶠ y : ℝ × Phase × ℝ in 𝓝 (t₀, x, b), 0 < ⟪e 0, y.2.1.2⟫ :=
      (hc 0).eventually (lt_mem_nhds (one_pos.trans_eq h4.symm))
    have e2 : ∀ᶠ y : ℝ × Phase × ℝ in 𝓝 (t₀, x, b), (⟪e 1, y.2.1.2⟫ / ⟪e 0, y.2.1.2⟫,
        ⟪e 2, y.2.1.2⟫ / ⟪e 0, y.2.1.2⟫) ∈ ball (0 : ℝ × ℝ) δ := by
      refine (((hc 1).div (hc 0) (h4.trans_ne one_ne_zero)).prodMk ((hc 2).div (hc 0)
        (h4.trans_ne one_ne_zero))).eventually (isOpen_ball.mem_nhds ?_)
      simp [h5, hδ]
    have e3 : ∀ᶠ y : ℝ × Phase × ℝ in 𝓝 (t₀, x, b), y.1 ∈ ball t₀ ρ :=
      continuousAt_fst.eventually (ball_mem_nhds _ hq.pos)
    have e4 : ∀ᶠ y : ℝ × Phase × ℝ in 𝓝 (t₀, x, b), σ * (t₀ - y.1) < δ :=
      Tendsto.eventually_lt_const (by simpa using hδ)
        (by fun_prop : ContinuousAt (fun y : ℝ × Phase × ℝ => σ * (t₀ - y.1)) (t₀, x, b))
    have e5 : ∀ᶠ y : ℝ × Phase × ℝ in 𝓝 (t₀, x, b), y.2.1 ∈ ball x ρ :=
      continuousAt_snd.fst.eventually (ball_mem_nhds _ hq.pos)
    have e6 : ∀ᶠ y : ℝ × Phase × ℝ in 𝓝 (t₀, x, b), reebFlow y.2.2 y.2.1 ∈ ball (reebFlow b x) ρ :=
      Tendsto.eventually (f := fun y : ℝ × Phase × ℝ => reebFlow y.2.2 y.2.1)
        (Continuous.tendsto (by unfold reebFlow; fun_prop) _) (ball_mem_nhds _ hq.pos)
    filter_upwards [e1, e2, e3, e4, e5, e6] with y e1 e2 e3 e4 e5 e6 h6 h7 h8 h9
    have h10 : unitChart e (⟪e 1, y.2.1.2⟫ / ⟪e 0, y.2.1.2⟫, ⟪e 2, y.2.1.2⟫ / ⟪e 0, y.2.1.2⟫) =
        y.2.1.2 := by rw [unitChart_eq he e1, h7, inv_one, one_smul]
    have h11 : y.2.1.2 ∈ ball x.2 ρ := (ball_prod_same x.1 x.2 ρ ▸ e5).2
    refine h3 y.1 h6 e4 _ e2 ((hq.hasFDerivAt_inner hq' rfl e3 (hE.differentiable (by simp)
      _).hasFDerivAt (h10.symm ▸ h11)).fderiv.trans (ContinuousLinearMap.ext fun w => ?_))
    have h12 : q' (y.1, y.2.1.2) - q (y.1, y.2.1.2) = y.2.2 • y.2.1.2 := by
      rw [← (hq.mem_iff y.1 e3 _ e5).1 h8, sub_eq_iff_eq_add']
      exact ((hq'.mem_iff y.1 e3 _ e6).1 h9).symm
    have h13 := inner_fderiv_unitChart he
      (⟪e 1, y.2.1.2⟫ / ⟪e 0, y.2.1.2⟫, ⟪e 2, y.2.1.2⟫ / ⟪e 0, y.2.1.2⟫) w
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, h10, h12, real_inner_smul_left]
    rw [h10] at h13
    rw [h13, mul_zero]
    rfl

end KnotContact

end
