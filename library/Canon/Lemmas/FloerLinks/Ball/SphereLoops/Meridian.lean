/-
Small circles of points round a moving point of a moving link of the sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleMotion

/-!
# Small circles round a strand

For two vectors `e₁`, `e₂` of four-space that complete a point of a link of the sphere and the
velocity there to a basis, the small circles `p + r (a e₁ + b e₂)`, pushed to the sphere, miss the
link, also while the link, the point and the vectors move.  So the values of the loops of views
from such circles are one together.

## Main definitions and results

* `FloerLinks.SphereLoops.circleDir`, `.CircleOff`, `.CircleForgotten`: circles of points and
  the loops of views from them.
* `FloerLinks.SphereLoops.circleForgotten_congr`: circles deformed off the link.
* `FloerLinks.SphereLoops.eventually_circleOff`: small circles miss the link.
* `FloerLinks.SphereLoops.smallCircles_congr`: small circles along a motion.
-/

open scoped Manifold ContDiff Topology Real
open Knot Metric Set Filter CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The point at the time `u` of the circle of the vectors `e₁`, `e₂`, run once in the unit of
time. -/
def circleDir (e₁ e₂ : E₄) (u : ℝ) : E₄ :=
  Real.cos (2 * π * u) • e₁ + Real.sin (2 * π * u) • e₂

/-- The translated circle misses the origin and, pushed to the sphere, the link. -/
def CircleOff {n : ℕ} (L : Link (𝓡 3) S₃ n) (p e₁ e₂ : E₄) : Prop :=
  ∀ u, p + circleDir e₁ e₂ u ≠ 0 ∧ ∀ j t,
    (L j t : E₄) ≠ ‖p + circleDir e₁ e₂ u‖⁻¹ • (p + circleDir e₁ e₂ u)

/-- The circle is periodic. -/
theorem circleDir_one (e₁ e₂ : E₄) : circleDir e₁ e₂ 1 = circleDir e₁ e₂ 0 := by
  simp [circleDir]

/-- A scaled circle is the scaled point of the circle. -/
theorem circleDir_smul (r : ℝ) (e₁ e₂ : E₄) (u : ℝ) :
    circleDir (r • e₁) (r • e₂) u = r • circleDir e₁ e₂ u := by
  simp only [circleDir, smul_add, smul_smul, mul_comm r]

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The loops of views of the link from the points of the circle are forgotten. -/
def CircleForgotten (L : Link (𝓡 3) S₃ n) (p e₁ e₂ : E₄) : Prop :=
  ∀ Q : ℝ → Link (𝓡 3) E₃ n,
    (∀ u, ∃ v : S₃, (v : E₄) = ‖p + circleDir e₁ e₂ u‖⁻¹ • (p + circleDir e₁ e₂ u) ∧
      SeenAt L v (Q u)) → Forgotten Ψ Q

variable {Ψ}

/-- Reversing a loop keeps it forgotten. -/
theorem Forgotten.reverse {Q : ℝ → Link (𝓡 3) E₃ n} (h : Forgotten Ψ fun u => Q (1 - u)) :
    Forgotten Ψ Q := fun hQ M h0 h1 => by
  have hw : ContDiff ℝ ∞ fun u : ℝ => 1 - u := contDiff_const.sub contDiff_id
  have e := h (hQ.comp hw) (M := M) (by simpa using h1) (by simpa using h0)
  rw [Ball.segTo_reparam (Ψ := Ψ) hQ (hQ.comp hw) hw (fun _ => rfl) (sub_zero 1) (sub_self 1)
    h1 h0] at e
  have := Ψ.segTo_comp hQ h0 h1 h0 (a := (0 : ℝ)) (b := 1)
  rwa [e, Category.comp_id, Ψ.segTo_self] at this

/-- The second vector of a circle may be reversed. -/
theorem CircleForgotten.neg_right {L : Link (𝓡 3) S₃ n} {p e₁ e₂ : E₄}
    (h : CircleForgotten Ψ L p e₁ e₂) : CircleForgotten Ψ L p e₁ (-e₂) := fun Q hQ =>
  Forgotten.reverse (h (fun u => Q (1 - u)) fun u => by
    obtain ⟨v, hv, hs⟩ := hQ (1 - u)
    refine ⟨v, ?_, hs⟩
    have : circleDir e₁ (-e₂) (1 - u) = circleDir e₁ e₂ u := by
      rw [circleDir, circleDir, show 2 * π * (1 - u) = 2 * π - 2 * π * u by ring,
        Real.cos_two_pi_sub, Real.sin_two_pi_sub, smul_neg, neg_smul, neg_neg]
    rw [hv, this])

/-- **Circles deformed off a moving link are forgotten together.** -/
theorem circleForgotten_congr {U : ℝ → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U)
    {p e₁ e₂ : ℝ → E₄} (hp : ContDiff ℝ ∞ p) (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂)
    (hoff : ∀ x ∈ Icc (0 : ℝ) 1, CircleOff (U x) (p x) (e₁ x) (e₂ x)) :
    CircleForgotten Ψ (U 0) (p 0) (e₁ 0) (e₂ 0) ↔ CircleForgotten Ψ (U 1) (p 1) (e₁ 1) (e₂ 1) := by
  have key : ∀ {α : ℝ → ℝ}, ContDiff ℝ ∞ α → (∀ x, α x ∈ Icc (0 : ℝ) 1) →
      CircleForgotten Ψ (U (α 1)) (p (α 1)) (e₁ (α 1)) (e₂ (α 1)) →
        CircleForgotten Ψ (U (α 0)) (p (α 0)) (e₁ (α 0)) (e₂ (α 0)) := by
    intro α hα hαI h Q hQ
    set c : ℝ × ℝ → E₄ := fun z => p (α z.1) + circleDir (e₁ (α z.1)) (e₂ (α z.1)) z.2
    have hαf : ContDiff ℝ ∞ fun z : ℝ × ℝ => α z.1 := hα.comp contDiff_fst
    have hc : ContDiff ℝ ∞ c := (hp.comp hαf).add
      (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).smul (h₁.comp hαf)).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).smul (h₂.comp hαf)))
    have hc0 : ∀ z, c z ≠ 0 := fun z => (hoff _ (hαI z.1) z.2).1
    have hmem : ∀ z, ‖c z‖⁻¹ • c z ∈ sphere (0 : E₄) 1 := fun z =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hc0 z))
    let w : ℝ × ℝ → S₃ := fun z => ⟨‖c z‖⁻¹ • c z, hmem z⟩
    have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ w :=
      (((hc.norm ℝ hc0).inv fun z => norm_ne_zero_iff.2 (hc0 z)).smul hc).contMDiff
        |>.codRestrict_sphere hmem
    obtain ⟨R, hR, hRv⟩ := exists_seen_family (U := fun z : ℝ × ℝ => U (α z.1)) (hU.comp hαf) hw
      fun z j t e => (hoff _ (hαI z.1) z.2).2 j t (congrArg Subtype.val e)
    have hloop : ∀ s, R (s, 1) = R (s, 0) := fun s => (hRv (s, 1)).unique (by
      have : w (s, 1) = w (s, 0) := Subtype.ext (by simp [w, c, circleDir_one])
      rw [this]; exact hRv (s, 0))
    have hQR : Q = fun t => R (0, t) := funext fun t => by
      obtain ⟨v, hv, hs⟩ := hQ t
      have : v = w (0, t) := Subtype.ext hv
      exact hs.unique (this ▸ hRv (0, t))
    rw [hQR]
    exact forgotten_of_square hR hloop (h _ fun t => ⟨w (1, t), rfl, hRv (1, t)⟩)
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  constructor <;> intro h
  · have := key (α := fun x => 1 - σ x) (contDiff_const.sub hσ)
      (fun x => ⟨sub_nonneg.2 (hσI x).2, sub_le_self _ (hσI x).1⟩)
    simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one, sub_self, sub_zero] at this
    exact this h
  · have := key hσ hσI
    simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one] at this
    exact this h

/-- The points of a moving link as vectors of four-space move smoothly. -/
theorem contDiff_coe_family {U : ℝ → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U) (i : Fin n) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => (U z.1 i z.2 : E₄) := by
  have h := (contMDiff_coe_sphere (n := 3)).comp (hU i)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

/-- **Small circles miss the link.**  The vectors, the point and the link may move. -/
theorem eventually_circleOff {U : ℝ → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U) {i : Fin n}
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {e₁ e₂ : ℝ → E₄} (h₁ : Continuous e₁) (h₂ : Continuous e₂)
    {s₀ : ℝ} (hli : LinearIndependent ℝ ![(U s₀ i (θ s₀) : E₄),
      deriv (fun t => (U s₀ i t : E₄)) (θ s₀), e₁ s₀, e₂ s₀]) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s₀, 0), 0 < z.2 →
      CircleOff (U z.1) (U z.1 i (θ z.1)) (z.2 • e₁ z.1) (z.2 • e₂ z.1) := by
  let P : ℝ → E₄ := fun s => (U s i (θ s) : E₄)
  have hF := contDiff_coe_family hU
  have hP : Continuous P := (hF i).continuous.comp (continuous_id.prodMk hθ.continuous)
  -- chords from the moving point are along its velocity
  let G : ℝ × ℝ → E₄ := fun z => (U z.1 i (θ z.1 + z.2) : E₄)
  have hG : ContDiff ℝ ∞ G := (hF i).comp (contDiff_fst.prodMk ((hθ.comp contDiff_fst).add contDiff_snd))
  set v := deriv (fun t => (U s₀ i t : E₄)) (θ s₀) with hv
  have hD : fderiv ℝ G (s₀, 0) (0, 1) = v := by
    have h := ((hG.differentiable (by simp)) (s₀, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) s₀).prodMk (hasDerivAt_id (0 : ℝ)))
    rw [hv, ← h.deriv]
    simpa [G, Function.comp_def] using deriv_comp_const_add (f := fun t => (U s₀ i t : E₄))
      (θ s₀) (x := 0)
  obtain ⟨ε, hε, hεli⟩ : ∃ ε > 0, ∀ q g a b : E₄, ‖q - P s₀‖ < ε → ‖g - v‖ < ε →
      ‖a - e₁ s₀‖ < ε → ‖b - e₂ s₀‖ < ε → LinearIndependent ℝ ![q, g, a, b] := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1
      (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := E₄) (ι := Fin 4)) _ hli
    refine ⟨ε, hε, fun q g a b hq hg ha hb => hsub ?_⟩
    rw [mem_ball, dist_pi_lt_iff hε]
    intro m
    fin_cases m <;> simp [dist_eq_norm] <;> assumption
  have hchord : ∀ᶠ z : ℝ × ℝ in 𝓝 (s₀, 0),
      ∃ g, ‖g - v‖ < ε ∧ G z = P z.1 + z.2 • g := by
    have h := ((hG.contDiffAt).hasStrictFDerivAt' (hG.differentiable (by simp) (s₀, 0)).hasFDerivAt
      (by simp)).isLittleO.bound (half_pos hε)
    have hpair : Tendsto (fun z : ℝ × ℝ => (z, (z.1, (0 : ℝ)))) (𝓝 (s₀, 0))
        (𝓝 ((s₀, 0), (s₀, 0))) :=
      (continuous_id.prodMk (continuous_fst.prodMk continuous_const)).continuousAt
    filter_upwards [hpair.eventually h] with z hz
    have e0 : z - (z.1, (0 : ℝ)) = ((0 : ℝ), z.2) := Prod.ext (sub_self _) (sub_zero _)
    simp only [e0] at hz
    have e : ((0 : ℝ), z.2) = z.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_smul, hD, norm_smul] at hz
    have hP0 : G (z.1, 0) = P z.1 := by simp [G, P]
    rw [hP0] at hz
    rcases eq_or_ne z.2 0 with h0 | h0
    · refine ⟨v, by simpa using hε, ?_⟩
      rw [h0, zero_smul, add_zero, ← hP0]
      rw [show z = (z.1, 0) from Prod.ext rfl h0]
    · refine ⟨z.2⁻¹ • (G z - P z.1), ?_, by simp [smul_smul, h0]⟩
      have e' : z.2⁻¹ • (G z - P z.1) - v = z.2⁻¹ • (G z - P z.1 - z.2 • v) := by
        simp [smul_sub, smul_smul, h0]
      have hv1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hv1, mul_one] at hz
      rw [e', norm_smul, norm_inv, inv_mul_eq_div, div_lt_iff₀ (norm_pos_iff.2 h0)]
      exact hz.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.2 h0))
  have hnear : ∀ᶠ s in 𝓝 s₀, ‖P s - P s₀‖ < ε ∧ ‖e₁ s - e₁ s₀‖ < ε ∧ ‖e₂ s - e₂ s₀‖ < ε := by
    have h : ∀ {f : ℝ → E₄}, Continuous f → ∀ᶠ s in 𝓝 s₀, ‖f s - f s₀‖ < ε := fun {f} hf =>
      (hf.sub continuous_const).norm.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
    exact (h hP).and ((h h₁).and (h h₂))
  -- one point of the window at a time
  set W : Set ((Fin n × ℝ) × ℝ × ℝ) := (univ ×ˢ Icc 0 (2 * π)) ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1
  have hW : IsCompact W := (isCompact_univ.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have key : ∀ᶠ z : ℝ × ℝ in 𝓝 (s₀, 0), ∀ x ∈ W, 0 < z.2 → x.2.1 ^ 2 + x.2.2 ^ 2 = 1 →
      ∀ w : E₄, w = P z.1 + z.2 • (x.2.1 • e₁ z.1 + x.2.2 • e₂ z.1) →
        w ≠ 0 ∧ (U z.1 x.1.1 x.1.2 : E₄) ≠ ‖w‖⁻¹ • w := by
    refine hW.eventually_forall_of_forall_eventually fun x _ => ?_
    obtain ⟨⟨j, t⟩, a, b⟩ := x
    have hz1 : Tendsto (fun z : (ℝ × ℝ) × (Fin n × ℝ) × ℝ × ℝ => z.1.1)
        (𝓝 ((s₀, 0), (j, t), a, b)) (𝓝 s₀) :=
      (continuous_fst.comp continuous_fst).continuousAt
    -- the translated circle misses the origin
    have hne : ∀ᶠ z : (ℝ × ℝ) × (Fin n × ℝ) × ℝ × ℝ in 𝓝 ((s₀, 0), (j, t), a, b),
        P z.1.1 + z.1.2 • (z.2.2.1 • e₁ z.1.1 + z.2.2.2 • e₂ z.1.1) ≠ 0 := by
      filter_upwards [hz1.eventually hnear] with z ⟨hp, ha, hb⟩ e
      have := Fintype.linearIndependent_iff.1 (hεli _ _ _ _ hp
        (show ‖v - v‖ < ε by simpa using hε) ha hb) ![1, 0, z.1.2 * z.2.2.1, z.1.2 * z.2.2.2] (by
          simp only [Fin.sum_univ_four]
          simpa [smul_add, smul_smul, add_assoc] using e) 0
      simp at this
    have hj : ∀ᶠ z : (ℝ × ℝ) × (Fin n × ℝ) × ℝ × ℝ in 𝓝 ((s₀, 0), (j, t), a, b),
        z.2.1.1 = j :=
      (continuous_fst.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_mem
        ((isOpen_discrete ({j} : Set (Fin n))).mem_nhds (by simp))
    by_cases hjt : (U s₀ j t : E₄) = P s₀
    · obtain ⟨rfl, k, hk⟩ := (U s₀).injective (Subtype.ext hjt)
      have ht : Tendsto (fun z : (ℝ × ℝ) × (Fin n × ℝ) × ℝ × ℝ =>
          (z.1.1, z.2.1.2 - θ z.1.1 - k * (2 * π))) (𝓝 ((s₀, 0), (j, t), a, b)) (𝓝 (s₀, 0)) := by
        have hc : Continuous fun z : (ℝ × ℝ) × (Fin n × ℝ) × ℝ × ℝ =>
            (z.1.1, z.2.1.2 - θ z.1.1 - k * (2 * π)) :=
          (continuous_fst.comp continuous_fst).prodMk
            (((continuous_snd.comp (continuous_fst.comp continuous_snd)).sub
              (hθ.continuous.comp (continuous_fst.comp continuous_fst))).sub continuous_const)
        have := hc.tendsto ((s₀, 0), (j, t), a, b)
        simpa [hk] using this
      filter_upwards [hz1.eventually hnear, hne, hj, ht.eventually hchord] with z ⟨hp, ha, hb⟩
        hne' hj' ⟨g, hg, hGe⟩ hr hab w hw
      refine ⟨hw ▸ hne', fun he => ?_⟩
      have hU' : (U z.1.1 z.2.1.1 z.2.1.2 : E₄) = G (z.1.1, z.2.1.2 - θ z.1.1 - k * (2 * π)) := by
        simp only [G, hj']
        rw [show θ z.1.1 + (z.2.1.2 - θ z.1.1 - k * (2 * π)) = z.2.1.2 - k * (2 * π) by ring,
          ((U z.1.1).periodic j).sub_int_mul_eq k]
      rw [hU', hGe] at he
      have hc0 : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hw ▸ hne'))
      set c := ‖w‖⁻¹
      set τ := z.2.1.2 - θ z.1.1 - k * (2 * π)
      have := Fintype.linearIndependent_iff.1 (hεli _ _ _ _ hp hg ha hb)
        ![1 - c, τ, -(c * z.1.2 * z.2.2.1), -(c * z.1.2 * z.2.2.2)] (by
          rw [hw] at he
          simp only [Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [← sub_eq_zero] at he
          rw [← he]
          simp only [smul_add, smul_smul, neg_smul, sub_smul, one_smul]
          simp only [← mul_assoc]
          abel)
      have h2 : z.2.2.1 = 0 := by simpa [hc0, hr.ne'] using this 2
      have h3 : z.2.2.2 = 0 := by simpa [hc0, hr.ne'] using this 3
      rw [h2, h3] at hab
      norm_num at hab
    · -- apart from the point
      let f : (ℝ × ℝ) × (Fin n × ℝ) × ℝ × ℝ → E₄ := fun z =>
        P z.1.1 + z.1.2 • (z.2.2.1 • e₁ z.1.1 + z.2.2.2 • e₂ z.1.1)
      have hf : Continuous f :=
        (hP.comp (continuous_fst.comp continuous_fst)).add
          ((continuous_snd.comp continuous_fst).smul
            (((continuous_fst.comp (continuous_snd.comp continuous_snd)).smul
              (h₁.comp (continuous_fst.comp continuous_fst))).add
              ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul
                (h₂.comp (continuous_fst.comp continuous_fst)))))
      have hU' : Continuous fun z : (ℝ × ℝ) × (Fin n × ℝ) × ℝ × ℝ =>
          (U z.1.1 j z.2.1.2 : E₄) := (hF j).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_snd)))
      have h0 : f ((s₀, 0), (j, t), a, b) = P s₀ := by simp [f]
      have hn1 : ‖P s₀‖ = 1 := norm_eq_of_mem_sphere _
      have hd : ∀ᶠ z in 𝓝 ((s₀, 0), (j, t), a, b),
          (U z.1.1 j z.2.1.2 : E₄) - ‖f z‖⁻¹ • f z ≠ 0 := by
        refine (hU'.continuousAt.sub ((hf.continuousAt.norm.inv₀ ?_).smul hf.continuousAt)
          ).eventually_ne ?_
        · rw [h0, hn1]; exact one_ne_zero
        · simp only [Pi.sub_apply, Pi.smul_apply', Pi.inv_apply, h0, hn1, inv_one, one_smul, sub_ne_zero]
          exact hjt
      filter_upwards [hd, hne, hj] with z hz hne' hj' _ _ w hw
      refine ⟨hw ▸ hne', fun he => hz ?_⟩
      rw [hw, hj'] at he
      rw [he, sub_self]
  filter_upwards [key] with z hz hr u
  have hcs : Real.cos (2 * π * u) ^ 2 + Real.sin (2 * π * u) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hI : ∀ {c : ℝ}, |c| ≤ 1 → c ∈ Icc (-1 : ℝ) 1 := fun {c} h => abs_le.1 h
  have hmemW : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * π),
      ((j, t), Real.cos (2 * π * u), Real.sin (2 * π * u)) ∈ W := fun j t ht =>
    ⟨⟨mem_univ _, ht⟩, hI (Real.abs_cos_le_one _), hI (Real.abs_sin_le_one _)⟩
  have hw : (U z.1 i (θ z.1) : E₄) + circleDir (z.2 • e₁ z.1) (z.2 • e₂ z.1) u =
      P z.1 + z.2 • (Real.cos (2 * π * u) • e₁ z.1 + Real.sin (2 * π * u) • e₂ z.1) := by
    rw [circleDir_smul]
    rfl
  refine ⟨(hz _ (hmemW i 0 ⟨le_rfl, by positivity⟩) hr hcs _ hw).1, fun j t => ?_⟩
  obtain ⟨t', ht', e⟩ := Function.Periodic.exists_mem_Ico₀ ((U z.1).periodic j) Real.two_pi_pos t
  rw [e]
  exact (hz _ (hmemW j t' (Ico_subset_Icc_self ht')) hr hcs _ hw).2

/-- **Small circles along a motion are forgotten together.** -/
theorem smallCircles_congr {U : ℝ → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U) {i : Fin n}
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {e₁ e₂ : ℝ → E₄} (h₁ : ContDiff ℝ ∞ e₁)
    (h₂ : ContDiff ℝ ∞ e₂) (hli : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(U s i (θ s) : E₄), deriv (fun t => (U s i t : E₄)) (θ s), e₁ s, e₂ s]) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), CircleForgotten Ψ (U 0) (U 0 i (θ 0)) (r • e₁ 0) (r • e₂ 0)) ↔
      ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleForgotten Ψ (U 1) (U 1 i (θ 1)) (r • e₁ 1) (r • e₂ 1) := by
  have hall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, 0 < r →
      CircleOff (U s) (U s i (θ s)) (r • e₁ s) (r • e₂ s) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (continuous_swap.tendsto ((0 : ℝ), s)).eventually
        (eventually_circleOff hU hθ h₁.continuous h₂.continuous (hli s hs))
  obtain ⟨δ, hδ, hoff⟩ := Metric.eventually_nhds_iff.1 hall
  have hp : ContDiff ℝ ∞ fun s => (U s i (θ s) : E₄) :=
    (contDiff_coe_family hU i).comp (contDiff_id.prodMk hθ)
  have step : ∀ r r' : ℝ, 0 < r → r < δ → 0 < r' → r' < δ →
      (CircleForgotten Ψ (U 0) (U 0 i (θ 0)) (r • e₁ 0) (r • e₂ 0) ↔
        CircleForgotten Ψ (U 1) (U 1 i (θ 1)) (r' • e₁ 1) (r' • e₂ 1)) := by
    intro r r' hr hrδ hr' hr'δ
    have hl : ContDiff ℝ ∞ fun x : ℝ => (1 - x) * r + x * r' :=
      ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
    have := circleForgotten_congr (Ψ := Ψ) hU hp (hl.smul h₁) (hl.smul h₂) fun x hx => by
      have hmin : min r r' ≤ (1 - x) * r + x * r' ∧ (1 - x) * r + x * r' ≤ max r r' := by
        constructor <;>
          nlinarith [hx.1, hx.2, min_le_left r r', min_le_right r r', le_max_left r r',
            le_max_right r r']
      have hpos : 0 < (1 - x) * r + x * r' := (lt_min hr hr').trans_le hmin.1
      exact hoff (by
        rw [dist_zero_right, Real.norm_of_nonneg hpos.le]
        exact hmin.2.trans_lt (max_lt hrδ hr'δ)) x hx hpos
    simpa using this
  have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
  constructor <;> intro h
  · obtain ⟨r, hr, hr0, hrδ⟩ := (h.and hmem).exists
    exact hmem.mono fun r' hr' => (step r r' hr0 hrδ hr'.1 hr'.2).1 hr
  · obtain ⟨r, hr, hr0, hrδ⟩ := (h.and hmem).exists
    exact hmem.mono fun r' hr' => (step r' r hr'.1 hr'.2 hr0 hrδ).2 hr

end FloerLinks.SphereLoops

end
