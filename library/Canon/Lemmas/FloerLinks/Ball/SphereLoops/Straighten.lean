/-
Loops of points near a point of space are forgotten with turned arcs.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.StraightMeridian
import Canon.Lemmas.Lasagna.DiffeoIsotopy.LinearMaps
import Canon.Lemmas.Tangle.MorsePieces.Real

/-!
# Loops of points near a point

A motion of space carries loops of points off a link to loops off the moved link, and their
values are forgotten together.  A translation, a swing, a shear along the graph of the strand and
a scaling carry the neighbourhood of a point of a link to the normal form, so every point has a
neighbourhood in which all loops off the link are forgotten.

## Main definitions and results

* `FloerLinks.SphereLoops.ForgetsLoopsIn`;
* `FloerLinks.SphereLoops.forgetsLoopsNear_of_motion`;
* `FloerLinks.SphereLoops.exists_forgetsLoopsIn`.
-/

open scoped Manifold ContDiff RealInnerProductSpace Real Topology
open Knot Metric Set CategoryTheory Filter

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The values forget every loop of views of the link from points of `W` off it. -/
def ForgetsLoopsIn (M : Link (𝓡 3) E₃ n) (W : Set E₃) : Prop :=
  ∀ y : ℝ → E₃, ContDiff ℝ ∞ y → y 1 = y 0 → (∀ u, y u ∈ W) → (∀ u i t, M i t ≠ y u) →
    ∀ Q : ℝ → Link (𝓡 3) E₃ n, (∀ u, SeenAt M.toSphere (stereoInv (y u)) (Q u)) → Forgotten Ψ Q

variable {Ψ} {M : Link (𝓡 3) E₃ n}

/-- **Loops near a point are forgotten as soon as they are after a motion of space.** -/
theorem forgetsLoopsNear_of_motion (G : Lasagna.SpaceMotion ℝ) (hG : ∀ x, G.toFun 0 x = x)
    {x : E₃} (h : ∃ W ∈ 𝓝 (G.toFun 1 x), ForgetsLoopsIn Ψ (G.move M 1) W) :
    ∃ W ∈ 𝓝 x, ForgetsLoopsIn Ψ M W := by
  obtain ⟨W, hW, hf⟩ := h
  refine ⟨G.toFun 1 ⁻¹' W, (G.contDiff_apply 1).continuous.continuousAt.preimage_mem_nhds hW,
    fun y hy hloop hmem hoff Q hQ => ?_⟩
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => G.toFun p.1 (y p.2) :=
    G.contDiff'.comp (contDiff_fst.prodMk (hy.comp contDiff_snd))
  obtain ⟨H, hH, hHv⟩ := exists_seen_family (U := fun p : ℝ × ℝ => (G.move M p.1).toSphere)
    ((Lasagna.isLinkFamily_toSphere (G.isLinkFamily_move M)).comp contDiff_fst)
    (w := fun p => stereoInv (G.toFun p.1 (y p.2))) (contMDiff_stereoInv.comp hz.contMDiff)
    fun p i t e => hoff p.2 i t (G.injective' p.1 (stereoInv_injective e))
  have hper : ∀ s, H (s, 1) = H (s, 0) := fun s => (hHv (s, 1)).unique (by
    simp only [hloop]
    exact hHv (s, 0))
  have hQ0 : Q = fun u => H (0, u) := funext fun u => (hQ u).unique (by
    simpa [hG, G.move_eq_self M hG] using hHv (0, u))
  rw [hQ0]
  refine forgotten_of_square hH hper (hf (fun u => G.toFun 1 (y u))
    ((G.contDiff_apply 1).comp hy) (by simp only [hloop]) hmem (fun u i t e => ?_)
    (fun u => H (1, u)) fun u => hHv (1, u))
  exact hoff u i t (G.injective' 1 e)

/-- Loops in a ball that misses the link are forgotten. -/
theorem forgetsLoopsIn_ball {x : E₃} {r : ℝ} (hr : ∀ i t, M i t ∉ ball x r) :
    ForgetsLoopsIn Ψ M (ball x r) := by
  intro y hy hloop hmem hoff Q hQ
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  let w : ℝ × ℝ → E₃ := fun p => y p.2 + σ p.1 • (y 0 - y p.2)
  have hw : ContDiff ℝ ∞ w := (hy.comp contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (contDiff_const.sub (hy.comp contDiff_snd)))
  obtain ⟨H, hH, hHv⟩ := exists_seen_family (U := fun _ : ℝ × ℝ => M.toSphere)
    (fun j => (M.toSphere.contMDiff j).comp contMDiff_snd)
    (w := fun p => stereoInv (w p)) (contMDiff_stereoInv.comp hw.contMDiff) fun p i t e => by
      refine hr i t ?_
      rw [stereoInv_injective e]
      exact (convex_ball x r).add_smul_sub_mem (hmem p.2) (hmem 0)
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hper : ∀ s, H (s, 1) = H (s, 0) := fun s => (hHv (s, 1)).unique (by
    simpa [w, hloop] using hHv (s, 0))
  have hQ0 : Q = fun u => H (0, u) := funext fun u => (hQ u).unique (by
    simpa [w, hσ] using hHv (0, u))
  rw [hQ0]
  refine forgotten_of_square hH hper fun hQ' N h0 h1 => ?_
  have hc : ∀ u, H (1, u) = N := fun u => by
    rw [← h0]
    exact (hHv (1, u)).unique (by simpa [w, hσ] using hHv (1, 0))
  exact Ψ.segTo_const hQ' hc 0 1

/-- A point of the open ball on the axis lies on a straight strand. -/
theorem IsStraight.exists_eq {K : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}
    (hK : IsStraight K i a b) {x : E₃} (h0 : x 0 = 0) (h1 : x 1 = 0) (hx : ‖x‖ ≤ 1) :
    ∃ θ, K i θ = x := by
  have hn : ∀ φ ∈ Icc a b, |K i φ 2| = ‖K i φ‖ := fun φ hφ => by
    rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), norm_sq_eq_sum_three, (hK.line φ hφ).1,
      (hK.line φ hφ).2, sq_abs]
    ring
  have hxn : |x 2| = ‖x‖ := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), norm_sq_eq_sum_three, h0, h1, sq_abs]
    ring
  have ea := (hn a ⟨le_rfl, hK.lt.le⟩).trans hK.start
  have eb := (hn b ⟨hK.lt.le, le_rfl⟩).trans hK.finish
  have hne : K i a 2 ≠ K i b 2 := fun e => by
    have hab : K i a = K i b := by
      ext m
      fin_cases m
      · simp [(hK.line a ⟨le_rfl, hK.lt.le⟩).1, (hK.line b ⟨hK.lt.le, le_rfl⟩).1]
      · simp [(hK.line a ⟨le_rfl, hK.lt.le⟩).2, (hK.line b ⟨hK.lt.le, le_rfl⟩).2]
      · simpa using e
    obtain ⟨-, m, hm⟩ := K.injective hab
    rcases lt_trichotomy m 0 with h | rfl | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [hK.lt, hK.lt_period, Real.pi_pos]
    · push_cast at hm; linarith [hK.lt]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [hK.lt, hK.lt_period, Real.pi_pos]
  have hz : x 2 ∈ uIcc (K i a 2) (K i b 2) := by
    obtain ⟨hl, hu⟩ := abs_le.1 (hxn ▸ hx)
    rcases (abs_eq zero_le_one).1 ea with ha | ha <;>
      rcases (abs_eq zero_le_one).1 eb with hb | hb <;> rw [ha, hb] at hne ⊢
    all_goals simp at hne ⊢
    all_goals exact ⟨hl, hu⟩
  have hc : Continuous fun θ => K i θ 2 :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (K.contMDiff i).continuous
  obtain ⟨θ, hθ, e⟩ := intermediate_value_uIcc hc.continuousOn hz
  rw [uIcc_of_le hK.lt.le] at hθ
  refine ⟨θ, ?_⟩
  obtain ⟨l0, l1⟩ := hK.line θ hθ
  ext m
  fin_cases m
  · simpa [h0] using l0
  · simpa [h1] using l1
  · simpa using e

variable (hT : HasTurnedArcs Ψ)

include hT

/-- Loops near the origin, where the strand is vertical. -/
theorem forgetsLoopsNear_line {i : Fin n} {t₀ p q : ℝ} (hp : p < t₀) (hq : t₀ < q)
    (hqp : q < p + 2 * π) (h0 : M i t₀ = 0)
    (hline : ∀ θ ∈ Icc p q, M i θ 0 = 0 ∧ M i θ 1 = 0)
    (hd : ∀ θ ∈ Icc p q, deriv (fun s => M i s 2) θ * deriv (fun s => M i s 2) t₀ > 0) :
    ∃ W ∈ 𝓝 (0 : E₃), ForgetsLoopsIn Ψ M W := by
  set d : ℝ := deriv (fun s => M i s 2) t₀ with hddef
  have hd0 : d ≠ 0 := fun e => by simpa [e] using hd t₀ ⟨hp.le, hq.le⟩
  set g : ℝ → ℝ := fun θ => d / |d| * M i θ 2 with hg
  have hz : ContDiff ℝ ∞ fun s => M i s 2 := contDiff_euclidean.1 (M.contMDiff i).contDiff 2
  have hgc : Continuous g := continuous_const.mul hz.continuous
  have hgd : ∀ θ ∈ Icc p q, 0 < deriv g θ := fun θ hθ => by
    rw [hg, deriv_const_mul _ (hz.differentiable (by simp) θ), div_mul_eq_mul_div]
    exact div_pos (by linarith [hd θ hθ]) (abs_pos.2 hd0)
  have hmono : StrictMonoOn g (Icc p q) :=
    strictMonoOn_of_deriv_pos (convex_Icc p q) hgc.continuousOn fun θ hθ =>
      hgd θ (interior_subset hθ)
  have hgn : ∀ θ ∈ Icc p q, ‖M i θ‖ = |g θ| := fun θ hθ => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_eq_sum_three, sq_abs, hg,
      (hline θ hθ).1, (hline θ hθ).2, mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hd0)]
    ring
  have hg0 : g t₀ = 0 := by simp [hg, h0]
  have hgp : g p < 0 := hg0 ▸ hmono ⟨le_rfl, (hp.trans hq).le⟩ ⟨hp.le, hq.le⟩ hp
  have hgq : 0 < g q := hg0 ▸ hmono ⟨hp.le, hq.le⟩ ⟨(hp.trans hq).le, le_rfl⟩ hq
  -- the other points keep away from the origin
  obtain ⟨μ, hμ, hfar⟩ : ∃ μ, 0 < μ ∧ ∀ j θ,
      (j ≠ i ∧ θ ∈ Icc 0 (2 * π)) ∨ (j = i ∧ θ ∈ Icc q (p + 2 * π)) → μ ≤ ‖M j θ‖ := by
    let s : Set (Fin n × ℝ) := {z | (z.1 ≠ i ∧ z.2 ∈ Icc 0 (2 * π)) ∨
      (z.1 = i ∧ z.2 ∈ Icc q (p + 2 * π))}
    have hs : IsCompact s := by
      have : s = ({j | j ≠ i} : Set (Fin n)) ×ˢ Icc 0 (2 * π) ∪
          ({i} : Set (Fin n)) ×ˢ Icc q (p + 2 * π) := Set.ext fun z => by
        simp [s, mem_prod]
      rw [this]
      exact ((toFinite _).isCompact.prod isCompact_Icc).union
        ((toFinite _).isCompact.prod isCompact_Icc)
    have hc : Continuous fun z : Fin n × ℝ => ‖M z.1 z.2‖ :=
      continuous_norm.comp (continuous_prod_of_discrete_left.2 fun j => (M.contMDiff j).continuous)
    obtain ⟨μ, hμ, hle⟩ := hs.exists_forall_le' hc.continuousOn (a := 0) fun z hz => by
      refine norm_pos_iff.2 fun e => ?_
      obtain ⟨ej, m, hm⟩ := M.injective (e.trans h0.symm)
      rcases hz with ⟨hj, -⟩ | ⟨-, hθ⟩
      · exact hj ej
      · rcases lt_trichotomy m 0 with h | rfl | h
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          nlinarith [hθ.1, hθ.2, Real.pi_pos]
        · push_cast at hm; linarith [hθ.1]
        · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ m by omega) with rfl | h'
          · push_cast at hm; linarith [hθ.2]
          · have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : (2 : ℤ) ≤ m)
            nlinarith [hθ.1, hθ.2, Real.pi_pos]
    exact ⟨μ, hμ, fun j θ h => hle (j, θ) h⟩
  set δ : ℝ := min μ (min (-g p) (g q)) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min hμ (lt_min (neg_pos.2 hgp) hgq))
  have hδμ : δ < μ := by rw [hδdef]; linarith [min_le_left μ (min (-g p) (g q))]
  have hδp : δ < -g p := by
    rw [hδdef]
    linarith [min_le_right μ (min (-g p) (g q)), min_le_left (-g p) (g q)]
  have hδq : δ < g q := by
    rw [hδdef]
    linarith [min_le_right μ (min (-g p) (g q)), min_le_right (-g p) (g q)]
  obtain ⟨a, ha, hga⟩ := intermediate_value_Ioo hp.le hgc.continuousOn
    (show -δ ∈ Ioo (g p) (g t₀) from ⟨by linarith, by rw [hg0]; linarith⟩)
  obtain ⟨b, hb, hgb⟩ := intermediate_value_Ioo hq.le hgc.continuousOn
    (show δ ∈ Ioo (g t₀) (g q) from ⟨by rw [hg0]; linarith, hδq⟩)
  have hab : a < b := ha.2.trans hb.1
  have hsub : Icc a b ⊆ Icc p q := Icc_subset_Icc ha.1.le hb.2.le
  let G : Lasagna.SpaceMotion ℝ := Lasagna.SpaceMotion.linear
    (fun s => (1 + Real.smoothTransition s * (δ⁻¹ - 1)) • ContinuousLinearMap.id ℝ E₃)
    ((contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).smul contDiff_const)
    fun s u v e => by
      have hpos : 0 < 1 + Real.smoothTransition s * (δ⁻¹ - 1) := by
        have h1 := Real.smoothTransition.nonneg s
        have h2 := Real.smoothTransition.le_one s
        rcases h1.eq_or_lt with h | h
        · rw [← h]; norm_num
        · nlinarith [mul_pos h (inv_pos.2 hδ)]
      exact (smul_right_inj hpos.ne').1 (by simpa using e)
  have hG0 : ∀ x, G.toFun 0 x = x := fun x => by simp [G, Lasagna.SpaceMotion.linear]
  have hG1 : ∀ x, G.toFun 1 x = δ⁻¹ • x := fun x => by simp [G, Lasagna.SpaceMotion.linear]
  have hK : IsStraight (G.move M 1) i a b := by
    have hap : a ∈ Icc p q := hsub ⟨le_rfl, hab.le⟩
    have hbq : b ∈ Icc p q := hsub ⟨hab.le, le_rfl⟩
    have hn : ∀ j θ, ‖G.move M 1 j θ‖ = ‖M j θ‖ / δ := fun j θ => by
      rw [Lasagna.SpaceMotion.move_apply, hG1, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hδ, inv_mul_eq_div]
    refine ⟨hab, by linarith [ha.1, hb.2], fun θ hθ => ?_, ?_, ?_, fun θ hθ => ?_,
      fun j θ h => ?_⟩
    · rw [Lasagna.SpaceMotion.move_apply, hG1]
      simp [(hline θ (hsub hθ)).1, (hline θ (hsub hθ)).2]
    · rw [hn, hgn a hap, hga, abs_neg, abs_of_pos hδ, div_self hδ.ne']
    · rw [hn, hgn b hbq, hgb, abs_of_pos hδ, div_self hδ.ne']
    · have hθ' := hsub (Ioo_subset_Icc_self hθ)
      rw [hn, hgn θ hθ', div_lt_one hδ, abs_lt, ← hga, ← hgb]
      exact ⟨hmono hap hθ' hθ.1, hmono hθ' hbq hθ.2⟩
    · rw [hn, one_le_div hδ]
      rcases h with hj | hθ
      · obtain ⟨θ', hθ', e⟩ := (M.periodic j).exists_mem_Ico₀ Real.two_pi_pos θ
        rw [e]
        exact hδμ.le.trans (hfar j θ' (Or.inl ⟨hj, Ico_subset_Icc_self hθ'⟩))
      · by_cases hj : j = i
        · subst hj
          rcases le_or_gt θ q with h1 | h1
          · have hm : θ ∈ Icc p q := ⟨hbq.1.trans hθ.1, h1⟩
            rw [hgn θ hm]
            exact le_trans (hgb ▸ hmono.monotoneOn hbq hm hθ.1) (le_abs_self _)
          rcases le_or_gt θ (p + 2 * π) with h2 | h2
          · exact hδμ.le.trans (hfar j θ (Or.inr ⟨rfl, h1.le, h2⟩))
          · have hm : θ - 2 * π ∈ Icc p q :=
              ⟨by linarith, by linarith [hθ.2, hap.2]⟩
            rw [← (M.periodic j).sub_eq θ, hgn _ hm]
            refine le_trans ?_ (neg_le_abs _)
            linarith [hga ▸ hmono.monotoneOn hm hap (show θ - 2 * π ≤ a by linarith [hθ.2])]
        · obtain ⟨θ', hθ', e⟩ := (M.periodic j).exists_mem_Ico₀ Real.two_pi_pos θ
          rw [e]
          exact hδμ.le.trans (hfar j θ' (Or.inl ⟨hj, Ico_subset_Icc_self hθ'⟩))
  refine forgetsLoopsNear_of_motion G hG0 ⟨ball 0 1, by simpa [hG1] using ball_mem_nhds _ one_pos,
    fun y hy hloop hmem hoff Q hQ => forgotten_of_straight hT hK hy
      (fun u => by simpa using hmem u) (fun u => ?_) hloop hQ⟩
  by_contra hc
  push Not at hc
  obtain ⟨θ, e⟩ := hK.exists_eq hc.1 hc.2 (mem_ball_zero_iff.1 (hmem u)).le
  exact hoff u i θ e

/-- Loops near the origin, where the velocity of the strand is vertical. -/
theorem forgetsLoopsNear_vertical {i : Fin n} {t₀ : ℝ} (h0 : M i t₀ = 0)
    (hd0 : deriv (M i) t₀ 0 = 0) (hd1 : deriv (M i) t₀ 1 = 0) :
    ∃ W ∈ 𝓝 (0 : E₃), ForgetsLoopsIn Ψ M W := by
  have hM : ContDiff ℝ ∞ (M i) := (M.contMDiff i).contDiff
  have hc : ∀ m, ContDiff ℝ ∞ fun s => M i s m := fun m => contDiff_euclidean.1 hM m
  have hder : ∀ m s, deriv (fun s => M i s m) s = deriv (M i) s m := fun m s =>
    ((PiLp.proj (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2 m).hasFDerivAt.comp_hasDerivAt s
      (hM.differentiable (by simp) s).hasDerivAt).deriv
  have hz0 : deriv (fun s => M i s 2) t₀ ≠ 0 := fun e => by
    refine M.mfderiv_ne_zero i t₀ ?_
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv]
    ext m
    fin_cases m
    · exact hd0
    · exact hd1
    · exact (hder 2 t₀) ▸ e
  obtain ⟨τ, p, q, hτ, hlo, hp, hq, hhi, hinv, -, hsign, -, -⟩ :=
    MorsePieces.exists_localInverse (hc 2) hz0 (r := π / 2) (by positivity)
  let h : ℝ → E₃ := fun u => M i (τ u) - (M i (τ u) 2) • Lasagna.axisVec
  have hh : ContDiff ℝ ∞ h := (hM.comp hτ).sub (((hc 2).comp hτ).smul contDiff_const)
  have hh2 : ∀ u, h u 2 = 0 := fun u => by simp [h, Lasagna.axisVec]
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  let S : Lasagna.SpaceMotion ℝ :=
    { toFun := fun s x => x - σ s • h (x 2)
      contDiff' := contDiff_snd.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (hh.comp (contDiff_euclidean.1 contDiff_snd 2)))
      injective' := fun s x x' e => by
        have e2 : x 2 = x' 2 := by
          have := congrArg (fun z : E₃ => z 2) e
          simpa [hh2] using this
        simpa [e2] using e
      fderiv_injective' := fun s x => by
        let D : E₃ →L[ℝ] E₃ := ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv h (x 2))).comp
          (PiLp.proj (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2 2)
        have hg := (hh.differentiable (by simp) (x 2)).hasDerivAt.hasFDerivAt
        have h' : HasFDerivAt (fun x : E₃ => h (x 2)) D x :=
          (hg.comp (g := h) x
            (PiLp.proj (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2 2).hasFDerivAt).congr_fderiv
            (by ext v; simp [D])
        have key : HasFDerivAt (fun x : E₃ => x - σ s • h (x 2))
            (ContinuousLinearMap.id ℝ E₃ - σ s • D) x :=
          (hasFDerivAt_id x).sub (h'.const_smul (σ s))
        rw [key.fderiv]
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have hd : deriv h (x 2) 2 = 0 := by
          have e : HasDerivAt (fun u => h u 2) (deriv h (x 2) 2) (x 2) :=
            (PiLp.proj (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2 2).hasFDerivAt.comp_hasDerivAt (x 2)
              (hh.differentiable (by simp) (x 2)).hasDerivAt
          rw [funext hh2] at e
          exact e.unique (hasDerivAt_const _ _)
        have v2 : v 2 = 0 := by
          have := congrArg (fun z : E₃ => z 2) hv
          simpa [D, hd] using this
        simpa [D, v2] using hv }
  have hS0 : ∀ x, S.toFun 0 x = x := fun x => by simp [S, hσ]
  have hS1 : ∀ x, S.toFun 1 x = x - h (x 2) := fun x => by simp [S, hσ]
  have hτ0 : τ 0 = t₀ := by
    have := hinv t₀ ⟨hp.le, hq.le⟩
    simpa [h0] using this
  have hz : ∀ θ, S.move M 1 i θ 2 = M i θ 2 := fun θ => by
    rw [Lasagna.SpaceMotion.move_apply, hS1]
    simp [hh2]
  refine forgetsLoopsNear_of_motion S hS0 ?_
  rw [show S.toFun 1 0 = 0 by rw [hS1]; simp [h, hτ0, h0]]
  refine forgetsLoopsNear_line hT (i := i) hp hq (by linarith [Real.pi_pos]) ?_ (fun θ hθ => ?_)
    fun θ hθ => ?_
  · rw [Lasagna.SpaceMotion.move_apply, h0, hS1]
    simp [h, hτ0, h0]
  · rw [Lasagna.SpaceMotion.move_apply, hS1]
    simp [h, hinv θ hθ, Lasagna.axisVec]
  · rw [funext hz, mul_comm]
    exact hsign θ hθ

/-- **Every point of space has a neighbourhood in which the loops off the link are forgotten.** -/
theorem exists_forgetsLoopsIn (M : Link (𝓡 3) E₃ n) (x : E₃) :
    ∃ W ∈ 𝓝 x, ForgetsLoopsIn Ψ M W := by
  by_cases hx : ∃ i t, M i t = x
  swap
  · push Not at hx
    have hcl : IsClosed (⋃ i, M i '' Icc 0 (2 * π)) :=
      (isCompact_iUnion fun i => isCompact_Icc.image (M.contMDiff i).continuous).isClosed
    have hmem : x ∉ ⋃ i, M i '' Icc 0 (2 * π) := by
      simp only [mem_iUnion, mem_image, not_exists, not_and]
      exact fun i t _ => hx i t
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x hmem
    refine ⟨ball x r, ball_mem_nhds x hr, forgetsLoopsIn_ball fun i t hit => hsub hit ?_⟩
    obtain ⟨t', ht', e⟩ := (M.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
    exact mem_iUnion.2 ⟨i, t', Ico_subset_Icc_self ht', e.symm⟩
  obtain ⟨i, t₀, rfl⟩ := hx
  -- to the origin
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  set x₀ := M i t₀ with hx₀
  let T : Lasagna.SpaceMotion ℝ :=
    { toFun := fun s x => x - σ s • x₀
      contDiff' := contDiff_snd.sub
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
      injective' := fun s => sub_left_injective
      fderiv_injective' := fun s x => by
        rw [fderiv_sub_const, fderiv_fun_id]
        exact fun u v e => e }
  have hT0 : ∀ x, T.toFun 0 x = x := fun x => by simp [T, hσ]
  have hT1 : ∀ x, T.toFun 1 x = x - x₀ := fun x => by simp [T, hσ]
  refine forgetsLoopsNear_of_motion T hT0 ?_
  rw [hT1, sub_self]
  set N := T.move M 1 with hN
  have hN0 : N i t₀ = 0 := by rw [hN, Lasagna.SpaceMotion.move_apply, hT1, sub_self]
  set v := deriv (N i) t₀ with hv
  have hNc : ContDiff ℝ ∞ (N i) := (N.contMDiff i).contDiff
  have hv0 : v ≠ 0 := fun e => by
    refine N.mfderiv_ne_zero i t₀ ?_
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv]
    exact e
  by_cases hray : Lasagna.IsOffRay Lasagna.axisVec v
  swap
  · simp only [Lasagna.IsOffRay, not_forall, not_not] at hray
    obtain ⟨r, -, e⟩ := hray
    exact forgetsLoopsNear_vertical hT hN0 (by rw [← hv, e]; simp [Lasagna.axisVec])
      (by rw [← hv, e]; simp [Lasagna.axisVec])
  -- to a vertical velocity
  have hq : ‖Lasagna.axisVec‖ = 1 := by simp [Lasagna.axisVec]
  let f : ℝ → E₃ := fun s => v + σ s • (Lasagna.axisVec - v)
  have hf : ∀ s, Lasagna.IsOffRay Lasagna.axisVec (f s) := fun s =>
    hray.segment hq ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hfc : ContDiff ℝ ∞ f :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  let G : Lasagna.SpaceMotion ℝ := Lasagna.SpaceMotion.linear
    (fun s => (Lasagna.axisSwing Lasagna.axisVec (f s)).comp
      (Lasagna.axisSwingInv Lasagna.axisVec v))
    ((Lasagna.contDiff_axisSwing hfc hf).clm_comp contDiff_const) fun s u w e => by
      have e' := congrArg (Lasagna.axisSwingInv Lasagna.axisVec (f s)) e
      simp only [ContinuousLinearMap.comp_apply] at e'
      rw [Lasagna.axisSwingInv_axisSwing hq (hf s), Lasagna.axisSwingInv_axisSwing hq (hf s)] at e'
      simpa [Lasagna.axisSwing_axisSwingInv hq hray] using
        congrArg (Lasagna.axisSwing Lasagna.axisVec v) e'
  have hG0 : ∀ x, G.toFun 0 x = x := fun x => by
    simp [G, Lasagna.SpaceMotion.linear, f, hσ, Lasagna.axisSwing_axisSwingInv hq hray]
  refine forgetsLoopsNear_of_motion G hG0 ?_
  rw [show G.toFun 1 0 = 0 by simp [G, Lasagna.SpaceMotion.linear]]
  have hcomp : deriv (G.move N 1 i) t₀ = Lasagna.axisVec := by
    set D : E₃ →L[ℝ] E₃ := (Lasagna.axisSwing Lasagna.axisVec (f 1)).comp
      (Lasagna.axisSwingInv Lasagna.axisVec v)
    have e : HasDerivAt (G.move N 1 i) (D v) t₀ :=
      D.hasFDerivAt.comp_hasDerivAt t₀ (hNc.differentiable (by simp) t₀).hasDerivAt
    rw [e.deriv]
    have e1 : Lasagna.axisSwingInv Lasagna.axisVec v v = Lasagna.axisVec := by
      conv_lhs => arg 2; rw [← Lasagna.axisSwing_self hq hray]
      rw [Lasagna.axisSwingInv_axisSwing hq hray]
    have ef : f 1 = Lasagna.axisVec := by simp [f, hσ]
    show Lasagna.axisSwing Lasagna.axisVec (f 1) (Lasagna.axisSwingInv Lasagna.axisVec v v) = _
    rw [e1, ef]
    exact Lasagna.axisSwing_self hq (ef ▸ hf 1)
  refine forgetsLoopsNear_vertical hT (i := i) (t₀ := t₀) ?_ (by rw [hcomp]; simp [Lasagna.axisVec])
    (by rw [hcomp]; simp [Lasagna.axisVec])
  rw [Lasagna.SpaceMotion.move_apply, hN0]
  simp [G, Lasagna.SpaceMotion.linear]

end FloerLinks.SphereLoops

end
