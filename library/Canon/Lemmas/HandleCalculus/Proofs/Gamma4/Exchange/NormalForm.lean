/-
A ball with two connected saddles of opposite signs on a level becomes a band ball.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Quadratic
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Sections
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.BandPath
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Straighten
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Generic

/-!
# The normal form at a bad level

Let a ball have exactly two tangencies near a level, of opposite signs, on it, non-degenerate and
in one component of the section. A height-preserving isotopy near the level and then a path of
balls with no other tangencies near the level carry it to a ball which is the model in a slab,
with both saddles at the middle.

## Main results

* `HandleCalculus.Gamma4.exists_slab_saddles`
* `HandleCalculus.Gamma4.exists_plane_saddles`
* `HandleCalculus.Gamma4.exists_bandBall`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {c δ : ℝ}

/-- **The slab at a bad level**: after a height-preserving isotopy it is linear in the height, with
two non-degenerate critical zeros of its section, neither isolated. -/
theorem exists_slab_saddles (hδ : 0 < δ) {x y : ℂ × ℝ} {τ υ : ℝ}
    (hx : IsTangency (φ '' unitBall) x τ) (hτ : 0 < τ) (hy : IsTangency (φ '' unitBall) y υ)
    (hυ : υ < 0) (hxc : x.2 = c) (hyc : y.2 = c)
    (honly : ∀ z ρ, IsTangency (φ '' unitBall) z ρ → |z.2 - c| ≤ δ → z = x ∨ z = y)
    (hnd : ∀ z, z = x ∨ z = y → ∀ w : ℂ × ℝ, fderiv ℝ (ballFun φ) z w = 0 →
      (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun φ)) z w (v, 0) = 0) → w = 0)
    (hconn : y ∈ connectedComponentIn (frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {c}) x) :
    ∃ (Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (g Λ : ℂ → ℝ) (v : Fin 2 → ℂ) (K : Set ℂ) (ε R : ℝ),
      IsDiffeoPath Θ ∧ (∀ p, Θ 0 p = p) ∧ (∀ s p, (Θ s p).2 = p.2) ∧
      (∀ s p, δ ≤ |p.2 - c| → Θ s p = p) ∧ 0 < ε ∧ ε < δ ∧
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ Λ ∧ IsCompact K ∧ (∀ a ∉ K, 0 < g a ∧ Λ a = 0) ∧
      (∀ i, g (v i) = 0 ∧ fderiv ℝ g (v i) = 0) ∧
      (∀ i w, fderiv ℝ (fderiv ℝ g) (v i) w = 0 → w = 0) ∧
      (∀ i, ¬ ∀ᶠ a in 𝓝[≠] v i, g a ≠ 0) ∧
      (∀ a, g a = 0 → fderiv ℝ g a = 0 → ∃ i, a = v i) ∧
      0 < R ∧ Disjoint (ball (v 0) R) (ball (v 1) R) ∧ (∀ a ∈ ball (v 0) R, Λ a = 1) ∧
      (∀ a ∈ ball (v 1) R, Λ a = -1) ∧
      ∀ p : ℂ × ℝ, |p.2 - c| ≤ ε →
        (ballFun (φ.trans (Θ 1)) p = 0 ↔ linearForm c g Λ p = 0) ∧
        (ballFun (φ.trans (Θ 1)) p < 0 ↔ linearForm c g Λ p < 0) := by
  set F := ballFun φ
  have hF : ContDiff ℝ ∞ F := contDiff_ballFun φ
  have htan : tangencies F c = {x.1, y.1} := by
    refine Set.ext fun a => ⟨fun ha => ?_, ?_⟩
    · obtain ⟨ρ, hρ⟩ := (exists_isTangency_iff φ (a, c)).2 ha
      rcases honly _ ρ hρ (by simp [hδ.le]) with e | e
      exacts [.inl (congrArg Prod.fst e), .inr (congrArg Prod.fst e)]
    · rintro (rfl | rfl)
      exacts [hxc ▸ (exists_isTangency_iff φ x).1 ⟨τ, hx⟩,
        hyc ▸ (exists_isTangency_iff φ y).1 ⟨υ, hy⟩]
  have hvert : ∀ a ∈ tangencies F c, vertDeriv F (a, c) ≠ 0 := fun a ha => by
    obtain ⟨ρ, hρ⟩ := (exists_isTangency_iff φ (a, c)).2 ha
    exact right_ne_zero_of_mul (isTangency_image_iff.1 hρ).2.2.ne'
  obtain ⟨ε₀, g, Λ, θ, θi, hε₀, hg, hΛ, hΛc, -, hΛ1, hsign, hcrit, hθ, hθi, hl, hr, hθ0, hθz, -,
    hband⟩ := exists_slabForm hF (isCompact_unitBall.image φ.contDiff.continuous)
      (fun p hp => not_le.1 fun h => hp (by rw [image_unitBall_eq]; exact h)) hvert isOpen_univ
      (subset_univ _)
  set ε := min ε₀ (δ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hδ)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  set β : ℝ → ℝ := fun z => Real.smoothTransition ((δ ^ 2 - (z - c) ^ 2) / (δ ^ 2 - ε ^ 2))
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  have hd : 0 < δ ^ 2 - ε ^ 2 := by nlinarith
  have hβ1 : ∀ z, |z - c| ≤ ε → β z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div hd, ← sq_abs (z - c)]
    nlinarith [abs_nonneg (z - c)]
  have hβ0 : ∀ z, δ ≤ |z - c| → β z = 0 := fun z hz => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    rw [← sq_abs (z - c)]
    nlinarith
  let Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toEquiv :=
        { toFun := fun p => θ (s * β p.2) p
          invFun := fun p => θi (s * β p.2) p
          left_inv := fun p => by simp [hθz, hl]
          right_inv := fun p => by
            show θ (s * β (θi (s * β p.2) p).2) (θi (s * β p.2) p) = p
            rw [show (θi (s * β p.2) p).2 = p.2 by
              conv_rhs => rw [← hr (s * β p.2) p]
              rw [hθz], hr] }
      contMDiff_toFun :=
        (hθ.comp ((contDiff_const.mul (hβ.comp contDiff_snd)).prodMk contDiff_id)).contMDiff
      contMDiff_invFun :=
        (hθi.comp ((contDiff_const.mul (hβ.comp contDiff_snd)).prodMk contDiff_id)).contMDiff }
  have hΘ : IsDiffeoPath Θ :=
    ⟨hθ.comp ((contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))).prodMk contDiff_snd),
      hθi.comp ((contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))).prodMk contDiff_snd)⟩
  set ψ := φ.trans (Θ 1)
  have hψ : ∀ p : ℂ × ℝ, |p.2 - c| ≤ ε →
      (ballFun ψ p = 0 ↔ linearForm c g Λ p = 0) ∧ (ballFun ψ p < 0 ↔ linearForm c g Λ p < 0) := by
    intro p hp
    show (F (θi (1 * β p.2) p) = 0 ↔ _) ∧ (F (θi (1 * β p.2) p) < 0 ↔ _)
    rw [one_mul, hβ1 _ hp]
    have hz : (θi 1 p).2 = p.2 := by
      conv_rhs => rw [← hr 1 p]
      rw [hθz]
    obtain ⟨e1, e2⟩ := hband (θi 1 p) (by rw [hz]; exact hp.trans (min_le_left _ _))
    rw [hr] at e1 e2
    exact ⟨e1, e2⟩
  -- the tangencies on the level are the critical zeros of the section
  have himg : ∀ z ρ, IsTangency (φ '' unitBall) z ρ → z.2 = c →
      g (Θ 1 z).1 = 0 ∧ fderiv ℝ g (Θ 1 z).1 = 0 ∧ 0 < ρ * Λ (Θ 1 z).1 := by
    intro z ρ hz hzc
    have hzc' : (Θ 1 z).2 = c := (hθz _ z).trans hzc
    have h1 := isTangency_image_of_height (L := Θ 1) (fun p => hθz _ p) hz
    rw [← image_trans, show Θ 1 z = ((Θ 1 z).1, c) from Prod.ext rfl hzc'] at h1
    set a := (Θ 1 z).1
    have hlin : ∀ v : ℂ × ℝ, fderiv ℝ (linearForm c g Λ) (a, c) v =
        fderiv ℝ g a v.1 + v.2 * Λ a := fun v => by
      have h := (((hg.differentiable (by simp) a).hasFDerivAt.comp (a, c) hasFDerivAt_fst).add
        (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := (a, c))).sub_const c).mul
          ((hΛ.differentiable (by simp) a).hasFDerivAt.comp (a, c) hasFDerivAt_fst)))
      rw [show fderiv ℝ (linearForm c g Λ) (a, c) = _ from h.fderiv]
      simp [mul_comm]
    obtain ⟨h2, h3, h4⟩ := h1.of_agree (G := linearForm c g Λ) (by
        filter_upwards [(Continuous.continuousAt (by fun_prop : Continuous fun q : ℂ × ℝ =>
          |q.2 - c|)).eventually_lt continuousAt_const (by simpa using hε)] with q hq
        rw [image_unitBall_eq]
        exact le_iff_lt_or_eq.trans ((or_congr (hψ q hq.le).2 (hψ q hq.le).1).trans
          le_iff_lt_or_eq.symm))
      ((contDiff_linearForm hg hΛ).differentiable (by simp) _) (fun h0 hz0 => by
        simp only [linearForm, sub_self, zero_mul, add_zero] at h0
        have hg0 : fderiv ℝ g a = 0 := ContinuousLinearMap.ext fun u => by
          simpa [hlin] using DFunLike.congr_fun hz0 (u, 0)
        have hΛ0 : Λ a = 0 := by simpa [hlin] using DFunLike.congr_fun hz0 (0, 1)
        have h1 := (hΛ1.filter_mono (nhds_le_nhdsSet (hcrit a h0 hg0))).self_of_nhds.1
        simp [hΛ0] at h1)
    refine ⟨by simpa [linearForm] using h2,
      ContinuousLinearMap.ext fun u => by simpa [hlin] using h3 u, by simpa [hlin] using h4⟩
  set v : Fin 2 → ℂ := ![(Θ 1 x).1, (Θ 1 y).1]
  obtain ⟨hx0, hx1, hx2⟩ := himg x τ hx hxc
  obtain ⟨hy0, hy1, hy2⟩ := himg y υ hy hyc
  have hΛx : 0 < Λ (v 0) := (mul_pos_iff_of_pos_left hτ).1 hx2
  have hΛy : Λ (v 1) < 0 := by
    show Λ (Θ 1 y).1 < 0
    nlinarith
  have hne : v 0 ≠ v 1 := fun h => by rw [h] at hΛx; exact lt_asymm hΛx hΛy
  have hmem : ∀ i, v i ∈ tangencies F c := Fin.forall_fin_two.2
    ⟨hcrit _ hx0 hx1, hcrit _ hy0 hy1⟩
  have hall : ∀ a ∈ tangencies F c, ∃ i, a = v i := fun a ha => by
    have h0 := hmem 0; have h1 := hmem 1
    rw [htan, mem_insert_iff, mem_singleton_iff] at ha h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases ha with ha | ha
    all_goals
      first
      | exact absurd (h0.trans h1.symm) hne
      | exact ⟨0, ha.trans h0.symm⟩
      | exact ⟨1, ha.trans h1.symm⟩
  have hgraph : ∀ i, ∀ᶠ a in 𝓝 (v i), Λ a = Λ (v i) ∧ |Λ a| = 1 ∧ F (a, c - g a * Λ a) = 0 := by
    intro i
    have h := hΛ1.filter_mono (nhds_le_nhdsSet (hmem i))
    have hone := h.self_of_nhds.1
    filter_upwards [h, Metric.tendsto_nhds.1 (hΛ.continuous.tendsto (v i)) 1 one_pos] with a ha hd
    refine ⟨?_, ha⟩
    rw [Real.dist_eq] at hd
    rcases abs_eq (zero_le_one' ℝ) |>.1 ha.1 with h | h <;>
      rcases abs_eq (zero_le_one' ℝ) |>.1 hone with h' | h' <;> rw [h, h'] at hd ⊢ <;>
      norm_num at hd
  have hΛx' : Λ (v 0) = 1 := by
    have := (hgraph 0).self_of_nhds.2.1
    rwa [abs_of_pos hΛx] at this
  have hΛy' : Λ (v 1) = -1 := by
    have := (hgraph 1).self_of_nhds.2.1
    rw [abs_of_neg hΛy] at this
    linarith
  obtain ⟨R, hR, hball⟩ : ∃ R > 0, 2 * R ≤ dist (v 0) (v 1) ∧
      ∀ i, ∀ a ∈ ball (v i) R, Λ a = Λ (v i) := by
    have h : ∀ᶠ R in 𝓝[>] (0 : ℝ), 2 * R ≤ dist (v 0) (v 1) ∧
        ∀ i, ∀ a ∈ ball (v i) R, Λ a = Λ (v i) := by
      refine (Eventually.mono (nhdsWithin_le_nhds (eventually_lt_nhds (half_pos (dist_pos.2 hne))))
        fun R hR => by linarith).and (eventually_all.2 fun i => ?_)
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hgraph i)
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with R hR a ha
      exact (hr' a (ball_subset_ball hR.le ha)).1
    obtain ⟨R, hR, hR0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨R, hR0, hR⟩
  refine ⟨Θ, g, Λ, v, Prod.fst '' (φ '' unitBall) ∪ tsupport Λ, ε, R, hΘ,
    fun p => by show θ (0 * β p.2) p = p; rw [zero_mul, hθ0], fun s p => hθz _ p,
    fun s p hp => by show θ (s * β p.2) p = p; rw [hβ0 _ hp, mul_zero, hθ0], hε, hεδ, hg, hΛ,
    ((isCompact_unitBall.image φ.contDiff.continuous).image continuous_fst).union hΛc,
    fun a ha => ⟨?_, image_eq_zero_of_notMem_tsupport fun h => ha (.inr h)⟩,
    Fin.forall_fin_two.2 ⟨⟨hx0, hx1⟩, hy0, hy1⟩, fun i w hw => ?_, fun i hiso => ?_,
    fun a h1 h2 => hall a (hcrit a h1 h2), hR, ball_disjoint_ball (by linarith [hball.1]),
    fun a ha => (hball.2 0 a ha).trans hΛx', fun a ha => (hball.2 1 a ha).trans hΛy', hψ⟩
  · obtain ⟨e1, e2⟩ := hsign a
    have hFa : ¬ F (a, c) ≤ 0 := fun h =>
      ha (.inl ⟨(a, c), by rw [image_unitBall_eq]; exact h, rfl⟩)
    exact lt_of_le_of_ne (not_lt.1 fun h => hFa (e1.2 h).le) fun h => hFa (e2.2 h.symm).le
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = Λ (v i) := ⟨_, rfl⟩
    have hσ0 : σ ≠ 0 := by
      have := (hgraph i).self_of_nhds.2.1
      rw [← hσ] at this
      intro h
      simp [h] at this
    have hv0 : g (v i) = 0 ∧ fderiv ℝ g (v i) = 0 :=
      (Fin.forall_fin_two (p := fun i => g (v i) = 0 ∧ fderiv ℝ g (v i) = 0)).2
        ⟨⟨hx0, hx1⟩, hy0, hy1⟩ i
    set η : ℂ → ℝ := fun a => c - σ * g a
    have hη1 : fderiv ℝ η = fun a => -(σ • fderiv ℝ g a) := funext fun a =>
      (((hg.differentiable (by simp) a).hasFDerivAt.const_mul σ).const_sub c).fderiv
    have hηv : η (v i) = c := by simp [η, hv0.1]
    refine eq_zero_of_graph_hessian (η := η) hF (contDiff_const.sub (contDiff_const.mul hg))
      ((hgraph i).mono fun a ha => by
        show F (a, c - σ * g a) = 0
        rw [hσ, mul_comm, ← ha.1]
        exact ha.2.2)
      (by simp [hη1, hv0.2]) (fun a => ?_) (fun w => ?_) ?_
    · rw [hηv]
      exact DFunLike.congr_fun (hmem i).2 a
    · rw [hηv]
      refine hnd (v i, c) ?_ w
      have := hmem i
      rw [htan, mem_insert_iff, mem_singleton_iff] at this
      exact this.imp (fun e => Prod.ext e hxc.symm) fun e => Prod.ext e hyc.symm
    · have h2 : HasFDerivAt (fderiv ℝ η) (-(σ • fderiv ℝ (fderiv ℝ g) (v i))) (v i) := by
        rw [hη1]
        exact (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          (v i)).hasFDerivAt.const_smul σ).neg
      rw [h2.fderiv]
      simp [hw]
  · -- an isolated zero would be a component of the section
    obtain ⟨z, hz, hzi⟩ : ∃ z, (z = x ∨ z = y) ∧ (Θ 1 z).1 = v i :=
      (Fin.forall_fin_two (p := fun i => ∃ z, (z = x ∨ z = y) ∧ (Θ 1 z).1 = v i)).2
        ⟨⟨x, .inl rfl, rfl⟩, y, .inr rfl, rfl⟩ i
    set S := frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {c}
    have hyS : y ∈ S := connectedComponentIn_subset _ _ hconn
    have hxS : x ∈ S := connectedComponentIn_nonempty_iff.1 ⟨y, hconn⟩
    have hzS : z ∈ S := by rcases hz with rfl | rfl <;> assumption
    have hiso' : ∀ᶠ p in 𝓝[S] z, p = z := by
      have ht : Tendsto (fun p => (Θ 1 p).1) (𝓝 z) (𝓝 (v i)) :=
        hzi ▸ ((continuous_fst.comp (Θ 1).contDiff.continuous).tendsto z)
      filter_upwards [(ht.mono_left nhdsWithin_le_nhds).eventually
        (eventually_nhdsWithin_iff.1 hiso), self_mem_nhdsWithin] with p hp ⟨hp0, hpc⟩
      have e : Θ 1 p = ((Θ 1 p).1, c) := Prod.ext rfl ((hθz _ p).trans hpc)
      by_contra hne'
      have h0 : (Θ 1 p).1 ≠ v i := fun h => hne' (EquivLike.injective (Θ 1) (by
        rw [e, h, ← hzi]
        exact (Prod.ext rfl ((hθz _ z).trans hzS.2) : Θ 1 z = ((Θ 1 z).1, c)).symm))
      refine hp h0 ?_
      have hfr : ballFun ψ (Θ 1 p) = 0 := by
        rw [frontier_image_unitBall] at hp0
        show F ((Θ 1).symm (Θ 1 p)) = 0
        rw [(Θ 1).symm_apply_apply]
        exact hp0
      have := (hψ (Θ 1 p) (by
        rw [show (Θ 1 p).2 = c from (hθz _ p).trans hpc]
        simp [hε.le])).1.1 hfr
      simpa [linearForm, show (Θ 1 p).2 = c from (hθz _ p).trans hpc] using this
    have hsingle : connectedComponentIn S z ⊆ {z} := by
      obtain ⟨O, hO, hzO, hOS⟩ := mem_nhdsWithin.1 hiso'
      intro p hp
      by_contra hpz
      obtain ⟨q, hq, hqO, hqz⟩ := isPreconnected_connectedComponentIn (F := S) (x := z) O {z}ᶜ hO
        isOpen_compl_singleton (fun q hq => by
          by_cases h : q = z
          exacts [.inl (h ▸ hzO), .inr h])
        ⟨z, mem_connectedComponentIn hzS, hzO⟩ ⟨p, hp, hpz⟩
      exact hqz (hOS ⟨hqO, connectedComponentIn_subset _ _ hq⟩)
    have hxy : x ≠ y := fun h => hne (by show (Θ 1 x).1 = (Θ 1 y).1; rw [h])
    rcases hz with rfl | rfl
    · exact hxy (hsingle hconn).symm
    · refine hxy (hsingle ?_)
      rw [← connectedComponentIn_eq hconn]
      exact mem_connectedComponentIn hxS

/-- **The plane function at a bad level**: blended to saddles in two charts, without a critical
zero but the two centres, also after adding small multiples of `Λ`. -/
theorem exists_plane_saddles {g Λ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ)
    {K : Set ℂ} (hK : IsCompact K) (hout : ∀ a ∉ K, 0 < g a ∧ Λ a = 0) {v : Fin 2 → ℂ}
    (hv : ∀ i, g (v i) = 0 ∧ fderiv ℝ g (v i) = 0)
    (hH : ∀ i w, fderiv ℝ (fderiv ℝ g) (v i) w = 0 → w = 0)
    (hiso : ∀ i, ¬ ∀ᶠ a in 𝓝[≠] v i, g a ≠ 0)
    (hcrit : ∀ a, g a = 0 → fderiv ℝ g a = 0 → ∃ i, a = v i) {R : ℝ} (hR : 0 < R)
    (hdisj : Disjoint (ball (v 0) R) (ball (v 1) R))
    (hΛ0 : ∀ a ∈ ball (v 0) R, Λ a = 1) (hΛ1 : ∀ a ∈ ball (v 1) R, Λ a = -1) :
    ∃ (g' : ℂ → ℝ) (ψ : Fin 2 → ℂ ≃ₘ[ℝ] ℂ) (f : Fin 2 → ℝ) (K' : Set ℂ) (ε₁ : ℝ),
      ContDiff ℝ ∞ g' ∧ (∀ i, 0 < f i) ∧ (∀ i, ψ i 0 = v i) ∧
      (∀ i, ψ i '' closedBall 0 2 ⊆ ball (v i) R) ∧
      (∀ i w, ‖w‖ ≤ 2 → g' (ψ i w) = f i * saddleForm w) ∧
      IsCompact K' ∧ (∀ a ∉ K', g' a = g a ∧ 0 < g a ∧ Λ a = 0) ∧ 0 < ε₁ ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, |a| ≤ ε₁ → ∀ u, g u + θ * (g' u - g u) + a * Λ u = 0 →
        fderiv ℝ (fun y => g y + θ * (g' y - g y) + a * Λ y) u = 0 → a = 0 ∧ ∃ i, u = v i := by
  have hb : ∀ i, ∃ (g' : ℂ → ℝ) (ψ : ℂ ≃ₘ[ℝ] ℂ) (f δ : ℝ), 0 < f ∧ 0 < δ ∧ δ ≤ R ∧
      ContDiff ℝ ∞ g' ∧ (∀ u ∉ closedBall (v i) (δ / 2), g' u = g u) ∧ ψ 0 = v i ∧
      ψ '' closedBall 0 2 ⊆ ball (v i) δ ∧ (∀ w, ‖w‖ ≤ 2 → g' (ψ w) = f * saddleForm w) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u ∈ ball (v i) δ,
        fderiv ℝ (fun y => g y + θ * (g' y - g y)) u = 0 → u = v i := fun i =>
    ((eventually_ne_zero_or_exists_saddle_blend hg (hv i).1 (hv i).2 (hH i)).resolve_left
      (hiso i)) R hR
  choose gi ψ f δ hf hδ hδR hgi hgout hψ0 hψR hψf hblend using hb
  have hsub : ∀ i, ball (v i) (δ i) ⊆ ball (v i) R := fun i => ball_subset_ball (hδR i)
  set g' : ℂ → ℝ := fun u => g u + (gi 0 u - g u) + (gi 1 u - g u)
  have hg' : ContDiff ℝ ∞ g' := (hg.add ((hgi 0).sub hg)).add ((hgi 1).sub hg)
  have hother : ∀ i j, i ≠ j → ∀ u ∈ ball (v i) R, gi j u = g u := fun i j hij u hu => by
    refine hgout j u fun h => ?_
    have h' : u ∈ ball (v j) R := hsub j (closedBall_subset_ball (half_lt_self (hδ j)) h)
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [disjoint_left.1 hdisj hu h', disjoint_left.1 hdisj h' hu]
  have hloc : ∀ i, ∀ u ∈ ball (v i) R, g' u = gi i u := Fin.forall_fin_two.2
    ⟨fun u hu => by simp [g', hother 0 1 (by simp) u hu],
      fun u hu => by simp [g', hother 1 0 (by simp) u hu]⟩
  have hcl : ∀ u, (∀ i, u ∉ closedBall (v i) (δ i / 2)) → g' u = g u := fun u hu => by
    simp [g', hgout 0 u (hu 0), hgout 1 u (hu 1)]
  set K' := K ∪ (closedBall (v 0) R ∪ closedBall (v 1) R)
  have hK' : IsCompact K' :=
    hK.union ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
  have hKout : ∀ u ∉ K', g' u = g u ∧ 0 < g u ∧ Λ u = 0 := fun u hu =>
    ⟨hcl u (Fin.forall_fin_two.2
      ⟨fun h => hu (.inr (.inl (closedBall_subset_closedBall (by linarith [hδ 0, hδR 0]) h))),
        fun h => hu (.inr (.inr (closedBall_subset_closedBall (by linarith [hδ 1, hδR 1]) h)))⟩),
      hout u fun h => hu (.inl h)⟩
  set C := K' \ (ball (v 0) (δ 0) ∪ ball (v 1) (δ 1))
  have hC : IsCompact C := hK'.diff (isOpen_ball.union isOpen_ball)
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℂ => g q.2 + q.1 * (g' q.2 - g q.2) :=
    (hg.comp contDiff_snd).add
      (contDiff_fst.mul ((hg'.comp contDiff_snd).sub (hg.comp contDiff_snd)))
  have hfree : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ u ∈ C, g u + θ * (g' u - g u) = 0 →
      fderiv ℝ (fun y => g y + θ * (g' y - g y)) u ≠ 0 := by
    intro θ _ u hu h0 hd
    have hu' : ∀ i, u ∉ closedBall (v i) (δ i / 2) := Fin.forall_fin_two.2
      ⟨fun h => hu.2 (.inl (closedBall_subset_ball (half_lt_self (hδ 0)) h)),
        fun h => hu.2 (.inr (closedBall_subset_ball (half_lt_self (hδ 1)) h))⟩
    have hev : (fun y => g y + θ * (g' y - g y)) =ᶠ[𝓝 u] g := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (hu' 0),
        isClosed_closedBall.isOpen_compl.mem_nhds (hu' 1)] with y h1 h2
      simp [hcl y (Fin.forall_fin_two.2 ⟨h1, h2⟩)]
    rw [hev.fderiv_eq] at hd
    obtain ⟨i, rfl⟩ := hcrit u (by simpa [hcl u hu'] using h0) hd
    exact hu' i (mem_closedBall_self (by linarith [hδ i]))
  obtain ⟨e, he, hsmall⟩ := Metric.eventually_nhds_iff.1
    (eventually_no_critical_zero hG hΛ hC hfree)
  refine ⟨g', ψ, f, K', e / 2, hg', hf, hψ0, fun i => (hψR i).trans (hsub i),
    fun i w hw => by
      rw [hloc i _ (hsub i (hψR i (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw))))]
      exact hψf i w hw,
    hK', hKout, half_pos he, fun θ hθ a ha u h0 hd => ?_⟩
  by_cases hball : ∃ i, u ∈ ball (v i) (δ i)
  · obtain ⟨i, hi⟩ := hball
    have hΛi : ∀ y ∈ ball (v i) R, Λ y = Λ (v i) ∧ Λ (v i) ≠ 0 :=
      (Fin.forall_fin_two (p := fun i => ∀ y ∈ ball (v i) R, Λ y = Λ (v i) ∧ Λ (v i) ≠ 0)).2
        ⟨fun y hy => by simp [hΛ0 y hy, hΛ0 _ (mem_ball_self hR)],
          fun y hy => by simp [hΛ1 y hy, hΛ1 _ (mem_ball_self hR)]⟩ i
    have hev : (fun y => g y + θ * (g' y - g y) + a * Λ y) =ᶠ[𝓝 u]
        fun y => g y + θ * (gi i y - g y) + a * Λ (v i) := by
      filter_upwards [isOpen_ball.mem_nhds (hsub i hi)] with y hy
      rw [hloc i y hy, (hΛi y hy).1]
    rw [hev.fderiv_eq, fderiv_add_const] at hd
    obtain rfl := hblend i θ hθ u hi hd
    have hz : gi i (v i) = 0 := by
      have := hψf i 0 (by simp)
      simpa [hψ0, saddleForm] using this
    rw [hloc i _ (mem_ball_self hR), hz, (hv i).1] at h0
    simp [(hΛi _ (mem_ball_self hR)).2] at h0
    exact ⟨h0, i, rfl⟩
  · push Not at hball
    exfalso
    by_cases huK : u ∈ K'
    · exact hsmall (y := a) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith) θ hθ u
        ⟨huK, fun h => h.elim (hball 0) (hball 1)⟩ h0 hd
    · obtain ⟨h1, h2, h3⟩ := hKout u huK
      rw [h1, h3] at h0
      simp at h0
      linarith

/-- **The normal form at a bad level.** -/
theorem exists_bandBall (hφ : IsPositive φ) (hδ : 0 < δ) {x y : ℂ × ℝ} {τ υ : ℝ}
    (hx : IsTangency (φ '' unitBall) x τ) (hτ : 0 < τ) (hy : IsTangency (φ '' unitBall) y υ)
    (hυ : υ < 0) (hxc : x.2 = c) (hyc : y.2 = c)
    (honly : ∀ z ρ, IsTangency (φ '' unitBall) z ρ → |z.2 - c| ≤ δ → z = x ∨ z = y)
    (hnd : ∀ z, z = x ∨ z = y → ∀ w : ℂ × ℝ, fderiv ℝ (ballFun φ) z w = 0 →
      (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun φ)) z w (v, 0) = 0) → w = 0)
    (hconn : y ∈ connectedComponentIn (frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {c}) x) :
    ∃ (X : SaddlePair) (Θ P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)),
      X.level = c ∧ 0 < X.side ∧ 0 < X.unit ∧ 4 * X.unit < δ ∧ IsDiffeoPath Θ ∧ (∀ p, Θ 0 p = p) ∧
      (∀ s p, (Θ s p).2 = p.2) ∧ (∀ s p, δ ≤ |p.2 - c| → Θ s p = p) ∧ IsDiffeoPath P ∧
      P 0 = φ.trans (Θ 1) ∧ (∀ t, IsPositive (P t)) ∧ X.IsSlabBall 5 0 0 (P 1 '' unitBall) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ p, δ ≤ |p.2 - c| → (p ∈ P s '' unitBall ↔ p ∈ φ '' unitBall)) ∧
        ∀ z ρ, IsTangency (P s '' unitBall) z ρ →
          z = (X.chart 0 0, c) ∧ 0 < ρ ∨ z = (X.chart 1 0, c) ∧ ρ < 0 ∨
            IsTangency (φ '' unitBall) z ρ ∧ δ < |z.2 - c| := by
  obtain ⟨Θ, g, Λ, v, K, ε, R, hΘ, hΘ0, hΘz, hΘfix, hε, hεδ, hg, hΛ, hK, hout, hv, hH, hiso, hcrit,
    hR, hdisj, hΛ0, hΛ1, hψ⟩ := exists_slab_saddles hδ hx hτ hy hυ hxc hyc honly hnd hconn
  obtain ⟨g', ch, f, K', ε₁, hg', hf, hch0, hchR, hchf, hK', hKout, hε₁, hgood⟩ :=
    exists_plane_saddles hg hΛ hK hout hv hH hiso hcrit hR hdisj hΛ0 hΛ1
  set e := min ε ε₁
  have he : 0 < e := lt_min hε hε₁
  have hcentre : ∀ i, g' (v i) = 0 := fun i => by
    simpa [hch0, saddleForm] using hchf i 0 (by simp)
  obtain ⟨Rb, hRb⟩ := hK'.isBounded.subset_closedBall 0
  let X : SaddlePair :=
    { side := 1
      level := c
      unit := e / 40
      planeFun := g'
      chart := ch
      factor := f
      side_ne_zero := one_ne_zero
      unit_ne_zero := by positivity
      factor_pos := hf
      contDiff_planeFun := hg'
      planeFun_chart := hchf
      disjoint_chart := hdisj.mono (hchR 0) (hchR 1)
      eq_centre_of_critical := fun u h0 hd => by
        obtain ⟨-, i, hi⟩ := hgood 1 ⟨zero_le_one, le_rfl⟩ 0 (by simp [hε₁.le]) u
          (by simpa using h0) (by simpa using hd)
        fin_cases i
        exacts [.inl (hi.trans (hch0 0).symm), .inr (hi.trans (hch0 1).symm)]
      exists_outside := ⟨Rb + 1, fun u hu => by
        obtain ⟨h1, h2, -⟩ := hKout u fun h => by
          have := hRb h
          rw [mem_closedBall_zero_iff] at this
          linarith
        simpa [h1] using h2⟩ }
  have hE8 : ∀ ζ : ℝ, |ζ| ≤ 5 → |e / 40 * ζ| ≤ e / 8 := fun ζ hζ => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < e / 40)]
    nlinarith
  set β : ℝ → ℝ := fun z =>
    Real.smoothTransition ((e ^ 2 / 16 - (z - c) ^ 2) / (3 * e ^ 2 / 64))
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  have hβI : ∀ z, β z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβ1 : ∀ z, |z - c| ≤ e / 8 → β z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity), ← sq_abs (z - c)]
    nlinarith [abs_nonneg (z - c)]
  have hβ0 : ∀ z, e / 4 ≤ |z - c| → β z = 0 := fun z hz => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    rw [← sq_abs (z - c)]
    nlinarith
  set m₁ : ℝ → ℝ := fun θ => Real.smoothTransition (2 * θ)
  set m₂ : ℝ → ℝ := fun θ => Real.smoothTransition (2 * θ - 1)
  have hm₁ : ContDiff ℝ ∞ m₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hm₂ : ContDiff ℝ ∞ m₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set w : ℝ → ℝ := fun z => saddleWeight ((z - c) / (e / 40))
  set E : ℝ → ℝ → ℂ → ℝ := fun θ z u => g u + m₁ θ * (g' u - g u) + (1 - m₂ θ) * (z - c) * Λ u +
    m₂ θ * w z * (f 0 * saddleBump ((ch 0).symm u) - f 1 * saddleBump ((ch 1).symm u))
  set H : ℝ × (ℂ × ℝ) → ℝ := fun q => E (q.1 * β q.2.2) q.2.2 q.2.1
  have hθs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.1 * β q.2.2 :=
    contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))
  have hu : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.2 - c :=
    (contDiff_snd.comp contDiff_snd).sub contDiff_const
  have hHs : ContDiff ℝ ∞ H :=
    ((((hg.comp hu).add ((hm₁.comp hθs).mul ((hg'.comp hu).sub (hg.comp hu)))).add
      (((contDiff_const.sub (hm₂.comp hθs)).mul hz).mul (hΛ.comp hu))).add
      (((hm₂.comp hθs).mul (contDiff_saddleWeight.comp (hz.div_const _))).mul
        ((contDiff_const.mul ((X.contDiff_chartBump 0).comp hu)).sub
          (contDiff_const.mul ((X.contDiff_chartBump 1).comp hu)))))
  have hedge : ∀ (s : ℝ) (p : ℂ × ℝ), s * β p.2 = 0 → H (s, p) = linearForm c g Λ p :=
    fun s p h => by
      simp [H, E, h, m₁, m₂, linearForm, Real.smoothTransition.zero_of_nonpos]
  -- the section is critical at zeros only at the centres on the middle level
  have hEcrit : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ z u, |z - c| ≤ e → E θ z u = 0 →
      fderiv ℝ (E θ z) u = 0 → z = c ∧ ∃ i, u = v i := by
    intro θ _ z u hz h0 hd
    by_cases hm : m₂ θ = 0
    · have e1 : E θ z = fun y => g y + m₁ θ * (g' y - g y) + (z - c) * Λ y := funext fun y => by
        simp [E, hm]
      rw [e1] at h0 hd
      obtain ⟨h1, hi⟩ := hgood (m₁ θ) ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩ (z - c) (hz.trans (min_le_right _ _)) u h0 hd
      exact ⟨sub_eq_zero.1 h1, hi⟩
    · have hθ : 0 < 2 * θ - 1 := not_le.1 fun h => hm (Real.smoothTransition.zero_of_nonpos h)
      have hm1 : m₁ θ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hm0 : 0 < m₂ θ := Real.smoothTransition.pos_of_pos hθ
      have hm2 : 0 ≤ 1 - m₂ θ := sub_nonneg.2 (Real.smoothTransition.le_one _)
      set a := (1 - m₂ θ) * (z - c)
      set b := m₂ θ * w z
      have e1 : E θ z = fun y => X.sectionFun b (-b) y + a * Λ y := funext fun y => by
        simp only [E, hm1, SaddlePair.sectionFun, X, a, b]
        ring
      rw [e1] at h0 hd
      have hab : 0 ≤ a * b := by
        rcases lt_trichotomy (z - c) 0 with h | h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm2 h.le)
            (mul_nonpos_of_nonneg_of_nonpos hm0.le
              (saddleWeight_neg (div_neg_of_neg_of_pos h (by positivity))).le)
        · simp [a, h]
        · exact mul_nonneg (mul_nonneg hm2 h.le)
            (mul_nonneg hm0.le (saddleWeight_pos (div_pos h (by positivity))).le)
      obtain ⟨i, hi, hcancel⟩ := X.eq_centre_of_critical_section (E := fun y => a * Λ y)
        (contDiff_const.mul hΛ) (e := ![a, -a]) (b := ![b, -b])
        (Fin.forall_fin_two.2
          ⟨fun y hy => by
            simp [hΛ0 _ (hchR 0 (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy.le))), X],
          fun y hy => by
            simp [hΛ1 _ (hchR 1 (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy.le))), X]⟩)
        (Fin.forall_fin_two.2 ⟨by simpa using hab, by simpa using hab⟩)
        (fun y h₀ h₁ hy hdy => by
          obtain ⟨-, i, hi⟩ := hgood 1 ⟨zero_le_one, le_rfl⟩ a
            (by
              rw [abs_mul, abs_of_nonneg hm2]
              nlinarith [hz.trans (min_le_right ε ε₁), abs_nonneg (z - c)]) y
            (by simpa [X] using hy) (by simpa [X] using hdy)
          have hmem : y ∈ ch i '' closedBall 0 1 := ⟨0, by simp, (hch0 i).trans hi.symm⟩
          fin_cases i
          exacts [h₀ hmem, h₁ hmem])
        (by simpa using h0) (by simpa using hd)
      refine ⟨by_contra fun hzc => ?_, i, hi.trans (hch0 i)⟩
      have hsum : a + b * f i = 0 := by
        fin_cases i <;> simp [X] at hcancel ⊢ <;> linarith
      rcases lt_or_gt_of_ne hzc with h | h
      · have hw : w z < 0 := saddleWeight_neg (div_neg_of_neg_of_pos (by linarith) (by positivity))
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hm2 (sub_nonpos.2 h.le),
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm0 hw) (hf i)]
      · have hw : 0 < w z := saddleWeight_pos (div_pos (by linarith) (by positivity))
        nlinarith [mul_nonneg hm2 (sub_nonneg.2 h.le), mul_pos (mul_pos hm0 hw) (hf i)]
  have hfd : ∀ (s : ℝ) (p : ℂ × ℝ) (u : ℂ), fderiv ℝ (fun q => H (s, q)) p (u, 0) =
      fderiv ℝ (E (s * β p.2) p.2) p.1 u := fun s p u => by
    rw [show fderiv ℝ (E (s * β p.2) p.2) p.1 = _ from (hasFDerivAt_slice (F := fun q => H (s, q))
      (x := p.1) (z := p.2)
      ((hHs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)).fderiv]
    rfl
  have hHcrit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, |p.2 - c| ≤ e → H (s, p) = 0 →
      (∀ u : ℂ, fderiv ℝ (fun q => H (s, q)) p (u, 0) = 0) →
      (p = (ch 0 0, c) ∧ 0 < fderiv ℝ (fun q => H (s, q)) p (0, 1)) ∨
        (p = (ch 1 0, c) ∧ fderiv ℝ (fun q => H (s, q)) p (0, 1) < 0) := by
    intro s hs p hp h0 hd
    obtain ⟨hpc, i, hi⟩ := hEcrit _ ⟨mul_nonneg hs.1 (hβI _).1,
      mul_le_one₀ hs.2 (hβI _).1 (hβI _).2⟩ p.2 p.1 hp h0
      (ContinuousLinearMap.ext fun u => by rw [← hfd]; exact hd u)
    obtain rfl : p = (v i, c) := Prod.ext hi hpc
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = Λ (v i) := ⟨_, rfl⟩
    have hbump : f 0 * saddleBump ((ch 0).symm (v i)) - f 1 * saddleBump ((ch 1).symm (v i)) =
        σ * f i := by
      have h1 : ∀ j, saddleBump ((ch j).symm (v j)) = 1 := fun j => by
        rw [← hch0 j, (ch j).symm_apply_apply]
        exact saddleBump_eq_one (by simp)
      have h2 : ∀ j k, j ≠ k → saddleBump ((ch j).symm (v k)) = 0 := fun j k hjk =>
        saddleBump_eq_zero (not_lt.1 fun hlt => by
          have h' : v k ∈ ch j '' closedBall 0 2 :=
            ⟨_, mem_closedBall_zero_iff.2 (by linarith), (ch j).apply_symm_apply _⟩
          have h'' : v k ∈ ball (v k) R := mem_ball_self hR
          rcases (show j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [disjoint_left.1 hdisj (hchR 0 h') h'', disjoint_left.1 hdisj h'' (hchR 1 h')])
      fin_cases i
      · simp at hσ ⊢
        simp [hσ, hΛ0 _ (mem_ball_self hR), h1, h2]
      · simp at hσ ⊢
        simp [hσ, hΛ1 _ (mem_ball_self hR), h1, h2]
    set k := (1 - m₂ s) + m₂ s * (deriv saddleWeight 0 / (e / 40)) * f i
    have hk : 0 < k := by
      rcases (Real.smoothTransition.nonneg (2 * s - 1)).lt_or_eq with h | h
      · have : 0 < m₂ s * (deriv saddleWeight 0 / (e / 40)) * f i :=
          mul_pos (mul_pos h (div_pos deriv_saddleWeight_zero_pos (by positivity))) (hf i)
        have hle : m₂ s ≤ 1 := Real.smoothTransition.le_one _
        simp only [k]
        linarith
      · simp [k, m₂, ← h]
    have hvert : fderiv ℝ (fun q => H (s, q)) (v i, c) (0, 1) = σ * k := by
      have h1 := (hasDerivAt_vertical (F := fun q => H (s, q)) (x := v i) (z := c)
        ((hHs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)).deriv
      rw [vertDeriv] at h1
      rw [← h1]
      have hev : (fun z => H (s, (v i, z))) =ᶠ[𝓝 c]
          fun z => σ * ((1 - m₂ s) * (z - c) + m₂ s * w z * f i) := by
        filter_upwards [(Continuous.continuousAt (by fun_prop : Continuous fun z : ℝ =>
          |z - c|)).eventually_lt continuousAt_const
          (show |c - c| < e / 8 by simpa using by positivity)] with z hz
        simp only [H, E, hβ1 z hz.le, mul_one, (hv i).1, hcentre, hbump, hσ]
        ring
      refine (HasDerivAt.congr_of_eventuallyEq ?_ hev).deriv
      have hw' : HasDerivAt w (deriv saddleWeight 0 / (e / 40)) c := by
        have h := ((contDiff_saddleWeight.differentiable (by simp) 0).hasDerivAt).comp_of_eq c
          (((hasDerivAt_id c).sub_const c).div_const (e / 40)) (by simp)
        exact h.congr_deriv (by ring)
      exact (((((hasDerivAt_id c).sub_const c).const_mul (1 - m₂ s)).add
        ((hw'.const_mul (m₂ s)).mul_const (f i))).const_mul σ).congr_deriv (by simp only [k]; ring)
    rw [hvert]
    fin_cases i
    · simp at hσ ⊢
      exact .inl ⟨(hch0 0).symm, by simpa [hσ, hΛ0 _ (mem_ball_self hR)] using hk⟩
    · simp at hσ ⊢
      exact .inr ⟨(hch0 1).symm, by simpa [hσ, hΛ1 _ (mem_ball_self hR)] using hk⟩
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, |p.2 - c| ≤ e → H (s, p) = 0 →
      p ∈ K' ×ˢ Icc (c - e) (c + e) ∪ (ch 0 '' closedBall 0 1 ∪ ch 1 '' closedBall 0 1) ×ˢ
        Icc (c - e) (c + e) := by
    intro s _ p hp h0
    have hI : p.2 ∈ Icc (c - e) (c + e) := by
      rw [abs_le] at hp
      exact ⟨by linarith, by linarith⟩
    by_contra hmem
    simp only [mem_union, mem_prod, hI, and_true, not_or] at hmem
    obtain ⟨h1, h2, h3⟩ := hKout p.1 hmem.1
    have hb : ∀ i, p.1 ∉ ch i '' closedBall 0 1 → saddleBump ((ch i).symm p.1) = 0 := fun i hi =>
      saddleBump_eq_zero (not_lt.1 fun h =>
        hi ⟨_, mem_closedBall_zero_iff.2 h.le, (ch i).apply_symm_apply _⟩)
    simp [H, E, h1, h3, hb 0 hmem.2.1, hb 1 hmem.2.2] at h0
    linarith
  obtain ⟨P, hP, hP0, hPpos, hPs⟩ := exists_band_path (φ := φ.trans (Θ 1)) (c := c) (ε := e)
    (hφ.trans (IsPositive.of_path hΘ (s := 0) (by
      rw [show Θ 0 = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ from Diffeomorph.ext hΘ0]
      exact .refl) 1)) he hHs
    ((hK'.prod isCompact_Icc).union
      ((((isCompact_closedBall _ _).image (ch 0).contDiff.continuous).union
        ((isCompact_closedBall _ _).image (ch 1).contDiff.continuous)).prod isCompact_Icc)) hzero
    (fun s _ p hp hp' => by
      rw [hedge s p (by rw [hβ0 _ (by linarith), mul_zero])]
      obtain ⟨e1, e2⟩ := hψ p (hp.trans (min_le_left _ _))
      exact ⟨e1.symm, e2.symm⟩)
    (fun p hp => by
      rw [hedge 0 p (zero_mul _)]
      obtain ⟨e1, e2⟩ := hψ p (hp.trans (min_le_left _ _))
      exact ⟨e1.symm, e2.symm⟩)
    (fun s hs p hp h0 hd => by
      rcases hHcrit s hs p hp h0 (fun u => by rw [hd]; rfl) with ⟨-, h⟩ | ⟨-, h⟩ <;>
        simp [hd] at h)
  have he8 : e / 8 ≤ e := by linarith
  refine ⟨X, Θ, P, rfl, one_pos, by show 0 < e / 40; positivity, ?_, hΘ, hΘ0, hΘz, hΘfix, hP, hP0,
    hPpos,
    ⟨⟨P 1, hPpos 1, rfl⟩, fun p hp => ?_⟩, fun s hs => ⟨fun p hp => ?_, fun z ρ hz => ?_⟩⟩
  · show 4 * (e / 40) < δ
    linarith [min_le_left ε ε₁]
  · have ht : |p.2 - c| ≤ e / 8 := by
      have e1 : e / 40 * X.relHeight p = p.2 - c := by
        show e / 40 * ((p.2 - c) / (e / 40)) = _
        field_simp
      rw [← e1]
      exact hE8 _ hp
    rw [(hPs 1 ⟨zero_le_one, le_rfl⟩).1 p (ht.trans he8)]
    have : H (1, p) = X.slabFun 0 0 p := by
      simp only [H, E, one_mul, hβ1 _ ht, m₁, m₂, Real.smoothTransition.one_of_one_le,
        show (1 : ℝ) ≤ 2 * 1 by norm_num, show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num,
        SaddlePair.slabFun, SaddlePair.sectionFun, SaddlePair.relHeight, X, w, sub_zero]
      ring
    rw [this]
  · rw [(hPs s hs).2.1 p (by linarith [min_le_left ε ε₁]), image_trans]
    refine ⟨?_, fun h => ⟨p, h, hΘfix 1 p hp⟩⟩
    rintro ⟨q, hq, rfl⟩
    rw [hΘz] at hp
    rwa [hΘfix 1 q hp]
  · obtain ⟨hin, hfar⟩ := (hPs s hs).2.2 z ρ hz
    rcases lt_or_ge |z.2 - c| e with h | h
    · obtain ⟨h0, h1, h2⟩ := hin h
      rcases hHcrit s hs z h.le h0 h1 with ⟨hz', hk⟩ | ⟨hz', hk⟩
      · exact .inl ⟨hz', (mul_pos_iff_of_pos_right hk).1 h2⟩
      · exact .inr (.inl ⟨hz', by nlinarith⟩)
    · refine .inr (.inr ?_)
      have h1 := hfar (by linarith)
      rw [image_trans] at h1
      have h2 := isTangency_of_image_of_height (fun p => hΘz 1 p) h1
      have hheight : ((Θ 1).symm z).2 = z.2 := symm_snd_of_height (fun p => hΘz 1 p) z
      have hlt : δ < |z.2 - c| := by
        by_contra! hle
        rcases honly _ ρ h2 (by rwa [hheight]) with e1 | e1 <;>
          simp [← hheight, e1, hxc, hyc] at h <;> linarith
      have hzz : (Θ 1).symm z = z := by
        conv_lhs => rw [← hΘfix 1 z hlt.le]
        exact (Θ 1).symm_apply_apply z
      exact ⟨hzz ▸ h2, hlt⟩

end HandleCalculus.Gamma4

end
