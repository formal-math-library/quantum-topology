/-
The passages over the two sides of an upper circle at a crossing with a lower one.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.WindowTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.JoinedClass

/-!
# A window at a crossing

Let an upper circle cross a lower one at the start of an arc of the lower one.  Near the crossing
the two halves of a band of the upper circle lie on its two sides, and the angles of the points of
the lower circle on one side pass from the start to the end of the arc at most once, those on the
other side not at all.

## Main results

* `FarFloer.Cosmetic.exists_crossing_window`: the window.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.SpinClass FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {G : LowerFlow w' g} {L L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {a b : Fin g → Circle → S}

/-- **A window at a crossing.**  In an open set about the crossing the halves of the upper band
lie in two open sets, over each of which the passages from the start to the end of the lower arc
are constant, at most one and zero on one of them. -/
theorem exists_crossing_window (B : LowerFlow.Bands F L) (B' : LowerFlow.Bands G L')
    (hemb : Topology.IsEmbedding ι) (hrange : range ι = F.level) (hlev : G.level = F.level)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hFc : ∀ i, range (fun c => ι (a i c)) = F.circle i)
    (hGc : ∀ j, range (fun c => ι (b j c)) = G.circle j) (i j : Fin g) {Φ : ℝ → ℝ} {ρ : ℤ}
    (hρ : ρ = 1 ∨ ρ = -1) (hper : ∀ θ (k : ℤ), Φ (θ + k * (2 * π)) = Φ θ + ρ * k * (2 * π))
    (hmono : StrictMono fun t => (ρ : ℝ) * Φ t)
    (hΦ : ∀ θ, ι (a i (Circle.exp (Φ θ))) = B.param i (0, θ)) {θ₀ θ₁ ν₀ φ : ℝ}
    (hx : a i (Circle.exp (Φ θ₀)) = b j (Circle.exp φ))
    (hν : B'.param j (0, ν₀) = ι (b j (Circle.exp φ))) (h01 : Φ θ₁ ≠ Φ θ₀)
    (hlt : |Φ θ₁ - Φ θ₀| < 2 * π) :
    ∃ (W Wp Wm : Set M) (κ : ℝ) (cp cm : ℤ), IsOpen W ∧ IsOpen Wp ∧ IsOpen Wm ∧ 0 < κ ∧
      W ∩ F.level ⊆ B.band i ∧ |cp| ≤ 1 ∧ |cm| ≤ 1 ∧ (cp = 0 ∨ cm = 0) ∧
      (∀ ν ∈ Icc (ν₀ - κ) (ν₀ + κ), B'.param j (0, ν) ∈ W) ∧
      (∀ δ ν, |δ| ≤ B'.ε j → B'.param j (δ, ν) ∈ W →
        (0 < δ → B'.param j (δ, ν) ∈ Wp) ∧ (δ < 0 → B'.param j (δ, ν) ∈ Wm)) ∧
      (∀ θ, B.param i (0, θ) ∈ Wp → crossCount θ θ₀ θ₁ = cp) ∧
      ∀ θ, B.param i (0, θ) ∈ Wm → crossCount θ θ₀ θ₁ = cm := by
  have : Nonempty S := ⟨a i (Circle.exp φ)⟩
  set s := Φ θ₀
  set t := Φ θ₁
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hC' : ∀ j, IsCompact (G.circle j) := fun j =>
    hGc j ▸ isCompact_range (hemb.continuous.comp (hb.continuous j))
  have hne' : ∀ j, (G.circle j).Nonempty := fun j => hGc j ▸ range_nonempty _
  -- the chart inside both bands
  obtain ⟨-, hBl, ⟨U₁, hU₁, hU₁e⟩, -⟩ := B.band_spec i (θ := θ₀) one_pos
    (by linarith [Real.pi_gt_three])
  obtain ⟨-, hB'l, ⟨U₂, hU₂, hU₂e⟩, -⟩ := B'.band_spec j (θ := ν₀) one_pos
    (by linarith [Real.pi_gt_three])
  set p := a i (Circle.exp s) with hpdef
  have hp₁ : ι p ∈ U₁ := (hU₁e.le (hΦ θ₀ ▸ ⟨(0, θ₀),
    ⟨⟨by linarith [B.ε_pos i], B.ε_pos i⟩, by linarith, by linarith⟩, rfl⟩)).1
  have hp₂ : ι p ∈ U₂ := (hU₂e.le (show ι p ∈ B'.openRect j ν₀ 1 by
    rw [hx, ← hν]
    exact ⟨(0, ν₀), ⟨⟨by linarith [B'.ε_pos j], B'.ε_pos j⟩, by linarith, by linarith⟩, rfl⟩)).1
  set U : Set S := ι ⁻¹' (U₁ ∩ U₂)
  have hU : U ∈ 𝓝 p := ((hU₁.inter hU₂).preimage hemb.continuous).mem_nhds ⟨hp₁, hp₂⟩
  obtain ⟨r, -, Ψ, hr, -, -, -, hΨ, hΨU, hline, -, haxes⟩ := exists_straightening_crossing
    one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hx hU
  set d := t - s with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 h01
  set ρ₀ := min 1 (min |d| (2 * π - |d|) / r)
  have hρ₀ : 0 < ρ₀ := lt_min one_pos
    (div_pos (lt_min (abs_pos.2 hd0) (by linarith)) hr)
  have hball : Metric.ball (0 : ℂ) ρ₀ ⊆ Ψ.target := by
    rw [hΨ.target_eq]
    exact Metric.ball_subset_ball (min_le_left _ _)
  set WS : Set S := Ψ.source ∩ Ψ ⁻¹' Metric.ball 0 ρ₀
  obtain ⟨W, hW, hWe⟩ := hemb.isInducing.isOpen_iff.1
    (Ψ.isOpen_inter_preimage (s := Metric.ball 0 ρ₀) Metric.isOpen_ball)
  change ι ⁻¹' W = WS at hWe
  have hWB : ∀ q ∈ WS, ι q ∈ B.band i ∧ ι q ∈ B'.band j := fun q hq => by
    have hl : ι q ∈ F.level := hrange.le (mem_range_self q)
    obtain ⟨h1, h2⟩ := (hΨU hq.1 : ι q ∈ U₁ ∩ U₂)
    exact ⟨image_mono (Set.prod_mono Ioo_subset_Icc_self (subset_univ _)) (hU₁e.ge ⟨h1, hl⟩),
      image_mono (Set.prod_mono Ioo_subset_Icc_self (subset_univ _)) (hU₂e.ge ⟨h2, hlev.ge hl⟩)⟩
  -- the height in the upper band on the halves of the disc
  set f : ℂ → ℝ := fun z => B'.descend j Prod.fst (ι (Ψ.symm z))
  have hfval : ∀ {z : ℂ} {δ ν : ℝ}, |δ| ≤ B'.ε j → ι (Ψ.symm z) = B'.param j (δ, ν) → f z = δ :=
    fun {z δ ν} hδ e => by
      simp only [f, e]
      exact B'.descend_param j (fun _ _ => rfl) ⟨abs_le.1 hδ, mem_univ _⟩
  have hmemS : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, Ψ.symm z ∈ WS := fun z hz =>
    ⟨Ψ.map_target (hball hz), by rwa [mem_preimage, Ψ.right_inv (hball hz)]⟩
  have hfc : ContinuousOn f (Metric.ball 0 ρ₀) :=
    (B'.continuousOn_descend j (G := Prod.fst) (fun _ _ => rfl) ((B'.band_spec j (θ := 0)
      one_pos (by linarith [Real.pi_gt_three])).1.isClosed) subset_rfl continuousOn_fst).comp
      (hemb.continuous.comp_continuousOn (Ψ.continuousOn_symm.mono hball))
      fun z hz => (hWB _ (hmemS z hz)).2
  have hf0 : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, f z = 0 ↔ z.re = 0 := fun z hz => by
    have hq := hmemS z hz
    rw [← show (Ψ (Ψ.symm z)).re = z.re by rw [Ψ.right_inv (hball hz)],
      ← (haxes _ hq.1).2]
    obtain ⟨⟨δ, ν⟩, hp', e⟩ := (hWB _ hq).2
    have hδ := abs_le.2 hp'.1
    rw [hfval hδ e.symm]
    constructor
    · rintro rfl
      have hc : ι (Ψ.symm z) ∈ G.circle j := (B'.mem_circle_iff_param hC' hne').2 ⟨ν, e⟩
      rw [← hGc j] at hc
      obtain ⟨c, hc⟩ := hc
      exact mem_iUnion.2 ⟨j, c, hemb.injective hc⟩
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨c, hc⟩ := hk
      have hck : ι (Ψ.symm z) ∈ G.circle k := hGc k ▸ ⟨c, congrArg ι hc⟩
      obtain rfl : k = j := not_ne_iff.1 fun hkj => disjoint_left.1 (B'.disjoint hkj)
        (B'.circle_subset_band hC' hne' k hck) ⟨(δ, ν), hp', e⟩
      obtain ⟨ν', hν'⟩ := (B'.mem_circle_iff_param hC' hne').1 hck
      exact ((B'.eq_of_param k (p := (0, ν')) (p' := (δ, ν))
        ⟨⟨by linarith [B'.ε_pos k], (B'.ε_pos k).le⟩, mem_univ _⟩ hp'
        (hν'.trans e.symm)).1).symm
  have hpW : ι p ∈ W := by
    rw [← mem_preimage, hWe]
    refine ⟨hΨ.mem_source, mem_ball_zero_iff.2 ?_⟩
    rw [show Ψ p = 0 from hΨ.map_self, norm_zero]
    exact hρ₀
  have hcp : ContinuousAt (B'.param j) (0, ν₀) := (B'.continuousOn_param j).continuousAt
    (prod_mem_nhds (Icc_mem_nhds (by linarith [B'.ε_pos j]) (B'.ε_pos j)) univ_mem)
  have hnear : ∀ᶠ δν : ℝ × ℝ in 𝓝 (0, ν₀), B'.param j δν ∈ W :=
    hcp.eventually_mem (hW.mem_nhds (by rw [hν, ← hx]; exact hpW))
  obtain ⟨η, hη, hηW⟩ := Metric.eventually_nhds_iff.1 hnear
  have hsign : ∀ δ : ℝ, |δ| < η → |δ| ≤ B'.ε j → ∃ z ∈ Metric.ball (0 : ℂ) ρ₀, f z = δ := by
    intro δ hδ hδ'
    have hmem := hηW (y := (δ, ν₀)) (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_lt hδ hη)
    obtain ⟨q, hq⟩ := hrange.ge (hlev.le (hB'l ⟨(δ, ν₀), ⟨abs_le.1 hδ', mem_univ _⟩, rfl⟩))
    have hqS : q ∈ WS := hWe ▸ (show ι q ∈ W by rw [hq]; exact hmem)
    exact ⟨Ψ q, hqS.2, hfval hδ' (by rw [Ψ.left_inv hqS.1]; exact hq)⟩
  set δ₀ := min (η / 2) (B'.ε j)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (B'.ε_pos j)
  have hδ₀η : δ₀ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  obtain ⟨zp, hzp, hfp⟩ := hsign δ₀ (by rwa [abs_of_pos hδ₀])
    (by rw [abs_of_pos hδ₀]; exact min_le_right _ _)
  obtain ⟨zm, hzm, hfm⟩ := hsign (-δ₀) (by rwa [abs_neg, abs_of_pos hδ₀])
    (by rw [abs_neg, abs_of_pos hδ₀]; exact min_le_right _ _)
  obtain ⟨σ, -, hσf⟩ := exists_sign_halves hfc hf0 ⟨zp, hzp, hfp ▸ hδ₀⟩
    ⟨zm, hzm, by linarith⟩
  -- the sides
  set side : ℝ → Set S := fun σ' => Ψ.source ∩ Ψ ⁻¹'
    (Metric.ball 0 ρ₀ ∩ {z | 0 < σ' * z.re})
  have hside : ∀ σ', IsOpen (side σ') := fun σ' => Ψ.isOpen_inter_preimage
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop)))
  obtain ⟨Wp, hWp, hWpe⟩ := hemb.isInducing.isOpen_iff.1 (hside σ)
  obtain ⟨Wm, hWm, hWme⟩ := hemb.isInducing.isOpen_iff.1 (hside (-σ))
  set val : ℝ → ℤ := fun σ' => if 0 < d * σ' then ρ * (if 0 < d then 1 else -1) else 0
  have hval : ∀ σ', ∀ θ, B.param i (0, θ) ∈ ι '' side σ' → crossCount θ θ₀ θ₁ = val σ' := by
    rintro σ' θ ⟨q, ⟨hq, hqb, hqs⟩, hqe⟩
    set u := (Ψ q).re with hu
    have hqa : q = a i (Circle.exp (Φ θ)) := hemb.injective (hqe.trans (hΦ θ).symm)
    have hreal : (u : ℂ) = Ψ q := Complex.ext rfl (by
      simp [((haxes q hq).1).1 (mem_iUnion.2 ⟨i, _, hqa.symm⟩)])
    have hu1 : |u| < ρ₀ := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hqb)
    have hq' : q = a i (Circle.exp (s + r * u)) := by
      rw [← hline u (hu1.trans_le (min_le_left _ _)), hreal, Ψ.left_inv hq]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (ha.injective i (hqa.symm.trans hq'))
    have hu0 : u ≠ 0 := fun e => by simp [u] at e; simp [e] at hqs
    have hru : |r * u| < min |d| (2 * π - |d|) := by
      rw [abs_mul, abs_of_pos hr, ← lt_div_iff₀' hr]
      exact hu1.trans_le (min_le_right _ _)
    have hcs := crossCount_beside (s := s) (t := t) (mul_ne_zero hr.ne' hu0)
      (hru.trans_le (min_le_left _ _)) (by linarith [hru.trans_le (min_le_right |d| (2 * π - |d|))])
    have hang : ∀ θ', IsAngle θ' θ → ∃ m : ℤ, s + r * u = Φ θ' + m * (2 * π) := by
      rintro θ' ⟨m, rfl⟩
      rw [hper] at hn
      exact ⟨ρ * m - n, by push_cast; linarith⟩
    have hsmall : ∀ x : ℝ, |x| < 2 * π → ∀ m : ℤ, x = m * (2 * π) → x = 0 := fun x hx m e => by
      rw [e, abs_mul, abs_of_pos Real.two_pi_pos] at hx
      have : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      rw [e, Int.abs_lt_one_iff.1 (show |m| < 1 by exact_mod_cast this)]
      simp
    have hlt' := hru.trans_le (min_le_left _ _)
    have hsum := hru.trans_le (min_le_right |d| (2 * π - |d|))
    have h0 : ¬IsAngle θ₀ θ := fun h => by
      obtain ⟨m, hm⟩ := hang _ h
      exact mul_ne_zero hr.ne' hu0 (hsmall _ (by linarith [abs_nonneg d]) m (by linarith))
    have h1 : ¬IsAngle θ₁ θ := fun h => by
      obtain ⟨m, hm⟩ := hang _ h
      have := hsmall (r * u - d) ((abs_sub _ _).trans_lt (by linarith)) m (by
        simp only [hd]; linarith)
      rw [sub_eq_zero] at this
      exact hlt'.ne (congrArg _ this)
    have hcc := crossCount_comp hρ hper hmono h0 h1
    rw [hn, show crossCount (s + r * u + n * (2 * π)) (Φ θ₀) (Φ θ₁) =
        crossCount (s + r * u) s t from
      (crossCount_periodic s t).int_mul n (s + r * u), hcs] at hcc
    have hsg : 0 < d * (r * u) ↔ 0 < d * σ' := by
      have e : d * (r * u) * (σ' * σ') = d * σ' * (r * (σ' * u)) := by ring
      have hσσ : 0 < σ' * σ' := mul_self_pos.2 fun h => by simp [h] at hqs
      have hru' : 0 < r * (σ' * u) := mul_pos hr hqs
      constructor <;> intro h
      · exact pos_of_mul_pos_left (e ▸ mul_pos h hσσ) hru'.le
      · exact pos_of_mul_pos_left (e.symm ▸ mul_pos h hru') hσσ.le
    have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> rfl
    rw [← one_mul (crossCount θ θ₀ θ₁), ← hρ2, mul_assoc, ← hcc]
    simp only [val, ← hd, hsg]
    split_ifs <;> ring
  have habs : ∀ σ', |val σ'| ≤ 1 := fun σ' => by
    simp only [val]
    rcases hρ with rfl | rfl <;> split_ifs <;> simp
  have hin : ∀ {σ' : ℝ} {V : Set M}, ι ⁻¹' V = side σ' → ∀ θ, B.param i (0, θ) ∈ V →
      crossCount θ θ₀ θ₁ = val σ' := fun {σ' V} e θ h => by
    obtain ⟨q, hq⟩ := hrange.ge (hBl ⟨(0, θ), ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩,
      mem_univ _⟩, rfl⟩)
    exact hval σ' θ ⟨q, e ▸ (show ι q ∈ V by rw [hq]; exact h), hq⟩
  refine ⟨W, Wp, Wm, η / 2, val σ, val (-σ), hW, hWp, hWm, by linarith, ?_, habs _, habs _, ?_,
    fun ν hν' => hηW ?_, fun δ ν hδ hW' => ?_, hin hWpe, hin hWme⟩
  · rintro q ⟨hq, hql⟩
    obtain ⟨q, rfl⟩ := hrange.ge hql
    exact (hWB q (hWe ▸ hq)).1
  · simp only [val]
    by_cases h : 0 < d * σ
    · exact Or.inr (if_neg (by rw [mul_neg]; linarith))
    · exact Or.inl (if_neg h)
  · rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hη
      ((abs_le.2 ⟨by linarith [hν'.1], by linarith [hν'.2]⟩).trans_lt (half_lt_self hη))
  · obtain ⟨q, hq⟩ := hrange.ge (hlev.le (hB'l ⟨(δ, ν), ⟨abs_le.1 hδ, mem_univ _⟩, rfl⟩))
    have hqS : q ∈ WS := hWe ▸ (show ι q ∈ W by rw [hq]; exact hW')
    replace hq : ι q = B'.param j (δ, ν) := hq
    have hfq : f (Ψ q) = δ := hfval hδ (by rw [Ψ.left_inv hqS.1]; exact hq)
    have key : δ ≠ 0 → 0 < σ * (Ψ q).re * δ := fun h0 => hfq ▸ hσf _ hqS.2 fun e =>
      h0 (hfq ▸ (hf0 _ hqS.2).2 e)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show B'.param j (δ, ν) ∈ Wp
      rw [← hq, ← mem_preimage, hWpe]
      exact ⟨hqS.1, hqS.2, pos_of_mul_pos_left (key h.ne') h.le⟩
    · show B'.param j (δ, ν) ∈ Wm
      rw [← hq, ← mem_preimage, hWme]
      refine ⟨hqS.1, hqS.2, ?_⟩
      show 0 < -σ * (Ψ q).re
      nlinarith [key h.ne]

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
