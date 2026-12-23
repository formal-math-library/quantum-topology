/-
The turns along upper edges of the turning function of two tuples differing in one point.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.BandWindings
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.CrossingWindow

/-!
# Turns of the lower turning function along upper edges

Let two tuples differ in one point, and let the two points be joined by an arc of a lower circle
which meets the upper circles in them alone, both on one upper circle.  In low enough bands the
exponential of the lower turning function does not turn along the edges about any other upper
circle, and along the two edges about this one it turns at most twice in all.

## Main results

* `FarFloer.Cosmetic.exists_bands_edge_turns`: such bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.SpinClass FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {G : LowerFlow w' g} {L L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {a b : Fin g → Circle → S}

/-- **Bands with few turns along the edges.**  The bands may be made so low, and rectangles so
narrow, that the edges of the upper bands miss the rectangles and the exponential of the turning
function turns along them at most as the crossings allow. -/
theorem exists_bands_edge_turns (B₀ : LowerFlow.Bands F L) (B'₀ : LowerFlow.Bands G L')
    (hemb : Topology.IsEmbedding ι) (hrange : range ι = F.level) (hlev : G.level = F.level)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hFc : ∀ i, range (fun c => ι (a i c)) = F.circle i)
    (hGc : ∀ j, range (fun c => ι (b j c)) = G.circle j) {i₀ j₀ : Fin g} {Φ : ℝ → ℝ} {ρ : ℤ}
    (hρ : ρ = 1 ∨ ρ = -1) (hper : ∀ θ (k : ℤ), Φ (θ + k * (2 * π)) = Φ θ + ρ * k * (2 * π))
    (hmono : StrictMono fun t => (ρ : ℝ) * Φ t)
    (hΦ : ∀ θ, ι (a i₀ (Circle.exp (Φ θ))) = B₀.param i₀ (0, θ)) {θx θy : Fin g → ℝ}
    (heq : ∀ i, i ≠ i₀ → θy i = θx i) (h01 : Φ (θy i₀) ≠ Φ (θx i₀))
    (hlt : |Φ (θy i₀) - Φ (θx i₀)| < 2 * π)
    (harc : ∀ r ∈ uIoo (Φ (θx i₀)) (Φ (θy i₀)), ∀ j, a i₀ (Circle.exp r) ∉ range (b j))
    (hxb : ∀ i, ∃ j, B₀.param i (0, θx i) ∈ G.circle j)
    {ν₀ ν₁ φ₀ φ₁ : ℝ} (hx : a i₀ (Circle.exp (Φ (θx i₀))) = b j₀ (Circle.exp φ₀))
    (hν₀ : B'₀.param j₀ (0, ν₀) = ι (b j₀ (Circle.exp φ₀)))
    (hy : a i₀ (Circle.exp (Φ (θy i₀))) = b j₀ (Circle.exp φ₁))
    (hν₁ : B'₀.param j₀ (0, ν₁) = ι (b j₀ (Circle.exp φ₁))) :
    ∃ (B : LowerFlow.Bands F L) (B' : LowerFlow.Bands G L') (η : ℝ),
      (∀ i, B.param i = B₀.param i) ∧ (∀ i, B.band i ⊆ B₀.band i) ∧
      (∀ j, B'.param j = B'₀.param j) ∧ (∀ j, B'.band j ⊆ B'₀.band j) ∧ 0 < η ∧ η < π ∧
      (∀ j δ θ, |δ| = B'.ε j → ∀ i, B'.param j (δ, θ) ∉ B.openRect i (θx i) η ∧
        B'.param j (δ, θ) ∉ B.openRect i (θy i) η) ∧
      (∀ j, j ≠ j₀ → ∀ d, Winds (fun θ => Complex.exp (2 * π * Complex.I *
        B.turn θx θy (B'.param j (B'.ε j, θ)))) d → d = 0) ∧
      ∀ d d', Winds (fun θ => Complex.exp (2 * π * Complex.I *
          B.turn θx θy (B'.param j₀ (B'.ε j₀, θ)))) d →
        Winds (fun θ => Complex.exp (2 * π * Complex.I *
          B.turn θx θy (B'.param j₀ (-B'.ε j₀, θ)))) d' → |d| + |d'| ≤ 2 := by
  classical
  set s := Φ (θx i₀)
  set t := Φ (θy i₀)
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hC' : ∀ j, IsCompact (G.circle j) := fun j =>
    hGc j ▸ isCompact_range (hemb.continuous.comp (hb.continuous j))
  have hne' : ∀ j, (G.circle j).Nonempty := fun j => hGc j ▸ range_nonempty _
  -- the arc and the angles of its ends on the upper circle
  set K := (fun r => ι (a i₀ (Circle.exp r))) '' uIcc s t
  have hKc : IsClosed K := ((isCompact_uIcc).image (hemb.continuous.comp
    ((ha.continuous i₀).comp Circle.exp.continuous))).isClosed
  have hends : B'₀.param j₀ (0, ν₁) ≠ B'₀.param j₀ (0, ν₀) := fun e => by
    rw [hν₀, hν₁, ← hx, ← hy] at e
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (ha.injective i₀ (hemb.injective e))
    have : |(n : ℝ)| < 1 := by
      rw [show t - s = n * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
      nlinarith [Real.pi_pos]
    exact h01 (by simpa [Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast this)] using hn)
  set ν := toIcoMod Real.two_pi_pos ν₀ ν₁
  have hνp : B'₀.param j₀ (0, ν) = B'₀.param j₀ (0, ν₁) := by
    rw [← B'₀.param_add_int j₀ 0 ν (toIcoDiv Real.two_pi_pos ν₀ ν₁), ← zsmul_eq_mul,
      toIcoMod_add_toIcoDiv_zsmul]
  have hνm := toIcoMod_mem_Ico Real.two_pi_pos ν₀ ν₁
  have hν01 : ν₀ < ν := hνm.1.lt_of_ne fun e => hends
    (hνp.symm.trans (congrArg (fun x => B'₀.param j₀ (0, x)) e.symm))
  -- the windows
  obtain ⟨W₁, P₁, M₁, κ₁, cp₁, cm₁, hW₁, hP₁, hM₁, hκ₁, hWB₁, hcp₁, hcm₁, h0₁, hcore₁, hside₁,
    hccp₁, hccm₁⟩ := exists_crossing_window B₀ B'₀ hemb hrange hlev ha hb hab hFc hGc i₀ j₀ hρ
      hper hmono hΦ (θ₀ := θx i₀) (θ₁ := θy i₀) hx hν₀ h01 hlt
  obtain ⟨W₂, P₂, M₂, κ₂, cp₂, cm₂, hW₂, hP₂, hM₂, hκ₂, hWB₂, hcp₂, hcm₂, h0₂, hcore₂, hside₂,
    hccp₂, hccm₂⟩ := exists_crossing_window B₀ B'₀ hemb hrange hlev ha hb hab hFc hGc i₀ j₀ hρ
      hper hmono hΦ (θ₀ := θy i₀) (θ₁ := θx i₀) (ν₀ := ν) hy (by rw [hνp, hν₁]) (Ne.symm h01)
      (by rwa [abs_sub_comm])
  set κ := min (min κ₁ κ₂) (min (ν - ν₀) (ν₀ + 2 * π - ν) / 3)
  have hκ : 0 < κ := lt_min (lt_min hκ₁ hκ₂)
    (div_pos (lt_min (by linarith) (by linarith [hνm.2])) three_pos)
  have hκa : κ ≤ κ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hκb : κ ≤ κ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hκc : κ ≤ min (ν - ν₀) (ν₀ + 2 * π - ν) / 3 := min_le_right _ _
  have hκg : 3 * κ ≤ ν - ν₀ := by linarith [min_le_left (ν - ν₀) (ν₀ + 2 * π - ν)]
  have hκh : 3 * κ ≤ ν₀ + 2 * π - ν := by linarith [min_le_right (ν - ν₀) (ν₀ + 2 * π - ν)]
  set Out : Fin g → Set ℝ := fun j => if j = j₀ then
    Icc (ν₀ + κ) (ν - κ) ∪ Icc (ν + κ) (ν₀ - κ + 2 * π) else Icc 0 (2 * π) with hOutdef
  have hOutc : ∀ j, IsCompact (Out j) := fun j => by
    simp only [hOutdef]
    split_ifs
    exacts [isCompact_Icc.union isCompact_Icc, isCompact_Icc]
  have hOut : ∀ j, ∀ θ ∈ Out j, B'₀.param j (0, θ) ∉ K := by
    rintro j θ hθ ⟨r, hr, e⟩
    obtain ⟨c, hc⟩ := (hGc j).ge ((B'₀.mem_circle_iff_param hC' hne').2 ⟨θ, rfl⟩)
    have hab' : a i₀ (Circle.exp r) = b j c := hemb.injective (e.trans hc.symm)
    have hr' : r = s ∨ r = t := by
      by_contra hne'
      obtain ⟨hrs, hrt⟩ := not_or.1 hne'
      refine harc r ?_ j ⟨c, hab'.symm⟩
      rw [mem_uIcc] at hr
      rcases hr with h | h
      · exact ⟨by rw [min_eq_left (h.1.trans h.2)]; exact h.1.lt_of_ne (Ne.symm hrs),
          by rw [max_eq_right (h.1.trans h.2)]; exact h.2.lt_of_ne hrt⟩
      · exact ⟨by rw [min_eq_right (h.1.trans h.2)]; exact h.1.lt_of_ne (Ne.symm hrt),
          by rw [max_eq_left (h.1.trans h.2)]; exact h.2.lt_of_ne hrs⟩
    have hj : j = j₀ := by
      by_contra hj
      rcases hr' with rfl | rfl
      · exact disjoint_left.1 (hb.disjoint hj) ⟨c, hab'.symm⟩ ⟨_, hx.symm⟩
      · exact disjoint_left.1 (hb.disjoint hj) ⟨c, hab'.symm⟩ ⟨_, hy.symm⟩
    subst hj
    simp only [hOutdef, if_true] at hθ
    have hs : ((0 : ℝ), θ) ∈ B'₀.strip j :=
      ⟨⟨by linarith [B'₀.ε_pos j], (B'₀.ε_pos j).le⟩, mem_univ _⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ = ν₀ + n * (2 * π) ∨ θ = ν + n * (2 * π) := by
      rcases hr' with rfl | rfl
      · obtain ⟨-, n, hn⟩ := B'₀.eq_of_param j (p := (0, ν₀)) (p' := (0, θ))
          ⟨hs.1, mem_univ _⟩ hs (by rw [hν₀, ← hx]; exact e)
        exact ⟨n, Or.inl hn⟩
      · obtain ⟨-, n, hn⟩ := B'₀.eq_of_param j (p := (0, ν)) (p' := (0, θ))
          ⟨hs.1, mem_univ _⟩ hs (by rw [hνp, hν₁, ← hy]; exact e)
        exact ⟨n, Or.inr hn⟩
    have hn0 : |(n : ℝ)| < 2 := by
      rw [abs_lt]
      rcases hn with rfl | rfl <;> rcases hθ with hθ | hθ <;>
        constructor <;> nlinarith [hθ.1, hθ.2, Real.pi_pos, hνm.2]
    have : n = -1 ∨ n = 0 ∨ n = 1 := by
      have := abs_lt.1 (show |n| < 2 by exact_mod_cast hn0)
      omega
    rcases this with rfl | rfl | rfl <;> rcases hn with rfl | rfl <;> rcases hθ with hθ | hθ <;>
      push_cast at hθ <;> linarith [hθ.1, hθ.2, Real.pi_pos, hνm.2]
  -- the low upper bands
  obtain ⟨e', ⟨he'0, he'ε⟩, he'K, he'1, he'2⟩ := (Filter.Eventually.and
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e)
      (eventually_all.2 fun j => eventually_of_mem (Ioo_mem_nhdsGT (B'₀.ε_pos j))
        fun _ h => h.2.le))
    ((eventually_all.2 fun j => eventually_image_subset B'₀ j (hOutc j) hKc.isOpen_compl
      (hOut j)).and
      ((eventually_image_subset B'₀ j₀ (isCompact_Icc (a := ν₀ - κ) (b := ν₀ + κ)) hW₁
        fun θ hθ => hcore₁ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).and
      (eventually_image_subset B'₀ j₀ (isCompact_Icc (a := ν - κ) (b := ν + κ)) hW₂
        fun θ hθ => hcore₂ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)))).exists
  obtain ⟨B', hR', -, hband', hε'⟩ := B'₀.exists_shrink he'0
  have hp' : ∀ j, B'.param j = B'₀.param j := fun j => by simp [LowerFlow.Bands.param, hR']
  have hstrip' : ∀ {j δ}, |δ| ≤ B'.ε j → |δ| ≤ B'₀.ε j := fun {j δ} h =>
    h.trans ((hε' j).trans (he'ε j))
  -- the edges
  set E : Set M := ⋃ j, B'.param j '' ({-B'.ε j, B'.ε j} ×ˢ Icc 0 (2 * π)) with hE
  have hEc : IsClosed E := (isCompact_iUnion fun j => (((toFinite _).isCompact.prod
    isCompact_Icc).image_of_continuousOn ((B'.continuousOn_param j).mono (prod_mono
      (insert_subset_iff.2 ⟨⟨le_rfl, by linarith [B'.ε_pos j]⟩,
        singleton_subset_iff.2 ⟨by linarith [B'.ε_pos j], le_rfl⟩⟩) (subset_univ _))))).isClosed
  have hmemE : ∀ j δ θ, |δ| = B'.ε j → B'.param j (δ, θ) ∈ E := fun j δ θ hδ => by
    refine mem_iUnion.2 ⟨j, (δ, toIcoMod Real.two_pi_pos 0 θ), ⟨?_, ?_⟩, ?_⟩
    · rcases abs_choice δ with e | e <;> rw [hδ] at e
      · exact Or.inr e.symm
      · exact Or.inl (by linarith)
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
      exact ⟨this.1, by linarith [this.2]⟩
    · conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ, zsmul_eq_mul,
        B'.param_add_int]
  have hEx : ∀ i θ, (∃ j, B₀.param i (0, θ) ∈ G.circle j) → B₀.param i (0, θ) ∈ Eᶜ := by
    rintro i θ ⟨k, hk⟩ hq
    obtain ⟨j, ⟨δ, θ'⟩, ⟨hδ, -⟩, e⟩ := mem_iUnion.1 hq
    have hδ' : |δ| = B'.ε j := by
      rcases hδ with rfl | rfl
      exacts [by rw [abs_neg, abs_of_pos (B'.ε_pos j)], abs_of_pos (B'.ε_pos j)]
    have hs : (δ, θ') ∈ B'.strip j := ⟨abs_le.1 hδ'.le, mem_univ _⟩
    obtain rfl : k = j := not_ne_iff.1 fun hkj => disjoint_left.1 (B'.disjoint hkj)
      (B'.circle_subset_band hC' hne' k hk) (e ▸ mem_image_of_mem _ hs)
    obtain ⟨θ'', he''⟩ := (B'.mem_circle_iff_param hC' hne').1 hk
    have := (B'.eq_of_param k (p := (δ, θ')) (p' := (0, θ'')) hs
      ⟨⟨by linarith [B'.ε_pos k], (B'.ε_pos k).le⟩, mem_univ _⟩ (e.trans he''.symm)).1
    simp only at this
    rw [this, abs_zero] at hδ'
    exact (B'.ε_pos k).ne hδ'
  have hyb : ∀ i, ∃ j, B₀.param i (0, θy i) ∈ G.circle j := fun i => by
    by_cases hi : i = i₀
    · subst hi
      exact ⟨j₀, hGc j₀ ▸ ⟨Circle.exp φ₁, (congrArg ι hy.symm).trans (hΦ _)⟩⟩
    · rw [heq i hi]
      exact hxb i
  obtain ⟨η, ⟨hη0, hη⟩, hηE⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun _ h => h).and
    (eventually_all.2 fun i => (B₀.eventually_rect_subset i hEc.isOpen_compl (hEx i _ (hxb i))).and
      (B₀.eventually_rect_subset i hEc.isOpen_compl (hEx i _ (hyb i))))).exists
  -- the low lower bands
  set Po : Fin g → Set M := fun j => B'.param j '' ({-B'.ε j, B'.ε j} ×ˢ Out j)
  set Pw : ℝ → ℝ → Set M := fun σ c => B'.param j₀ '' ({σ * B'.ε j₀} ×ˢ Icc (c - κ) (c + κ))
  have habs1 : ∀ {σ : ℝ}, |σ| = 1 → |σ * B'.ε j₀| = B'.ε j₀ := fun {σ} h => by
    rw [abs_mul, h, one_mul, abs_of_pos (B'.ε_pos j₀)]
  have hcl : ∀ (j : Fin g) (D C : Set ℝ), IsCompact C → D ⊆ Icc (-B'.ε j) (B'.ε j) → D.Finite →
      IsClosed (B'.param j '' (D ×ˢ C)) := fun j D C hCc hD hDf =>
    ((hDf.isCompact.prod hCc).image_of_continuousOn
      ((B'.continuousOn_param j).mono (prod_mono hD (subset_univ _)))).isClosed
  have hPw : ∀ {σ c : ℝ}, |σ| = 1 → IsClosed (Pw σ c) := fun {σ c} h =>
    hcl _ _ _ isCompact_Icc (singleton_subset_iff.2 (abs_le.1 (habs1 h).le)) (finite_singleton _)
  have hcoreK : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j, ∀ δ θ, |δ| ≤ e → B₀.param i₀ (δ, θ) ∈ Po j →
      B₀.param i₀ (0, θ) ∈ Kᶜ := eventually_all.2 fun j => eventually_core_mem B₀ i₀
    (hcl j _ _ (hOutc j) (insert_subset_iff.2 ⟨⟨le_rfl, by linarith [B'.ε_pos j]⟩,
      singleton_subset_iff.2 ⟨by linarith [B'.ε_pos j], le_rfl⟩⟩) (toFinite _))
    hKc.isOpen_compl fun θ hθ => by
      obtain ⟨⟨δ, r⟩, ⟨hδ, hr⟩, e⟩ := hθ
      rw [← e, hp']
      refine he'K j δ ?_ r hr
      rcases hδ with rfl | rfl
      exacts [by rw [abs_neg, abs_of_pos (B'.ε_pos j)]; exact hε' j,
        by rw [abs_of_pos (B'.ε_pos j)]; exact hε' j]
  have hwin : ∀ {W U : Set M} {c σ : ℝ}, |σ| = 1 →
      (∀ δ ν, |δ| ≤ B'₀.ε j₀ → B'₀.param j₀ (δ, ν) ∈ W → 0 < σ * δ → B'₀.param j₀ (δ, ν) ∈ U) →
      (∀ δ, |δ| ≤ e' → ∀ r ∈ Icc (c - κ) (c + κ), B'₀.param j₀ (δ, r) ∈ W) →
      IsOpen U →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ δ θ, |δ| ≤ e → B₀.param i₀ (δ, θ) ∈ Pw σ c →
        B₀.param i₀ (0, θ) ∈ U := by
    intro W U c σ hσ hside hW hU
    refine eventually_core_mem B₀ i₀ (hPw hσ) hU fun θ hθ => ?_
    obtain ⟨⟨δ, r⟩, ⟨hδ, hr⟩, e⟩ := hθ
    obtain rfl : δ = σ * B'.ε j₀ := hδ
    rw [← e, hp']
    refine hside _ r (hstrip' (habs1 hσ).le) (hW _ ((habs1 hσ).trans_le (hε' j₀)) r hr) ?_
    rw [← mul_assoc, ← abs_mul_abs_self σ, hσ]
    linarith [B'.ε_pos j₀]
  obtain ⟨e, ⟨⟨he0, heη⟩, heε⟩, heK, hep₁, hem₁, hep₂, hem₂⟩ := (((eventually_of_mem
    (Ioo_mem_nhdsGT hη0)
    fun _ h => h).and (eventually_of_mem (Ioo_mem_nhdsGT (B₀.ε_pos i₀))
    fun _ h => h.2.le)).and (hcoreK.and
      ((hwin (σ := 1) (c := ν₀) (by simp) (fun δ r hδ hW hs => (hside₁ δ r hδ hW).1 (by linarith))
        he'1 hP₁).and
      ((hwin (σ := -1) (c := ν₀) (by simp) (fun δ r hδ hW hs => (hside₁ δ r hδ hW).2 (by linarith))
        he'1 hM₁).and
      ((hwin (σ := 1) (c := ν) (by simp) (fun δ r hδ hW hs => (hside₂ δ r hδ hW).1 (by linarith))
        he'2 hP₂).and
      (hwin (σ := -1) (c := ν) (by simp) (fun δ r hδ hW hs => (hside₂ δ r hδ hW).2 (by linarith))
        he'2 hM₂)))))).exists
  obtain ⟨B, hR, -, hband, hε⟩ := B₀.exists_shrink he0
  have hp : ∀ i, B.param i = B₀.param i := fun i => by simp [LowerFlow.Bands.param, hR]
  -- the turning function
  have hTband : ∀ {δ θ : ℝ}, |δ| ≤ B.ε i₀ → B.turn θx θy (B₀.param i₀ (δ, θ)) =
      -(((B.o i₀ * crossCount θ (θx i₀) (θy i₀) : ℤ) : ℝ) * bandStep (B.ε i₀) δ) :=
    fun {δ θ} h => by
    rw [← hp, B.turn_param i₀ θx θy ⟨abs_le.1 h, mem_univ _⟩, bandTurn]
    push_cast
    ring
  have hT0 : ∀ q, (∀ δ θ, |δ| ≤ B.ε i₀ → B₀.param i₀ (δ, θ) = q →
      crossCount θ (θx i₀) (θy i₀) = 0) → B.turn θx θy q = 0 := fun q hq => by
    by_cases hb' : ∃ i, q ∈ B.band i
    · obtain ⟨i, ⟨δ, θ⟩, hδθ, rfl⟩ := hb'
      show B.turn θx θy (B.param i (δ, θ)) = 0
      rw [B.turn_param i θx θy hδθ, bandTurn]
      by_cases hi : i = i₀
      · subst hi
        rw [hq δ θ (abs_le.2 hδθ.1) (by rw [← hp]; rfl)]
        simp
      · simp [heq i hi, crossCount_self]
    · exact B.turn_of_forall_notMem θx θy fun i hi => hb' ⟨i, hi⟩
  have hccK : ∀ θ, B₀.param i₀ (0, θ) ∈ Kᶜ → crossCount θ (θx i₀) (θy i₀) = 0 := fun θ hθ => by
    have key : ∀ r ∈ uIcc s t, ∀ n : ℤ, Φ θ + n * (2 * π) ≠ r := fun r hr n e => hθ ⟨r, hr, by
      show ι (a i₀ (Circle.exp r)) = _
      rw [← e, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hΦ]⟩
    have hna : ∀ θ', Φ θ' ∈ uIcc s t → ¬IsAngle θ' θ := fun θ' hθ' ⟨m, hm⟩ =>
      key _ hθ' (-(ρ * m)) (by rw [hm, hper]; push_cast; ring)
    have h := crossCount_comp hρ hper hmono (hna _ left_mem_uIcc) (hna _ right_mem_uIcc)
    rw [crossCount_eq_zero fun n hn => key _ hn n rfl] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (by rcases hρ with rfl | rfl <;> norm_num)
  have hTout : ∀ j, ∀ θ ∈ Out j, ∀ δ, |δ| = B'.ε j → B.turn θx θy (B'.param j (δ, θ)) = 0 :=
    fun j θ hθ δ hδ => hT0 _ fun δ' θ' hδ' e => hccK θ' (heK j δ' θ' (hδ'.trans (hε i₀)) (e ▸
      mem_image_of_mem _ ⟨by
        rcases abs_choice δ with e' | e' <;> rw [hδ] at e'
        · exact Or.inr e'.symm
        · exact Or.inl (by linarith), hθ⟩))
  refine ⟨B, B', η, hp, hband, hp', hband', hη0, hη, fun j δ θ hδ i => ?_, fun j hj d hd => ?_, ?_⟩
  · have key : ∀ {θ₀ : ℝ}, (∀ δ' r, |δ'| ≤ η → |r - θ₀| ≤ η → B₀.param i (δ', r) ∈ Eᶜ) →
        B'.param j (δ, θ) ∉ B.openRect i θ₀ η := by
      rintro θ₀ h ⟨⟨δ', r⟩, ⟨hδ', hr⟩, e⟩
      refine h δ' r ((abs_lt.2 hδ').le.trans ((hε i).trans heη.le))
        (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) ?_
      rw [← hp]
      exact (show B.param i (δ', r) = B'.param j (δ, θ) from e) ▸ hmemE j δ θ hδ
    exact ⟨key (hηE i).1, key (hηE i).2⟩
  · have h := winds_eq_of_log (L := fun _ => (0 : ℂ))
      (fun θ => by
        show Complex.exp (_ * (B.turn θx θy (B'.param j (B'.ε j, θ + 2 * π)) : ℂ)) = _
        rw [show B'.param j (B'.ε j, θ + 2 * π) = B'.param j (B'.ε j, θ) by
          simpa using B'.param_add_int j (B'.ε j) θ 1]) hd (b := 0) continuous_const fun θ hθ => by
        rw [hTout j θ (by simp only [hOutdef, if_neg hj]; simpa using hθ) _
          (abs_of_pos (B'.ε_pos j))]
        simp
    rw [sub_self] at h
    exact_mod_cast (mul_eq_zero.1 h.symm).resolve_right Complex.two_pi_I_ne_zero
  -- the two windows
  have hwindow : ∀ {σ c : ℝ} {W U : Set M} {k : ℤ}, |σ| = 1 → W ∩ F.level ⊆ B₀.band i₀ →
      (∀ δ, |δ| ≤ e' → ∀ r ∈ Icc (c - κ) (c + κ), B'₀.param j₀ (δ, r) ∈ W) →
      (∀ δ θ, |δ| ≤ e → B₀.param i₀ (δ, θ) ∈ Pw σ c → B₀.param i₀ (0, θ) ∈ U) →
      (∀ θ, B₀.param i₀ (0, θ) ∈ U → crossCount θ (θx i₀) (θy i₀) = k) →
      B.turn θx θy (B'.param j₀ (σ * B'.ε j₀, c - κ)) = 0 →
      B.turn θx θy (B'.param j₀ (σ * B'.ε j₀, c + κ)) = 0 →
      ∃ (Λ : ℝ → ℝ) (m : ℤ), Continuous Λ ∧ (∀ θ ∈ Icc (c - κ) (c + κ), ∃ n : ℤ,
        Λ θ = B.turn θx θy (B'.param j₀ (σ * B'.ε j₀, θ)) + n) ∧ |m| ≤ |k| ∧
        Λ (c + κ) - Λ (c - κ) = m := by
    intro σ c W U k hσ hWB hW hU hk hTa hTb
    set γ : ℝ → M := fun θ => B'.param j₀ (σ * B'.ε j₀, θ)
    have hγ : Continuous γ := (B'.continuousOn_param j₀).comp_continuous (by fun_prop)
      fun θ => ⟨abs_le.1 (habs1 hσ).le, mem_univ _⟩
    have hγband : ∀ θ ∈ Icc (c - κ) (c + κ), γ θ ∈ B₀.band i₀ := fun θ hθ => by
      refine hWB ⟨?_, hlev.le ((B'.band_spec j₀ (θ := 0) one_pos
        (by linarith [Real.pi_gt_three])).2.1 ⟨(_, θ), ⟨abs_le.1 (habs1 hσ).le, mem_univ _⟩, rfl⟩)⟩
      show B'.param j₀ _ ∈ W
      rw [hp']
      exact hW _ ((habs1 hσ).trans_le (hε' j₀)) θ hθ
    have hD : ContinuousOn (fun θ => B₀.descend i₀ Prod.fst (γ θ)) (Icc (c - κ) (c + κ)) :=
      (B₀.continuousOn_descend i₀ (G := Prod.fst) (fun _ _ => rfl) ((B₀.band_spec i₀ (θ := 0)
        one_pos (by linarith [Real.pi_gt_three])).1.isClosed) subset_rfl continuousOn_fst).comp
        hγ.continuousOn hγband
    obtain ⟨Λ, m, hΛ, hΛn, hm, hdiff⟩ := exists_window_lift (by linarith) hD (B.ε_pos i₀)
      (T := fun θ => B.turn θx θy (γ θ)) (c := B.o i₀ * k) (fun θ hθ hD' => by
        obtain ⟨⟨δ, r⟩, hs, hq⟩ := hγband θ hθ
        have hq' : B₀.param i₀ (δ, r) = γ θ := hq
        rw [show B₀.descend i₀ Prod.fst (γ θ) = δ by
          rw [← hq', B₀.descend_param i₀ (fun _ _ => rfl) hs]] at hD' ⊢
        have hcr : crossCount r (θx i₀) (θy i₀) = k :=
          hk r (hU δ r (hD'.trans (hε i₀)) (hq' ▸ mem_image_of_mem _ ⟨mem_singleton _, hθ⟩))
        rw [← hq', hTband hD', hcr])
      (fun θ hθ hD' => hT0 _ fun δ r hδ hq => absurd hD' (not_lt.2 (by
        rw [← hq, B₀.descend_param i₀ (fun _ _ => rfl) (p := (δ, r))
          ⟨abs_le.1 (hδ.trans ((hε i₀).trans heε)), mem_univ _⟩]
        exact hδ)))
      hTa hTb
    refine ⟨Λ, m, hΛ, hΛn, hm.trans (le_of_eq ?_), hdiff⟩
    rw [abs_mul]
    rcases B.o_eq i₀ with h | h <;> simp [h]
  intro d d' hd hd'
  have hloop : ∀ {σ : ℝ} {U₁ U₂ : Set M} {k₁ k₂ d : ℤ}, |σ| = 1 →
      (∀ δ θ, |δ| ≤ e → B₀.param i₀ (δ, θ) ∈ Pw σ ν₀ → B₀.param i₀ (0, θ) ∈ U₁) →
      (∀ δ θ, |δ| ≤ e → B₀.param i₀ (δ, θ) ∈ Pw σ ν → B₀.param i₀ (0, θ) ∈ U₂) →
      (∀ θ, B₀.param i₀ (0, θ) ∈ U₁ → crossCount θ (θx i₀) (θy i₀) = k₁) →
      (∀ θ, B₀.param i₀ (0, θ) ∈ U₂ → crossCount θ (θx i₀) (θy i₀) = k₂) →
      Winds (fun θ => Complex.exp (2 * π * Complex.I *
        B.turn θx θy (B'.param j₀ (σ * B'.ε j₀, θ)))) d → |d| ≤ |k₁| + |k₂| := by
    intro σ U₁ U₂ k₁ k₂ d hσ hU₁ hU₂ hk₁ hk₂ hd
    have hz : ∀ θ ∈ Icc (ν₀ + κ) (ν - κ) ∪ Icc (ν + κ) (ν₀ - κ + 2 * π),
        B.turn θx θy (B'.param j₀ (σ * B'.ε j₀, θ)) = 0 := fun θ hθ =>
      hTout j₀ θ (by simpa only [hOutdef, if_true] using hθ) _ (habs1 hσ)
    have hpT : Periodic (fun θ => B.turn θx θy (B'.param j₀ (σ * B'.ε j₀, θ))) (2 * π) :=
      fun θ => by
      simpa using congrArg (B.turn θx θy) (B'.param_add_int j₀ (σ * B'.ε j₀) θ 1)
    obtain ⟨Λ₁, m₁, hc₁, hn₁, hm₁, hd₁⟩ := hwindow hσ hWB₁ he'1 hU₁ hk₁
      (by
        exact (hpT (ν₀ - κ)).symm.trans (hz (ν₀ - κ + 2 * π) (Or.inr ⟨by linarith, le_rfl⟩)))
      (hz _ (Or.inl ⟨le_rfl, by linarith⟩))
    obtain ⟨Λ₂, m₂, hc₂, hn₂, hm₂, hd₂⟩ := hwindow hσ hWB₂ he'2 hU₂ hk₂
      (hz _ (Or.inl ⟨by linarith, le_rfl⟩)) (hz _ (Or.inr ⟨le_rfl, by linarith⟩))
    rw [winds_eq_add_of_windows hpT (by linarith) (by linarith) (by linarith) (by linarith) hc₁ hc₂
      hn₁ hn₂ hz hd₁ hd₂ hd]
    exact (abs_add_le _ _).trans (add_le_add hm₁ hm₂)
  have hswap : ∀ {U : Set M} {k : ℤ}, (∀ θ, B₀.param i₀ (0, θ) ∈ U →
      crossCount θ (θy i₀) (θx i₀) = k) → ∀ θ, B₀.param i₀ (0, θ) ∈ U →
      crossCount θ (θx i₀) (θy i₀) = -k := fun {U k} h θ hθ => by rw [crossCount_swap, h θ hθ]
  have hP := hloop (σ := 1) (by simp) hep₁ hep₂ hccp₁ (hswap hccp₂) (by simpa using hd)
  have hM := hloop (σ := -1) (by simp) hem₁ hem₂ hccm₁ (hswap hccm₂) (by simpa using hd')
  rw [abs_neg] at hP hM
  have h1 : |cp₁| + |cm₁| ≤ 1 := by rcases h0₁ with h | h <;> simp [h, hcp₁, hcm₁]
  have h2 : |cp₂| + |cm₂| ≤ 1 := by rcases h0₂ with h | h <;> simp [h, hcp₂, hcm₂]
  linarith

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
