/-
The pairs of the upper families of the twisted system are flat.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductFlat
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieDomains
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieTriangles

/-!
# The pairs of the upper families

The ends of a disc of two upper families are common points of their members.  On the horizontal
circle below the descent the edges at the meridian pass no windows in sum, and their lifts close
up, as off the meridian these cancel at every common point.  For the two twisted curves the
difference of the strands at a crossing lies in `[1, q m]` and would change by `q m` times the
windows, so there are none; for the second curve and the cores the two equations fix the strand.
So a disc jumps across neither curve at the meridian and has one value at all marked points.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_strands`: the common points of the two curves.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isWavePair_first_second`, `isWavePair_second_core`.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.first_second_flat`, `second_core_flat`: one value.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Equal tuples on two families whose members meet only at one index are componentwise equal. -/
theorem eq_of_mk_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b : Fin d → Circle → S} (hab : ∀ i j u v, a i u = b j v → i = j) {s e : Fin d → Circle}
    (h : SymmetricProductSpace.mk (fun k => a k (s k)) =
      SymmetricProductSpace.mk fun k => b k (e k)) (k : Fin d) : a k (s k) = b k (e k) := by
  obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1 h.symm
  have e' : a k (s k) = b (σ k) (e (σ k)) := congrFun hσ k
  rwa [← hab _ _ _ _ e'] at e'

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- **The common points of the two curves** are crossings of two strands inside the descent whose
difference is in `[1, q m]`. -/
theorem exists_strands {u v : Circle} (he : γ u = δ v) :
    ∃ (j j' : ℤ) (θ : ℝ), θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      twistLevel q n m a ε (b + c) j' θ = b + turnLevel q n ε j θ ∧
      twistDescent m a θ = c + slotLevel q ε j' - slotLevel q ε j ∧
      1 ≤ j' - j ∧ j' - j ≤ m * q ∧
      u = strandParam a₀ δ₀ q n j θ ∧ v = strandParam a₀ δ₀ q (n + q * m) j' θ := by
  have h : shiftedFamily F φ γ F.μ u = fractionalFamily F δ F.μ v := by
    rwa [shiftedFamily_self, fractionalFamily_self]
  obtain ⟨-, ⟨h', -⟩ | ⟨-, j, j', θ, hθ, hlev, hpt⟩⟩ := D.first_second_cases h
  · exact absurd rfl h'
  rw [shiftedFamily_self] at hpt
  have hθ' : |θ| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨-, hd⟩ := (twistLevel_eq_turnLevel_iff D.first.strands.pos D.width_pos D.width_le
    D.neg.ne (by rw [abs_of_neg D.neg]; exact D.neg_lt) j).1 hlev
  have hmono := monotone_twistDescent (m := m) D.turns_lt
  have h0 : 0 ≤ twistDescent m a θ := by
    rw [← twistDescent_of_le (m := m) (a := a) (le_refl (-(1 / 2) : ℝ))]
    exact hmono hθ.1.le
  have h1 : twistDescent m a θ ≤ m * (2 * π) := by
    rw [← twistDescent_of_ge (m := m) (a := a) (le_refl (1 / 2 : ℝ))]
    exact hmono hθ.2.le
  have hqm := slotLevel_add_mul (ε := ε) D.first.strands.pos j (m : ℤ)
  refine ⟨j, j', θ, hθ, hlev, hd, ?_, ?_,
    D.first.curve.isSmoothEmbedding.isEmbedding.injective
      (hpt.trans (D.first.apply_strandParam j hθ').symm),
    D.second.curve.isSmoothEmbedding.isEmbedding.injective
      ((he.symm.trans hpt).trans ?_)⟩
  · by_contra! hlt
    rcases eq_or_lt_of_le (show j' ≤ j by omega) with rfl | h
    · linarith [D.neg]
    · linarith [slotLevel_add_le D.first.strands.pos D.width_pos D.width_le h, D.neg, D.width_pos]
  · by_contra! hlt
    have := slotLevel_add_le D.first.strands.pos D.width_pos D.width_le
      (show j + m * q < j' by omega)
    push_cast at hqm
    linarith [D.neg_lt]
  · rw [D.second.apply_strandParam j' hθ', hlev]

section Windows

variable [Nonempty S] {f : S → ℤ} {sγ eγ sδ eδ : ℝ}
  (hf : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
    ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)
  {C : Set S} (hC : C ⊆ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
    circleSet F.core)
  (hf' : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u)
  (hjγ : ∀ y, γ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
    circleSet F.core → HasJump f γ y (crossCount y sγ eγ))
  (hjδ : ∀ y, δ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
    circleSet F.core → HasJump f δ y (crossCount y sδ eδ))

include hf hC hf' hjγ hjδ

omit [Nonempty S] in
/-- **The horizontal circle below the descent** sees no windows in sum for a domain of the upper
families. -/
theorem circle_passages_eq_zero :
    crossCount (a₀ + δ₀ * (3 / 5)) (q * sγ) (q * eγ) +
      crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ) (q * eδ) = 0 := by
  have hπ := Real.pi_pos
  set top := (b + ε * q + min (F.s₀ + η) (F.s₀ + π)) / 2 with htop
  have hlt : b + ε * q < min (F.s₀ + η) (F.s₀ + π) := lt_min D.lt_gap D.lt_half
  have h1 : b + ε * q < top := by rw [htop]; linarith
  have h2 : top < F.s₀ + η := by
    rw [htop]; linarith [min_le_left (F.s₀ + η) (F.s₀ + π), D.lt_gap]
  have h3 : top < F.s₀ + π := by
    rw [htop]; linarith [min_le_right (F.s₀ + η) (F.s₀ + π), D.lt_half]
  refine D.passages_eq_zero hf hjγ hjδ h1.le h2 h3 ?_
  rw [← (F.isBand F.μ).periodic F.s₀ (-(3 / 5))]
  refine Plus.eq_of_isPreconnected hf' ((isPreconnected_Icc (a := top) (b := F.s₀ + 2 * π)).image
    (fun x => F.band F.μ (x, -(3 / 5))) (((F.isBand F.μ).contMDiff.continuous.comp
      (by fun_prop)).continuousOn)) ?_ ⟨_, right_mem_Icc.2 (by linarith), rfl⟩
    ⟨_, left_mem_Icc.2 (by linarith), rfl⟩
  rintro _ ⟨x, hx, rfl⟩ hm
  have hθ : |(-(3 / 5) : ℝ)| ≤ 3 / 4 := by norm_num
  have hθ1 : |(-(3 / 5) : ℝ)| < 1 := by norm_num
  have hq := D.first.strands.pos
  -- no slot of either curve is over the rest of the circle
  have hslot : ∀ (d : ℝ) (l : ℤ), d ∈ Icc c 0 → x ≠ b + d + slotLevel q ε l := by
    intro d l hd e
    obtain ⟨s1, s2⟩ := slotLevel_mem hq D.width_pos l
    have hlo : (0 : ℝ) < (l / q : ℤ) := by nlinarith [hx.1, hd.2]
    have hhi : ((l / q : ℤ) : ℝ) < 1 := by nlinarith [hx.2, hd.1, D.radius_lt]
    have hlo' : (0 : ℤ) < l / q := by exact_mod_cast hlo
    have hhi' : l / (q : ℤ) < 1 := by exact_mod_cast hhi
    omega
  rcases hC hm with (hm | hm) | hm
  · obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [shiftedFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
        D.first.injective hθ).1 ⟨u, hu⟩
      rw [turnLevel_of_le (by norm_num)] at hl
      exact hslot 0 l ⟨D.neg.le, le_rfl⟩ (by linarith)
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [shiftedFamily_exp φ γ hk] at hu
      exact hk (F.band_disjoint k F.μ _ _
        (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)) hθ1 hu)
  · obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [fractionalFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective hθ).1 ⟨u, hu⟩
      rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_of_le (by norm_num),
        sub_zero] at hl
      exact hslot c l ⟨le_rfl, D.neg.le⟩ hl
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp δ hk] at hu
      exact hk (F.band_disjoint k F.μ _ _
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hθ1 hu)
  · exact F.band_notMem_core (j := F.μ) (p := (x, -(3 / 5))) hθ1 (by norm_num) hm

end Windows

variable {M : Fin (t + 1) → ℝ × ℝ → ℝ} (hM : IsBandLifts F M) {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ}

include hM

omit [RiemannSurface S] in
/-- **Two crossings of the twisted curves that close up are one.** -/
theorem eq_of_closure_strands
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) {sγ eγ sδ eδ : ℝ} (hx : γ (Circle.exp sγ) = δ (Circle.exp eδ))
    (hy : γ (Circle.exp eγ) = δ (Circle.exp sδ))
    (hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * sγ) (q * eγ) +
      crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ) (q * eδ) = 0)
    (hlift : Hγ eγ - Hγ sγ + (Hδ eδ - Hδ sδ) = 0) : sγ = eγ ∧ sδ = eδ := by
  obtain ⟨j, j', θ, hθ, hlev, hd, hj1, hj2, hu, hv⟩ := D.exists_strands hx
  obtain ⟨i, i', θy, hθy, hlevy, hdy, hi1, hi2, huy, hvy⟩ := D.exists_strands hy
  have hθa : |θ| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hθya : |θy| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθy.1], by linarith [hθy.2]⟩
  obtain ⟨W, l, ej, ey, fe⟩ := D.first.exists_strand_window (by linarith [hθ.1])
    (by linarith [hθ.2]) hu
  obtain ⟨W', l', ej', ey', fe'⟩ := D.second.exists_strand_window (by linarith [hθ.1])
    (by linarith [hθ.2]) hv
  obtain ⟨V, k, ei, ez, ge⟩ := D.first.exists_strand_window (by linarith [hθy.1])
    (by linarith [hθy.2]) huy
  obtain ⟨V', k', ei', ez', ge'⟩ := D.second.exists_strand_window (by linarith [hθy.1])
    (by linarith [hθy.2]) hvy
  rw [hγ.apply_strand D.first hθya ei ez hM, hγ.apply_strand D.first hθa ej ey hM,
    hδ.apply_strand D.second hθa ej' ey' hM, hδ.apply_strand D.second hθya ei' ez' hM,
    hlev, hlevy] at hlift
  rw [crossCount, crossCount, ge, fe, fe', ge'] at hpass
  have hl : k - l = k' - l' := by
    have : ((k - l - (k' - l') : ℤ) : ℝ) * (2 * π) = 0 := by push_cast; linarith
    have := mul_eq_zero.1 this
    have h0 : ((k - l - (k' - l') : ℤ) : ℝ) = 0 := this.resolve_right Real.two_pi_pos.ne'
    have : k - l - (k' - l') = 0 := by exact_mod_cast h0
    omega
  have hW : V - W = 0 := by
    have hVW : V' - W' = V - W := by omega
    have e : (i' - i) - (j' - j) = m * q * (V - W) := by
      linear_combination ei' - ei - ej' + ej + (n + q * m) * hVW - (q : ℤ) * hl
    rcases eq_or_ne (V - W) 0 with h | h
    · exact h
    · refine absurd (Int.eq_zero_of_abs_lt_dvd (m := (m : ℤ) * q) ⟨V - W, e⟩
        (abs_lt.2 ⟨by omega, by omega⟩)) fun h0 => h ?_
      have hmq : (0 : ℤ) < m * q :=
        mul_pos (by have := D.turns_lt; omega) (by exact_mod_cast D.first.strands.pos)
      rw [h0] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hmq.ne'
  obtain rfl : V = W := by omega
  obtain rfl : V' = W' := by omega
  have hi : i = j + (k - l) * q := by linear_combination ei - ej
  have hi' : i' = j' + (k - l) * q := by linear_combination ei' - ej' - (q : ℤ) * hl
  -- one height
  obtain rfl : θy = θ := by
    rw [hi, hi', slotLevel_add_mul D.first.strands.pos,
      slotLevel_add_mul D.first.strands.pos] at hdy
    have hqm := slotLevel_add_mul (ε := ε) D.first.strands.pos j (m : ℤ)
    push_cast at hqm
    have hlo : 0 < c + slotLevel q ε j' - slotLevel q ε j := by
      linarith [slotLevel_add_le D.first.strands.pos D.width_pos D.width_le
        (show j < j' by omega), D.neg_lt]
    have hhi : c + slotLevel q ε j' - slotLevel q ε j < m * (2 * π) := by
      rcases eq_or_lt_of_le (show j' ≤ j + m * q by omega) with rfl | h
      · linarith [D.neg]
      · linarith [slotLevel_add_le D.first.strands.pos D.width_pos D.width_le h, D.neg,
          D.width_pos]
    refine (existsUnique_twistDescent D.turns_lt ⟨hlo, hhi⟩ fun e => ?_).unique
      ⟨hθy, hdy.trans (by ring)⟩ ⟨hθ, hd⟩
    exact slotLevel_sub_ne_odd D.first.strands.pos D.width_pos
      (by rw [abs_of_neg D.neg]; exact D.spread) j j' a (by push_cast; linarith)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
  exact ⟨mul_left_cancel₀ hq (ey.trans ez.symm), mul_left_cancel₀ hq (ez'.trans ey'.symm)⟩

omit [RiemannSurface S] in
/-- **Two crossings of the second curve and the core of the meridian that close up are one.** -/
theorem eq_of_closure_middle
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) {sδ eδ sβ eβ : ℝ} (hx : δ (Circle.exp sδ) = F.core F.μ (Circle.exp eβ))
    (hy : δ (Circle.exp eδ) = F.core F.μ (Circle.exp sβ))
    (hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ) (q * eδ) = 0)
    (hlift : Hδ eδ - Hδ sδ + (M F.μ (eβ, 0) - M F.μ (sβ, 0)) = 0) : sδ = eδ ∧ sβ = eβ := by
  have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  have key : ∀ {s r : ℝ}, δ (Circle.exp s) = F.core F.μ (Circle.exp r) →
      ∃ W l : ℤ, r = twistLevel q n m a ε (b + c) ((n + q * m) * W + l * q) 0 ∧
        (q : ℝ) * s = a₀ + W * (2 * π) - δ₀ * 0 ∧
        ⌊((q : ℝ) * s - (a₀ + δ₀ * (3 / 5))) / (2 * π)⌋ = W - 1 ∧
        Hδ s = M F.μ (r, 0) - l * (2 * π) := by
    intro s r h
    rw [F.core_exp] at h
    obtain ⟨j, hj⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective h0).1 ⟨_, h⟩
    obtain ⟨W, l, ej, ey, fe⟩ := D.second.exists_strand_window (θ := 0) (by norm_num) (by norm_num)
      (D.second.curve.isSmoothEmbedding.isEmbedding.injective
        (h.trans (by rw [hj, D.second.apply_strandParam j h0])))
    exact ⟨W, l, ej ▸ hj, ey, fe, by rw [hδ.apply_strand D.second h0 ej ey hM, ← hj]⟩
  obtain ⟨W, l, hr, ey, fe, He⟩ := key hx
  obtain ⟨V, k, hr', ez, ge, He'⟩ := key hy
  rw [He, He'] at hlift
  rw [crossCount, fe, ge] at hpass
  obtain rfl : V = W := by omega
  obtain rfl : k = l := by
    have h1 : ((l - k : ℤ) : ℝ) * (2 * π) = 0 := by push_cast; linarith
    have h2 : ((l - k : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.1 h1).resolve_right Real.two_pi_pos.ne'
    have h3 : l - k = 0 := by exact_mod_cast h2
    omega
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
  exact ⟨mul_left_cancel₀ hq (ey.trans ez.symm), hr'.trans hr.symm⟩

omit hM

omit [RiemannSurface S] in
/-- The second family and the cores meet only at the same index. -/
theorem second_core_index {i j : Fin (t + 1)} {u v : Circle}
    (he : fractionalFamily F δ i u = F.core j v) : i = j :=
  (D.second.curve.family_core_cases D.second.strands D.second.frame D.second.injective
    D.second.gap D.second.slots he).1

/-- **The waves and the translates are a pair of waves.** -/
theorem isWavePair_first_second : IsWavePair F (firstWave φ) secondWave (shiftedFamily F φ γ)
    (fractionalFamily F δ) where
  small := by
    rw [firstWave, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [Real.abs_cos_le_one φ, Real.abs_sin_le_one φ]
  small' := by norm_num [secondWave]
  ne e := D.phase.sin_ne (by
    have := congrArg Prod.snd e
    simp only [firstWave, secondWave] at this
    linarith)
  family := D.isCurveFamily_first
  family' := D.isCurveFamily 2
  crosses := D.crosses_first_second
  smooth := D.isCurveFamily_first.contMDiff
  smooth' := (D.isCurveFamily 2).contMDiff
  apply_tunnel j hj s := (families_eq_wave (δ := δ) hj s).1
  apply_tunnel' j hj s := (families_eq_wave (φ := φ) (γ := γ) hj s).2.1
  notMem j hj p hp := by
    rw [shiftedFamily_self]
    rintro ⟨u, hu⟩
    exact D.band_ne_first hj (p := (p.1, p.2 / 2))
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) u hu.symm
  notMem' j hj p hp := by
    rw [fractionalFamily_self]
    rintro ⟨u, hu⟩
    exact D.second.curve.band_ne D.second.strands D.second.frame D.second.injective D.second.gap
      D.second.slots hj (p := (p.1, p.2 / 2))
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) u hu.symm

/-- **The translates and the cores are a pair of waves.** -/
theorem isWavePair_second_core :
    IsWavePair F secondWave 0 (fractionalFamily F δ) F.core where
  small := by norm_num [secondWave]
  small' := by simp
  ne e := by
    have := congrArg Prod.fst e
    norm_num [secondWave] at this
  family := D.isCurveFamily 2
  family' := F.isCurveFamily_core
  crosses := D.second.curve.crosses_family_core D.second.strands D.second.frame D.second.injective
    D.second.gap D.second.slots
  smooth := (D.isCurveFamily 2).contMDiff
  smooth' := F.isCurveFamily_core.contMDiff
  apply_tunnel j hj s := (families_eq_wave (φ := φ) (γ := γ) hj s).2.1
  apply_tunnel' j hj s := (families_eq_wave (φ := φ) (γ := γ) (δ := δ) hj s).2.2
  notMem j hj p hp := by
    rw [fractionalFamily_self]
    rintro ⟨u, hu⟩
    exact D.second.curve.band_ne D.second.strands D.second.frame D.second.injective D.second.gap
      D.second.slots hj (p := (p.1, p.2 / 2))
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) u hu.symm
  notMem' j hj p hp := by
    rintro ⟨u, hu⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [F.core_exp] at hu
    exact hj (F.band_disjoint F.μ j (s, 0) (p.1, p.2 / 2) (by simp)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) hu).symm

variable [Nonempty S] (hη : b + ε * q ≤ F.s₀ + η / 2) (hι : Topology.IsEmbedding ι)

include hη hι

/-- **The waves and translates are flat**: a domain of their pair has one value at all marked
points. -/
theorem first_second_flat {x y : SymmetricProductSpace S (t + 1)}
    {ψ : WhitneyClass (torus (range ∘ shiftedFamily F φ γ))
      (torus (range ∘ fractionalFamily F δ)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ shiftedFamily F φ γ) (range ∘ fractionalFamily F δ) ψ g)
    {z z' : S} (hz : z ∈ tunnelOutside F (shiftedFamily F φ γ) (fractionalFamily F δ))
    (hz' : z' ∈ tunnelOutside F (shiftedFamily F φ γ) (fractionalFamily F δ)) : g z = g z' := by
  obtain ⟨f, sa, ea, sb, eb, hconst, hmult, ha, hb, hsum⟩ :=
    exists_disc_edges D.isCurveFamily_first (D.isCurveFamily 2) ψ
  have hgf : ∀ {w}, w ∈ tunnelOutside F (shiftedFamily F φ γ) (fractionalFamily F δ) →
      g w = f w := fun {w} hw =>
    (hmult w (fun h => hw.1 (Or.inl h)) (fun h => hw.1 (Or.inr h)) _).1 ((hg w hw.1 _).2 rfl)
  rw [hgf hz, hgf hz']
  have hx := eq_of_mk_eq (fun i j u v e => (D.first_second_cases e).1)
    (s := fun k => Circle.exp (sa k)) (e := fun k => Circle.exp (eb k))
    (ha.start.trans hb.finish.symm)
  have hy := eq_of_mk_eq (fun i j u v e => (D.first_second_cases e).1)
    (s := fun k => Circle.exp (ea k)) (e := fun k => Circle.exp (sb k))
    (ha.finish.trans hb.start.symm)
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨R, Hγ, Hδ, -, hγ, hδ, hlγ, hlδ, -⟩ := D.exists_family_lifts hη hι hM
  have hlift : Hγ (ea F.μ) - Hγ (sa F.μ) + (Hδ (eb F.μ) - Hδ (sb F.μ)) = 0 := by
    have h := hsum F.map _ _ hlγ hlδ
    rw [← Finset.sum_add_distrib, Fintype.sum_eq_single F.μ fun j hj => ?_] at h
    · simpa only [update_self] using h
    have key : ∀ {r r' : ℝ}, shiftedFamily F φ γ j (Circle.exp r) =
        fractionalFamily F δ j (Circle.exp r') →
        M j (r, shiftHeight φ r) = M j (r', translateHeight r') := fun {r r'} e => by
      rw [shiftedFamily_exp φ γ hj, fractionalFamily_exp δ hj] at e
      exact hM.congr hj (((shiftHeight_spec φ).2.2 r).trans_lt (by norm_num))
        ((translateHeight_spec.2.2 r').trans_lt (by norm_num)) e
    simp only [update_of_ne hj, key (hx j), key (hy j)]
    ring
  obtain ⟨s₀, s₁, s₂, -⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hpass := D.circle_passages_eq_zero (const_of_subset (union_subset s₁ s₂) hconst)
    (C := circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ)) subset_union_left
    hconst (sγ := sa F.μ) (eγ := ea F.μ) (sδ := sb F.μ) (eδ := eb F.μ)
    (fun u hu => by
      rw [← shiftedFamily_self (F := F) φ γ] at hu ⊢
      exact ha.jump F.μ u fun h => hu (Or.inl (Or.inr h)))
    (fun u hu => by
      rw [← fractionalFamily_self (F := F) δ] at hu ⊢
      exact hb.jump F.μ u fun h => hu (Or.inl (Or.inr h)))
  obtain ⟨e₁, e₂⟩ := D.eq_of_closure_strands hM hγ hδ
    (by simpa only [shiftedFamily_self, fractionalFamily_self] using hx F.μ)
    (by simpa only [shiftedFamily_self, fractionalFamily_self] using hy F.μ) hpass hlift
  refine D.isWavePair_first_second.eq_of_hasJump_zero hconst (fun θ hθ => ?_) (fun θ hθ => ?_)
    hz hz'
  · have := ha.jump F.μ θ hθ
    rwa [e₁, crossCount_self] at this
  · have := hb.jump F.μ θ hθ
    rwa [e₂, crossCount_self] at this

/-- **The translates and cores are flat.** -/
theorem second_core_flat {x y : SymmetricProductSpace S (t + 1)}
    {ψ : WhitneyClass (torus (range ∘ fractionalFamily F δ)) (torus (range ∘ F.core)) x y}
    {g : S → ℤ} (hg : IsDomain (range ∘ fractionalFamily F δ) (range ∘ F.core) ψ g)
    {z z' : S} (hz : z ∈ tunnelOutside F (fractionalFamily F δ) F.core)
    (hz' : z' ∈ tunnelOutside F (fractionalFamily F δ) F.core) : g z = g z' := by
  obtain ⟨f, sa, ea, sb, eb, hconst, hmult, ha, hb, hsum⟩ :=
    exists_disc_edges (D.isCurveFamily 2) F.isCurveFamily_core ψ
  have hgf : ∀ {w}, w ∈ tunnelOutside F (fractionalFamily F δ) F.core → g w = f w :=
    fun {w} hw =>
      (hmult w (fun h => hw.1 (Or.inl h)) (fun h => hw.1 (Or.inr h)) _).1 ((hg w hw.1 _).2 rfl)
  rw [hgf hz, hgf hz']
  have hx := eq_of_mk_eq (fun i j u v e => D.second_core_index e)
    (s := fun k => Circle.exp (sa k)) (e := fun k => Circle.exp (eb k))
    (ha.start.trans hb.finish.symm)
  have hy := eq_of_mk_eq (fun i j u v e => D.second_core_index e)
    (s := fun k => Circle.exp (ea k)) (e := fun k => Circle.exp (sb k))
    (ha.finish.trans hb.start.symm)
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  obtain ⟨R, -, Hδ, -, -, hδ, -, hlδ, hlβ⟩ := D.exists_family_lifts hη hι hM
  have hlift : Hδ (ea F.μ) - Hδ (sa F.μ) + (M F.μ (eb F.μ, 0) - M F.μ (sb F.μ, 0)) = 0 := by
    have h := hsum F.map _ _ hlδ hlβ
    rw [← Finset.sum_add_distrib, Fintype.sum_eq_single F.μ fun j hj => ?_] at h
    · simpa only [update_self] using h
    have key : ∀ {r r' : ℝ}, fractionalFamily F δ j (Circle.exp r) =
        F.core j (Circle.exp r') → M j (r, translateHeight r) = M j (r', 0) := fun {r r'} e => by
      rw [fractionalFamily_exp δ hj, F.core_exp] at e
      exact hM.congr hj ((translateHeight_spec.2.2 r).trans_lt (by norm_num)) (by simp) e
    simp only [update_of_ne hj, key (hx j), key (hy j)]
    ring
  obtain ⟨-, -, s₂, s₃⟩ := subset_families (F := F) (φ := φ) (γ := γ) (δ := δ)
  have hC : IsClosed (circleSet (fractionalFamily F δ) ∪ circleSet F.core) :=
    (D.isClosed_member 2).union (D.isClosed_member 3)
  have hpass := D.circle_passages_eq_zero (const_of_subset (union_subset s₂ s₃) hconst)
    (C := circleSet (fractionalFamily F δ) ∪ circleSet F.core)
    (union_subset_union_left _ subset_union_right) hconst
    (sγ := 0) (eγ := 0) (sδ := sa F.μ) (eδ := ea F.μ)
    (fun u hu => by
      rw [crossCount_self]
      exact hasJump_zero hC hconst fun h => hu (h.imp_left Or.inr))
    (fun u hu => by
      rw [← fractionalFamily_self (F := F) δ] at hu ⊢
      exact ha.jump F.μ u fun h => hu (Or.inr h))
  rw [mul_zero, crossCount_self, zero_add] at hpass
  obtain ⟨e₁, e₂⟩ := D.eq_of_closure_middle hM hδ
    (by simpa only [fractionalFamily_self] using hx F.μ)
    (by simpa only [fractionalFamily_self] using hy F.μ) hpass hlift
  refine D.isWavePair_second_core.eq_of_hasJump_zero hconst (fun θ hθ => ?_) (fun θ hθ => ?_)
    hz hz'
  · have := ha.jump F.μ θ hθ
    rwa [e₁, crossCount_self] at this
  · have := hb.jump F.μ θ hθ
    rwa [e₂, crossCount_self] at this

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
