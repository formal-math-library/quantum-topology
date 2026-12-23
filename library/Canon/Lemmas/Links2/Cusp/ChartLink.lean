/-
Coordinates near the cusps of a uniformised surface.
-/
import Canon.Lemmas.Links2.Cusp.Chart
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink

/-!
# Coordinates near the cusps of a uniformised surface

## Main results

* `Published2.Cusp.isChart_iff_isCuspChart`: the two descriptions of a coordinate at a puncture of
  a uniformised surface agree.
-/

namespace Published2.Cusp

open UpperHalfPlane Filter Topology Teichmuller
open scoped MatrixGroups

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {Δ : Subgroup SL(2, ℝ)}
  {p : ℍ → S} {ι : S → X} {x : X} {σ : SL(2, ℝ)}

/-- Two points differ by an integer if and only if a translation by an integer moves one to the
other. -/
theorem coe_eq_add_iff {z w : ℍ} {n : ℤ} : (z : ℂ) = w + n * (1 : ℝ) ↔ z = trans n • w := by
  rw [UpperHalfPlane.ext_iff, trans_smul_coe]
  simp

/-- A Möbius map of the upper half-plane with two fixed points is the identity. -/
theorem smul_eq_self_of_fixed {M : SL(2, ℝ)} {z w : ℍ} (hzw : z ≠ w) (hz : M • z = z)
    (hw : M • w = w) (u : ℍ) : M • u = u := by
  have h (z : ℍ) (hz : M • z = z) :
      M 0 0 - M 1 1 = 2 * M 1 0 * z.re ∧ M 0 1 = - M 1 0 * (z.re ^ 2 + z.im ^ 2) := by
    rw [UpperHalfPlane.ext_iff, sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero M _)] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [Complex.mul_re, Complex.mul_im] at hre him
    have h1 : M 0 0 - M 1 1 = 2 * M 1 0 * z.re :=
      mul_right_cancel₀ z.im_pos.ne' (by linear_combination him)
    exact ⟨h1, by linear_combination hre - z.re * h1⟩
  obtain ⟨h1, h2⟩ := h z hz
  obtain ⟨h3, h4⟩ := h w hw
  have h0 : M 1 0 = 0 := by
    by_contra h0
    have h5 : z.re = w.re :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) (h1.symm.trans h3)
    have h6 : z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2 :=
      mul_left_cancel₀ (neg_ne_zero.2 h0) (h2.symm.trans h4)
    rw [h5, add_right_inj, sq_eq_sq₀ z.im_pos.le w.im_pos.le] at h6
    exact hzw (UpperHalfPlane.ext_re_im h5 h6)
  rw [h0, mul_zero, zero_mul, sub_eq_zero] at h1
  rw [h0, neg_zero, zero_mul] at h2
  rw [UpperHalfPlane.ext_iff, sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero M _), h0, h1, h2]
  simp [mul_comm]

/-- A cusp chart is a coordinate. -/
theorem isChart_of_isCuspChart (hp : IsUniformization Δ p) (hι : IsOpenEmbedding ι)
    (hx : x ∉ Set.range ι) (H : IsCuspChart Δ (ι ∘ p) x σ) : IsChart (ι ∘ p) x σ 1 := by
  refine .of_horoballs (hι.continuous.comp hp.2.2.1.continuous)
    (hι.isOpenMap.comp hp.2.2.1.isOpenMap) one_pos ?_ ?_
  · obtain ⟨Y, -, hY⟩ := H.exists_height
    obtain ⟨δ, hδ, h⟩ := H.exists_trans
    refine ⟨Y + 1, fun z w hz hw => ?_⟩
    simp only [coe_eq_add_iff]
    rw [Function.comp_apply, Function.comp_apply, hι.injective.eq_iff]
    constructor
    · intro e
      obtain ⟨γ, hγ, hγw⟩ := (hp.2.2.2 _ _).1 e.symm
      obtain ⟨n, hn⟩ := hY γ hγ w z ((lt_add_one Y).trans_le hw) ((lt_add_one Y).trans_le hz) hγw
      exact ⟨n, (smul_left_cancel σ ((hn w).symm.trans hγw)).symm⟩
    · rintro ⟨n, rfl⟩
      have h1 := zpow_smul_of_smul h n w
      rw [trans_zpow, mul_one] at h1
      rw [← h1, hp.apply_smul (Δ.zpow_mem hδ n)]
  · refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨H.tendsto_atImInfty, .of_forall fun z h => ?_⟩)
      fun s hs => ?_
    · exact hx ⟨_, h⟩
    · obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hs
      refine mem_of_superset (H.image_mem_nhdsWithin A) ?_
      rintro _ ⟨z, hz, rfl⟩
      simpa using hA (σ⁻¹ • z) (le_of_lt hz)

/-- A coordinate is a cusp chart. -/
theorem isCuspChart_of_isChart (hp : IsUniformization Δ p) (hι : Function.Injective ι)
    (H : IsChart (ι ∘ p) x σ 1) : IsCuspChart Δ (ι ∘ p) x σ := by
  obtain ⟨A, hA⟩ := H.eventually_eq_iff
  simp only [coe_eq_add_iff] at hA
  have hm := H.map_atImInfty
  have hT : ∃ γ ∈ Δ, ∀ w : ℍ, γ • σ • w = σ • trans 1 • w := by
    by_contra! hT
    have := hp.countable
    have h1 (γ : Δ) : {w : ℍ | γ.1 • σ • w = σ • trans 1 • w}.Subsingleton := by
      intro z hz w hw
      by_contra hzw
      obtain ⟨u, hu⟩ := hT γ γ.2
      refine hu ?_
      have h2 (z : ℍ) : ((σ * trans 1)⁻¹ * γ.1 * σ) • z = z ↔ γ.1 • σ • z = σ • trans 1 • z := by
        rw [mul_smul, mul_smul, inv_smul_eq_iff, mul_smul]
      exact (h2 u).1 (smul_eq_self_of_fixed hzw ((h2 z).2 hz) ((h2 w).2 hw) u)
    have h2 := Set.countable_iUnion fun γ => (h1 γ).countable
    let f (t : ℝ) : ℍ := ⟨⟨t, max A 1⟩, one_pos.trans_le (le_max_right A 1)⟩
    refine Cardinal.not_countable_real ((h2.preimage_of_injOn (f := f) ?_).mono fun t _ => ?_)
    · intro t _ t' _ e
      exact congrArg UpperHalfPlane.re e
    · have h5 : A ≤ (f t).im := le_max_left A 1
      have h3 := (hA (trans 1 • f t) (f t) (h5.trans_eq (trans_smul_im 1 _).symm) h5).2
        ⟨1, by rw [Int.cast_one]⟩
      obtain ⟨γ, hγ, h4⟩ := (hp.2.2.2 _ _).1 (hι h3.symm)
      exact Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, h4⟩
  obtain ⟨δ, hδ, h⟩ := hT
  refine ⟨⟨δ, hδ, h⟩, ⟨max A 1, one_pos.trans_le (le_max_right _ _),
    fun γ hγ w w' hw hw' e => ?_⟩, hm.le.trans inf_le_left, fun Y => ?_⟩
  · obtain ⟨n, rfl⟩ := (hA w' w ((le_max_left A 1).trans hw'.le) ((le_max_left A 1).trans hw.le)).1
      (by rw [← e, hp.comp_smul hγ])
    have h1 := zpow_smul_of_smul h n
    simp only [trans_zpow, mul_one] at h1
    exact ⟨n, fun u => (hp.smul_eq_smul hγ (Δ.zpow_mem hδ n) (e.trans (h1 w).symm) _).trans (h1 u)⟩
  · rw [← hm]
    exact (atImInfty_mem _).2 ⟨Y + 1, fun z hz =>
      ⟨σ • z, smul_mem_cuspHoroball.2 ((lt_add_one Y).trans_le hz), rfl⟩⟩

/-- The two descriptions of a coordinate at a puncture agree. -/
theorem isChart_iff_isCuspChart (hp : IsUniformization Δ p) (hι : IsOpenEmbedding ι)
    (hx : x ∉ Set.range ι) : IsChart (ι ∘ p) x σ 1 ↔ IsCuspChart Δ (ι ∘ p) x σ :=
  ⟨isCuspChart_of_isChart hp hι.injective, isChart_of_isCuspChart hp hι hx⟩

end Published2.Cusp
