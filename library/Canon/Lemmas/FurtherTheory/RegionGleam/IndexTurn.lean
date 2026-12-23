/-
The index read in any sheet chart.
-/
import Canon.Lemmas.HandleCalculus.LineField.AnnulusPower
import Canon.Lemmas.FurtherTheory.RegionGleam.AdaptedTransition

/-!
# The index in a sheet chart

If on all small circles of an adapted chart about a singular point the product of the normal
coordinates of short pushes turns by `4 π c`, then in every sheet chart about the point the
product is, on each small annulus and for short pushes, the power `2 c` times the exponential of a
continuous function.  So the index does not depend on the chart.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.exists_index_exponent`: the exponent.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open scoped Real

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g g₀ : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N N₀ : Set (Fin k → ℝ)} {x : Fin k → ℝ}
  {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c r : ℝ}

/-- A curve whose direction has the continuous argument `θ` turns by the change of `θ`. -/
theorem logChange_im_eq_of_exp {w : unitInterval → ℂ} (hw : Continuous w) (h0 : ∀ t, w t ≠ 0)
    {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (he : ∀ t, w t = (‖w t‖ : ℝ) * Complex.exp ((θ t : ℝ) * Complex.I)) :
    (Complex.logChange w).im = θ 1 - θ 0 := by
  rw [Complex.logChange_eq (ℓ := fun t => (Real.log ‖w t‖ : ℂ) + (θ t : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp (hw.norm.log fun t => norm_ne_zero_iff.2 (h0 t))).add
      ((Complex.continuous_ofReal.comp hθ).mul continuous_const)) fun t => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 t)), ← he t]]
  simp

/-- **The index in a sheet chart.**  If on the small circles of a positive adapted chart about the
interior point `x` the products of the normal coordinates of short pushes turn by `4 π c`, then
near `x` in a sheet chart they are, on each small annulus, the power `2 c` of the coordinate times
the exponential of a continuous function. -/
theorem IsSheetChart.exists_index_exponent (hc₁ : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hx : x ∈ N) (hxB : x ∉ (C.boundary 2).space)
    (hg₀ : IsAdaptedChart W.space X C.space f x g₀ N₀) (hpos : ω.IsPositiveCube g₀)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hfree : ∀ y ∈ N₀, y ∉ (C.boundary 2).space ∧ (y ∈ S → y = x))
    (hdisc : ∀ q ∈ closedBall (0 : ℂ) r, ∃ y ∈ N₀, f y = g₀ ![q.re, q.im, 0, 0])
    (hev : ∀ r' ∈ Ioc (0 : ℝ) r, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ (y : ℝ → Fin k → ℝ) (a b : ℝ → Fin 4 → ℝ) (θ : ℝ → ℝ),
        ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧
          θ 1 - θ 0 = 4 * π * c ∧
            ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ N₀ ∧
              f (y t) = g₀ ![r' * Real.cos (2 * π * t), r' * Real.sin (2 * π * t), 0, 0] ∧
              a t ∈ Icc (-1) 1 ∧ b t ∈ Icc (-1) 1 ∧ P (y t) s = s(g₀ (a t), g₀ (b t)) ∧
              normalCoord (a t) * normalCoord (b t) ≠ 0 ∧
              normalCoord (a t) * normalCoord (b t) =
                (‖normalCoord (a t) * normalCoord (b t)‖ : ℝ) *
                  Complex.exp ((θ t : ℝ) * Complex.I))
    (hP : ∀ y ∈ C.space, y ∉ S → IsPushOffAt W.space X C.space (C.boundary 2).space f P y) :
    ∃ ρ > 0, (∀ u ∈ closedBall (sheetParam g f x) ρ, ∃ z ∈ N, sheetParam g f z = u) ∧
      ∀ δ ∈ Ioc (0 : ℝ) ρ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (m : ℤ) (l : ℂ → ℂ),
        (m : ℝ) = 2 * c ∧ ContinuousOn l (Complex.closedAnnulus δ ρ) ∧
          ∀ z ∈ N, sheetParam g f z - sheetParam g f x ∈ Complex.closedAnnulus δ ρ →
            pairProduct g (P z s) = (sheetParam g f z - sheetParam g f x) ^ m *
              Complex.exp (l (sheetParam g f z - sheetParam g f x)) := by
  classical
  have hN₀ := hg₀.2.2.2.2.2.1
  have hinj₀ := hg₀.2.2.2.2.2.2.1
  have hN₀C := hg₀.2.2.2.2.1
  have hPL := hg₀.1
  -- a compact neighbourhood in the part of the surface
  obtain ⟨ρ', hρ', hρsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem (hc₁.mem_nhds x hx) hN₀)
  set K := closedBall x (ρ' / 2) ∩ C.space
  have hKN : K ⊆ N ∩ N₀ := fun w hw =>
    hρsub ⟨closedBall_subset_ball (half_lt_self hρ') hw.1, hw.2⟩
  have hK : IsCompact K := h.isCompact_space.inter_left isClosed_closedBall
  have hc := hc₁.mono (isOpen_ball (x := x) (ε := ρ' / 2))
  have hxN : x ∈ N ∩ ball x (ρ' / 2) := ⟨hx, mem_ball_self (half_pos hρ')⟩
  have hNK : N ∩ ball x (ρ' / 2) ⊆ K := fun w hw =>
    ⟨ball_subset_closedBall hw.2, hc₁.subset hw.1⟩
  obtain ⟨ρ, hρ, σ, hσ, ε, U, Λ, hε, hU, hcov, hUn, hlaw, hloop⟩ :=
    hc.exists_adapted_transition h hxN hxB hg₀ hpos hr hdisc
  set u₀ := sheetParam g f x
  have hinj : InjOn (sheetParam g f) K := hc₁.injOn_param.mono fun w hw => (hKN hw).1
  have hpc : ContinuousOn (sheetParam g f) K :=
    (hc₁.continuousOn_param h).mono fun w hw => (hKN hw).1
  have hcovK : ∀ u ∈ closedBall u₀ ρ, u ∈ sheetParam g f '' K := fun u hu => by
    obtain ⟨z, hz, e⟩ := hcov u hu
    exact ⟨z, hNK hz.1, e⟩
  let Z : ℂ → Fin k → ℝ := Function.invFunOn (sheetParam g f) K
  have hZ : ContinuousOn Z (closedBall u₀ ρ) := by
    refine ContinuousOn.mono (continuousOn_iff_isClosed.2 fun t ht =>
      ⟨sheetParam g f '' (K ∩ t),
        ((hK.inter_right ht).image_of_continuousOn (hpc.mono inter_subset_left)).isClosed, ?_⟩)
      hcovK
    ext v
    constructor
    · rintro ⟨hv, w, hw, rfl⟩
      exact ⟨⟨w, ⟨hw, by simpa [Z, hinj.leftInvOn_invFunOn hw] using hv⟩, rfl⟩, w, hw, rfl⟩
    · rintro ⟨⟨w, ⟨hw, hwt⟩, rfl⟩, -⟩
      exact ⟨by simpa [Z, hinj.leftInvOn_invFunOn hw] using hwt, w, hw, rfl⟩
  refine ⟨ρ, hρ, fun u hu => (hcov u hu).imp fun z hz => ⟨hz.1.1.1, hz.2⟩, fun δ hδ => ?_⟩
  -- the circle
  set cσ : ℝ → ℂ := fun t => σ * Complex.exp (2 * π * Complex.I * t)
  have hcirc : ∀ t : ℝ,
      ![σ * Real.cos (2 * π * t), σ * Real.sin (2 * π * t), 0, 0] = sheetPoint (cσ t) := fun t => by
    ext i; fin_cases i <;> simp [sheetPoint, cσ, Complex.exp_re, Complex.exp_im]
  choose! y₀ hy₀N hy₀ using hdisc
  let Y : unitInterval → Fin k → ℝ := fun t => y₀ (cσ t)
  have hcσ : ∀ t : ℝ, cσ t ∈ closedBall (0 : ℂ) r := fun t => by
    rw [mem_closedBall_zero_iff]
    simpa [cσ, Complex.norm_exp, abs_of_pos hσ.1] using hσ.2
  obtain ⟨hYN, hvc, hv0, hv1, hturn⟩ := hloop σ ⟨hσ.1, le_rfl⟩ Y
    fun t => ⟨hy₀N _ (hcσ t), hy₀ _ (hcσ t)⟩
  set v : unitInterval → ℂ := fun t => sheetParam g f (Y t) - u₀
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hvc.norm.continuousOn
  set δ' := min δ ‖v t₀‖
  have hδ' : 0 < δ' := lt_min hδ.1 (norm_pos_iff.2 (hv0 t₀))
  have hvann : ∀ t, v t ∈ Complex.closedAnnulus δ' ρ := fun t =>
    ⟨(min_le_right _ _).trans (ht₀ (mem_univ t)), (hYN t).2⟩
  set A := K ∩ (fun z => sheetParam g f z - u₀) ⁻¹' Complex.closedAnnulus δ' ρ
  have hann : IsClosed (Complex.closedAnnulus δ' ρ) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA : IsCompact A := hK.of_isClosed_subset
    ((hpc.sub continuousOn_const).preimage_isClosed_of_isClosed hK.isClosed hann) inter_subset_left
  have hAfree : ∀ z ∈ A, z ∉ (C.boundary 2).space ∧ z ∉ S := fun z hz =>
    ⟨(hfree z (hKN hz.1).2).1, fun hzS => by
      have : δ' ≤ ‖sheetParam g f z - u₀‖ := hz.2.1
      rw [(hfree z (hKN hz.1).2).2 hzS, sub_self, norm_zero] at this
      linarith⟩
  have hAc : A ⊆ N ∩ ball x (ρ' / 2) := fun z hz => by
    obtain ⟨z', hz', e⟩ := hcov (sheetParam g f z) (mem_closedBall_iff_norm.2 hz.2.2)
    obtain rfl := hinj (hNK hz'.1) hz.1 e
    exact hz'.1
  filter_upwards [hc.eventually_pairProduct h hA hAc
      (disjoint_left.2 fun z hz => (hAfree z hz).1)
      (fun z hz => hP z (hc.subset (hAc hz)) (hAfree z hz).2)
      (U := U) (fun z hz => hUn z (hAc hz) hz.2.2), hev σ hσ]
    with s ⟨hmem, hcont, hne, _⟩ ⟨y, a, b, θ, ha, hb, hθ, hθc, hyab⟩
  have hYy : ∀ t : unitInterval, y t = Y t := fun t => by
    obtain ⟨h1, h2, -⟩ := hyab t t.2
    exact hinj₀ h1 (hy₀N _ (hcσ t)) (h2.trans ((congrArg g₀ (hcirc t)).trans (hy₀ _ (hcσ t)).symm))
  have hYA : ∀ t, Y t ∈ A := fun t => ⟨hNK (hYN t).1, hvann t⟩
  have hball : MapsTo (fun w => u₀ + w) (Complex.closedAnnulus δ' ρ) (closedBall u₀ ρ) :=
    fun w hw => mem_closedBall_iff_norm.2 (by simpa using hw.2)
  have hZA : MapsTo (fun w => Z (u₀ + w)) (Complex.closedAnnulus δ' ρ) A := fun w hw => by
    have hm := hcovK _ (hball hw)
    exact ⟨Function.invFunOn_mem hm, by simpa [Z, Function.invFunOn_eq hm] using hw⟩
  let F : ℂ → ℂ := fun w => pairProduct g (P (Z (u₀ + w)) s)
  obtain ⟨m, l, hl, hlF⟩ := Complex.exists_zpow_mul_exp_annulus hδ'
    ((hvann t₀).1.trans (hvann t₀).2) (F := F)
    (hcont.comp (hZ.comp (continuous_const.add continuous_id).continuousOn hball) hZA)
    fun w hw => hne _ (hZA hw)
  have hFz : ∀ z ∈ N, sheetParam g f z - u₀ ∈ Complex.closedAnnulus δ' ρ →
      F (sheetParam g f z - u₀) = pairProduct g (P z s) := fun z hz hzA => by
    obtain ⟨w, hw, e⟩ := hcovK (sheetParam g f z) (mem_closedBall_iff_norm.2 hzA.2)
    obtain rfl := hc₁.injOn_param (hKN hw).1 hz e
    simp only [F, Z, add_sub_cancel, hinj.leftInvOn_invFunOn hw]
  refine ⟨m, l, ?_, hl.mono fun w hw => ⟨(min_le_left _ _).trans hw.1, hw.2⟩,
    fun z hz hzA => (hFz z hz ⟨(min_le_left _ _).trans hzA.1, hzA.2⟩).symm.trans
      (hlF _ ⟨(min_le_left _ _).trans hzA.1, hzA.2⟩)⟩
  -- the exponent, along the circle
  let α : unitInterval → E := fun t => g₀ (a t)
  let β : unitInterval → E := fun t => g₀ (b t)
  have hαc : Continuous α := hPL.continuousOn.comp_continuous
    (ha.comp_continuous continuous_subtype_val fun t => t.2) fun t => (hyab t t.2).2.2.1
  have hβc : Continuous β := hPL.continuousOn.comp_continuous
    (hb.comp_continuous continuous_subtype_val fun t => t.2) fun t => (hyab t t.2).2.2.2.1
  have hPαβ : ∀ t, P (Y t) s = s(α t, β t) := fun t => hYy t ▸ (hyab t t.2).2.2.2.2.1
  have hαU : ∀ t, α t ∈ U ∧ α t ∉ X := fun t =>
    (hmem _ (hYA t) (α t) (by rw [hPαβ t]; exact Sym2.mem_mk_left _ _)).imp_right And.left
  have hβU : ∀ t, β t ∈ U ∧ β t ∉ X := fun t =>
    (hmem _ (hYA t) (β t) (by rw [hPαβ t]; exact Sym2.mem_mk_right _ _)).imp_right And.left
  have hnc : Continuous normalCoord := continuous_normalCoord
  have hcoord : ∀ {γ : unitInterval → E}, Continuous γ → (∀ t, γ t ∈ U ∧ γ t ∉ X) →
      Continuous (fun t => normalCoord (cubeCoord g (γ t))) ∧
        ∀ t, normalCoord (cubeCoord g (γ t)) ≠ 0 := fun {γ} hγ hm => by
    refine ⟨hnc.comp (hc.patch.continuousOn_coord.comp_continuous hγ fun t =>
      hc.patch.inter_subset_image (hU (hm t).1).1), fun t => ?_⟩
    rw [← sideValue_eq_normalCoord (hU (hm t).1).2 1]
    exact hc.patch.sideValue_ne (hU (hm t).1).1 (hm t).2 abs_one
  have hna : Continuous fun t : unitInterval => normalCoord (a t) :=
    hnc.comp (ha.comp_continuous continuous_subtype_val fun t => t.2)
  have hnb : Continuous fun t : unitInterval => normalCoord (b t) :=
    hnc.comp (hb.comp_continuous continuous_subtype_val fun t => t.2)
  have hab0 : ∀ t : unitInterval, normalCoord (a t) ≠ 0 ∧ normalCoord (b t) ≠ 0 := fun t =>
    mul_ne_zero_iff.1 (hyab t t.2).2.2.2.2.2.1
  have hθ4 : (Complex.logChange fun t : unitInterval => normalCoord (a t)).im +
      (Complex.logChange fun t : unitInterval => normalCoord (b t)).im = 4 * π * c := by
    rw [← Complex.add_im, ← Complex.logChange_mul hna (fun t => (hab0 t).1) hnb fun t => (hab0 t).2,
      logChange_im_eq_of_exp (w := fun t : unitInterval => normalCoord (a t) * normalCoord (b t))
        (hna.mul hnb) (fun t => mul_ne_zero (hab0 t).1 (hab0 t).2)
        (θ := fun t => θ t) (hθ.comp_continuous continuous_subtype_val fun t => t.2)
        fun t => (hyab t t.2).2.2.2.2.2.2]
    simpa using hθc
  have hinv : ∀ {p : Fin 4 → ℝ}, p ∈ Icc (-1 : Fin 4 → ℝ) 1 → cubeCoord g₀ (g₀ p) = p :=
    fun hp => hPL.1.leftInvOn_invFunOn hp
  have e1 := hlaw α hαc hαU
  have e2 := hlaw β hβc hβU
  simp only [α, β, hinv (hyab _ (Subtype.prop _)).2.2.1, hinv (hyab _ (Subtype.prop _)).2.2.2.1]
    at e1 e2
  have hY10 : Y 1 = Y 0 := hc.injOn_param (hYN 1).1 (hYN 0).1 hv1
  have hΛ : Λ (α 1) + Λ (β 1) = Λ (α 0) + Λ (β 0) := by
    rcases Sym2.eq_iff.1 ((hPαβ 1).symm.trans ((congrArg (P · s) hY10).trans (hPαβ 0))) with
      ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exact add_comm _ _
  have hpair : (Complex.logChange fun t => normalCoord (cubeCoord g (α t))).im +
      (Complex.logChange fun t => normalCoord (cubeCoord g (β t))).im = m * (ε * (2 * π)) := by
    obtain ⟨h1, h1'⟩ := hcoord hαc hαU
    obtain ⟨h2, h2'⟩ := hcoord hβc hβU
    rw [← Complex.add_im, ← Complex.logChange_mul h1 h1' h2 h2', show
      (fun t => normalCoord (cubeCoord g (α t)) * normalCoord (cubeCoord g (β t))) =
        fun t => F (v t) from funext fun t => by
        rw [hFz _ (hYN t).1.1 (hvann t), hPαβ t]; rfl,
      Complex.logChange_zpow_mul_exp_annulus hδ' hl hlF hvc hvann, hturn,
      show v 1 = v 0 by simp [v, hv1], sub_self, add_zero]
    simp
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with e | e <;> simp [e]
  simp only [α, β] at hΛ hpair
  have hmain : (4 : ℝ) * π * c = m * (2 * π) := by
    linear_combination -hθ4 + e1 + e2 + (ε : ℝ) * hpair + hΛ + (2 * π * (m : ℝ)) * hεε
  exact mul_left_cancel₀ (two_pos.ne' : (2 : ℝ) ≠ 0) (by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination -hmain)

end FurtherTheory.RegionGleam

end
