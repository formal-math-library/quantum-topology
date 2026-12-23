/-
Transverse equivariant functions near a given function of the pairs on trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Generic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.NearbyFunctions

/-!
# Transverse equivariant functions near a given one

The equivariant function near a given function of the pairs on a slice is changed by a small generic
one, without new zeros on the trajectories in moduli spaces of dimension at most two.  Then it is
transverse to zero along all trajectories.  A second generic function has no common zeros with it on
the trajectories in moduli spaces of dimension at most three.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_transverse_near`: the two functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Multiples of a function by one which has a minimum where it vanishes do not change derivatives
there. -/
private theorem deriv_add_mul {χ χ' χ'' : (D.Slice → ℂ) → ℂ}
    {H n S : MonopoleFloer.Field D.Slice → ℂ} (hH : D.IsEquivariantFunction χ H)
    (hn : D.IsEquivariantFunction χ' n) (hS : D.IsEquivariantFunction χ'' S)
    (hH0 : ∀ c, IsSmoothField c → c.2 ≠ 0 → H c = ‖H c‖) {c v : MonopoleFloer.Field D.Slice}
    (hc : IsSmoothField c) (hc0 : c.2 ≠ 0) (hv : IsSmoothField v) (h0 : H c = 0) :
    deriv (fun r : ℝ => n (c + r • v) + H (c + r • v) * S (c + r • v)) 0 =
      deriv (fun r : ℝ => n (c + r • v)) 0 := by
  have hl := isSmoothFamily_add_smul hc hv
  have hd {χ : (D.Slice → ℂ) → ℂ} {F} (hF : D.IsEquivariantFunction χ F) :
      HasDerivAt (fun r : ℝ => F (c + r • v)) (deriv (fun r : ℝ => F (c + r • v)) 0) 0 :=
    (hasDerivAt_comp_of_contDiff hF.contDiff hl).differentiableAt.hasDerivAt
  have hx0 : c + (0 : ℝ) • v = c := by rw [zero_smul, add_zero]
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, H (c + r • v) = ‖H (c + r • v)‖ := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hc0
    have h1 : Continuous fun r : ℝ => c.2 y + r • v.2 y := by fun_prop
    have h2 : c.2 y + (0 : ℝ) • v.2 y ≠ 0 := by simpa using hy
    filter_upwards [h1.continuousAt.eventually_ne h2] with r hr
    exact hH0 _ (isSmoothField_add_smul hc hv r) fun h => hr (congrFun h y)
  have h2 : HasDerivAt (fun r : ℝ => ‖H (c + r • v)‖) (deriv (fun r : ℝ => H (c + r • v)) 0).re 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hd hH)).congr_of_eventuallyEq <| by
      filter_upwards [h1] with r hr
      exact (congrArg Complex.re hr).symm
  have h3 : IsLocalMin (fun r : ℝ => ‖H (c + r • v)‖) 0 := .of_forall fun r => by
    simp only [hx0, h0, norm_zero]
    exact norm_nonneg _
  have h4 := h2.ofReal_comp.congr_of_eventuallyEq h1
  rw [h3.hasDerivAt_eq_zero h2, Complex.ofReal_zero] at h4
  refine ((hd hn).add (h4.mul (hd hS))).deriv.trans ?_
  rw [hx0, h0, zero_mul, zero_mul, add_zero, add_zero]

variable (hD : D.IsRegular) (P : PhaseAtlas D.frame)
include hD

/-- The integrals of spinors are bounded on the pairs on trajectories. -/
private theorem exists_norm_spinors_le (m : ℤ) : ∃ C > 0, ∀ c, D.IsOnTrajectory m c →
    ∀ K : C(D.Slice, Fin P.card → ℍ[ℝ]), ‖P.spinors D.isLocalFrameOn D.field K c‖ ≤ C * ‖K‖ := by
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  obtain ⟨t, -, ht, h⟩ := hD.exists_compactSpace P m
  choose L hL using fun c : {c // D.IsOnTrajectory m c} =>
    P.exists_clm_spinors (he := D.isLocalFrameOn) hu c.2.isSmoothField.1
  obtain ⟨C, hC⟩ := banach_steinhaus (g := L) fun K => by
    have hK := isEquivariantFunction_spinors P K
    have h1 := h 1 _ (fun x hx g hg => by rw [pow_one]; exact hK.apply_gaugeField hx hg)
      fun z hz _ => hK.continuous hz
    let F : C({c // D.IsOnTrajectory m c}, ℂ) := ⟨_, h1⟩
    exact ⟨‖F‖, fun c => (hL c K).symm ▸ F.norm_coe_le_norm c⟩
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun c hc K => ?_⟩
  rw [← hL ⟨c, hc⟩]
  exact (L _).le_of_opNorm_le ((hC _).trans (le_max_left _ _)) K

variable {s : MonopoleFloer.Field D.Slice → ℂ}
  (hs : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
    (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => s (z t))
  (hsg : ∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
    s (gaugeField D.isLocalFrameOn D.field g x) = P.character g * s x)
  (hst : ∀ x y z, D.IsGenerator x → D.IsGenerator y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → s (z 0) = 0 →
        D.IsTransverse s x y z)
include hs hsg hst

/-- **Transverse equivariant functions near a given one**, with the same derivatives at the zeros on
the trajectories of dimension at most two. -/
theorem IsRegular.exists_transverse_near : ∃ f g : MonopoleFloer.Field D.Slice → ℂ,
    D.IsEquivariantFunction P.character f ∧ D.IsEquivariantFunction P.character g ∧
    (∀ x y z, D.IsGenerator x → D.IsGenerator y →
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → f (z 0) = 0 →
          D.IsTransverse f x y z) ∧
    (∀ c, D.IsOnTrajectory 3 c → f c = 0 → g c ≠ 0) ∧
    ∀ x y z, D.IsGenerator x → D.IsGenerator y →
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → D.flow x y ≤ 2 →
          ‖f (z 0) - s (z 0)‖ ≤ 3 / 4 * ‖s (z 0)‖ ∧
          (s (z 0) = 0 → ∀ h, DecaysBetween D.isLocalFrameOn D.field x y h →
            pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 →
            deriv (fun r : ℝ => f (z 0 + r • h 0)) 0 =
              deriv (fun r : ℝ => s (z 0 + r • h 0)) 0) := by
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  obtain ⟨H, n, hH, hn, hH0, ⟨M, hM, hMs⟩, R, hR, hRs, hRz⟩ := hD.exists_near P hs hsg hst
  obtain ⟨C, hC, hCs⟩ := exists_norm_spinors_le hD P 2
  let Q : Type := C(D.Slice, Fin P.card → ℍ[ℝ])
  let S (K : Q) : MonopoleFloer.Field D.Slice → ℂ := P.spinors D.isLocalFrameOn D.field K
  have hS (K : Q) : D.IsEquivariantFunction P.character (S K) := isEquivariantFunction_spinors P K
  let f (K : Q) (c : MonopoleFloer.Field D.Slice) : ℂ := n c + H c * S K c
  have hf (K : Q) : D.IsEquivariantFunction P.character (f K) :=
    hn.add ((hH.mul (hS K)).congr fun _ _ => (one_mul _).symm)
  have hT {x} (hx : IsSmoothField x) : ∃ L : Q →L[ℝ] ℂ, ∀ K, f K x = f 0 x + H x • L K ∧
      S K x = L K := by
    obtain ⟨L, hL⟩ := P.exists_clm_spinors (he := D.isLocalFrameOn) hu hx
    have h0 : S 0 x = 0 := (hL 0).symm.trans (map_zero L)
    exact ⟨L, fun K => ⟨by simp only [f, h0, hL K, S]; ring, (hL K).symm⟩⟩
  have hU (g) (hg : g ∈ gaugeGroup D.Slice) : ∃ U : ℂ ≃L[ℝ] ℂ, ∀ a, U a = P.character g * a := by
    have h0 : P.character g ≠ 0 := norm_ne_zero_iff.1 ((P.norm_character hg).trans_ne one_ne_zero)
    exact ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h0)).restrictScalars ℝ,
      fun a => mul_comm _ _⟩
  -- generic functions and generic pairs of functions
  obtain ⟨G, hG, hGd, h1⟩ := hD.exists_isGδ_isTransverse (fun K => (hf K).contDiff) (fun x hx => by
    obtain ⟨L, hL⟩ := hT hx
    exact ⟨H x • L, fun K => (hL K).1⟩) fun g hg => by
      obtain ⟨U, hU⟩ := hU g hg
      exact ⟨U, fun K x hx => ((hf K).apply_gaugeField hx hg).trans (hU _).symm⟩
  obtain ⟨G', hG', hGd', h2⟩ := hD.exists_isGδ_isTransverse
    (f := fun (K : Q × Q) c => (f K.1 c, S K.2 c))
    (fun K {k z} hz => ((hf K.1).contDiff hz).prodMk ((hS K.2).contDiff hz)) (fun x hx => by
      obtain ⟨L, hL⟩ := hT hx
      refine ⟨((H x • L).comp (.fst ℝ Q Q)).prod (L.comp (.snd ℝ Q Q)), fun K => ?_⟩
      refine Prod.ext (hL K.1).1 ?_
      simp [(hL _).2]) fun g hg => by
      obtain ⟨U, hU⟩ := hU g hg
      exact ⟨U.prodCongr U, fun K x hx => Prod.ext
        (((hf K.1).apply_gaugeField hx hg).trans (hU _).symm)
        (((hS K.2).apply_gaugeField hx hg).trans (hU _).symm)⟩
  have hv {c : MonopoleFloer.Field D.Slice} (hc : IsSmoothField c) (hc0 : c.2 ≠ 0) (a : ℂ) :
      ∃ K, S K c = a := P.exists_spinors_eq (he := D.isLocalFrameOn) hu hc hc0 a
  have h3 (r) (hr : r ∈ R) :
      IsOpen {K : Q × Q | S K.2 r ≠ 0} ∧ Dense {K : Q × Q | S K.2 r ≠ 0} := by
    have hc := (hRs r hr).1.isSmoothField
    obtain ⟨L, hL⟩ := hT hc.1
    simp only [(hL _).2]
    refine ⟨isOpen_ne_fun (by fun_prop) continuous_const, interior_eq_empty_iff_dense_compl.1
      (not_nonempty_iff_eq_empty.1 fun h => ?_)⟩
    have h3 := (L.comp (.snd ℝ Q Q)).ker.eq_top_of_nonempty_interior' h
    obtain ⟨K, hK⟩ := hv hc.1 hc.2 1
    have h4 : ((0, K) : Q × Q) ∈ (L.comp (.snd ℝ Q Q)).ker := h3 ▸ Submodule.mem_top
    exact one_ne_zero (hK.symm.trans ((hL K).2.trans h4))
  obtain ⟨⟨K, K'⟩, hK, ⟨hKG, hKG'⟩, hKR⟩ := (((hGd.preimage isOpenMap_fst).inter_of_Gδ
    (hG.preimage continuous_fst) hG' hGd').inter_of_Gδ ((hG.preimage continuous_fst).inter hG')
      (.biInter_of_isOpen hR.countable fun r hr => (h3 r hr).1)
        (dense_biInter_of_isOpen (fun r hr => (h3 r hr).1) hR.countable fun r hr => (h3 r hr).2)
    ).inter_open_nonempty {K : Q × Q | ‖K.1‖ < 1 / (4 * M * C)}
      (isOpen_lt (by fun_prop) continuous_const) ⟨0, by simp; positivity⟩
  -- the derivative where `H` vanishes
  have h4 {x y z} (hx : D.IsGenerator x) (hy : D.IsGenerator y)
      (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (h0 : H (z 0) = 0) (h)
      (hh : DecaysBetween D.isLocalFrameOn D.field x y h)
      (hh0 : pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0) :
      deriv (fun r : ℝ => f K (z 0 + r • h 0)) 0 = deriv (fun r : ℝ => s (z 0 + r • h 0)) 0 :=
    (deriv_add_mul hH hn (hS K) hH0 (isSmoothField_slice hz.smooth 0) (hz.spinor_ne_zero hu.1 hu.2
      D.isTame hx.spinor_ne_zero 0) (isSmoothField_slice hh.1 0) h0).trans
        ((hRz x y z hx hy hz h0).2 h hh hh0)
  refine ⟨f K, S K', hf K, hS K', fun x y z hx hy hz h0 => ?_, fun c hc h0 h0' => ?_,
    fun x y z hx hy hz hm => ?_⟩
  · have hc := isSmoothField_slice hz.smooth 0
    by_cases hHz : H (z 0) = 0
    · obtain ⟨r, hr, g, hg, hrz⟩ := (hRz x y z hx hy hz hHz).1
      have hs0 : s (z 0) = 0 := by
        rw [hrz, hsg _ (hRs r hr).1.isSmoothField.1 g hg, (hRs r hr).2, mul_zero]
      intro c
      obtain ⟨h, hh, hh0, hd⟩ := hst x y z hx hy hz hs0 c
      exact ⟨h, hh, hh0, (h4 hx hy hz hHz h hh hh0).trans hd⟩
    · refine h1 K hKG x y z hx hy hz (fun c => ?_) h0
      obtain ⟨L, hL⟩ := hv hc (hz.spinor_ne_zero hu.1 hu.2 D.isTame hx.spinor_ne_zero 0)
        ((c - n (z 0)) / H (z 0))
      exact ⟨L, by simp only [f, hL, mul_div_cancel₀ _ hHz, add_sub_cancel]⟩
  · obtain ⟨x, y, z, hx, hy, hz, hm, rfl⟩ := hc
    have hc := isSmoothField_slice hz.smooth 0
    by_cases hHz : H (z 0) = 0
    · obtain ⟨r, hr, g, hg, hrz⟩ := (hRz x y z hx hy hz hHz).1
      rw [hrz, (hS K').apply_gaugeField (hRs r hr).1.isSmoothField.1 hg, mul_eq_zero] at h0'
      exact h0'.elim (norm_ne_zero_iff.1 ((P.norm_character hg).trans_ne one_ne_zero))
        (mem_iInter₂.1 hKR r hr)
    · have h5 := h2 (K, K') hKG' x y z hx hy hz (fun c => by
        have hc0 := hz.spinor_ne_zero hu.1 hu.2 D.isTame hx.spinor_ne_zero 0
        obtain ⟨L, hL⟩ := hv hc hc0 ((c.1 - n (z 0)) / H (z 0))
        obtain ⟨L', hL'⟩ := hv hc hc0 c.2
        exact ⟨(L, L'), Prod.ext (by simp only [f, hL, mul_div_cancel₀ _ hHz, add_sub_cancel]) hL'⟩)
          (Prod.ext h0 h0')
      have h6 := h5.finrank_le hD hx hy hz
        (fun hz _ => ((hf K).contDiff hz).prodMk ((hS K').contDiff hz)) fun g hg => by
          rw [(hf K).apply_gaugeField hc hg, (hS K').apply_gaugeField hc hg, h0, h0', mul_zero]
          rfl
      rw [finrank_prod, Complex.finrank_real_complex] at h6
      omega
  · obtain ⟨h5, h6⟩ := hMs _ ⟨x, y, z, hx, hy, hz, hm, rfl⟩
    have h7 := hCs _ ⟨x, y, z, hx, hy, hz, hm, rfl⟩ K
    have h8 : ‖H (z 0) * S K (z 0)‖ ≤ ‖s (z 0)‖ / 4 := by
      rw [norm_mul]
      calc ‖H (z 0)‖ * ‖S K (z 0)‖ ≤ M * ‖s (z 0)‖ * (C * (1 / (4 * M * C))) := by
            gcongr
            exact h7.trans (by gcongr; exact hK.le)
        _ = ‖s (z 0)‖ / 4 := by field_simp
    have h9 : ‖f K (z 0) - s (z 0)‖ ≤ 3 / 4 * ‖s (z 0)‖ := by
      have h9 := norm_add_le (n (z 0) - s (z 0)) (H (z 0) * S K (z 0))
      rw [sub_add_eq_add_sub] at h9
      exact h9.trans (by linarith)
    refine ⟨h9, fun h => h4 hx hy hz ?_⟩
    rw [h, norm_zero, mul_zero] at h5
    exact norm_le_zero_iff.1 h5

end FurtherProofs.MonopoleKnot.SliceDatum
