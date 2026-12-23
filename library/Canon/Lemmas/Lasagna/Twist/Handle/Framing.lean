/-
The windings of a framing of the standard handle and framings with prescribed values.
-/
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.Twist.Handle.Angles
import Canon.Lemmas.Lasagna.Twist.Handle.BaseField
import Canon.Lemmas.Lasagna.Twist.Handle.Codes
import Mathlib.Topology.TietzeExtension

/-!
# Framings of the standard handle

A field along the standard handle which is `e₂` on the rim has a code in the field of the slice
and a partner that extends by a positive number over the flat disc, so up to an exponential it is
a product of powers of the two directions.  Values on a closed set in this class are taken by an
isotopic diagram in the same class.

## Main definitions and results

* `Lasagna.StandardHandle.winding`: the powers, pulled back to the handle.
* `Lasagna.StandardHandle.HasClass`: the framing has these windings.
* `Lasagna.StandardHandle.exists_hasClass`: every framing has windings.
* `Lasagna.StandardHandle.exists_normalForm`: prescribed values in a class.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function

noncomputable section

namespace Lasagna.StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The diagrams without balls over the round unknot. -/
abbrev DiscDiagram : Type := Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot

/-- The product of powers of the two directions, on the handle. -/
def winding (a b : ℤ) (z : E4) : ℂ := horizDir (uninvert z) ^ a * meridDir (uninvert z) ^ b

theorem winding_ne_zero {a b : ℤ} {z : E4} (hz : z ∈ carrier) : winding a b z ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (horizDir_ne_zero (mem_carrier_iff.1 hz).2.2))
    (zpow_ne_zero _ (meridDir_ne_zero (mem_carrier_iff.1 hz).2.2))

/-- The framing of the diagram has the windings `a` and `b`, seen in the field of the slice and
its partner `m`. -/
def HasClass (U : DiscDiagram) (m v : E4 → E4) (a b : ℤ) : Prop :=
  U.surface.normal = (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) E4)) '' U.surface.carrier ∧
    ContinuousOn v U.surface.carrier ∧
    (∀ q ∈ U.surface.frames, v q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) ∧
    ∃ g : E4 → ℂ, ContinuousOn g U.surface.carrier ∧ U.surface.IsCode sliceField m v g ∧
      IsLogEquiv U.surface.carrier g (winding a b)

/-- The boundary of such a diagram is the great circle of the plane. -/
theorem mem_boundary_iff (U : DiscDiagram) {z : E4} :
    z ∈ U.surface.boundary ↔ ‖z‖ = 1 ∧ z 2 = 0 ∧ z 3 = 0 := by
  rw [U.boundary_eq', iUnion_of_empty, union_empty, CapDiagram.carrier_roundUnknot, ← range_comp]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨norm_eq_of_mem_sphere _, ?_⟩
    rw [comp_apply]
    show ((Knot.SphereTube.greatCircle 0 t : sphere (0 : E4) 1) : E4) 2 = 0 ∧ _ = (0 : ℝ)
    rw [show ((Ball.standard.sphereMap (Knot.SphereTube.greatCircle 0 t)) : E4) =
      ((Knot.SphereTube.greatCircle 0 t : sphere (0 : E4) 1) : E4) from rfl,
      FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
    simp
  · rintro ⟨h1, h2, h3⟩
    have h : z 0 ^ 2 + z 1 ^ 2 = 1 := by
      have e := EuclideanSpace.norm_sq_eq z
      simp [h1, Fin.sum_univ_four, h2, h3] at e
      linarith
    obtain ⟨t, hc, hs⟩ : ∃ t : ℝ, Real.cos t = z 0 ∧ Real.sin t = z 1 := by
      refine ⟨(⟨z 0, z 1⟩ : ℂ).arg, ?_, ?_⟩ <;>
        have hn : ‖(⟨z 0, z 1⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
      · rw [Complex.cos_arg (fun e => by simp [e] at hn), hn, div_one]
      · rw [Complex.sin_arg, hn, div_one]
    refine ⟨t, ?_⟩
    show ((Knot.SphereTube.greatCircle 0 t : sphere (0 : E4) 1) : E4) = z
    rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
    ext i
    fin_cases i <;> simp [hc, hs, h2, h3]

/-- On the rim the framing is `e₂`. -/
theorem field_of_mem_boundary (U : DiscDiagram) {v : E4 → E4}
    (hv : U.surface.normal = (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) E4)) '' U.surface.carrier)
    {z : E4} (hz : z ∈ U.surface.boundary) : v z = FlatDisc.normalVector := by
  rw [U.boundary_eq', iUnion_of_empty, union_empty] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  rw [CapDiagram.carrier_roundUnknot] at hp
  obtain ⟨t, rfl⟩ := hp
  have h := U.crosses_standard'.2.2 ⟨_, ⟨t, rfl⟩, rfl⟩
  rw [show Ball.standard.sphereMap = (Subtype.val : sphere (0 : E4) 1 → E4) from rfl,
    FlatDisc.tangentMap_coe_coreField, hv] at h
  obtain ⟨x, -, hx⟩ := h
  obtain ⟨rfl, e⟩ := Bundle.TotalSpace.mk.inj hx
  rw [eq_of_heq e.symm, ← FlatDisc.coe_greatCircle_eq_plane]
  rfl

/-- A field of the slice which increases the equation has a positive code. -/
theorem code_of_slice {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier) {m v : E4 → E4}
    {g : E4 → ℂ} (hm : S.IsPartner sliceField m) (hg : S.IsCode sliceField m v g)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames)
    (h3 : v q.1.proj 3 = 0)
    (hpos : 0 < fderiv ℝ (torusEq ∘ uninvert) q.1.proj (v q.1.proj)) :
    0 < (g q.1.proj).re ∧ (g q.1.proj).im = 0 := by
  have hx : q.1.proj ∈ carrier := hS ▸ (S.proj_mem_carrier_of_mem_frames hq).1
  obtain ⟨⟨ha, hb⟩, hfa, hfb⟩ := frames_of_carrier hS hq
  obtain ⟨a, b, e⟩ := hg q hq
  have hm3 : m q.1.proj 3 ≠ 0 := fun h => by
    have := hm q hq
    rw [Lasagna.vol_eq] at this
    simp [ha, hb, h, sliceField_three hx] at this
  have e3 := congrArg (fun w : E4 => w 3) e
  simp [h3, ha, hb, sliceField_three hx, hm3] at e3
  refine ⟨?_, e3⟩
  rw [e, e3] at hpos
  simp [hfa, hfb] at hpos
  exact pos_of_mul_pos_left hpos (fderiv_torusEq_uninvert_sliceField_pos hx).le

/-- Near the rim `e₂` increases the equation. -/
theorem fderiv_normalVector_pos {z : E4} (hz : z ∈ carrier) (hd : 1 / 2 ≤ ‖z‖) :
    0 < fderiv ℝ (torusEq ∘ uninvert) z FlatDisc.normalVector := by
  obtain ⟨h0, -, h⟩ := mem_carrier_iff.1 hz
  obtain ⟨-, h2, h3⟩ := (mem_carrier_iff_of_half_le hd).1 hz
  have hy : ‖uninvert z - spot‖ ≤ 1 / 5 := by
    rw [norm_uninvert_sub, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨-, hy2⟩ := (mem_torusSet_iff_of_near hy).1 h
  have hr : |radial (uninvert z) - 4| ≤ 1 := by
    have hs : ‖uninvert z - spot‖ ^ 2 ≤ 1 / 25 := by
      nlinarith [norm_nonneg (uninvert z - spot)]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spot] at hs
    obtain ⟨l, u⟩ := abs_le.1 (abs_le_of_sq_le_sq (show (uninvert z 0 - 2) ^ 2 ≤ (1 / 5) ^ 2 by
      nlinarith [sq_nonneg (uninvert z 1), sq_nonneg (uninvert z 2 - 1), sq_nonneg (uninvert z 3)])
      (by norm_num))
    rw [abs_le]
    unfold radial
    constructor <;> nlinarith [sq_nonneg (uninvert z 1), sq_nonneg (uninvert z 2 - 1),
      sq_nonneg (uninvert z 3)]
  rw [fderiv_comp z (contDiff_torusEq.contDiffAt.differentiableAt (by simp))
    ((contDiffAt_uninvert h0).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    fderiv_torusEq]
  have hb : deriv FoamCat.FlatSpotTorus.bump ((radial (uninvert z) - 4) ^ 2) = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun w => by
      rw [FoamCat.FlatSpotTorus.bump_of_le ((sq_le_one_iff_abs_le_one _).2 hr)]
      exact FoamCat.FlatSpotTorus.bump_nonneg w)
  rw [hb, zero_mul, zero_add, hy2, mul_one]
  refine mul_pos two_pos ?_
  have hc : DifferentiableAt ℝ (fun x : E4 => (10 * ‖x‖ ^ 2)⁻¹) z :=
    ((contDiffAt_const.mul ((contDiffAt_id (n := (1 : ℕ∞))).norm_sq ℝ)).inv
      (show (10 : ℝ) * ‖z‖ ^ 2 ≠ 0 by
        have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
        positivity)).differentiableAt (by simp)
  have hu : HasFDerivAt uninvert _ z :=
    (hc.hasFDerivAt.smul (hasFDerivAt_id z)).const_add spot
  rw [hu.fderiv]
  simp [h2, FlatDisc.normalVector]
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  positivity

/-- Fields which are `e₂` up to a positive factor near the rim have positive codes there. -/
theorem code_of_normalVector {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier) {m v : E4 → E4}
    {g : E4 → ℂ} (hm : S.IsPartner sliceField m) (hg : S.IsCode sliceField m v g) {z : E4}
    (hz : z ∈ carrier) (hd : 1 / 2 ≤ ‖z‖) {k : ℝ} (hk : 0 < k)
    (hv : v z = k • FlatDisc.normalVector) : 0 < (g z).re ∧ (g z).im = 0 := by
  obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames (hS.symm ▸ hz)
  have hq := hT z ⟨hS.symm ▸ hz, mem_of_mem_nhds hO⟩
  refine code_of_slice hS hm hg hq ?_ ?_
  · show v z 3 = 0
    simp [hv, FlatDisc.normalVector]
  · show 0 < fderiv ℝ (torusEq ∘ uninvert) z (v z)
    rw [hv, map_smul, smul_eq_mul]
    exact mul_pos hk (fderiv_normalVector_pos hz hd)

/-- **Every framing has windings.** -/
theorem exists_hasClass (U : DiscDiagram) (hU : U.surface.carrier = carrier) {m v : E4 → E4}
    (hm : U.surface.IsPartner sliceField m) (hmc : ContinuousOn m U.surface.carrier)
    (hv : U.surface.normal = (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) E4)) '' U.surface.carrier)
    (hvc : ContinuousOn v U.surface.carrier)
    (hvt : ∀ q ∈ U.surface.frames, v q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) :
    ∃ a b : ℤ, HasClass U m v a b := by
  classical
  obtain ⟨g, hgc, hg⟩ := U.surface.exists_code hm (hU.symm ▸ continuousOn_sliceField) hmc hvc
  have hne : ∀ z ∈ carrier, g z ≠ 0 := fun z hz => by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := U.surface.exists_local_frames (hU.symm ▸ hz)
    have hq := hT z ⟨hU.symm ▸ hz, mem_of_mem_nhds hO⟩
    exact hg.ne_zero hq (hvt _ hq)
  let F : E4 → ℂ := fun y => if 1 / 10 ≤ ‖y - spot‖ then g (invert y) / ‖g (invert y)‖ else 1
  have hinv : ∀ {y}, y ∈ torusSet → 1 / 10 ≤ ‖y - spot‖ → invert y ∈ carrier :=
    fun {y} hy hd => ⟨y, ⟨hy, hd⟩, rfl⟩
  have hrim : ∀ y ∈ torusSet, ‖y - spot‖ = 1 / 10 → g (invert y) / ‖g (invert y)‖ = 1 := by
    intro y hy hd
    have hz := hinv hy hd.ge
    have hn : ‖invert y‖ = 1 := by rw [norm_invert, hd]; norm_num
    obtain ⟨-, h2, h3⟩ := (mem_carrier_iff_of_half_le (by rw [hn]; norm_num)).1 hz
    have he := field_of_mem_boundary U hv ((mem_boundary_iff U).2 ⟨hn, h2, h3⟩)
    obtain ⟨hre, him⟩ := code_of_normalVector hU hm hg hz (by rw [hn]; norm_num) one_pos
      (by rw [he, one_smul])
    rw [← Complex.re_add_im (g (invert y)), him]
    simp [abs_of_pos hre, hre.ne']
  have hFc : ContinuousOn F torusSet := by
    have h1 : ContinuousOn (fun y => g (invert y) / ‖g (invert y)‖)
        (torusSet ∩ {y | 1 / 10 ≤ ‖y - spot‖}) := by
      have hc : ContinuousOn (fun y => g (invert y)) (torusSet ∩ {y | 1 / 10 ≤ ‖y - spot‖}) :=
        (hU ▸ hgc).comp (fun y hy =>
          (contDiffAt_invert (ne_spot_of_far hy.2)).continuousAt.continuousWithinAt)
          fun y hy => hinv hy.1 hy.2
      exact hc.div (Complex.continuous_ofReal.comp_continuousOn hc.norm)
        fun y hy => by simpa using hne _ (hinv hy.1 hy.2)
    refine ContinuousOn.if ?_ ?_ continuousOn_const
    · rintro y ⟨hy, hd⟩
      exact hrim y hy (frontier_le_subset_eq continuous_const
        (continuous_id.sub continuous_const).norm hd).symm
    · have hcl : IsClosed {a : E4 | 1 / 10 ≤ ‖a - spot‖} :=
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      rwa [hcl.closure_eq]
  have hF0 : ∀ y ∈ torusSet, F y ≠ 0 := fun y hy => by
    simp only [F]
    split_ifs with hd
    · have := hne _ (hinv hy hd)
      simp [this]
    · exact one_ne_zero
  obtain ⟨a, b, l, hl, hle⟩ := exists_powers hFc hF0
  refine ⟨a, b, hv, hvc, hvt, g, hgc, hg, ?_⟩
  have hmaps : MapsTo uninvert carrier torusSet := fun z hz => (mem_carrier_iff.1 hz).2.2
  rw [hU] at hgc ⊢
  refine ⟨fun z => l (uninvert z) + (Real.log ‖g z‖ : ℂ), (hl.comp (fun z hz =>
    (contDiffAt_uninvert (mem_carrier_iff.1 hz).1).continuousAt.continuousWithinAt) hmaps).add
    (Complex.continuous_ofReal.comp_continuousOn (hgc.norm.log fun z hz => by
      simpa using hne z hz)), fun z hz => ?_⟩
  obtain ⟨h0, h1, h⟩ := mem_carrier_iff.1 hz
  have hd : 1 / 10 ≤ ‖uninvert z - spot‖ := by
    rw [norm_uninvert_sub, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have e := hle _ h
  simp only [F, if_pos hd, invert_uninvert h0] at e
  have hgz : (‖g z‖ : ℂ) ≠ 0 := by simpa using hne z hz
  rw [Complex.exp_add, ← mul_assoc,
    show winding a b z * Complex.exp (l (uninvert z)) = g z / ‖g z‖ from e.symm,
    ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne z hz)), div_mul_cancel₀ _ hgz]

/-- **Prescribed values in a class.**  A smooth field near a closed set which holds the boundary,
equal to the framing there and in the class of the framing, is the framing of an isotopic
diagram, whose framing is in the class. -/
theorem exists_normalForm (U : DiscDiagram) (hU : U.surface.carrier = carrier)
    {m v w : E4 → E4} {a b : ℤ} (hm : U.surface.IsPartner sliceField m)
    (hmc : ContinuousOn m U.surface.carrier) (hcl : HasClass U m v a b) {A O : Set E4}
    (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O) (hw : ContDiffOn ℝ ∞ w O)
    (hwb : ∀ x ∈ U.surface.boundary, x ∈ A ∧ w x = v x) {gw : E4 → ℂ}
    (hgw : ∀ q ∈ U.surface.frames, q.1.proj ∈ A → ∃ c d : ℝ, w q.1.proj =
      c • fibreVec q.1 + d • fibreVec q.2 + (gw q.1.proj).re • sliceField q.1.proj +
        (gw q.1.proj).im • m q.1.proj)
    (hclA : IsLogEquiv (A ∩ carrier) gw (winding a b)) :
    ∃ (N : E4 → E4) (U' : DiscDiagram), ContDiff ℝ ∞ N ∧ EqOn N w A ∧
      U'.surface.carrier = carrier ∧ U'.surface.frames = U.surface.frames ∧
      HasClass U' m N a b ∧ U.IsIsotopicRel U' := by
  obtain ⟨hv, hvc, hvt, g, hgc, hg, hgl⟩ := hcl
  have hne : ∀ z ∈ U.surface.carrier, g z ≠ 0 :=
    hgl.ne_zero fun z hz => winding_ne_zero (hU ▸ hz)
  -- the partner with the code turned by a quarter
  let mv : E4 → E4 := fun x => (-(g x).im) • sliceField x + (g x).re • m x
  have hn : ContinuousOn sliceField U.surface.carrier := hU.symm ▸ continuousOn_sliceField
  have hmvc : ContinuousOn mv U.surface.carrier :=
    ((Complex.continuous_im.comp_continuousOn hgc).neg.smul hn).add
      ((Complex.continuous_re.comp_continuousOn hgc).smul hmc)
  have hmv : U.surface.IsCode sliceField m mv fun x => ⟨-(g x).im, (g x).re⟩ := fun q _ =>
    ⟨0, 0, by simp [mv]⟩
  have hvm : U.surface.IsPartner v mv := fun q hq => by
    rw [hg.vol_pair hmv hq]
    refine mul_pos ?_ (hm q hq)
    have h0 := hne _ (U.surface.proj_mem_carrier_of_mem_frames hq).1
    have := Complex.normSq_pos.2 h0
    rw [Complex.normSq_apply] at this
    simpa using this
  -- the logarithm of the values
  obtain ⟨l, hl, hle⟩ : IsLogEquiv (A ∩ carrier) gw g :=
    hclA.trans ((hgl.mono (fun x hx => hU.symm ▸ hx.2)).symm)
  have hKc : IsClosed (A ∩ carrier) := hA.inter isCompact_carrier.isClosed
  -- on the rim the values are the framing, so the shift is whole
  have hk : ∃ k : ℤ, ∀ x ∈ U.surface.boundary, (l x).im = k * (2 * Real.pi) := by
    set f : E4 → ℝ := fun x => (l x).im / (2 * Real.pi)
    have hpre : IsPreconnected U.surface.boundary := by
      have e : U.surface.boundary =
          range fun t : ℝ => FlatDisc.plane !₂[Real.cos t, Real.sin t] := by
        rw [U.boundary_eq', iUnion_of_empty, union_empty, CapDiagram.carrier_roundUnknot,
          ← range_comp]
        exact congrArg range (funext fun t => FlatDisc.coe_greatCircle_eq_plane t)
      rw [e]
      exact isPreconnected_range (by fun_prop)
    have hbA : ∀ x ∈ U.surface.boundary, x ∈ A ∩ carrier := fun x hx => ⟨(hwb x hx).1, by
      obtain ⟨h1, h2, h3⟩ := (mem_boundary_iff U).1 hx
      exact (mem_carrier_iff_of_half_le (by rw [h1]; norm_num)).2 ⟨h1.le, h2, h3⟩⟩
    have hint : ∀ x ∈ U.surface.boundary, f x ∈ range ((↑) : ℤ → ℝ) := fun x hx => by
      have hxc : x ∈ U.surface.carrier := hU ▸ (hbA x hx).2
      obtain ⟨O', T₁, T₂, hO', -, -, hT⟩ := U.surface.exists_local_frames hxc
      have hq := hT x ⟨hxc, mem_of_mem_nhds hO'⟩
      have hwg : U.surface.IsCode sliceField m v g := hg
      obtain ⟨c, d, e⟩ := hgw _ hq (hwb x hx).1
      obtain ⟨c', d', e'⟩ := hg _ hq
      have h2 : gw x = g x := by
        have hv' : w x = v x := (hwb x hx).2
        have k1 := e.symm.trans (hv'.trans e')
        have k2 : ((gw x).re - (g x).re) • sliceField x + ((gw x).im - (g x).im) • m x ∈
            Submodule.span ℝ ({T₁ x, T₂ x} : Set E4) := by
          refine Submodule.mem_span_pair.2 ⟨c' - c, d' - d, ?_⟩
          have k3 : c • T₁ x + d • T₂ x + (gw x).re • sliceField x + (gw x).im • m x =
              c' • T₁ x + d' • T₂ x + (g x).re • sliceField x + (g x).im • m x := k1
          linear_combination (norm := module) -k3
        by_contra hne'
        refine notMem_span_pair_of_vol (hm _ hq).ne' 0 0 (x := (gw x).re - (g x).re)
          (y := (gw x).im - (g x).im) ?_ (by simpa using k2)
        by_contra! hh
        exact hne' (Complex.ext (by linarith [hh.1]) (by linarith [hh.2]))
      have h3 := hle x (hbA x hx)
      rw [h2, eq_comm, mul_eq_left₀ (hne x hxc), Complex.exp_eq_one_iff] at h3
      obtain ⟨k, hk⟩ := h3
      exact ⟨k, by simp [f, hk]⟩
    have hfc : ContinuousOn f U.surface.boundary :=
      ((Complex.continuous_im.comp_continuousOn hl).div_const _).mono hbA
    rcases U.surface.boundary.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp [he]⟩
    obtain ⟨k, hk⟩ := hint x₀ hx₀
    refine ⟨k, fun x hx => ?_⟩
    have hsub : (f '' U.surface.boundary).Subsingleton := by
      have hc : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
        (Set.countable_range _).isTotallyDisconnected
      exact hc _ (image_subset_iff.2 hint) (hpre.image f hfc)
    have hh := hsub (mem_image_of_mem f hx) (mem_image_of_mem f hx₀)
    rw [← hk] at hh
    simp only [f] at hh
    rw [div_eq_iff (by positivity)] at hh
    exact hh
  obtain ⟨k, hk⟩ := hk
  obtain ⟨θ, hθ⟩ : ∃ θ : C(E4, ℝ), ∀ x ∈ A ∩ carrier, θ x = (l x).im - k * (2 * Real.pi) := by
    obtain ⟨θ, hθ⟩ := ContinuousMap.exists_restrict_eq hKc
      ⟨fun x : ↥(A ∩ carrier) => (l x).im - k * (2 * Real.pi),
        ((Complex.continuous_im.comp_continuousOn hl).sub continuousOn_const).domRestrict⟩
    exact ⟨θ, fun x hx => congrFun (congrArg DFunLike.coe hθ) ⟨x, hx⟩⟩
  have hbA : ∀ x ∈ U.surface.boundary, x ∈ A ∩ carrier := fun x hx => ⟨(hwb x hx).1, by
    obtain ⟨h1, h2, h3⟩ := (mem_boundary_iff U).1 hx
    exact (mem_carrier_iff_of_half_le (by rw [h1]; norm_num)).2 ⟨h1.le, h2, h3⟩⟩
  have hexp : ∀ x ∈ A ∩ carrier, gw x =
      Real.exp (l x).re • (g x * Complex.exp ((θ x : ℂ) * Complex.I)) := fun x hx => by
    rw [hle x hx, hθ x hx, Complex.real_smul, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by apply Complex.ext <;> simp⟩
  obtain ⟨N, U', hN, hNA, -, hc', -, hf', hn', hseg, hiso⟩ := U.exists_prescribed hv hvc hvm hmvc
    θ.continuous.continuousOn (fun x hx => by rw [hθ x (hbA x hx), hk x hx, sub_self]) hA hO hAO hw
    (fun q hq hqA => by
      have hx : q.1.proj ∈ A ∩ carrier :=
        ⟨hqA, hU ▸ (U.surface.proj_mem_carrier_of_mem_frames hq).1⟩
      obtain ⟨c, d, e⟩ := hgw q hq hqA
      obtain ⟨c', d', e'⟩ := hg q hq
      set x := q.1.proj
      refine ⟨c - Real.exp (l x).re * Real.cos (θ x) * c',
        d - Real.exp (l x).re * Real.cos (θ x) * d', Real.exp (l x).re, Real.exp_pos _, ?_⟩
      rw [e, hexp x hx, Surface.turnField, e', Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      generalize Real.exp (l x).re = r
      generalize Real.cos (θ x) = p
      generalize Real.sin (θ x) = p'
      simp [mv]
      module)
    hwb
  have hc : U'.surface.carrier = carrier := hc'.trans hU
  refine ⟨N, U', hN, hNA, hc, hf', ⟨by rw [hn', hc'], hN.continuous.continuousOn,
    fun q hq => ?_, ?_⟩, hiso⟩
  · have h := hseg 1 ⟨zero_le_one, le_rfl⟩ q (hf' ▸ hq)
    rw [sub_self, zero_smul, one_smul, zero_add] at h
    exact h
  · obtain ⟨gN, hgNc, hgN⟩ := U.surface.exists_code hm hn hmc hN.continuous.continuousOn
    refine ⟨gN, hc'.symm ▸ hgNc, fun q hq => hgN q (hf' ▸ hq), ?_⟩
    rw [hc']
    refine IsLogEquiv.trans (g := fun x => g x * Complex.exp ((θ x : ℂ) * Complex.I)) ?_
      (IsLogEquiv.trans (g := g) ?_ hgl)
    · refine IsLogEquiv.of_segment hgNc
        (hgc.mul (Complex.continuous_exp.comp (by fun_prop)).continuousOn) fun x hx s hs h0 => ?_
      obtain ⟨O', T₁, T₂, hO', -, -, hT⟩ := U.surface.exists_local_frames hx
      have hq := hT x ⟨hx, mem_of_mem_nhds hO'⟩
      have ht : U.surface.IsCode sliceField m (Surface.turnField v mv θ)
          fun x => g x * Complex.exp ((θ x : ℂ) * Complex.I) := by
        intro q hq
        obtain ⟨c, d, e⟩ := hg.combine hmv (fun x => Real.cos (θ x)) (fun x => Real.sin (θ x)) q hq
        refine ⟨c, d, e.trans ?_⟩
        beta_reduce
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        generalize Real.cos (θ q.1.proj) = p
        generalize Real.sin (θ q.1.proj) = p'
        simp
        module
      have hcomb := ht.combine hgN (fun _ => 1 - s) (fun _ => s)
      refine hcomb.ne_zero hq (hseg s hs _ hq) h0
    · exact ⟨fun x => (θ x : ℂ) * Complex.I, (by fun_prop : Continuous _).continuousOn,
        fun x _ => rfl⟩

end Lasagna.StandardHandle

end
