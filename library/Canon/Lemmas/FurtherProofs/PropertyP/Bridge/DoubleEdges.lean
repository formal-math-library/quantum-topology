/-
The two copies in a double are joined along an edge.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Double
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneUnion
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Edges of doubles

A twisted space contains two copies of the product of a part of the plane and a surface, which are
joined along two edges.  The union of the copies along one of the edges is such a product, too.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsDouble.exists_innerEdge`
* `FurtherProofs.PropertyP.SurfaceNeck.IsDouble.exists_outerEdge`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- An annulus without some points of the positive real axis. -/
theorem isPreconnected_annulus_diff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {F : Set ℂ}
    (hF : ∀ w ∈ F, w = (‖w‖ : ℂ)) : IsPreconnected {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂ ∧ w ∉ F} := by
  -- the part off the axis
  let S : Set ℂ := {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂ ∧ -w ∈ Complex.slitPlane}
  have hS : IsPreconnected S := by
    have h1 : S = (fun z => -Complex.exp z) '' (Complex.re ⁻¹' Ioo (Real.log r₁) (Real.log r₂) ∩
        Complex.im ⁻¹' Ioo (-Real.pi) Real.pi) := by
      ext w
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h4 := hr₁.trans h1
        refine ⟨Complex.log (-w), ⟨?_, ?_⟩, ?_⟩
        · rw [mem_preimage, Complex.log_re, norm_neg]
          exact ⟨Real.log_lt_log hr₁ h1, Real.log_lt_log h4 h2⟩
        · rw [mem_preimage, Complex.log_im]
          exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
            (Complex.slitPlane_arg_ne_pi h3)⟩
        · show -Complex.exp (Complex.log (-w)) = w
          rw [Complex.exp_log (Complex.slitPlane_ne_zero h3), neg_neg]
      · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        show r₁ < ‖-Complex.exp z‖ ∧ ‖-Complex.exp z‖ < r₂ ∧ - -Complex.exp z ∈ Complex.slitPlane
        rw [norm_neg, neg_neg, Complex.norm_exp]
        refine ⟨(Real.log_lt_iff_lt_exp hr₁).1 h1, (Real.lt_log_iff_exp_lt hr₂).1 h2, ?_⟩
        rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im, Complex.log_exp h3.1 h3.2.le]
        exact ⟨h3.2.ne, Complex.exp_ne_zero z⟩
    rw [h1]
    exact (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected.image _
        Complex.continuous_exp.neg.continuousOn
  have hSF : S ⊆ {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂ ∧ w ∉ F} := fun w hw => ⟨hw.1, hw.2.1, fun h => by
    have h1 := hw.2.2
    rw [hF w h, ← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane] at h1
    linarith [norm_nonneg w]⟩
  have hc : ∀ w : ℂ, r₁ < ‖w‖ → ‖w‖ < r₂ → (-‖w‖ : ℂ) ∈ S := fun w h1 h2 => by
    have h3 : ‖(-‖w‖ : ℂ)‖ = ‖w‖ := by rw [norm_neg, Complex.norm_real, norm_norm]
    refine ⟨h1.trans_eq h3.symm, h3.trans_lt h2, ?_⟩
    rw [neg_neg, Complex.ofReal_mem_slitPlane]
    exact hr₁.trans h1
  have key : ∀ w ∈ {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂ ∧ w ∉ F}, ∃ t ⊆ {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂ ∧ w ∉ F},
      w ∈ t ∧ S ⊆ t ∧ IsPreconnected t := fun w hw => by
    by_cases h1 : -w ∈ Complex.slitPlane
    · exact ⟨S, hSF, ⟨hw.1, hw.2.1, h1⟩, subset_rfl, hS⟩
    have h2 : w = (‖w‖ : ℂ) := by
      obtain ⟨h2, h3⟩ := not_or.1 (mt Complex.mem_slitPlane_iff.2 h1)
      rw [Complex.neg_re, not_lt, neg_nonpos] at h2
      rw [Complex.neg_im, not_not, neg_eq_zero] at h3
      have h4 : w = (w.re : ℂ) := Complex.ext rfl h3
      rw [h4, Complex.norm_real, Real.norm_of_nonneg h2]
    refine ⟨S ∪ Metric.sphere 0 ‖w‖, union_subset hSF fun z hz => ?_, .inr (by simp),
      subset_union_left, hS.union (-‖w‖ : ℂ) (hc w hw.1 hw.2.1) (by simp)
        (isConnected_sphere (by simp) 0 (norm_nonneg w)).isPreconnected⟩
    have h3 : ‖z‖ = ‖w‖ := by simpa using hz
    exact ⟨h3 ▸ hw.1, h3 ▸ hw.2.1, fun h => hw.2.2 (by rwa [h2, ← h3, ← hF z h])⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨t, ht, hxt, hSt, htc⟩ := key x hx
  obtain ⟨t', ht', hyt, hSt', htc'⟩ := key y hy
  exact ⟨t ∪ t', union_subset ht ht', .inl hxt, .inr hyt, htc.union _ (hSt (hc x hx.1 hx.2.1))
    (hSt' (hc x hx.1 hx.2.1)) htc'⟩

/-- Factors next to one are squares. -/
theorem isSquareTimes_one_sub_mul {W : Type*} [TopologicalSpace W] {U : Set W} {F ζ : W → ℂ}
    (hζ : ContinuousOn ζ U) (h : ∀ w ∈ U, ‖ζ w‖ < 1) :
    IsSquareTimes U F fun w => (1 - ζ w) * F w := by
  have h1 : ∀ w ∈ U, 1 - ζ w ∈ Complex.slitPlane := fun w hw => by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact h w hw)
  refine ⟨fun w => Complex.exp (Complex.log (1 - ζ w) / 2),
    ((continuousOn_const.sub hζ).clog h1 |>.div_const 2).cexp, fun w hw =>
      ⟨Complex.exp_ne_zero _, ?_⟩⟩
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (Complex.slitPlane_ne_zero (h1 w hw))]

namespace SurfaceNeck.IsDouble

variable {K : SurfaceNeck} {X : TwistedSpace} {O O₁ : Opens ℂ} {q ρ : ℝ}
  {h₀ : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O} {χ : ℤˣ → K.planePiece h₀ → X.toPiece}
  (H : K.IsDouble X χ q ρ)

include H

/-- **The edge zero**: the union of the two copies along this edge. -/
theorem exists_innerEdge (h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O₁)
    (hO : ∀ w, w ∈ O₁ ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q) :
    ∃ σ : K.planePiece h → X.toPiece, Piece.IsPart σ ∧
      IsPlaneCopy σ (χ 1) id {w | q / ρ < ‖w‖} ∧
      IsPlaneCopy σ (χ (-1)) (fun w => q / w) {w | ‖w‖ < ρ} := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  have hqρ : q / ρ < ρ := by
    rw [div_lt_iff₀ hρ, ← sq]
    exact H.lt_sq
  have hqρ' : q * ρ < q / ρ := by
    rw [lt_div_iff₀ hρ]
    nlinarith [mul_pos hq hρ]
  have hqρ'' : ρ⁻¹ < ρ / q := by
    rw [lt_div_iff₀ hq, inv_mul_eq_div]
    exact hqρ
  have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hdiv : ∀ {w w' : ℂ}, q / w = q / w' → w = w' := fun h =>
    inv_injective (mul_left_cancel₀ hq0 (by simpa only [div_eq_mul_inv] using h))
  have hO0 : ∀ w ∈ O₁, w ≠ 0 := fun w hw =>
    norm_pos_iff.1 ((mul_pos hq hρ).trans ((hO w).1 hw).1)
  let O₂ : Bool → Opens ℂ
    | false => ⟨{w | w ∈ O₁ ∧ q / ρ < ‖w‖}, O₁.2.inter (isOpen_lt continuous_const continuous_norm)⟩
    | true => ⟨{w | w ∈ O₁ ∧ ‖w‖ < ρ}, O₁.2.inter (isOpen_lt continuous_norm continuous_const)⟩
  have hO₂ : ∀ i, ∀ w ∈ O₂ i, w ∈ O₁
    | false, w, hw => hw.1
    | true, w, hw => hw.1
  let φ : Bool → ℂ → ℂ
    | false => fun w => w
    | true => fun w => q / w
  let c : Bool → ℂ → ℂ
    | false => fun _ => 1
    | true => fun w => Complex.I * √q / w
  have hφ : ∀ i, MapsTo (φ i) (O₂ i) O
    | false, w, hw => (H.mem_iff w).2 ⟨hw.2, ((hO w).1 hw.1).2.1.trans hqρ'', ((hO w).1 hw.1).2.2.1⟩
    | true, w, hw => (H.mem_iff _).2 (by
      obtain ⟨h1, h2, h3, h4⟩ := (hO w).1 hw.1
      have h5 := norm_pos_iff.2 (hO0 w hw.1)
      show q / ρ < ‖q / w‖ ∧ ‖q / w‖ < ρ / q ∧ q / w ≠ 1
      rw [norm_div, hn]
      refine ⟨div_lt_div_of_pos_left hq h5 hw.2, lt_trans ?_ hqρ'', fun h6 => ?_⟩
      · rw [div_lt_iff₀ h5, inv_mul_eq_div, lt_div_iff₀ hρ]
        exact h1
      · exact h4 ((div_eq_one_iff_eq (hO0 w hw.1)).1 h6).symm)
  have hφi : ∀ i, InjOn (φ i) (O₂ i)
    | false => injOn_id _
    | true => fun w _ w' _ h => hdiv h
  have hinv : ContDiffOn ℝ ∞ (fun w : ℂ => w⁻¹) (O₂ true) :=
    contDiffOn_id.inv fun w hw => hO0 w hw.1
  have hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (O₂ i)
    | false => contDiffOn_id
    | true => (contDiffOn_const.mul hinv).congr fun w _ => div_eq_mul_inv (q : ℂ) w
  have hc : ∀ i, ContDiffOn ℝ ∞ (c i) (O₂ i)
    | false => contDiffOn_const
    | true => (contDiffOn_const.mul hinv).congr fun w _ => div_eq_mul_inv (Complex.I * √q) w
  have hsq : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  have hφc : ∀ i, ∀ w ∈ O₂ i, c i w ≠ 0 ∧ HasDerivAt (φ i) (c i w ^ 2) w
    | false, w, _ => ⟨one_ne_zero, by
      show HasDerivAt (fun w => w) ((1 : ℂ) ^ 2) w
      rw [one_pow]
      exact hasDerivAt_id w⟩
    | true, w, hw => ⟨div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 hq).ne')) (hO0 w hw.1), by
      have h1 := (hasDerivAt_inv (hO0 w hw.1)).const_mul (q : ℂ)
      have h2 : (Complex.I * √q / w) ^ 2 = q * -(w ^ 2)⁻¹ := by
        rw [div_pow, mul_pow, hsq, Complex.I_sq]
        ring
      show HasDerivAt (fun w : ℂ => (q : ℂ) / w) ((Complex.I * √q / w) ^ 2) w
      rw [h2]
      exact h1⟩
  have hqρ₁ : q < q / ρ := by
    rw [lt_div_iff₀ hρ]
    exact mul_lt_of_lt_one_right hq hρ1
  have hF : ∀ i j, IsSquareTimes (O₂ i)
      ((![fun w => (1 - w) * (1 - q / w), fun w => w] : Fin 2 → ℂ → ℂ) j)
      fun w => (![fun w => 1 - w, fun w => w] : Fin 2 → ℂ → ℂ) j (φ i w)
    | false => Fin.forall_fin_two.2 ⟨by
        have h1 : (fun w : ℂ => (1 - w) * (1 - q / w)) = fun w : ℂ => (1 - q / w) * (1 - w) :=
          funext fun w => mul_comm _ _
        show IsSquareTimes _ (fun w : ℂ => (1 - w) * (1 - q / w)) fun w => 1 - w
        rw [h1]
        refine (isSquareTimes_one_sub_mul (continuousOn_const.div continuousOn_id fun w hw =>
          hO0 w hw.1) fun w hw => ?_).symm
        show ‖(q : ℂ) / w‖ < 1
        rw [norm_div, hn]
        exact (div_lt_one (norm_pos_iff.2 (hO0 w hw.1))).2 (hqρ₁.trans hw.2),
      ⟨fun _ => 1, continuousOn_const, fun w _ => ⟨one_ne_zero, by simp [φ]⟩⟩⟩
    | true => Fin.forall_fin_two.2 ⟨(isSquareTimes_one_sub_mul continuousOn_id fun w hw =>
        hw.2.trans hρ1).symm, ⟨fun w => √q / w, continuousOn_const.div continuousOn_id fun w hw =>
          hO0 w hw.1, fun w hw => ⟨div_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne')
            (hO0 w hw.1), by
          have h1 := hO0 w hw.1
          show (q : ℂ) / w = (√q / w) ^ 2 * w
          rw [div_pow, hsq]
          field_simp⟩⟩⟩
  have hOc : IsPreconnected {w | w ∈ O₂ false ∧ w ∈ O₂ true} := by
    convert isPreconnected_annulus_diff (div_pos hq hρ) hρ (F := ∅) (fun w hw => hw.elim) using 1
    ext w
    refine ⟨fun h => ⟨h.1.2, h.2.2, notMem_empty _⟩, fun ⟨h1, h2, _⟩ => ?_⟩
    have h3 : w ∈ O₁ := (hO w).2 ⟨hqρ'.trans h1, (h2.trans hρ1).trans ((one_lt_inv₀ hρ).2 hρ1),
      fun h => by simp [h] at h2; linarith, fun h => by rw [h, hn] at h1; linarith⟩
    exact ⟨⟨h3, h1⟩, h3, h2⟩
  obtain ⟨σ, hσ, hσκ⟩ := exists_planeJoin (O₀ := O₂) h h₀ (fun w => ⟨fun hw => by
      rcases lt_or_ge ‖w‖ ρ with h1 | h1
      exacts [⟨true, hw, h1⟩, ⟨false, hw, hqρ.trans_le h1⟩], fun ⟨i, hi⟩ => hO₂ i w hi⟩) hOc
    (χ := fun i => χ (cond i (-1) 1)) (fun i => H.isPart _) hφ hφi hφs hc hφc hF
    (fun w hw hw' x hx => by
      have hx : (K.planeBase h₀ x).1 = w := hx
      obtain ⟨y, hy, hyb⟩ := H.exists_inner x (hx ▸ hw'.2)
      exact ⟨y, hy, by rw [hyb, hx]⟩) fun w hw w' hw' x y hx hy hxy => by
      have hx : (K.planeBase h₀ x).1 = w := hx
      have hy : (K.planeBase h₀ y).1 = q / w' := hy
      rcases H.eq_or_eq x y hxy with ⟨-, h1⟩ | ⟨h1, -⟩
      · have h2 := hy.symm.trans (congrArg Prod.fst h1)
        rw [hx] at h2
        exact ⟨(hdiv h2).symm, (congrArg Prod.snd h1).symm⟩
      · rw [hx] at h1
        exact absurd ((hO w).1 hw.1).2.1 h1.not_gt
  exact ⟨σ, hσ, fun U hU hU' => hσκ false U hU fun x hx => ⟨planeBase_mem x, hU' x hx⟩,
    fun U hU hU' => hσκ true U hU fun x hx => ⟨planeBase_mem x, hU' x hx⟩⟩

/-- **The edge at infinity**: the union of the two copies along this edge. -/
theorem exists_outerEdge (h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O₁)
    (hO : ∀ w, w ∈ O₁ ↔ √q < ‖w‖ ∧ ‖w‖ < (q * √q)⁻¹ ∧ w ≠ 1 ∧ w ≠ (q : ℂ)⁻¹) :
    ∃ τ : K.planePiece h → X.toPiece, Piece.IsPart τ ∧
      IsPlaneCopy τ (χ 1) id {w | ‖w‖ < ρ / q} ∧
      IsPlaneCopy τ (χ (-1)) (fun w => (q * w)⁻¹) {w | ρ⁻¹ < ‖w‖} := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  obtain ⟨e, he, heq⟩ : ∃ e : ℝ, 0 < e ∧ e ^ 2 = q := ⟨√q, Real.sqrt_pos.2 hq, Real.sq_sqrt hq.le⟩
  have heq' : √q = e := by rw [← heq, Real.sqrt_sq he.le]
  rw [heq'] at hO
  have heρ : e < ρ := lt_of_pow_lt_pow_left₀ 2 hρ.le (heq.trans_lt H.lt_sq)
  have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hinv : ∀ {w w' : ℂ}, (q * w)⁻¹ = (q * w')⁻¹ → w = w' := fun h =>
    mul_left_cancel₀ hq0 (inv_injective h)
  have hO0 : ∀ w ∈ O₁, w ≠ 0 := fun w hw => norm_pos_iff.1 (he.trans ((hO w).1 hw).1)
  let O₂ : Bool → Opens ℂ
    | false => ⟨{w | w ∈ O₁ ∧ ‖w‖ < ρ / q}, O₁.2.inter (isOpen_lt continuous_norm continuous_const)⟩
    | true => ⟨{w | w ∈ O₁ ∧ ρ⁻¹ < ‖w‖}, O₁.2.inter (isOpen_lt continuous_const continuous_norm)⟩
  have hO₂ : ∀ i, ∀ w ∈ O₂ i, w ∈ O₁
    | false, w, hw => hw.1
    | true, w, hw => hw.1
  let φ : Bool → ℂ → ℂ
    | false => fun w => w
    | true => fun w => (q * w)⁻¹
  let c : Bool → ℂ → ℂ
    | false => fun _ => 1
    | true => fun w => Complex.I * (e * w)⁻¹
  have hqe : q / ρ < e := by
    rw [div_lt_iff₀ hρ, ← heq, sq]
    exact mul_lt_mul_of_pos_left heρ he
  have hφ : ∀ i, MapsTo (φ i) (O₂ i) O
    | false, w, hw => (H.mem_iff w).2 ⟨hqe.trans ((hO w).1 hw.1).1, hw.2, ((hO w).1 hw.1).2.2.1⟩
    | true, w, hw => (H.mem_iff _).2 (by
      obtain ⟨h1, h2, h3, h4⟩ := (hO w).1 hw.1
      have h5 := norm_pos_iff.2 (hO0 w hw.1)
      show q / ρ < ‖(q * w)⁻¹‖ ∧ ‖(q * w)⁻¹‖ < ρ / q ∧ (q * w)⁻¹ ≠ 1
      rw [norm_inv, norm_mul, hn]
      refine ⟨hqe.trans ?_, ?_, fun h6 => h4 ?_⟩
      · rw [inv_eq_one_div, lt_div_iff₀ (mul_pos hq he)] at h2
        rw [inv_eq_one_div, lt_div_iff₀ (mul_pos hq h5)]
        linarith [show e * (q * ‖w‖) = ‖w‖ * (q * e) by ring]
      · have h6 : 1 < ρ * ‖w‖ := by
          have h7 := mul_lt_mul_of_pos_left hw.2 hρ
          rwa [mul_inv_cancel₀ hρ.ne'] at h7
        rw [inv_eq_one_div, div_lt_div_iff₀ (mul_pos hq h5) hq]
        linarith [mul_lt_mul_of_pos_left h6 hq, show ρ * (q * ‖w‖) = q * (ρ * ‖w‖) by ring]
      · rw [inv_eq_one] at h6
        exact eq_inv_of_mul_eq_one_right h6)
  have hφi : ∀ i, InjOn (φ i) (O₂ i)
    | false => injOn_id _
    | true => fun w _ w' _ h => hinv h
  have hew : ∀ w ∈ O₂ true, (e * w : ℂ) ≠ 0 := fun w hw =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 he.ne') (hO0 w hw.1)
  have hqw : ∀ w ∈ O₂ true, (q * w : ℂ) ≠ 0 := fun w hw => mul_ne_zero hq0 (hO0 w hw.1)
  have hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (O₂ i)
    | false => contDiffOn_id
    | true => (contDiffOn_const.mul contDiffOn_id).inv hqw
  have hc : ∀ i, ContDiffOn ℝ ∞ (c i) (O₂ i)
    | false => contDiffOn_const
    | true => contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).inv hew)
  have heq₂ : (e : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, heq]
  have hφc : ∀ i, ∀ w ∈ O₂ i, c i w ≠ 0 ∧ HasDerivAt (φ i) (c i w ^ 2) w
    | false, w, _ => ⟨one_ne_zero, by
      show HasDerivAt (fun w => w) ((1 : ℂ) ^ 2) w
      rw [one_pow]
      exact hasDerivAt_id w⟩
    | true, w, hw => ⟨mul_ne_zero Complex.I_ne_zero (inv_ne_zero (hew w hw)), by
      have h1 := ((hasDerivAt_id w).const_mul (q : ℂ)).inv (hqw w hw)
      have h2 : (Complex.I * (e * w)⁻¹) ^ 2 = -(q * 1) / (q * w) ^ 2 := by
        have h3 := hO0 w hw.1
        rw [mul_pow, inv_pow, mul_pow, heq₂, Complex.I_sq]
        field_simp
      show HasDerivAt (fun w : ℂ => (q * w : ℂ)⁻¹) ((Complex.I * (e * w)⁻¹) ^ 2) w
      rw [h2]
      exact h1⟩
  have hF : ∀ i j, IsSquareTimes (O₂ i)
      ((![fun w => (1 - w) * (1 - q * w), fun w => w] : Fin 2 → ℂ → ℂ) j)
      fun w => (![fun w => 1 - w, fun w => w] : Fin 2 → ℂ → ℂ) j (φ i w)
    | false => Fin.forall_fin_two.2 ⟨by
        have h1 : (fun w : ℂ => (1 - w) * (1 - q * w)) = fun w : ℂ => (1 - q * w) * (1 - w) :=
          funext fun w => mul_comm _ _
        show IsSquareTimes _ (fun w : ℂ => (1 - w) * (1 - q * w)) fun w => 1 - w
        rw [h1]
        refine (isSquareTimes_one_sub_mul (continuousOn_const.mul continuousOn_id) fun w hw =>
          ?_).symm
        show ‖(q * w : ℂ)‖ < 1
        rw [norm_mul, hn]
        exact ((lt_div_iff₀' hq).1 hw.2).trans hρ1,
      ⟨fun _ => 1, continuousOn_const, fun w _ => ⟨one_ne_zero, by simp [φ]⟩⟩⟩
    | true => Fin.forall_fin_two.2 ⟨by
        obtain ⟨r, hr, h1⟩ : IsSquareTimes (O₂ true) (fun w => (1 - w⁻¹) * (-w * (1 - q * w)))
            fun w => -w * (1 - q * w) :=
          (isSquareTimes_one_sub_mul (continuousOn_id.inv₀ fun w hw => hO0 w hw.1) fun w hw => by
            show ‖w⁻¹‖ < 1
            rw [norm_inv]
            exact inv_lt_one_of_one_lt₀ (((one_lt_inv₀ hρ).2 hρ1).trans hw.2)).symm
        refine ⟨fun w => r w * (e * w)⁻¹,
          hr.mul ((continuousOn_const.mul continuousOn_id).inv₀ hew),
          fun w hw => ⟨mul_ne_zero (h1 w hw).1 (inv_ne_zero (hew w hw)), ?_⟩⟩
        have h2 : -w * (1 - q * w) = r w ^ 2 * ((1 - w⁻¹) * (-w * (1 - q * w))) := (h1 w hw).2
        have h3 := hO0 w hw.1
        show 1 - (q * w : ℂ)⁻¹ = (r w * (e * w)⁻¹) ^ 2 * ((1 - w) * (1 - q * w))
        have h4 : (1 - w⁻¹) * (-w * (1 - q * w)) = (1 - w) * (1 - q * w) := by
          field_simp
          ring
        rw [h4] at h2
        rw [mul_pow, inv_pow, mul_pow, heq₂, mul_right_comm, ← h2]
        field_simp
        ring, ⟨fun w => (e * w)⁻¹, (continuousOn_const.mul continuousOn_id).inv₀ hew, fun w hw =>
          ⟨inv_ne_zero (hew w hw), by
            have h1 := hO0 w hw.1
            show (q * w : ℂ)⁻¹ = (e * w : ℂ)⁻¹ ^ 2 * w
            rw [inv_pow, mul_pow, heq₂]
            field_simp⟩⟩⟩
  have hOc : IsPreconnected {w | w ∈ O₂ false ∧ w ∈ O₂ true} := by
    convert isPreconnected_annulus_diff (inv_pos.2 hρ) (div_pos hρ hq) (F := ∅)
      (fun w hw => hw.elim) using 1
    ext w
    refine ⟨fun h => ⟨h.2.2, h.1.2, notMem_empty _⟩, fun ⟨h1, h2, _⟩ => ?_⟩
    have h4 := (one_lt_inv₀ hρ).2 hρ1
    have h3 : w ∈ O₁ := (hO w).2 ⟨(heρ.trans hρ1).trans (h4.trans h1), h2.trans ?_,
      fun h => by simp [h] at h1; linarith, fun h => ?_⟩
    exact ⟨⟨h3, h2⟩, h3, h1⟩
    · rw [mul_inv, ← div_eq_inv_mul]
      exact div_lt_div_of_pos_right ((lt_inv_comm₀ hρ he).2 ((heρ.trans hρ1).trans h4)) hq
    · rw [h, norm_inv, hn, inv_eq_one_div] at h2
      exact hρ1.not_gt ((div_lt_div_iff_of_pos_right hq).1 h2)
  obtain ⟨σ, hσ, hσκ⟩ := exists_planeJoin (O₀ := O₂) h h₀ (fun w => ⟨fun hw => by
      rcases lt_or_ge ‖w‖ (ρ / q) with h1 | h1
      · exact ⟨false, hw, h1⟩
      · refine ⟨true, hw, lt_of_lt_of_le ?_ h1⟩
        rw [lt_div_iff₀ hq, inv_mul_eq_div, div_lt_iff₀ hρ, ← sq]
        exact H.lt_sq, fun ⟨i, hi⟩ => hO₂ i w hi⟩) hOc
    (χ := fun i => χ (cond i (-1) 1)) (fun i => H.isPart _) hφ hφi hφs hc hφc hF
    (fun w hw hw' x hx => by
      have hx : (K.planeBase h₀ x).1 = w := hx
      obtain ⟨y, hy, hyb⟩ := H.exists_outer x (hx ▸ hw'.2)
      exact ⟨y, hy, by rw [hyb, hx]⟩) fun w hw w' hw' x y hx hy hxy => by
      have hx : (K.planeBase h₀ x).1 = w := hx
      have hy : (K.planeBase h₀ y).1 = (q * w')⁻¹ := hy
      rcases H.eq_or_eq x y hxy with ⟨-, h1⟩ | ⟨-, h1⟩
      · have h2 := hy.symm.trans (congrArg Prod.fst h1)
        rw [hx, eq_div_iff (hO0 w hw.1), inv_mul_eq_iff_eq_mul₀ (hqw w' hw')] at h2
        have h3 := ((hO w').1 hw'.1).2.1
        rw [inv_eq_one_div, lt_div_iff₀ (mul_pos hq he)] at h3
        have h4 := ((hO w).1 hw.1).1
        rw [h2, norm_mul, norm_mul, hn] at h4
        nlinarith
      · have h2 := hy.symm.trans (congrArg Prod.fst h1)
        rw [hx] at h2
        exact ⟨(hinv h2).symm, (congrArg Prod.snd h1).symm⟩
  exact ⟨σ, hσ, fun U hU hU' => hσκ false U hU fun x hx => ⟨planeBase_mem x, hU' x hx⟩,
    fun U hU hU' => hσκ true U hU fun x hx => ⟨planeBase_mem x, hU' x hx⟩⟩

end SurfaceNeck.IsDouble

end FurtherProofs.PropertyP
