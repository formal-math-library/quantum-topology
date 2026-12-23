/-
The factor between the universal equation and the linearised equation of a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EquationFactor

/-!
# The factor between two linearised equations

At a zero of the universal equation its derivative is the linearised equation of a disc, in the bent
charts along another map and multiplied by `1 - W`.  The factor between the two is a continuous
field of isomorphisms, bounded from below.

## Main definitions

* `KnotContact.transferFactor N J' J₁ W x v`: the factor.

## Main results

* `KnotContact.continuousOn_transferFactor`, `KnotContact.norm_le_transferFactor`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily fibreScaling punctured relDist)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {t : Parameters} {C ρ : ℝ} {x : Phase} {v : Vec}

/-- The derivative of a bent chart is bounded in the cylindrical metric. -/
theorem norm_fderiv_nearby_le (h : ∀ v v' : Vec, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
      relDist (nearby N J x v) (nearby N J x v') ≤ C * ‖v - v'‖) (hv : ‖v‖ < ρ)
    (hd : DifferentiableAt ℝ (nearby N J x) v) (b : Vec) :
    ‖(fderiv ℝ (nearby N J x) v b).1‖ +
      ‖(nearby N J x v).2‖⁻¹ * ‖(fderiv ℝ (nearby N J x) v b).2‖ ≤ C * ‖b‖ := by
  have h1 : HasDerivAt (fun ε : ℝ => v + ε • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add v
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp))
  have hc : Continuous fun p : Phase => ‖p.1‖ + ‖(nearby N J x v).2‖⁻¹ * ‖p.2‖ := by fun_prop
  refine le_of_tendsto ((hc.tendsto _).comp h2) ?_
  have h3 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ‖v + ε • b‖ ≤ ρ := by
    have h4 : ContinuousAt (fun ε : ℝ => ‖v + ε • b‖) 0 := by fun_prop
    exact (h4.eventually_le_const (by simpa using hv)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h3, self_mem_nhdsWithin] with ε h3 h4
  have h5 := h (v + ε • b) v h3 hv.le
  rw [add_sub_cancel_left, norm_smul, relDist] at h5
  have h6 : 0 < ‖ε‖ := norm_pos_iff.2 h4
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, norm_smul, norm_inv]
  rw [← mul_le_mul_iff_right₀ h6]
  calc _ = ‖(nearby N J x (v + ε • b)).1 - (nearby N J x v).1‖ + ‖(nearby N J x v).2‖⁻¹ *
        ‖(nearby N J x (v + ε • b)).2 - (nearby N J x v).2‖ := by field_simp
    _ ≤ _ := h5.trans_eq (by ring)

/-- The factor of the universal equation is bounded from below in the cylindrical metric. -/
theorem IsVariedFamily.exists_norm_le_factor (h : IsVariedFamily J W μ) (ht : ‖t‖ < 1)
    (h𝒯 : IsFamily 𝒯) {T : Target} (hT : T ∈ 𝒯)
    (hTt : EqOn T.acs (vary J (W + combine μ t)) punctured) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Phase, y.2 ≠ 0 → ‖y.1‖ ≤ R → ∀ a : Vec,
      let p := (ContinuousLinearMap.id ℝ Phase - (W + combine μ t) y) (complexFrame T.acs y a)
      ‖a‖ ≤ M * (‖p.1‖ + ‖y.2‖⁻¹ * ‖p.2‖) := by
  obtain ⟨C, hC, hP⟩ := exists_complexFrame_bound h𝒯 R
  obtain ⟨M, hM⟩ := h.exists_norm_inverse_sub_le h𝒯 hT ht hTt R
  refine ⟨C * (2 * |M|), by positivity, fun y hy hyR a => ?_⟩
  intro p
  set B := ContinuousLinearMap.id ℝ Phase - (W + combine μ t) y
  have hB : B.IsInvertible := (h.isContraction t ht y hy).isInvertible_sub
  set S := fibreScaling ‖y.2‖⁻¹
  have hc : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have h1 := ((hP T hT y hy hyR).2 a).1
  rw [inv_mul_le_iff₀ hC] at h1
  have hSn (p : Phase) : ‖(S p).1‖ + ‖(S p).2‖ = ‖p.1‖ + ‖y.2‖⁻¹ * ‖p.2‖ := by
    simp [S, fibreScaling, norm_smul]
  have hS (p : Phase) : fibreScaling ‖y.2‖ (S p) = p := scaleFibre_inv hc.ne' p
  have h2 : (S.comp (B.inverse.comp (fibreScaling ‖y.2‖))) (S p) = S (complexFrame T.acs y a) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS, hB.inverse_apply_self]
  have h3 := (S.comp (B.inverse.comp (fibreScaling ‖y.2‖))).le_of_opNorm_le
    ((hM y hy hyR).trans (le_abs_self M)) (S p)
  rw [h2] at h3
  rw [← hSn] at h1 ⊢
  refine h1.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h4 := norm_fst_le (S (complexFrame T.acs y a))
  have h5 := norm_snd_le (S (complexFrame T.acs y a))
  have h6 : ‖S p‖ ≤ ‖(S p).1‖ + ‖(S p).2‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg M)
  linarith


/-- The factor between the universal equation and the linearised one. -/
def transferFactor (N : Phase → Phase) (J' J₁ W : Phase → Phase →L[ℝ] Phase) (x : Phase) (v : Vec) :
    Vec →L[ℝ] Vec :=
  (fderiv ℝ (nearby N J' x) v).inverse.comp ((ContinuousLinearMap.id ℝ Phase -
    W (nearby N J' x v)).comp (complexFrame J₁ (nearby N J' x v)))

theorem continuousOn_transferFactor {J' J₁ : Phase → Phase →L[ℝ] Phase}
    (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hJ' : ContDiffOn ℝ ∞ J' {x | x.2 ≠ 0})
    (hJ₁ : ContDiffOn ℝ ∞ J₁ {x | x.2 ≠ 0}) (hW : ContinuousOn W {x | x.2 ≠ 0}) {S : Set ℂ}
    {u : ℂ → Phase} {v : ℂ → Vec} (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (h0 : ∀ z ∈ S, (u z).2 ≠ 0) (h1 : ∀ z ∈ S, (u z + complexFrame J' (u z) (v z)).2 ≠ 0 ∧
      (nearby N J' (u z) (v z)).2 ≠ 0 ∧ (fderiv ℝ (nearby N J' (u z)) (v z)).IsInvertible) :
    ContinuousOn (fun z => transferFactor N J' J₁ W (u z) (v z)) S := by
  have hG (z : ℂ) (hz : z ∈ S) := contDiffAt_nearby hN hJ' (h0 z hz) (h1 z hz).1
  have huv : ContinuousOn (fun z => (u z, v z)) S := hu.prodMk hv
  have hy : ContinuousOn (fun z => nearby N J' (u z) (v z)) S := fun z hz =>
    (hG z hz).continuousAt.comp_continuousWithinAt (f := fun z => (u z, v z)) (huv z hz)
  have hd : ContinuousOn (fun z => fderiv ℝ (nearby N J' (u z)) (v z)) S := by
    have h2 : ContinuousOn (fun z => (fderiv ℝ (fun a : Phase × Vec => nearby N J' a.1 a.2)
        (u z, v z)).comp (.inr ℝ Phase Vec)) S := fun z hz =>
      (((hG z hz).fderiv_right (m := ∞) (by simp)).continuousAt.comp_continuousWithinAt
        (f := fun z => (u z, v z)) (huv z hz)).clm_comp continuousWithinAt_const
    refine h2.congr fun z hz => ContinuousLinearMap.ext fun b => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      fderiv_nearby_apply hN hJ' (h0 z hz) (h1 z hz).1, map_zero, zero_add]
  have hi : ContinuousOn (fun z => (fderiv ℝ (nearby N J' (u z)) (v z)).inverse) S := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      (f := fun z => fderiv ℝ (nearby N J' (u z)) (v z))
      ((h1 z hz).2.2.contDiffAt_map_inverse (n := 0)).continuousAt (hd z hz)
  have hP : ContinuousOn (fun z => complexFrame J₁ (nearby N J' (u z) (v z))) S := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := complexFrame J₁)
      (f := fun z => nearby N J' (u z) (v z))
      (contDiffAt_complexFrame hJ₁ (h1 z hz).2.1).continuousAt (hy z hz)
  exact hi.clm_comp ((continuousOn_const.sub (hW.comp hy fun z hz => (h1 z hz).2.1)).clm_comp hP)


/-- The factor is bounded from below. -/
theorem norm_le_transferFactor {J' J₁ : Phase → Phase →L[ℝ] Phase} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : Vec,
      let p := (ContinuousLinearMap.id ℝ Phase - W (nearby N J' x v))
        (complexFrame J₁ (nearby N J' x v) a)
      ‖a‖ ≤ M * (‖p.1‖ + ‖(nearby N J' x v).2‖⁻¹ * ‖p.2‖))
    (hd : ∀ b : Vec, ‖(fderiv ℝ (nearby N J' x) v b).1‖ +
      ‖(nearby N J' x v).2‖⁻¹ * ‖(fderiv ℝ (nearby N J' x) v b).2‖ ≤ C * ‖b‖)
    (hi : (fderiv ℝ (nearby N J' x) v).IsInvertible) (a : Vec) :
    ‖a‖ ≤ M * C * ‖transferFactor N J' J₁ W x v a‖ := by
  have h1 := hd (transferFactor N J' J₁ W x v a)
  rw [transferFactor, ContinuousLinearMap.comp_apply, hi.self_apply_inverse] at h1
  rw [mul_assoc]
  exact (h a).trans (mul_le_mul_of_nonneg_left h1 hM)

end KnotContact

end
