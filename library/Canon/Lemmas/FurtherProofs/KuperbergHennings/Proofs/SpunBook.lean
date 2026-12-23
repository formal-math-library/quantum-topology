/-
The open book of the spun disc with holes.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageSpread
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunOrientation
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryBook

/-!
# The open book of the spun disc with holes

The closed 3-manifold `f p + ‖v‖² = 0` spun from the disc with `n` holes is an open book with
trivial monodromy: the pages are the sets on which the vector `v` has a fixed direction.

## Main results

* `FurtherProofs.KuperbergHennings.exists_spunBook`: the open book.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold.SpunDomain DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The direction of the page with the number `t`. -/
def pageDirection (t : ℝ) : Plane :=
  !₂[Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)]

theorem norm_pageDirection (t : ℝ) : ‖pageDirection t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [pageDirection]

theorem contDiff_pageDirection : ContDiff ℝ ∞ pageDirection := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg

/-- Two pages have the same direction when their numbers differ by an integer. -/
theorem pageDirection_eq_iff {s t : ℝ} :
    pageDirection s = pageDirection t ↔ ∃ m : ℤ, s = t + m := by
  have h₁ : pageDirection s = pageDirection t ↔
      Complex.exp (2 * Real.pi * s * Complex.I) = Complex.exp (2 * Real.pi * t * Complex.I) := by
    have e : ∀ t : ℝ, Complex.exp (2 * Real.pi * t * Complex.I) =
        ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩ := fun t => by
      rw [show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; rfl]
      exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
    rw [e, e, Complex.mk.injEq]
    refine ⟨fun h => ⟨congrFun (congrArg WithLp.ofLp h) 0, ?_⟩, fun ⟨h, h'⟩ => ?_⟩
    · exact neg_injective (congrFun (congrArg WithLp.ofLp h) 1)
    · rw [pageDirection, h, h', pageDirection]
  rw [h₁, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ?_
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [show (2 * Real.pi * t * Complex.I + m * (2 * Real.pi * Complex.I) : ℂ) =
    ((t + m : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    show (2 * Real.pi * s * Complex.I : ℂ) = (s : ℂ) * (2 * Real.pi * Complex.I) by ring,
    mul_left_inj' hπ, Complex.ofReal_inj]

/-- Every vector of the plane lies on a page. -/
theorem exists_eq_smul_pageDirection (v : Plane) :
    ∃ t ∈ Icc (0 : ℝ) 1, v = ‖v‖ • pageDirection t := by
  set z : ℂ := ⟨v 0, -v 1⟩ with hz
  have hn : ‖v‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [hz]
  refine ⟨Int.fract (z.arg / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have hd : pageDirection (Int.fract (z.arg / (2 * Real.pi))) =
      pageDirection (z.arg / (2 * Real.pi)) :=
    pageDirection_eq_iff.2 ⟨-⌊z.arg / (2 * Real.pi)⌋, by
      rw [Int.fract]; push_cast; ring⟩
  rw [hd, hn, pageDirection, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  ext i
  fin_cases i
  · simp [Complex.norm_mul_cos_arg, hz]
  · simp [Complex.norm_mul_sin_arg, hz]

/-- The pages with numbers between `0` and `1 / 2` lie on the negative side. -/
theorem pageDirection_one_neg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : pageDirection t 1 < 0 :=
  neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity)
    (by nlinarith [Real.pi_pos, ht.2]))

/-- The pages with numbers between `1 / 2` and `1` lie on the positive side. -/
theorem pageDirection_one_pos {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) : 0 < pageDirection t 1 := by
  have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := 2 * Real.pi * t - 2 * Real.pi)
    (by nlinarith [Real.pi_pos, ht.2]) (by nlinarith [Real.pi_pos, ht.1])
  rw [Real.sin_sub_two_pi] at h
  exact neg_pos.2 h

theorem pageDirection_zero_one : pageDirection 0 1 = 0 := by
  simp [pageDirection]

theorem pageDirection_half_one : pageDirection (1 / 2) 1 = 0 := by
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  simp only [pageDirection, h]
  simp

/-- **The open book of the spun disc with holes**: the pages are the sets on which the second vector
has a fixed direction. -/
theorem exists_spunBook (n : ℕ) :
    ∃ Φ : ℂ × ℝ → (isDefining_discFun n).Carrier, IsBookMap n id Φ ∧ ∀ q ∈ page n, ∀ t,
      (isDefining_discFun n).val (Φ (q, t)) =
        (toPlane (spread n q), √(-discFun n (spread n q)) • pageDirection t) := by
  set h := isDefining_discFun n
  have hex : ∀ x : ℂ × ℝ, x.1 ∈ page n → ∃ y : h.Carrier,
      h.val y = (toPlane (spread n x.1), √(-discFun n (spread n x.1)) • pageDirection x.2) :=
    fun x hx => by
    refine ⟨h.point (toPlane (spread n x.1), √(-discFun n (spread n x.1)) • pageDirection x.2) ?_,
      rfl⟩
    rw [spinFun, norm_smul, norm_pageDirection, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (neg_nonneg.2 (discFun_spread_nonpos_iff.2 hx)), toPlane.symm_apply_apply,
      add_neg_cancel]
  have h9 : (-9 : ℂ) ∈ page n := by
    refine ⟨by simpa using (by positivity : (0 : ℝ) ≤ n + 9), fun k => ?_⟩
    rw [← norm_neg, show -(-9 - (k.val : ℂ)) = ((9 + k.val : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    push_cast
    linarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]
  have : Nonempty h.Carrier := ⟨(hex (-9, 0) h9).choose⟩
  choose! Φ hΦ using hex
  have hs : ∀ q ∈ page n, (√(-discFun n (spread n q)) = 0 ↔ q ∉ pageInterior n) := fun q hq => by
    rw [Real.sqrt_eq_zero (neg_nonneg.2 (discFun_spread_nonpos_iff.2 hq)), neg_eq_zero,
      ← discFun_spread_neg_iff, not_lt]
    exact ⟨fun e => e.ge, fun e => le_antisymm (discFun_spread_nonpos_iff.2 hq) e⟩
  refine ⟨Φ, ⟨?_, fun y => ?_, fun {x y} hx hy => ?_⟩, fun q hq t => hΦ (q, t) hq⟩
  · refine h.isEmbedding_val.continuousOn_iff.2 (Continuous.continuousOn (f := fun x : ℂ × ℝ =>
      (toPlane (spread n x.1), √(-discFun n (spread n x.1)) • pageDirection x.2)) ?_ |>.congr
        fun x hx => hΦ x hx.1)
    have h₁ : Continuous fun x : ℂ × ℝ => spread n x.1 :=
      (contDiff_spread n).continuous.comp continuous_fst
    exact (toPlane.continuous.comp h₁).prodMk
      (((contDiff_discFun n).continuous.comp h₁).neg.sqrt.smul
        (contDiff_pageDirection.continuous.comp continuous_snd))
  · have hy := h.spinFun_val y
    rw [spinFun] at hy
    obtain ⟨q, hq⟩ := (bijective_spread n).surjective (toPlane.symm (h.val y).1)
    have hf : discFun n (spread n q) = -‖(h.val y).2‖ ^ 2 := by
      rw [hq]
      linarith
    have hqp : q ∈ page n := discFun_spread_nonpos_iff.1 (by rw [hf, neg_nonpos]; positivity)
    obtain ⟨t, ht, e'⟩ := exists_eq_smul_pageDirection (h.val y).2
    refine ⟨(q, t), ⟨hqp, ht⟩, h.val_injective ?_⟩
    rw [hΦ _ hqp]
    refine Prod.ext (by simp [hq]) ?_
    change √(-discFun n (spread n q)) • pageDirection t = _
    rw [hf, neg_neg, Real.sqrt_sq (norm_nonneg _), ← e']
  · rw [← h.val_injective.eq_iff, hΦ x hx.1, hΦ y hy.1, Prod.mk.injEq,
      toPlane.injective.eq_iff, (bijective_spread n).injective.eq_iff]
    obtain ⟨p, s⟩ := x
    obtain ⟨q, t⟩ := y
    rcases eq_or_ne p q with rfl | hpq
    · by_cases hp : p ∈ pageInterior n
      · rw [(smul_right_injective Plane ((hs p hx.1).not.2 (not_not.2 hp))).eq_iff,
          pageDirection_eq_iff]
        have hx₂ : s ∈ Icc (0 : ℝ) 1 := hx.2
        have hy₂ : t ∈ Icc (0 : ℝ) 1 := hy.2
        simp only [true_and, Prod.mk.injEq, hp, not_true, and_false, false_or, id]
        constructor
        · rintro ⟨m, rfl⟩
          have h₁ : (-1 : ℝ) ≤ m := by linarith [hx₂.1, hy₂.2]
          have h₂ : (m : ℝ) ≤ 1 := by linarith [hx₂.2, hy₂.1]
          have h₁' : -1 ≤ m := by exact_mod_cast h₁
          have h₂' : m ≤ 1 := by exact_mod_cast h₂
          obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
          · push_cast at hx₂ ⊢
            have : t = 1 := le_antisymm hy₂.2 (by linarith [hx₂.1])
            simp [this]
          · simp
          · push_cast at hx₂ ⊢
            have : t = 0 := le_antisymm (by linarith [hx₂.2]) hy₂.1
            simp [this]
        · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · exact ⟨-1, by simp⟩
      · simp [(hs p hx.1).2 hp, hp]
    · simp [hpq, hpq.symm]

theorem hasDerivAt_pageDirection (t : ℝ) : HasDerivAt pageDirection
    !₂[-(2 * Real.pi * Real.sin (2 * Real.pi * t)), -(2 * Real.pi * Real.cos (2 * Real.pi * t))]
      t := by
  have h₀ : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h₁ := (h₀.cos.smul_const (EuclideanSpace.single 0 1 : Plane)).sub
    (h₀.sin.smul_const (EuclideanSpace.single 1 1 : Plane))
  refine (h₁.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) <;>
  · ext i
    fin_cases i <;> simp [pageDirection, mul_comm]

/-- The point reflection reverses the orientation of space. -/
theorem preservesAt_neg_euclidean (y : Space) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      (fun y : Space => -y) y := by
  refine (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff
    (ContinuousLinearEquiv.neg ℝ (M := Space))).2 ?_ y
  have h : ((ContinuousLinearEquiv.neg ℝ (M := Space)).toLinearEquiv : Space →ₗ[ℝ] Space) =
      (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- **The open book reverses the orientation**: near a point outside the box about the slots the
page times the interval goes into the spun disc with holes smoothly and reverses the orientation. -/
theorem exists_preservesAt_spunBook {Φ : ℂ × ℝ → (isDefining_discFun n).Carrier}
    (hΦ : ∀ q ∈ page n, ∀ t, (isDefining_discFun n).val (Φ (q, t)) =
      (toPlane (spread n q), √(-discFun n (spread n q)) • pageDirection t)) :
    ∃ y, (slab y).1 ∈ pageInterior n ∧ (slab y).1 ∉ box n ∧ (slab y).2 ∈ Ioo (0 : ℝ) (1 / 2) ∧
      ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (slab z)) z ∧
        (Manifold.Orientation.euclidean 3).PreservesAt (-(isDefining_discFun n).orientation)
          (fun z => Φ (slab z)) z := by
  have hn : (0 : ℝ) ≤ n := by positivity
  set U : Set Space := {z | (slab z).1 ∈ pageInterior n ∧ ‖(slab z).1 - (n - 1) / 2‖ < 2 * (n + 1) ∧
    (∀ k : Fin n, 1 / 15 < ‖(slab z).1 - k.val‖) ∧ ‖(slab z).1 + 9‖ < n + 35 / 4 ∧
    (slab z).2 ∈ Ioo (0 : ℝ) (1 / 2)} with hU
  have hUo : IsOpen U := by
    have hc : Continuous fun z => (slab z).1 := continuous_slab.fst
    have hk : IsOpen {z | ∀ k : Fin n, 1 / 15 < ‖(slab z).1 - k.val‖} := by
      rw [show {z | ∀ k : Fin n, 1 / 15 < ‖(slab z).1 - k.val‖} =
        ⋂ k : Fin n, {z | 1 / 15 < ‖(slab z).1 - k.val‖} from Set.ext fun z => by simp]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt continuous_const (hc.sub continuous_const).norm
    exact ((isOpen_pageInterior n).preimage hc).inter ((isOpen_lt (hc.sub continuous_const).norm
      continuous_const).inter (hk.inter ((isOpen_lt (hc.add continuous_const).norm
        continuous_const).inter (isOpen_Ioo.preimage continuous_slab.snd))))
  have hval : ∀ z ∈ U, (isDefining_discFun n).val (Φ (slab z)) =
      (toPlane (shrink n (slab z).1), (3 / 5 : ℝ) • pageDirection (slab z).2) := fun z hz => by
    rw [hΦ _ (pageInterior_subset_page n hz.1), spread_of_le hz.2.2.2.1.le,
      discFun_shrink hz.2.1.le fun k => (hz.2.2.1 k).le, neg_neg,
      show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set y : Space := !₂[((n : ℝ) - 1) / 2, 3 / 2, 1 / 4] with hy
  have hyU : y ∈ U := by
    have e : (slab y).1 = (((n - 1) / 2 : ℝ) : ℂ) + (3 / 2 : ℝ) * Complex.I :=
      Complex.ext (by simp [slab, hy]) (by simp [slab, hy])
    have e₁ : (slab y).1 - (n - 1) / 2 = (3 / 2 : ℝ) * Complex.I := by
      rw [e]; push_cast; ring
    have h₁ : ∀ k : Fin n, 3 / 2 ≤ ‖(slab y).1 - k.val‖ := fun k => by
      have := Complex.abs_im_le_norm ((slab y).1 - k.val)
      rw [e] at this ⊢
      refine le_trans ?_ this
      simp
      norm_num
    have h₂ : ‖(slab y).1 + 9‖ < n + 35 / 4 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by positivity), e]
      simp
      nlinarith
    refine ⟨⟨by linarith, fun k => by linarith [h₁ k]⟩, ?_, fun k => by linarith [h₁ k], h₂, ?_⟩
    · rw [e₁, norm_mul, Complex.norm_I, Complex.norm_real]
      norm_num
      linarith
    · rw [show (slab y).2 = 1 / 4 from rfl]
      constructor <;> norm_num
  refine ⟨y, hyU.1, fun hb => ?_, hyU.2.2.2.2, (hUo.eventually_mem hyU).mono fun z hz => ?_⟩
  · have := hb.2.2
    norm_num [slab, hy] at this
  set L : Space →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))) with hL
  set A : Space → Ambient := fun z => (toPlane (shrink n (L z)), (3 / 5 : ℝ) • pageDirection (z 2))
    with hA
  have hAz : ∀ z ∈ U, (isDefining_discFun n).val (Φ (slab z)) = A z := fun z hz => by
    rw [hval z hz, hA]
    rfl
  have hAs : ContDiff ℝ ∞ A :=
    (toPlane.contDiff.comp ((contDiff_shrink n).comp L.contDiff)).prodMk
      ((contDiff_pageDirection.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).const_smul (3 / 5 : ℝ))
  have hsm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (slab z)) z :=
    (isDefining_discFun n).contMDiffAt_of_comp_val (hAs.contMDiff.contMDiffAt.congr_of_eventuallyEq
      ((hUo.eventually_mem hz).mono hAz))
  refine ⟨hsm, ?_⟩
  set t : ℝ := z 2
  set c : ℝ := 1 / (20 * (n + 1)) with hc
  have hc₀ : 0 < c := by positivity
  -- the derivative of the formula
  have hA' : HasFDerivAt A (((toPlane.toContinuousLinearEquiv : ℂ →L[ℝ] Plane).comp (c • L)).prod
      ((3 / 5 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
        (!₂[-(2 * Real.pi * Real.sin (2 * Real.pi * t)),
          -(2 * Real.pi * Real.cos (2 * Real.pi * t))] : Plane))) z := by
    refine HasFDerivAt.prodMk (toPlane.toContinuousLinearEquiv.hasFDerivAt.comp z ?_) ?_
    · have h := ((L.hasFDerivAt (x := z)).sub_const (((n : ℂ) - 1) / 2)).const_smul c
      refine (h.const_add (4 / 5 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      have h₁ : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      simp [shrink, hc]
      field_simp
    · exact ((hasDerivAt_pageDirection t).hasFDerivAt.comp z
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).const_smul (3 / 5 : ℝ)
  -- the function is constant near the point
  have hf : (fun p => discFun n (toPlane.symm p)) =ᶠ[𝓝 (toPlane (shrink n (slab z).1))]
      fun _ => -(9 / 25) := by
    have he : Continuous fun p : Plane => expand n (toPlane.symm p) :=
      (contDiff_expand n).continuous.comp toPlane.symm.continuous
    have e : expand n (toPlane.symm (toPlane (shrink n (slab z).1))) = (slab z).1 := by simp
    have h₁ := (isOpen_lt (he.sub (continuous_const (y := ((n : ℂ) - 1) / 2))).norm
      continuous_const).mem_nhds (show ‖expand n (toPlane.symm (toPlane (shrink n (slab z).1))) -
        (n - 1) / 2‖ < 2 * (n + 1) by rw [e]; exact hz.2.1)
    have h₂ := eventually_all.2 fun k : Fin n => (isOpen_lt continuous_const
      (he.sub (continuous_const (y := (k.val : ℂ)))).norm).mem_nhds
        (show 1 / 15 < ‖expand n (toPlane.symm (toPlane (shrink n (slab z).1))) - k.val‖ by
          rw [e]; exact hz.2.2.1 k)
    filter_upwards [h₁, h₂] with p h₁ h₂
    have := discFun_shrink (le_of_lt h₁) fun k => le_of_lt (h₂ k)
    rwa [shrink_expand] at this
  have hN : (isDefining_discFun n).normal (Φ (slab z)) = (0, (3 / 5 : ℝ) • pageDirection t) := by
    rw [IsDefining.normal, hval z hz, hf.fderiv_eq]
    simp
    rfl
  have hk : (Manifold.Orientation.euclidean 3).PreservesAt (isDefining_discFun n).orientation
      (fun v => Φ (slab (-v))) (-z) := by
    have hsm' : MDifferentiableAt (𝓡 3) (𝓡 3) (fun v => Φ (slab (-v))) (-z) :=
      MDifferentiableAt.comp (g := fun z => Φ (slab z)) (-z) (by
        rw [neg_neg]
        exact hsm.mdifferentiableAt (by simp))
        (contDiff_neg.contMDiff.mdifferentiableAt one_ne_zero)
    have h₁ : (fun v => (isDefining_discFun n).val (Φ (slab (-v)))) =ᶠ[𝓝 (-z)] fun v => A (-v) :=
      (continuous_neg.continuousAt.eventually_mem (by
        rw [neg_neg]
        exact hUo.mem_nhds hz)).mono fun v hv => hAz (-v) hv
    have h₀ : HasFDerivAt (fun v : Space => -v) (-ContinuousLinearMap.id ℝ Space) (-z) :=
      (hasFDerivAt_id (-z)).neg
    rw [← neg_neg z] at hA'
    have h₂ : HasFDerivAt (fun v => A (-v)) _ (-z) := hA'.comp (-z) h₀
    refine preservesAt_euclidean (isDefining_discFun n) hsm'
      (w := ![(0, (3 / 5 : ℝ) • pageDirection t), (toPlane (-c), 0),
        (toPlane (-(c * Complex.I)), 0), (0, (3 / 5 : ℝ) • !₂[2 * Real.pi *
          Real.sin (2 * Real.pi * t), 2 * Real.pi * Real.cos (2 * Real.pi * t)])])
      ?_ (fun i => ?_) ?_
    · rw [neg_neg, hN]
      rfl
    · rw [h₁.fderiv_eq, h₂.fderiv]
      fin_cases i <;> refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;>
        fin_cases i <;> simp [L]
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pageDirection]
      rw [show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 from rfl]
      have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      refine mul_pos hc₀ (mul_pos hc₀ ?_)
      refine lt_of_lt_of_eq (by positivity : 0 < 18 / 25 * Real.pi) ?_
      simp only [Matrix.cons_val]
      linear_combination -(18 / 25 * Real.pi) * h
  have h₁ := Manifold.Orientation.PreservesAt.of_comp_right (ψ := fun z => Φ (slab z))
    (Manifold.Orientation.PreservesAt.of_neg_right (preservesAt_neg_euclidean (-z)))
    (Manifold.Orientation.PreservesAt.neg_neg hk) (by
      rw [neg_neg]
      exact hsm.mdifferentiableAt (by simp)) (contDiff_neg.contMDiff.mdifferentiableAt one_ne_zero)
  rwa [neg_neg] at h₁

end FurtherProofs.KuperbergHennings

end
