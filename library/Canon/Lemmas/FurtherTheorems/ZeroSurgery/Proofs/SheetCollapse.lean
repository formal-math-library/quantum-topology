/-
A sheet is turned to a constant on a compact set that it misses.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Turning a sheet to a constant away from it

On a compact set without levels the map of a sheet is turned to a given value other than one.
The turn keeps away from the sheet and from a given closed set, and nothing crosses the level.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_turn_eq`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The angle in `(0, 2 * π)` of a number that is not a positive real. -/
def lowAngle (w : ℂ) : ℝ := Complex.arg (-w) + π

theorem lowAngle_exp {a : ℝ} (ha : a ∈ Ioo 0 (2 * π)) : lowAngle (Circle.exp a) = a := by
  have h : -(Circle.exp a : ℂ) = Circle.exp (a - π) := by
    rw [Circle.exp_sub, Circle.coe_div, Circle.coe_exp π, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [lowAngle, h, Circle.arg_exp (by linarith [ha.1]) (by linarith [ha.2]), sub_add_cancel]

/-- A point of the circle other than one has an angle in `(0, 2 * π)`. -/
theorem exists_exp_eq {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) :
    ∃ a ∈ Ioo 0 (2 * π), w = Circle.exp a := by
  have hne : -w ≠ -1 := fun h => h1 (neg_injective h)
  have hnw : ‖-w‖ = 1 := by rw [norm_neg, hw]
  have hexp : (Circle.exp (Complex.arg (-w)) : ℂ) = -w := by
    have := Complex.norm_mul_exp_arg_mul_I (-w)
    rwa [hnw, Complex.ofReal_one, one_mul, ← Circle.coe_exp] at this
  have hlt : Complex.arg (-w) < π := (Complex.arg_le_pi _).lt_of_ne fun h => hne <| by
    rw [← hexp, h, Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨Complex.arg (-w) + π, ⟨by linarith [Complex.neg_pi_lt_arg (-w)], by linarith⟩, ?_⟩
  rw [Circle.exp_add, Circle.coe_mul, hexp, Circle.coe_exp, Complex.exp_pi_mul_I]
  ring

/-- An angle between zero and a full turn is not that of one. -/
theorem exp_ne_one_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo 0 (2 * π)) : Circle.exp a ≠ 1 := fun h => by
  have h0 := lowAngle_exp ha
  rw [h, lowAngle, Circle.coe_one, Complex.arg_neg_one] at h0
  linarith [ha.2]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- A sheet turned on a closed set on which nothing is one is a sheet. -/
theorem isSheet_turn (hφ : P.IsSheet φ) {D : N → ℝ} (hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D)
    {K : Set N} (hK : IsClosed K) (hDK : ∀ y ∉ K, D y = 0)
    (hne : ∀ y ∈ K, y ∈ P.side → φ y * (Circle.exp (D y) : ℂ) ≠ 1) :
    P.IsSheet fun y => φ y * (Circle.exp (D y) : ℂ) := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => φ y * (Circle.exp (D y) : ℂ) := by
    have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * Complex.exp (q.2 * Complex.I) :=
      contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    refine (hF.contMDiff.comp (hφ.contMDiff.prodMk_space hD)).congr fun y => ?_
    simp [Circle.coe_exp]
  have hev {y} (hy : y ∈ P.side) (h1 : φ y * (Circle.exp (D y) : ℂ) = 1) :
      (fun z => φ z * (Circle.exp (D z) : ℂ)) =ᶠ[𝓝 y] φ := by
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hne y h hy h1] with z hz
    rw [hDK z hz, Circle.exp_zero, Circle.coe_one, mul_one]
  have him {y} (hy : y ∈ P.side) (h1 : φ y * (Circle.exp (D y) : ℂ) = 1) :
      (fun z => (φ z * (Circle.exp (D z) : ℂ)).im) =ᶠ[𝓝 y] fun z => (φ z).im :=
    (hev hy h1).fun_comp Complex.im
  refine ⟨hs, fun y hy => by rw [norm_mul, hφ.norm_eq_one y hy, Circle.norm_coe, one_mul],
    fun y hy h1 => ?_, fun y hy h1 => ?_, fun y hy hy' h1 => ?_, fun y hy h1 => ?_⟩
  · rw [(him hy h1).mfderiv_eq]
    exact hφ.regular y hy ((hev hy h1).self_of_nhds.symm.trans h1)
  · have hy' : y ∈ P.side := hy.ge
    rw [(EventuallyEq.rfl.prodMk (him hy' h1) :
      (fun z => (P.height z, (φ z * (Circle.exp (D z) : ℂ)).im)) =ᶠ[𝓝 y]
        fun z => (P.height z, (φ z).im)).mfderiv_eq]
    exact hφ.transverse y hy ((hev hy' h1).self_of_nhds.symm.trans h1)
  · have hys : y ∈ P.side := hy.ge
    rw [(EventuallyEq.rfl.prodMk (EventuallyEq.rfl.prodMk (him hys h1)) :
      (fun z => (P.height z, P.sign z, (φ z * (Circle.exp (D z) : ℂ)).im)) =ᶠ[𝓝 y]
        fun z => (P.height z, P.sign z, (φ z).im)).mfderiv_eq]
    exact hφ.transverse_sutures y hy hy' ((hev hys h1).self_of_nhds.symm.trans h1)
  · have hys : y ∈ P.side := (P.filled_subset hy).1.ge
    exact hφ.ne_one_of_filled y hy ((hev hys h1).self_of_nhds.symm.trans h1)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- On a compact set without levels the map of a sheet is turned to given angles.  The turn is zero
on a given closed set, near the sheet and where the angle is the given one, and it keeps all angles
between zero and a full turn. -/
theorem exists_turn_eq (hφ : P.IsSheet φ) {S F : Set N} (hS : IsCompact S) (hSP : S ⊆ P.side)
    (hSφ : ∀ y ∈ S, φ y ≠ 1) (hF : IsClosed F) (hSF : Disjoint S F) {a : N → ℝ}
    (has : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) (ha : ∀ y, a y ∈ Ioo 0 (2 * π)) :
    ∃ D : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D ∧ (∀ y ∈ F, D y = 0) ∧
      (∀ᶠ y in 𝓝ˢ S, y ∈ P.side → φ y * (Circle.exp (D y) : ℂ) = Circle.exp (a y)) ∧
      (∀ y, φ y = Circle.exp (a y) → D y = 0) ∧ (∀ y, φ y = 1 → D =ᶠ[𝓝 y] 0) ∧
      (∀ y, ∀ b ∈ Ioo 0 (2 * π), φ y = Circle.exp b → b + D y ∈ Ioo 0 (2 * π)) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, P.IsSheet fun y => φ y * (Circle.exp (v * D y) : ℂ) := by
  have hφc := hφ.contMDiff.continuous
  set V : Set N := {y | -φ y ∈ Complex.slitPlane} ∩ Fᶜ
  have hV : IsOpen V := (Complex.isOpen_slitPlane.preimage hφc.neg).inter hF.isOpen_compl
  have hV1 {y} (hy : y ∈ V) : φ y ≠ 1 := fun h => by
    have := hy.1
    rw [mem_ofPred_eq, h, Complex.mem_slitPlane_iff] at this
    norm_num at this
  have hSV : S ⊆ V := fun y hy => by
    refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hSφ y hy ?_, neg_ne_zero.2 fun h => ?_⟩,
      disjoint_left.1 hSF hy⟩
    · have h1 := Complex.norm_mul_exp_arg_mul_I (-φ y)
      rw [norm_neg, hφ.norm_eq_one y (hSP hy), h, Complex.exp_pi_mul_I] at h1
      exact neg_injective (by simpa using h1.symm)
    · have h1 := hφ.norm_eq_one y (hSP hy)
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨K, hK, hSK, hKV⟩ := exists_compact_between hS hV hSV
  obtain ⟨K', hK', hSK', hK'K⟩ := exists_compact_between hS isOpen_interior hSK
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl hK'.isClosed
    (disjoint_left.2 fun x hx hx' => hx (hK'K hx'))
  set D : N → ℝ := fun y => χ y * (a y - lowAngle (φ y))
  have hDK : ∀ y ∉ K, D y = 0 := fun y hy => by
    simp [D, hχ0 fun h => hy (interior_subset h)]
  have hDs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D := fun y => by
    by_cases hy : y ∈ V
    · have hlog : ContDiffAt ℝ ∞ lowAngle (φ y) :=
        ((Complex.imCLM.contDiff.contDiffAt.comp _
          (((Complex.contDiffAt_log hy.1).restrict_scalars ℝ).comp _ contDiff_neg.contDiffAt)).add
            (contDiffAt_const (c := π))).congr_of_eventuallyEq (Eventually.of_forall fun w => by
              simp [lowAngle, Complex.log_im])
      exact χ.contMDiff.contMDiffAt.mul (has.contMDiffAt.sub
        (hlog.contMDiffAt.comp y hφ.contMDiff.contMDiffAt))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hy (hKV h)] with z hz
        using hDK z hz
  have hval {y} {b : ℝ} (hb : b ∈ Ioo 0 (2 * π)) (h : φ y = Circle.exp b) :
      D y = χ y * (a y - b) := by
    simp only [D, h, lowAngle_exp hb]
  have hang (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) {y} {b : ℝ} (hb : b ∈ Ioo 0 (2 * π))
      (h : φ y = Circle.exp b) : b + v * D y ∈ Ioo 0 (2 * π) := by
    rw [hval hb h]
    convert convex_Ioo (0 : ℝ) (2 * π) (ha y) hb (mul_nonneg hv.1 (hχI y).1)
      (sub_nonneg.2 (mul_le_one₀ hv.2 (hχI y).1 (hχI y).2)) (add_sub_cancel _ _) using 1
    simp only [smul_eq_mul]
    ring
  refine ⟨D, hDs, fun y hy => hDK y fun h => (hKV h).2 hy, ?_,
    fun y h => by rw [hval (ha y) h, sub_self, mul_zero], fun y hy => ?_,
    fun y b hb h => by simpa using hang 1 (by norm_num) hb h, fun v hv => ?_⟩
  · filter_upwards [isOpen_interior.mem_nhdsSet.2 hSK'] with y hy hyP
    obtain ⟨b, hb, h⟩ := exists_exp_eq (hφ.norm_eq_one y hyP)
      (hV1 (hKV (interior_subset (hK'K (interior_subset hy)))))
    rw [hval hb h, h, hχ1 (interior_subset hy), ← Circle.coe_mul, ← Circle.exp_add]
    simp
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hV1 (hKV h) hy] with z hz
      using hDK z hz
  · refine isSheet_turn hφ (contMDiff_const.mul hDs) hK.isClosed
      (fun y hy => by rw [hDK y hy, mul_zero]) fun y hy hyP h => ?_
    obtain ⟨b, hb, hb'⟩ := exists_exp_eq (hφ.norm_eq_one y hyP) (hV1 (hKV hy))
    rw [hb', ← Circle.coe_mul, ← Circle.exp_add] at h
    exact exp_ne_one_of_mem_Ioo (hang v hv hb hb') (Circle.coe_eq_one.1 h)

end FurtherTheorems.ZeroSurgery

end
