/-
The sheet of the levels of a function.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# The sheet of the levels of a function

The places of a piece where a function is a whole number and a half are the sheet of its
exponential. A sheet that is made of copies of `R₊` alone is one of these, and its Euler
characteristic is at most that of the copies, if the piece is taut.

## Main definitions

* `FurtherTheorems.ZeroSurgery.levelMap`

## Main results

* `FurtherTheorems.ZeroSurgery.isSheet_levelMap`
* `FurtherTheorems.ZeroSurgery.eulerCharacteristic_sheet_le`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

section

variable {N : Type*} {U : N → ℝ} {x : N}

/-- The exponential of a function, turned so that it is one at the whole numbers and a half. -/
def levelMap (U : N → ℝ) (x : N) : ℂ := -(Circle.exp (2 * π * U x) : ℂ)

/-- The level map has values on the unit circle. -/
theorem norm_levelMap (U : N → ℝ) (x : N) : ‖levelMap U x‖ = 1 := by
  rw [levelMap, norm_neg, Circle.norm_coe]

/-- The half turn of the level map may be put into the exponent. -/
theorem levelMap_eq_exp (U : N → ℝ) (x : N) :
    levelMap U x = Complex.exp (((2 * π * U x + π : ℝ) : ℂ) * Complex.I) := by
  rw [levelMap, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    mul_neg_one]

/-- The level map is one exactly where the function is a whole number and a half. -/
theorem levelMap_eq_one_iff : levelMap U x = 1 ↔ ∃ i : ℤ, U x = i + 1 / 2 := by
  rw [levelMap_eq_exp, ← Circle.coe_exp, Circle.coe_eq_one, Circle.exp_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i - 1, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rw [hi]; push_cast; ring⟩

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {U : N → ℝ} {δ : ℝ} {o : N → ℝ} {n : ℕ} {φ : N → ℂ}

/-- The level map of a smooth function is smooth. -/
theorem contMDiff_levelMap (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (levelMap U) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => -(Circle.exp (2 * π * t) : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp.neg
  exact h.contMDiff.comp hU

variable [IsManifold (𝓡 3) ∞ N]

/-- Where a map is one and near there a multiple of the exponential of a function, its imaginary
part moves with the function. -/
theorem mfderiv_im_apply (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U)
    {x : N} (hx : φ x = 1) (h : ∀ᶠ y in 𝓝 x, (‖φ y‖ : ℂ) * levelMap U y = φ y)
    (X : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x X) =
      2 * π * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x X) := by
  obtain ⟨c, hc0, hc, hcd⟩ := exists_curve_hasDerivAt x X
  have hd {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) := hcd f (hf.mdifferentiableAt (by simp))
  set A : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x X
  set B : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x X
  have him : HasDerivAt (fun t => (φ (c t)).im) A 0 :=
    hd (Complex.imCLM.contDiff.contMDiff.comp hφ)
  obtain ⟨R, hre⟩ : ∃ R : ℝ, HasDerivAt (fun t => (φ (c t)).re) R 0 :=
    ⟨_, hd (Complex.reCLM.contDiff.contMDiff.comp hφ)⟩
  have hθ : HasDerivAt (fun t => 2 * π * U (c t) + π) (2 * π * B) 0 :=
    ((hd hU).const_mul (2 * π)).add_const π
  have hval (y : N) (hy : (‖φ y‖ : ℂ) * levelMap U y = φ y) :
      (φ y).re = ‖φ y‖ * Real.cos (2 * π * U y + π) ∧
        (φ y).im = ‖φ y‖ * Real.sin (2 * π * U y + π) := by
    rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im, ← levelMap_eq_exp,
      ← Complex.re_ofReal_mul, ← Complex.im_ofReal_mul, hy]
    exact ⟨rfl, rfl⟩
  have hx' := hval x h.self_of_nhds
  rw [hx, norm_one, one_mul, one_mul, Complex.one_re, Complex.one_im] at hx'
  have hev : (fun t => (φ (c t)).im * Real.cos (2 * π * U (c t) + π)) =ᶠ[𝓝 0]
      fun t => (φ (c t)).re * Real.sin (2 * π * U (c t) + π) := by
    have hc' : Tendsto c (𝓝 0) (𝓝 x) := hc0 ▸ hc
    filter_upwards [hc'.eventually h] with t ht
    obtain ⟨h1, h2⟩ := hval _ ht
    rw [h1, h2]
    ring
  have := (him.mul hθ.cos).unique ((hre.mul hθ.sin).congr_of_eventuallyEq hev)
  simpa [hc0, hx, ← hx'.1, ← hx'.2] using this

/-- So the map is transversal there where the function is. -/
private theorem transverse_iff (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) {x : N} (hx : φ x = 1)
    (h : ∀ᶠ y in 𝓝 x, (‖φ y‖ : ℂ) * levelMap U y = φ y) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = 0 ↔ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x = 0) ∧
      (Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x) ↔
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (U y, P.height y)) x)) := by
  have hd {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have key := mfderiv_im_apply hφ hU hx h
  have hp : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · refine ⟨fun h0 => ContinuousLinearMap.ext fun X => ?_,
      fun h0 => ContinuousLinearMap.ext fun X => ?_⟩
    · exact (mul_eq_zero.1 ((key X).symm.trans (DFunLike.congr_fun h0 X))).resolve_left hp
    · refine (key X).trans ?_
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U x X) = 0 from DFunLike.congr_fun h0 X, mul_zero]
      rfl
  · have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
      Complex.imCLM.contDiff.contMDiff.comp hφ
    rw [surjective_mfderiv_pair_iff (hd P.isCompactSide.contMDiff) (hd him),
      surjective_mfderiv_pair_iff (hd hU) (hd P.isCompactSide.contMDiff)]
    refine ⟨fun hs a b => ?_, fun hs a b => ?_⟩
    · obtain ⟨X, h1, h2⟩ := hs b (2 * π * a)
      exact ⟨X, mul_left_cancel₀ hp ((key X).symm.trans h2), h1⟩
    · obtain ⟨X, h1, h2⟩ := hs (b / (2 * π)) a
      exact ⟨X, h2, (key X).trans ((congrArg _ h1).trans (mul_div_cancel₀ _ hp))⟩

/-- A function with transversal levels, none of them on the sutures, gives a sheet. -/
theorem isSheet_levelMap (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U)
    (h0 : ∀ x ∈ P.sutures, levelMap U x ≠ 1) : P.IsSheet (levelMap U) := by
  have key (x) (hx : levelMap U x = 1) := transverse_iff (P := P) (contMDiff_levelMap hU) hU hx
    (.of_forall fun y => by rw [norm_levelMap, Complex.ofReal_one, one_mul])
  have hlev (x) (hx : 0 ≤ P.height x) (h1 : levelMap U x = 1) :=
    (levelMap_eq_one_iff.1 h1).elim fun i hi => ht x hx i hi
  exact ⟨contMDiff_levelMap hU, fun x _ => norm_levelMap U x,
    fun x hx h1 => (key x h1).1.not.2 (hlev x hx h1).1,
    fun x hx h1 => (key x h1).2.2 ((hlev x hx.ge h1).2 hx),
    fun x hx hs h1 => (h0 x ⟨hx, hs⟩ h1).elim, fun x hx => h0 x (P.filled_subset hx)⟩

variable [T2Space N] [SigmaCompactSpace N]

/-- In a taut piece a sheet that is made of `n` copies of `R₊` has an Euler characteristic at most
`n` times that of `R₊`. -/
theorem eulerCharacteristic_sheet_le (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hs : P.IsStraight (fun _ => -1) δ) (ho : P.IsSideChoice δ o)
    (hφ : P.IsRepresentative (fun _ => -1) δ o n φ) :
    eulerCharacteristic ↥(P.sheet φ) ≤ n * eulerCharacteristic P.rPlus := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  obtain ⟨a, b, u, ha, hb, hu, hφu, hue⟩ := hφ.isShifted
  obtain ⟨v, V, hd, hvu⟩ := exists_isLiftedPair hφ.isSheet
    (⟨contMDiff_const, fun _ _ => by simp, fun _ _ h => (hne h).elim, fun _ _ h => (hne h).elim,
      fun _ _ _ h => (hne h).elim, fun _ _ => hne⟩ : P.IsSheet fun _ => -1) hu hφu
  have hv (x) (hx : x ∈ P.edge) : v x = (1 - o x) * a (P.sign x) + o x * b (P.sign x + δ) :=
    (hvu hx.ge).trans (hue x hx)
  have hlev (x) (hx : x ∈ V) : (‖φ x‖ : ℂ) * levelMap v x = φ x := by
    have := hd.eq x hx
    rw [norm_neg, norm_one, Complex.ofReal_one, mul_one] at this
    rw [levelMap]
    exact Eq.trans (by ring) this.symm
  have hone (x) (hx : 0 ≤ P.height x) : φ x = 1 ↔ ∃ i : ℤ, v x = i + 1 / 2 := by
    rw [← levelMap_eq_one_iff, ← hlev x (hd.side_subset hx), hφ.isSheet.norm_eq_one x hx,
      Complex.ofReal_one, one_mul]
  have ht : P.AreLevelsTransversal v := fun x hx i hi => by
    have h1 := (hone x hx).2 ⟨i, hi⟩
    have key := transverse_iff (P := P) hφ.isSheet.contMDiff hd.contMDiff h1
      (by filter_upwards [hd.isOpen.mem_nhds (hd.side_subset hx)] with y hy using hlev y hy)
    exact ⟨key.1.not.1 (hφ.isSheet.regular x hx h1),
      fun hh => key.2.1 (hφ.isSheet.transverse x hh h1)⟩
  -- the function climbs on the edge
  have hδ := hs.1
  have hbelow (x) (hx : x ∈ P.edge) (h : P.sign x ≤ -δ) : v x = 0 := by
    rw [hv x hx, ha.eq_zero _ (by linarith), hb.eq_zero _ (by linarith)]
    ring
  have habove (x) (hx : x ∈ P.edge) (h : δ ≤ P.sign x) : v x = n := by
    rw [hv x hx, ha.eq_natCast _ h, hb.eq_natCast _ (by linarith)]
    ring
  have hmem (x) (hx : x ∈ P.edge) : v x ∈ Icc (0 : ℝ) n :=
    hv x hx ▸ convex_Icc (0 : ℝ) n (ha.mem_Icc _) (hb.mem_Icc _) (sub_nonneg.2 (ho.mem_Icc x).2)
      (ho.mem_Icc x).1 (by ring)
  have hrise : P.IsEdgeRise (fun _ => -1) δ 0 0 n v := by
    refine ⟨hd.contMDiff.continuous, fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.trans (by simp)⟩,
      fun x hx h => by simp [turnRise, hbelow x hx h],
      fun x hx h => by simp [turnRise, habove x hx h], fun γ I c hI hγ hγI _ t ht t' ht' htt => ?_⟩
    have hoeq : o (γ t) = o (γ t') := eq_of_isPreconnected_of_int hI
      (ho.contMDiff.continuous.comp_continuousOn hγ)
      (fun s hs => (ho.eq_zero_or_one (hγI s hs).1 (hγI s hs).2.2).elim
        (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩) ht ht'
    obtain ⟨he, hst, -⟩ := hγI t ht
    obtain ⟨he', hst', -⟩ := hγI t' ht'
    obtain ⟨ho0, ho1⟩ := ho.mem_Icc (γ t')
    rw [comp_apply, comp_apply, hv _ he, hv _ he', hoeq, hst, hst']
    gcongr
    · exact ha.monotone (by linarith)
    · exact hb.monotone (by linarith)
  have hsf (i) : SphereFree (P.levelSlice v i) := fun x hx => by
    have hsub : P.levelSlice v i ⊆ P.sheet φ := fun y hy => ⟨hy.1, (hone y hy.1).2 ⟨i, hy.2⟩⟩
    have : connectedComponentIn (P.levelSlice v i) x = connectedComponentIn (P.sheet φ) x := by
      refine (connectedComponentIn_mono x hsub).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hsub hx)) fun y hy => ?_)
      have := eq_of_isPreconnected_of_int (f := fun y => v y - 1 / 2)
        isPreconnected_connectedComponentIn
        (hd.contMDiff.continuous.sub continuous_const).continuousOn (fun z hz => by
          obtain ⟨h0, h1⟩ := connectedComponentIn_subset _ _ hz
          obtain ⟨j, hj⟩ := (hone z h0).1 h1
          exact ⟨j, by rw [hj]; ring⟩) hy (mem_connectedComponentIn (hsub hx))
      exact ⟨(connectedComponentIn_subset _ _ hy).1, (sub_left_inj.1 this).trans hx.2⟩
    rw [this]
    exact hφ.sphereFree x (hsub hx)
  -- the levels between are competitors of `R₊`, the others do not meet the edge
  obtain ⟨m, -, hsum⟩ := exists_sum_levelSlice hN hd.contMDiff ht
  obtain ⟨χ, hχ, hL⟩ := hsum (Finset.Icc (-m) m ∪ Finset.Ico 0 n) Finset.subset_union_left
  have hmid (i : ℤ) (hi : i ∈ Finset.Ico (0 : ℤ) n) : χ i ≤ eulerCharacteristic P.rPlus := by
    obtain ⟨hi0, hin⟩ := Finset.mem_Ico.1 hi
    have hi0' : (0 : ℝ) ≤ i := by exact_mod_cast hi0
    have hin' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hin
    obtain ⟨g, hg, ⟨e⟩⟩ := exists_isCompetitor_levelSlice hd.contMDiff ht i hδ
      (fun x hx h => by rw [hbelow x hx h]; linarith)
      (fun x hx h => by rw [habove x hx h]; linarith)
      (fun x hx h => hrise.exists_rising_vector hd.contMDiff hs hx h) (hsf i)
    rw [← ((hχ i).of_homeomorph e).eulerCharacteristic_eq]
    exact hP.chi_le g hg
  have hout (i : ℤ) (hi : i ∉ Finset.Ico (0 : ℤ) n) : χ i ≤ 0 := by
    have hemp : IsEmpty {x | x ∈ P.edge ∧ v x = i + 1 / 2} :=
      (isEmpty_subtype _).2 fun x ⟨hx, hxv⟩ => hi (by
        obtain ⟨h0, h1⟩ := hmem x hx
        rw [hxv] at h0 h1
        have a : ((-1 : ℤ) : ℝ) < i := by push_cast; linarith
        have b : (i : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith
        have a' := Int.cast_lt.1 a
        exact Finset.mem_Ico.2 ⟨by omega, Int.cast_lt.1 b⟩)
    obtain ⟨c, hc, hle⟩ := exists_hasEulerChar_levelSlice_le hN hd.contMDiff ht i (hsf i)
      (Set.toFinite _)
    rw [(hχ i).unique hc]
    simpa [range_eq_empty] using hle
  have hsheet : P.sheet φ = {x | 0 ≤ P.height x ∧ ∃ i : ℤ, v x = i + 1 / 2} :=
    Set.ext fun x => and_congr_right fun hx => hone x hx
  rw [hsheet, hL.eulerCharacteristic_eq, ← Finset.sum_sdiff Finset.subset_union_right]
  refine (add_le_add (Finset.sum_nonpos fun i hi => hout i (Finset.mem_sdiff.1 hi).2)
    (Finset.sum_le_card_nsmul _ _ _ hmid)).trans_eq ?_
  rw [zero_add, Int.card_Ico, nsmul_eq_mul, sub_zero, Int.toNat_natCast]

end FurtherTheorems.ZeroSurgery

end
