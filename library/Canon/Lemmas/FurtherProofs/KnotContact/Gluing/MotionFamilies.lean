/-
The equation of holomorphic maps after a motion of the half plane, and families of motions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.EndField
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.Fields
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.Scales

/-!
# Families of motions of the half plane

A map `f` becomes holomorphic after a motion `φ` if and only if `f_x + μ f_y = 0` with the slope `μ`
of `φ`.  The motions of the punctures of a disc are diffeomorphisms of the half plane.  Motions that
are the identity far out can be glued into others at small scales, because they preserve large half
discs.

## Main results

* `KnotContact.Gluing.holomorphic_comp_iff`: the equation after a motion.
* `KnotContact.Gluing.isMotion_endMotion`, `KnotContact.Gluing.isMotion_discMotion`: the motions of
  the punctures of a disc.
* `KnotContact.Gluing.Motion.IsMotion.glue_of_lt`, `KnotContact.Gluing.Motion.IsMotion.glue`:
  motions at small scales.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Gluing

/-- A real linear map that is complex linear on one vector that is not zero is complex linear. -/
theorem map_I_mul_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℂ →L[ℝ] E}
    {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) {b : ℂ} (hb : b ≠ 0) (h : L (Complex.I * b) = J (L b))
    (w : ℂ) : L (Complex.I * w) = J (L w) := by
  have hw : w = (w / b).re • b + (w / b).im • (Complex.I * b) := by
    refine (div_mul_cancel₀ w hb).symm.trans ?_
    conv_lhs => rw [← Complex.re_add_im (w / b)]
    simp only [Complex.real_smul]
    ring
  have h2 : L (Complex.I * (Complex.I * b)) = J (L (Complex.I * b)) := by
    rw [h, hJ, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg]
  rw [hw, mul_add, mul_smul_comm, mul_smul_comm]
  simp only [map_add, map_smul, h, h2]

/-- **The equation after a motion.** -/
theorem holomorphic_comp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    {φ ψ : ℂ → ℂ} {z : ℂ} (hz : z ∈ upperHalf) (hφ : MapsTo φ upperHalf upperHalf)
    (hψ : MapsTo ψ upperHalf upperHalf) (hinv : LeftInvOn ψ φ upperHalf)
    (hdφ : DifferentiableWithinAt ℝ φ upperHalf z)
    (hdψ : DifferentiableWithinAt ℝ ψ upperHalf (φ z)) (hf : DifferentiableWithinAt ℝ f upperHalf z)
    {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) :
    fderivWithin ℝ (f ∘ ψ) upperHalf (φ z) 1 +
        J (fderivWithin ℝ (f ∘ ψ) upperHalf (φ z) Complex.I) = 0 ↔
      fderivWithin ℝ f upperHalf z 1 + ((slope φ z).re • fderivWithin ℝ f upperHalf z Complex.I +
        (slope φ z).im • J (fderivWithin ℝ f upperHalf z Complex.I)) = 0 := by
  have hU := uniqueDiffOn_upperHalf
  set P := fderivWithin ℝ ψ upperHalf (φ z)
  set a := fderivWithin ℝ φ upperHalf z 1 with ha
  set b := fderivWithin ℝ φ upperHalf z Complex.I with hb
  have hP (v : ℂ) : P (fderivWithin ℝ φ upperHalf z v) = v := by
    have h1 := hdψ.hasFDerivWithinAt.comp z hdφ.hasFDerivWithinAt hφ
    have h2 : HasFDerivWithinAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ ℂ) upperHalf z :=
      (hasFDerivWithinAt_id z upperHalf).congr (fun w hw => hinv hw) (hinv hz)
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) ((hU z hz).eq h1 h2)
  have hg : fderivWithin ℝ (f ∘ ψ) upperHalf (φ z) = (fderivWithin ℝ f upperHalf z).comp P := by
    have h1 : HasFDerivWithinAt f (fderivWithin ℝ f upperHalf z) upperHalf (ψ (φ z)) := by
      rw [hinv hz]
      exact hf.hasFDerivWithinAt
    exact (h1.comp (φ z) hdψ.hasFDerivWithinAt hψ).fderivWithin (hU _ (hφ hz))
  set G := (fderivWithin ℝ f upperHalf z).comp P with hG
  have hGa : fderivWithin ℝ f upperHalf z 1 = G a := by simp [hG, ha, hP]
  have hGb : fderivWithin ℝ f upperHalf z Complex.I = G b := by simp [hG, hb, hP]
  have hb0 : b ≠ 0 := fun h => Complex.I_ne_zero (by rw [← hP Complex.I, ← hb, h, map_zero])
  set μ := slope φ z with hμ
  have hab : a = -(μ * b) := by
    rw [hμ, slope, neg_mul, neg_neg, div_mul_cancel₀ _ hb0]
  have hμb : μ * b = μ.re • b + μ.im • (Complex.I * b) := by
    conv_lhs => rw [← Complex.re_add_im μ]
    simp only [Complex.real_smul]
    ring
  have hμ0 : μ.im ≠ 0 := fun h => by
    have h1 : (1 : ℂ) = -(μ.re • Complex.I) := by
      rw [← hP 1, ← ha, hab, hμb, h, zero_smul, add_zero, map_neg, map_smul, hP]
    simpa using congrArg Complex.re h1
  rw [hg, hGa, hGb, hab, hμb, map_neg, map_add, map_smul, map_smul]
  have h1 : G 1 + J (G Complex.I) = 0 ↔ ∀ w, G (Complex.I * w) = J (G w) := by
    refine ⟨fun h => map_I_mul_of_ne_zero hJ one_ne_zero ?_, fun h => ?_⟩
    · rw [mul_one, ← neg_eq_iff_eq_neg.2 (hJ (G Complex.I)), ← map_neg,
        ← eq_neg_of_add_eq_zero_left h]
    · have h1 := h 1
      rw [mul_one] at h1
      rw [h1, hJ, add_neg_cancel]
  rw [h1]
  refine ⟨fun h => by rw [h]; abel, fun h => map_I_mul_of_ne_zero hJ hb0 ?_⟩
  have h2 : μ.im • (G (Complex.I * b) - J (G b)) = 0 := by
    rw [smul_sub]
    rw [← neg_eq_zero, ← h]
    abel
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hμ0)

/-- The motions of the punctures of a disc that hangs at a neck. -/
theorem isMotion_endMotion {k : ℕ} {x : Fin k → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) : (endMotion x ρ).IsMotion (Finset.univ.image x) := by
  have hc (z : ℂ) := sum_bump_mem (z := z) hρ hx
  refine isMotion_ofFields (contDiff_endField hρ) (continuous_const.sub
      (continuous_finsetSum _ fun i _ => (contDiff_bump (half_pos hρ)).continuous))
    (fun z => abs_le.2 ⟨by linarith [(hc z).2], by linarith [(hc z).1]⟩) im_endField (fun z => ?_)
    (fun a ha => ?_) ?_
  · by_cases h : ∀ i, ρ ≤ ‖z - x i‖
    · exact .inl (by rw [sum_bump_eq_zero hρ h, sub_zero])
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact .inr ⟨(x i + ρ : ℝ), by rw [sum_bump_eq_zero hρ (le_norm_add_sub hρ hx), sub_zero], _,
      fun j => ⟨fderiv_endField hρ hx hi.le j, fderiv_endField hρ hx (norm_add_sub_self hρ).le j⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨ρ / 2, half_pos hρ, _, _, fun z hz => ⟨?_, endField_eq hρ hx (by linarith)⟩⟩
    rw [sum_bump_eq hρ hx (by linarith), bump_eq_one (half_pos hρ) hz, sub_self]
  · obtain ⟨R, hR⟩ := Finite.exists_le fun i => |x i| + 2 * ρ
    refine ⟨R, 0, fun z hz j => ?_, .inr rfl⟩
    rw [endField_eq_zero hρ fun i => ?_]
    · simp
    · have h1 := norm_sub_norm_le z (x i)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [hR i]

/-- The motions of the punctures of a disc, with infinity. -/
theorem isMotion_discMotion {k : ℕ} {x : Fin k → ℝ} {ρ R : ℝ} (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (hR : 0 < R) (hxR : ∀ i, |x i| + 2 * ρ < R) :
    (discMotion x ρ R).IsMotion (Finset.univ.image x) := by
  have hc (z : ℂ) := sum_bump_mem (z := z) hρ hx
  have hin {z : ℂ} (h : ‖z‖ ≤ R) : (1 - bump 0 R z) • z = 0 := by
    rw [bump_eq_one hR (by simpa using h), sub_self, zero_smul]
  have hout {z : ℂ} (h : 2 * R ≤ ‖z‖) : (1 - bump 0 R z) • z = z := by
    rw [bump_eq_zero hR (by simpa using h), sub_zero, one_smul]
  have hd : ContDiff ℝ ∞ fun z : ℂ => (1 - bump 0 R z) • z :=
    (contDiff_const.sub (contDiff_bump hR)).smul contDiff_id
  have hfar {z : ℂ} (h : R ≤ ‖z‖) (i : Fin k) : 2 * ρ ≤ ‖z - x i‖ := by
    have h1 := norm_sub_norm_le z (x i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hxR i]
  have hnear {z : ℂ} {i : Fin k} (h : ‖z - x i‖ ≤ ρ) : ‖z‖ ≤ R := by
    have h1 := norm_sub_norm_le z (x i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hxR i]
  have hb {z : ℂ} (h : ‖z‖ ≤ 2 * R) : bump 0 (2 * R) z = 1 :=
    bump_eq_one (by linarith) (by simpa using h)
  refine isMotion_ofFields (fun j => ?_) ((contDiff_bump (by linarith)).continuous.sub
      (continuous_finsetSum _ fun i _ => (contDiff_bump (half_pos hρ)).continuous))
    (fun z => abs_le.2 ⟨?_, ?_⟩) (fun j s => ?_) (fun z => ?_) (fun a ha => ?_)
    ⟨4 * R, Sum.elim 0 1, fun z hz j => ?_, .inl fun z hz => ?_⟩
  · rcases j with j | j
    · exact contDiff_endField hρ j
    · exact hd
  · linarith [(hc z).2, bump_nonneg (a := 0) (ρ := 2 * R) (z := z)]
  · linarith [(hc z).1, bump_le_one (a := 0) (ρ := 2 * R) (z := z)]
  · rcases j with j | j
    · exact im_endField j s
    · simp
  · by_cases h : ∀ i, ρ ≤ ‖z - x i‖
    · by_cases hz : ‖z‖ ≤ 2 * R
      · exact .inl (by rw [sum_bump_eq_zero hρ h, sub_zero, hb hz])
      have h2 : ‖((2 * R : ℝ) : ℂ)‖ = 2 * R := by simp [hR.le]
      have key {z : ℂ} (hz : 2 * R ≤ ‖z‖) (j : Fin k × Fin 2 ⊕ Unit) :
          fderiv ℝ (Sum.elim (endField x ρ) (fun _ z => (1 - bump 0 R z) • z) j) z =
            (Sum.elim 0 1 j : ℝ) • .id ℝ ℂ := by
        have hz : z ∈ closure (closedBall 0 (2 * R))ᶜ := by
          rw [closure_compl, interior_closedBall _ (by linarith)]
          simpa using hz
        rcases j with j | j
        · refine fderiv_eq_of_mem_closure (contDiff_endField hρ j) isClosed_closedBall.isOpen_compl
            (a := 0) (b := 0) (fun w hw => ?_) hz
          have hw : 2 * R < ‖w‖ := by simpa using hw
          rw [endField_eq_zero hρ (hfar (by linarith))]
          simp
        · refine fderiv_eq_of_mem_closure hd isClosed_closedBall.isOpen_compl
            (a := 0) (b := 0) (fun w hw => ?_) hz
          have hw : 2 * R < ‖w‖ := by simpa using hw
          rw [hout hw.le]
          simp
      refine .inr ⟨(2 * R : ℝ), ?_, _, fun j => ⟨key (not_le.1 hz).le j, key h2.ge j⟩⟩
      rw [hb h2.le, sum_bump_eq_zero hρ fun i => ?_, sub_zero]
      linarith [hfar (by linarith : R ≤ ‖((2 * R : ℝ) : ℂ)‖) i]
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine .inr ⟨(x i + ρ : ℝ), ?_, Sum.elim _ 0, Sum.rec (fun j => ⟨fderiv_endField hρ hx hi.le j,
      fderiv_endField hρ hx (norm_add_sub_self hρ).le j⟩) fun _ => ?_⟩
    · rw [sum_bump_eq_zero hρ (le_norm_add_sub hρ hx), sub_zero, hb]
      linarith [hnear (norm_add_sub_self (x := x) (i := i) hρ).le]
    · have key {z : ℂ} (hz : ‖z - x i‖ ≤ ρ) :
          fderiv ℝ (fun z : ℂ => (1 - bump 0 R z) • z) z = (0 : ℝ) • .id ℝ ℂ := by
        refine fderiv_eq_of_mem_closure hd (isOpen_ball (x := (x i : ℂ)) (ε := ρ)) (a := 0) (b := 0)
          (fun w hw => ?_) ?_
        · rw [hin (hnear (mem_ball_iff_norm.1 hw).le)]
          simp
        · rwa [closure_ball _ hρ.ne', mem_closedBall_iff_norm]
      exact ⟨key hi.le, key (norm_add_sub_self hρ).le⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨ρ / 2, half_pos hρ, Sum.elim _ 0, Sum.elim _ 0, fun z hz => ⟨?_, Sum.rec
      (endField_eq hρ hx (by linarith)) fun _ => ?_⟩⟩
    · rw [sum_bump_eq hρ hx (by linarith), bump_eq_one (half_pos hρ) hz, hb, sub_self]
      linarith [hnear (hz.trans (half_le_self hρ.le))]
    · simpa using hin (hnear (hz.trans (half_le_self hρ.le)))
  · rcases j with j | j
    · simpa using endField_eq_zero hρ (hfar (by linarith)) j
    · simpa using hout (by linarith)
  · rw [bump_eq_zero (by linarith) (by simpa using by linarith), sum_bump_eq_zero hρ, sub_zero]
    exact fun i => by linarith [hfar (by linarith : R ≤ ‖z‖) i]

/-- Motions that are the identity from the distance `R` on can be glued in within discs of the
radius `δ` in which the motions `m` are real affine. -/
theorem Motion.IsMotion.glue_of_lt {ι U : Type*} [Fintype ι] {U' : ι → Type*} {m : Motion U}
    {m' : ∀ i, Motion (U' i)} {X : Finset ℝ} {X' : ι → Finset ℝ} (h : m.IsMotion X)
    (h' : ∀ i, (m' i).IsMotion (X' i)) {x : ι → ℝ} (hx : Function.Injective x) (hX : ∀ i, x i ∈ X)
    {δ R : ℝ} (hδ : 0 < δ) (h0 : ∀ i, ∀ z : ℂ, ‖z - x i‖ < δ → m.part z = 0)
    (hXδ : ∀ i, ∀ a ∈ X, a ≠ x i → 2 * δ ≤ |a - x i|)
    (hm : ∀ i q, m.IsSmall q → ∃ b c : ℝ, 0 < c ∧
      ∀ z ∈ upperHalf, ‖z - x i‖ < δ → m.map q z = b + c * (z - x i))
    (hR : ∀ i q, (m' i).IsSmall q → ∀ z, R ≤ ‖z‖ → (m' i).map q z = z)
    (hR0 : ∀ i z, R ≤ ‖z‖ → (m' i).part z = 0) (hX' : ∀ i, ∀ a ∈ X' i, |a| ≤ R)
    {r : ι → ℝ} (s : ι → ℝ) (hr : ∀ i, 0 < r i ∧ R * r i < δ) : (m.glue m' x r s).IsMotion
      ((X \ Finset.univ.image x) ∪
        Finset.univ.biUnion fun i => (X' i).image fun a => x i + r i * a) := by
  classical
  obtain ⟨K₀, hK₀, hKX, hK0⟩ := h.support
  choose K₁ hK₁ hKX' hK1 using fun i => (h' i).support
  -- the supports, without the parts where the motions are known
  set K : Set ℂ := K₀ \ ⋃ i, ball (x i : ℂ) δ with hKdef
  have hK : IsCompact K := hK₀.diff (isOpen_iUnion fun i => isOpen_ball)
  replace hK0 (z : ℂ) (hz : z ∉ K) : m.part z = 0 := by
    by_cases h1 : z ∈ K₀
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h2 => hz ⟨h1, h2⟩)
      exact h0 i z (mem_ball_iff_norm.1 hi)
    · exact hK0 z h1
  obtain ⟨R', hRR', hR'⟩ : ∃ R' > R, ∀ i, R' * r i < δ := by
    have h1 : ∀ᶠ R' in 𝓝[>] R, ∀ i, R' * r i < δ := eventually_all.2 fun i =>
      ((by fun_prop : Continuous fun R' => R' * r i).continuousAt.eventually_lt_const
        (hr i).2).filter_mono nhdsWithin_le_nhds
    obtain ⟨R', h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨R', h3, h2⟩
  set K' : ι → Set ℂ := fun i => K₁ i ∩ closedBall 0 R with hK'def
  have hK' (i : ι) : IsCompact (K' i) ∧ (∀ z ∉ K' i, (m' i).part z = 0) ∧ (∀ z ∈ K' i, ‖z‖ < R') ∧
      ∀ a ∈ X' i, (a : ℂ) ∉ K' i ∧ |a| < R' := by
    refine ⟨(hK₁ i).inter_right isClosed_closedBall, fun z hz => ?_, fun z hz =>
      (mem_closedBall_zero_iff.1 hz.2).trans_lt hRR', fun a ha =>
        ⟨fun h1 => hKX' i a ha h1.1, (hX' i a ha).trans_lt hRR'⟩⟩
    by_cases h1 : z ∈ K₁ i
    · exact hR0 i z (not_le.1 fun h2 => hz ⟨h1, mem_closedBall_zero_iff.2 h2⟩).le
    · exact hK1 i z h1
  replace hr (i : ι) : 0 < r i ∧ R' * r i < δ := ⟨(hr i).1, hR' i⟩
  have hr0 (i : ι) : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr i).1.ne'
  have hsep {i : ι} {a : ℝ} (ha : a ∈ X) (hai : a ≠ x i) (z : ℂ) :
      2 * δ ≤ ‖z - a‖ + ‖z - x i‖ := by
    refine (hXδ i a ha hai).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, norm_sub_rev z a]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  -- the discs within which the motions `m' i` are glued in
  set D : ι → Set ℂ := fun i => ball (x i) (R' * r i) with hDr
  have hDδ {i : ι} {z : ℂ} (hz : z ∈ D i) : ‖z - x i‖ < δ := (mem_ball_iff_norm.1 hz).trans (hr i).2
  have hD : Pairwise (Function.onFun Disjoint D) := fun i j hij => disjoint_left.2 fun z hi hj => by
    linarith [hsep (hX i) (hx.ne hij) z, hDδ hi, hDδ hj]
  have hDK {i : ι} {z : ℂ} (hz : z ∈ D i) : m.part z = 0 := h0 i z (hDδ hz)
  have hdiv (z : ℂ) (i : ι) : ‖(z - x i) / r i‖ * r i = ‖z - x i‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr i).1.le,
      div_mul_cancel₀ _ (hr i).1.ne']
  have hDdiv {z : ℂ} {i : ι} : z ∈ D i ↔ ‖(z - x i) / r i‖ < R' := by
    rw [hDr, mem_ball_iff_norm, ← hdiv, mul_lt_mul_iff_left₀ (hr i).1]
  have hDR {z : ℂ} {i : ι} (hz : z ∉ D i) : R < ‖(z - x i) / r i‖ :=
    hRR'.trans_le (not_lt.1 fun h1 => hz (hDdiv.2 h1))
  have hnot {a : ℝ} (ha : a ∈ X \ Finset.univ.image x) {z : ℂ} (hz : ‖z - a‖ < δ) (i : ι) :
      z ∉ D i := fun hi => by
    have h1 : x i ≠ a := fun h1 =>
      (Finset.mem_sdiff.1 ha).2 (h1 ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    linarith [hsep (Finset.mem_sdiff.1 ha).1 h1.symm z, hDδ hi]
  have hDx {i : ι} {w : ℂ} (hw : ‖w‖ < R') : x i + r i * w ∈ D i := by
    rwa [hDdiv, add_sub_cancel_left, mul_div_cancel_left₀ _ (hr0 i)]
  -- the parts
  have hpart0 {z : ℂ} {i : ι} (hz : z ∉ D i) : (m' i).part ((z - x i) / r i) = 0 :=
    (hK' i).2.1 _ fun h1 => hz (hDdiv.2 ((hK' i).2.2.1 _ h1))
  have hpart (z : ℂ) (q : U ⊕ (Σ i, U' i) → ℝ) : (m.glue m' x r s).part z q =
      (m.part z fun j => q (.inl j)) +
        ∑ i, (m' i).part ((z - x i) / r i) fun j => s i * q (.inr ⟨i, j⟩) := by
    rw [Motion.glue, add_apply, sum_apply]
    rfl
  have hpart_in {z : ℂ} {i : ι} (hz : z ∈ D i) (q : U ⊕ (Σ i, U' i) → ℝ) :
      (m.glue m' x r s).part z q =
        (m' i).part ((z - x i) / r i) fun j => s i * q (.inr ⟨i, j⟩) := by
    rw [hpart, hDK hz, zero_apply, zero_add]
    exact Finset.sum_eq_single i
      (fun j _ hj => by rw [hpart0 (disjoint_left.1 (hD hj.symm) hz), zero_apply]) (by simp)
  have hpart_out {z : ℂ} (hz : ∀ i, z ∉ D i) (q : U ⊕ (Σ i, U' i) → ℝ) :
      (m.glue m' x r s).part z q = m.part z fun j => q (.inl j) := by
    rw [hpart, Finset.sum_eq_zero fun i _ => by rw [hpart0 (hz i), zero_apply], add_zero]
  have hsmall {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) :
      m.IsSmall fun j => q (.inl j) := fun z => by
    by_cases hz : ∃ i, z ∈ D i
    · obtain ⟨i, hi⟩ := hz
      rw [hDK hi, zero_apply, norm_zero]
      norm_num
    · exact hpart_out (not_exists.1 hz) q ▸ hq z
  have hsmall' {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) (i : ι) :
      (m' i).IsSmall fun j => s i * q (.inr ⟨i, j⟩) := fun w => by
    have hw : (x i + r i * w - x i) / r i = w := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hr0 i)]
    by_cases hz : x i + r i * w ∈ D i
    · have h1 := hpart_in hz q ▸ hq (x i + r i * w)
      rwa [hw] at h1
    · rw [← hw, hpart0 hz, zero_apply, norm_zero]
      norm_num
  -- the maps
  have hid {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) {i : ι} {z : ℂ}
      (hz : R ≤ ‖(z - x i) / r i‖) :
      x i + r i * (m' i).map (fun j => s i * q (.inr ⟨i, j⟩)) ((z - x i) / r i) = z := by
    rw [hR i _ (hsmall' hq i) _ hz, mul_div_cancel₀ _ (hr0 i), add_sub_cancel]
  have hid' {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) (i : ι) (z : ℂ)
      (hz : z ∉ D i) := hid hq (hDR hz).le
  have hbij {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) (i : ι) :=
    bijOn_coordinates (x := x i) (hr i).1 ((h' i).bijOn _ (hsmall' hq i))
  have hmap_in {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) (i : ι) :
      ∃ b c : ℝ, 0 < c ∧ ∀ z ∈ upperHalf, z ∈ D i → (m.glue m' x r s).map q z =
        b + c * (m' i).map (fun j => s i * q (.inr ⟨i, j⟩)) ((z - x i) / r i) := by
    obtain ⟨b, c, hc, h1⟩ := hm i _ (hsmall hq)
    refine ⟨b, c * r i, mul_pos hc (hr i).1, fun z hz hi => ?_⟩
    have h2 := mapsTo_inter_of_bijOn (hbij hq i) (hid' hq i) ⟨hz, hi⟩
    refine (congrArg (m.map _) (add_sum_eq hD (hid' hq) hi)).trans
      ((h1 _ ((hbij hq i).mapsTo hz) (hDδ h2)).trans ?_)
    rw [add_sub_cancel_left, Complex.ofReal_mul, mul_assoc]
  have hmap_out {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) {z : ℂ}
      (hz : ∀ i, R ≤ ‖(z - x i) / r i‖) :
      (m.glue m' x r s).map q z = m.map (fun j => q (.inl j)) z := by
    refine congrArg (m.map _) ?_
    rw [Finset.sum_eq_zero fun i _ => by rw [hid hq (hz i), sub_self], add_zero]
  have hloc_in {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) {i : ι} {z : ℂ}
      (hz : z ∈ D i) : ∃ b c : ℝ, 0 < c ∧ (m.glue m' x r s).map q =ᶠ[𝓝[upperHalf] z]
        fun w => b + c * (m' i).map (fun j => s i * q (.inr ⟨i, j⟩)) ((w - x i) / r i) := by
    obtain ⟨b, c, hc, h1⟩ := hmap_in hq i
    refine ⟨b, c, hc, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
      using h1
  have hloc_out {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) {z : ℂ}
      (hz : ∀ i, z ∉ D i) : (m.glue m' x r s).map q =ᶠ[𝓝 z] m.map fun j => q (.inl j) := by
    have h1 : ∀ᶠ w : ℂ in 𝓝 z, ∀ i, R < ‖(w - x i) / r i‖ := eventually_all.2 fun i =>
      (by fun_prop : Continuous fun w : ℂ => ‖(w - x i) / r i‖).continuousAt.eventually_const_lt
        (hDR (hz i))
    filter_upwards [h1] with w hw using hmap_out hq fun i => (hw i).le
  have hderiv {q : U ⊕ (Σ i, U' i) → ℝ} (hq : (m.glue m' x r s).IsSmall q) {i : ι} {z : ℂ}
      (hzu : z ∈ upperHalf) (hz : z ∈ D i) : ∃ c : ℝ, 0 < c ∧
        fderivWithin ℝ ((m.glue m' x r s).map q) upperHalf z = c • fderivWithin ℝ
          ((m' i).map fun j => s i * q (.inr ⟨i, j⟩)) upperHalf ((z - x i) / r i) := by
    obtain ⟨b, c, hc, h1⟩ := hloc_in hq hz
    refine ⟨c / r i, div_pos hc (hr i).1, ?_⟩
    rw [h1.fderivWithin_eq_of_mem hzu]
    exact (hasFDerivWithinAt_coordinates (hr i).1 (((h' i).contDiffOn _ (hsmall' hq i) _
      (mapsTo_upperHalf_div (hr i).1 hzu)).differentiableWithinAt (by simp))).fderivWithin
        (uniqueDiffOn_upperHalf z hzu)
  -- the parameters and the points at which the given motions are taken
  have hpar (i : ι) : Continuous fun a : (U ⊕ (Σ i, U' i) → ℝ) × ℂ =>
      ((fun j => s i * a.1 (.inr ⟨i, j⟩) : U' i → ℝ), (a.2 - x i) / r i) := by
    fun_prop
  have hpar' (i : ι) : MapsTo (fun a : (U ⊕ (Σ i, U' i) → ℝ) × ℂ =>
      ((fun j => s i * a.1 (.inr ⟨i, j⟩) : U' i → ℝ), (a.2 - x i) / r i))
      ({q | (m.glue m' x r s).IsSmall q} ×ˢ upperHalf) ({q | (m' i).IsSmall q} ×ˢ upperHalf) :=
    fun a ha => ⟨hsmall' ha.1 i, mapsTo_upperHalf_div (hr i).1 ha.2⟩
  have hin : ContinuousOn (fun a : (U ⊕ (Σ i, U' i) → ℝ) × ℂ => ((fun j => a.1 (.inl j) : U → ℝ),
      a.2 + ∑ i, (x i + r i * (m' i).map (fun j => s i * a.1 (.inr ⟨i, j⟩)) ((a.2 - x i) / r i) -
        a.2))) ({q | (m.glue m' x r s).IsSmall q} ×ˢ upperHalf) :=
    (by fun_prop : Continuous fun a : (U ⊕ (Σ i, U' i) → ℝ) × ℂ =>
      (fun j => a.1 (.inl j) : U → ℝ)).continuousOn.prodMk
        (continuousOn_snd.add (continuousOn_finsetSum _ fun i _ => (continuousOn_const.add
          (continuousOn_const.mul ((h' i).continuousOn_map.comp (hpar i).continuousOn
            (hpar' i)))).sub continuousOn_snd))
  have hin' : MapsTo (fun a : (U ⊕ (Σ i, U' i) → ℝ) × ℂ => ((fun j => a.1 (.inl j) : U → ℝ),
      a.2 + ∑ i, (x i + r i * (m' i).map (fun j => s i * a.1 (.inr ⟨i, j⟩)) ((a.2 - x i) / r i) -
        a.2))) ({q | (m.glue m' x r s).IsSmall q} ×ˢ upperHalf) ({q | m.IsSmall q} ×ˢ upperHalf) :=
    fun a ha => ⟨hsmall ha.1, (bijOn_add_sum hD (hid' ha.1) (hbij ha.1)).mapsTo ha.2⟩
  refine ⟨?_, h.continuousOn_map.comp hin hin', ?_,
    ⟨K ∪ ⋃ i, (fun w => x i + r i * w) '' K' i, ?_, fun a ha => ?_, fun z hz => ?_⟩,
    fun z => ?_, fun q hq => ?_, fun q hq z hz => ?_, fun q hq z hz => ?_, fun q hq t => ?_,
    fun q hq z hz => ?_, fun a ha => ?_, ?_⟩
  · refine ((ContinuousLinearMap.precomp _ _).continuous.comp h.continuous_part).add
      (continuous_finsetSum _ fun i _ => (ContinuousLinearMap.precomp _ _).continuous.comp
        ((h' i).continuous_part.comp (by fun_prop)))
  · have hid : ContinuousOn (fun _ => ContinuousLinearMap.id ℝ ℂ)
        ({q | (m.glue m' x r s).IsSmall q} ×ˢ upperHalf) := continuousOn_const
    refine ((h.continuousOn_fderivWithin.comp hin hin').clm_comp (hid.add
      (continuousOn_finsetSum Finset.univ fun i _ => (((h' i).continuousOn_fderivWithin.comp
        (hpar i).continuousOn (hpar' i)).const_smul (r i / r i)).sub hid))).congr fun a ha => ?_
    have h1 : HasFDerivWithinAt (fun z => z + ∑ i, (x i + r i *
        (m' i).map (fun j => s i * a.1 (.inr ⟨i, j⟩)) ((z - x i) / r i) - z)) _ upperHalf a.2 :=
      (hasFDerivWithinAt_id a.2 upperHalf).add (.fun_sum fun i _ =>
        (hasFDerivWithinAt_coordinates (hr i).1 (((h' i).contDiffOn _ (hsmall' ha.1 i) _
          (hpar' i ha).2).differentiableWithinAt (by simp))).sub
            (hasFDerivWithinAt_id a.2 upperHalf))
    exact (((h.contDiffOn _ (hsmall ha.1) _ (hin' ha).2).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp a.2 h1 (bijOn_add_sum hD (hid' ha.1)
        (hbij ha.1)).mapsTo).fderivWithin (uniqueDiffOn_upperHalf a.2 ha.2)
  · exact hK.union (isCompact_iUnion fun i => (hK' i).1.image (by fun_prop))
  · intro hmem
    rcases Finset.mem_union.1 ha with ha | ha
    · rcases hmem with h1 | h1
      · exact hKX a (Finset.mem_sdiff.1 ha).1 h1.1
      · obtain ⟨i, w, hw, h2⟩ := mem_iUnion.1 h1
        exact hnot ha (by rwa [sub_self, norm_zero]) i
          (mem_of_eq_of_mem h2.symm (hDx ((hK' i).2.2.1 w hw)))
    · obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 h1
      have hai : ((x i + r i * a' : ℝ) : ℂ) ∈ D i := by
        simpa using hDx (w := a') (by simpa using ((hK' i).2.2.2 a' ha').2)
      rcases hmem with h1 | h1
      · exact h1.2 (mem_iUnion.2 ⟨i, mem_ball_iff_norm.2 (hDδ hai)⟩)
      · obtain ⟨j, w, hw, h2⟩ := mem_iUnion.1 h1
        have hj : j = i := by
          by_contra hj
          exact disjoint_left.1 (hD hj) (hDx ((hK' j).2.2.1 w hw)) (mem_of_eq_of_mem h2 hai)
        subst hj
        refine ((hK' j).2.2.2 a' ha').1 (mem_of_eq_of_mem ?_ hw)
        simpa [hr0 j] using h2.symm
  · ext1 q
    rw [hpart, hK0 z fun h1 => hz (.inl h1), zero_apply, zero_add, zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hK' i).2.1 _ fun h1 => hz (.inr (mem_iUnion.2 ⟨i, _, h1, ?_⟩)), zero_apply]
    simp [mul_div_cancel₀ _ (hr0 i)]
  · have h1 (i : ι) : (m' i).map (fun j => s i * (0 : U ⊕ (Σ i, U' i) → ℝ) (.inr ⟨i, j⟩))
        ((z - x i) / r i) = (z - x i) / r i :=
      (congrArg (fun q' => (m' i).map q' _) (funext fun j => mul_zero _)).trans ((h' i).map_zero _)
    refine (congrArg (m.map _) ?_).trans (h.map_zero z)
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
    rw [h1, mul_div_cancel₀ _ (hr0 i), add_sub_cancel, sub_self]
  · exact (h.bijOn _ (hsmall hq)).comp (bijOn_add_sum hD (hid' hq) (hbij hq))
  · by_cases h1 : ∃ i, z ∈ D i
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨b, c, hc, h1⟩ := hloc_in hq hi
      exact (contDiffOn_coordinates (hr i).1 ((h' i).contDiffOn _ (hsmall' hq i)) z
        hz).congr_of_eventuallyEq_of_mem h1 hz
    · exact (h.contDiffOn _ (hsmall hq) z hz).congr_of_eventuallyEq_of_mem
        ((hloc_out hq (not_exists.1 h1)).filter_mono nhdsWithin_le_nhds) hz
  · by_cases h1 : ∃ i, z ∈ D i
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨c, hc, h1⟩ := hderiv hq hz hi
      rw [h1]
      exact (smul_right_injective _ hc.ne').comp ((h' i).injective_fderivWithin _ (hsmall' hq i) _
        (mapsTo_upperHalf_div (hr i).1 hz))
    · rw [((hloc_out hq (not_exists.1 h1)).filter_mono
        nhdsWithin_le_nhds).fderivWithin_eq_of_mem hz]
      exact h.injective_fderivWithin _ (hsmall hq) z hz
  · have h1 (i : ι) : ((m' i).map (fun j => s i * q (.inr ⟨i, j⟩)) ((t - x i) / r i)).im = 0 := by
      simpa using (h' i).im_eq_zero _ (hsmall' hq i) ((t - x i) / r i)
    have h2 : (t + ∑ i, (x i +
        r i * (m' i).map (fun j => s i * q (.inr ⟨i, j⟩)) ((t - x i) / r i) - t) : ℂ).im = 0 := by
      simp [h1]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, (u : ℂ) = _ := CanLift.prf _ h2
    exact (congrArg (fun w => (m.map _ w).im) hu.symm).trans (h.im_eq_zero _ (hsmall hq) u)
  · by_cases h1 : ∃ i, z ∈ D i
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨c, hc, h1⟩ := hderiv hq hz hi
      rw [hpart_in hi, ← (h' i).slope_eq _ (hsmall' hq i) _ (mapsTo_upperHalf_div (hr i).1 hz),
        slope, slope, h1, smul_apply, smul_apply, Complex.real_smul,
        Complex.real_smul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
    · rw [hpart_out (not_exists.1 h1), ← h.slope_eq _ (hsmall hq) z hz, slope, slope,
        ((hloc_out hq (not_exists.1 h1)).filter_mono nhdsWithin_le_nhds).fderivWithin_eq_of_mem hz]
  · rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨ρ, hρ, h2⟩ := h.affine a (Finset.mem_sdiff.1 ha).1
      refine ⟨min ρ (δ / 2), lt_min hρ (half_pos hδ), fun q hq => ?_⟩
      obtain ⟨b, c, hc, h1⟩ := h2 _ (hsmall hq)
      refine ⟨b, c, hc, fun z hz hza => ?_⟩
      obtain ⟨h3, h4⟩ := le_min_iff.1 hza
      exact (hmap_out hq fun i => (hDR (hnot ha (by linarith) i)).le).trans (h1 z hz h3)
    · obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨ρ, hρ, h2⟩ := (h' i).affine a' ha'
      have h3 : 0 < R' - |a'| := sub_pos.2 ((hK' i).2.2.2 a' ha').2
      refine ⟨r i * min ρ ((R' - |a'|) / 2), mul_pos (hr i).1 (lt_min hρ (half_pos h3)),
        fun q hq => ?_⟩
      obtain ⟨b, c, hc, h4⟩ := hmap_in hq i
      obtain ⟨b', c', hc', h5⟩ := h2 _ (hsmall' hq i)
      refine ⟨b + c * b', c * c' / r i, div_pos (mul_pos hc hc') (hr i).1, fun z hz hza => ?_⟩
      have h6 : (z - x i) / r i - a' = (z - (x i + r i * a' : ℝ)) / r i := by
        have := hr0 i
        push_cast
        field_simp
        ring
      have h7 : ‖(z - x i) / r i - a'‖ ≤ min ρ ((R' - |a'|) / 2) := by
        rw [h6, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr i).1.le]
        exact (div_le_iff₀' (hr i).1).2 hza
      have h8 : z ∈ D i := by
        have h9 := norm_sub_norm_le ((z - x i) / r i) a'
        rw [Complex.norm_real, Real.norm_eq_abs] at h9
        exact hDdiv.2 (by linarith [h7.trans (min_le_right _ _)])
      rw [h4 z hz h8, h5 _ (mapsTo_upperHalf_div (hr i).1 hz) (h7.trans (min_le_left _ _)), h6]
      push_cast
      ring
  · obtain ⟨C, hC⟩ := h.affine_top
    obtain ⟨C', hC'⟩ := Finite.exists_le fun i => |x i| + δ
    refine ⟨max C C', fun q hq => ?_⟩
    obtain ⟨c, hc, h1⟩ := hC _ (hsmall hq)
    refine ⟨c, hc, fun z hz hzC => (hmap_out hq fun i => (hDR fun hi => ?_).le).trans
      (h1 z hz ((le_max_left _ _).trans hzC))⟩
    have h2 := norm_sub_norm_le z (x i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [hDδ hi, hC' i, (le_max_right C C').trans hzC]

/-- Motions that are the identity far out can be glued in at small scales. -/
theorem Motion.IsMotion.glue {ι U : Type*} [Fintype ι] {U' : ι → Type*} {m : Motion U}
    {m' : ∀ i, Motion (U' i)} {X : Finset ℝ} {X' : ι → Finset ℝ} (h : m.IsMotion X)
    (h' : ∀ i, (m' i).IsMotion (X' i)) {x : ι → ℝ} (hx : Function.Injective x) (hX : ∀ i, x i ∈ X)
    {R : ℝ} (hR : ∀ i q, (m' i).IsSmall q → ∀ z, R ≤ ‖z‖ → (m' i).map q z = z) :
    ∃ r₀ > 0, ∀ r s : ι → ℝ, (∀ i, 0 < r i ∧ r i < r₀) → (m.glue m' x r s).IsMotion
      ((X \ Finset.univ.image x) ∪
        Finset.univ.biUnion fun i => (X' i).image fun a => x i + r i * a) := by
  obtain ⟨δ, hδ, K, hK, hK0, hm⟩ := h.exists_scale
  obtain ⟨R', hR', hRR', K', hK'⟩ := Motion.IsMotion.exists_radius h' R
  refine ⟨δ / R', div_pos hδ hR', fun r s hr => h.glue_of_lt h' hx hX hδ
    (fun i z hz => hK0 z fun h1 => ((hm _ (hX i)).1 z h1).not_gt hz)
    (fun i a ha hai => (hm _ (hX i)).2.1 a ha hai) (fun i q hq => ?_)
    (fun i q hq z hz => hR i q hq z (hRR'.le.trans hz))
    (fun i z hz => (hK' i).2.1 z fun h1 => ((hK' i).2.2.1 z h1).not_ge hz)
    (fun i a ha => ((hK' i).2.2.2 a ha).2.le) s fun i => ⟨(hr i).1, (lt_div_iff₀' hR').1 (hr i).2⟩⟩
  obtain ⟨b, c, hc, h1⟩ := (hm _ (hX i)).2.2 q hq
  exact ⟨b, c, hc, fun z hz h2 => h1 z hz h2.le⟩

end KnotContact.Gluing
