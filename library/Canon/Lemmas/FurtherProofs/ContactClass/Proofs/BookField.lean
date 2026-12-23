/-
The contact field of the imaginary part of a book function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.ContactCovector
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms

/-!
# The contact field of the book function

Let `F` be the smooth function with the angle of an open book and `α` a contact form adapted to the
book that does not change under rotations near the binding.  Along the contact field of `Im F` the
real part of `F` falls, except on the pages `F = 1` and `F = -1`.

## Main results

* `ContactClass.norm_bookFunction_le`: the book function takes values in the unit disc.
* `ContactClass.re_dC_bookFunction_neg`: the real part falls.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3 FarFloer.Contact
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {m : M → ℝ} {e : (x : M) → TangentSpace (𝓡 3) x}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- The book function takes values in the unit disc. -/
theorem norm_bookFunction_le (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (x : M) :
    ‖bookFunction π T x‖ ≤ 1 := by
  by_cases hx : x ∈ T.closedTube
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
    rw [mem_closedBall_zero_iff] at hp
    rcases eq_or_ne p.2 0 with hw | hw
    · simp [bookFunction_apply, hw, radialMap]
    · have hn : 0 < ‖p.2‖ := norm_pos_iff.2 hw
      rw [bookFunction_apply, radialMap, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hn.ne',
        Real.norm_of_nonneg (radialWeight_pos hn).le]
      exact (radialWeight_mono hp).trans (radialWeight_of_one_le le_rfl).le
  · rw [bookFunction_of_notMem hπ hx, (hB.1 x fun hb => hx ?_).2.1]
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨j, (s, 0), ⟨mem_univ _, by simp⟩, T.core j s⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a multiple of a complex function. -/
theorem dC_const_mul {F : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (u : ℂ) (x : M)
    (v : TangentSpace (𝓡 3) x) : dC (fun y => u * F y) x v = u * dC F x v := by
  have h := mfderiv_comp_apply x ((ContinuousLinearMap.mul ℝ ℂ u).differentiableAt
    (x := F x)).mdifferentiableAt (hF.mdifferentiable (by simp) x) v
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

/-- **The real part of the book function falls** along the contact field of its imaginary part,
except where the function is `1` or `-1`. -/
theorem re_dC_bookFunction_neg [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    {u : ℂ} (hu : ‖u‖ = 1) (he : IsContactField α (fun y => (u * bookFunction π T y).im) m e)
    {x : M} (h1 : u * bookFunction π T x ≠ 1) (h2 : u * bookFunction π T x ≠ -1) :
    (dC (fun y => u * bookFunction π T y) x (e x)).re < 0 := by
  have hsm := fun x hx => (hB.1 x hx).1
  have hF := contMDiff_bookFunction hsm hπ
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => u * bookFunction π T y :=
    ((ContinuousLinearMap.mul ℝ ℂ) u).contMDiff.comp hF
  have hvol : ∀ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x → 0 < contactVolume α x (frame b) := fun b hb =>
    (isContactForm_iff.1 hα).2 x b hb
  have hunit : ‖bookFunction π T x‖ = 1 → (u * bookFunction π T x).im ≠ 0 := fun hn h0 => by
    have h3 : (u * bookFunction π T x).re ^ 2 = 1 := by
      have := Complex.sq_norm (u * bookFunction π T x)
      rw [norm_mul, hu, hn, Complex.normSq_apply, h0] at this
      linarith
    rcases sq_eq_one_iff.1 h3 with h | h
    · exact h1 (Complex.ext h h0)
    · exact h2 (Complex.ext h (by simpa using h0))
  have hone : conj u * u = 1 := by
    rw [Complex.conj_mul', hu]
    norm_num
  by_cases hx : x ∈ T.closedTube
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
    rw [mem_closedBall_zero_iff] at hp
    rcases eq_or_ne p.2 0 with hw | hw
    · obtain ⟨b, hb, hbe⟩ := exists_tube_frame hT i p one_ne_zero
      have hd : ∀ v, dC (bookFunction π T) (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) =
          v.2 := fun v => by
        refine (mfderiv_bookFunction_apply hsm hπ i p v).trans ?_
        rw [hw, fderiv_radialMap_zero]
        rfl
      have e0 := congrFun hbe 0
      have d0 : dC (bookFunction π T) (T i p) (frame b 0) = 0 := by rw [e0]; exact hd _
      have d1 : dC (bookFunction π T) (T i p) (frame b 1) = 1 := by
        rw [congrFun hbe 1]; exact hd _
      have d2 : dC (bookFunction π T) (T i p) (frame b 2) = Complex.I := by
        rw [congrFun hbe 2]; exact (hd _).trans (mul_one _)
      have h0 : bookFunction π T (T i p) = 0 := by
        rw [bookFunction_apply, hw, radialMap_of_le (by norm_num)]
      have h3 : (conj u * (u * Complex.I)).im = 1 := by
        rw [← mul_assoc, hone, one_mul, Complex.I_im]
      have h4 : 0 < α (T i p) ![frame b 0] := by rw [e0]; exact hpos i p hp
      have key := he.re_dC_mul_contactVolume hG b
      simp only [dC_const_mul hF, d0, d1, d2, h0, mul_zero, mul_one, map_zero, zero_mul,
        Complex.zero_im, h3, sub_zero, add_zero, zero_sub] at key
      rw [dC_const_mul hF]
      nlinarith [hvol b hb]
    · obtain ⟨b, hb, hbe, hd, d0, ⟨a, ha, ha', d1⟩, d2⟩ := exists_tube_frame_page hB hα' hT hπ i hw
      set c := radialWeight ‖p.2‖ / ‖p.2‖ with hc
      have hn : 0 < ‖p.2‖ := norm_pos_iff.2 hw
      have hcpos : 0 < c := div_pos (radialWeight_pos hn) hn
      have hF0 : bookFunction π T (T i p) = c • p.2 := bookFunction_apply i p
      have h3 : (u * (Complex.I * c • p.2)).re = -(u * c • p.2).im := by
        rw [mul_left_comm]
        simp
      have h4 : (conj (u * a • p.2) * (u * (Complex.I * c • p.2))).im = a * c * ‖p.2‖ ^ 2 := by
        rw [show conj (u * a • p.2) * (u * (Complex.I * c • p.2)) =
          (conj u * u) * (conj p.2 * p.2) * (a * c) * Complex.I by
            simp only [map_mul, Complex.real_smul, Complex.conj_ofReal]; ring, hone,
          Complex.conj_mul']
        simp only [one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
          Complex.I_im]
        ring
      have h5 : Manifold.extDeriv (𝓡 3) α (T i p) ![frame b 0, frame b 2] = 0 := by
        rw [congrFun hbe 0, congrFun hbe 2]
        exact hrot i p hp
      have h6 : 0 < α (T i p) ![frame b 0] := by
        rw [congrFun hbe 0]
        exact hpos i p hp
      have key := he.re_dC_mul_contactVolume hG b
      simp only [dC_const_mul hF, d0, d1, d2, hF0, show radialMap p.2 = c • p.2 from rfl, h3, h4,
        h5, mul_zero, map_zero, zero_mul, Complex.zero_im, Complex.zero_re, sub_zero, add_zero,
        zero_add] at key
      rw [dC_const_mul hF]
      have h7 : 0 < (u * c • p.2).im ^ 2 *
          Manifold.extDeriv (𝓡 3) α (T i p) ![frame b 0, frame b 1] +
            α (T i p) ![frame b 0] * (a * c * ‖p.2‖ ^ 2) := by
        rcases hp.lt_or_eq with hp | hp
        · have := ha' hp
          positivity
        · have h8 : (u * c • p.2).im ≠ 0 := by
            rw [← hF0]
            refine hunit ?_
            rw [bookFunction_apply, radialMap, hp, radialWeight_of_one_le le_rfl, div_one,
              one_smul, hp]
          positivity
      nlinarith [hvol b hb]
  · have hxL : x ∉ ⋃ i, range (L i) := fun hb => hx (by
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨j, (s, 0), ⟨mem_univ _, by simp⟩, T.core j s⟩)
    have hFπ : bookFunction π T =ᶠ[𝓝 x] π := by
      filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact bookFunction_of_notMem hπ hy
    have hd : ∀ v, dC (bookFunction π T) x v = dC π x v := fun v =>
      congrArg (fun A : Space3 →L[ℝ] ℂ => A v) hFπ.mfderiv_eq
    obtain ⟨b, hb, d0, d1, ⟨r, hr, d2⟩, h3⟩ := exists_page_frame hB hα' hxL
    have h4 : (u * (r * (Complex.I * π x))).re = -(r * (u * π x).im) := by
      rw [mul_left_comm, mul_left_comm u, Complex.re_ofReal_mul]
      simp
      ring
    have key := he.re_dC_mul_contactVolume hG b
    simp only [dC_const_mul hF, hd, d0, d1, d2, hFπ.self_of_nhds, h4, mul_zero, map_zero, zero_mul,
      Complex.zero_im, Complex.zero_re, sub_zero, add_zero, zero_add] at key
    rw [dC_const_mul hF, hd]
    have h5 : (u * π x).im ≠ 0 := by
      rw [← hFπ.self_of_nhds]
      exact hunit (by rw [hFπ.self_of_nhds, (hB.1 x hxL).2.1])
    have h6 : 0 < r * (u * π x).im ^ 2 * Manifold.extDeriv (𝓡 3) α x ![frame b 0, frame b 1] := by
      positivity
    nlinarith [hvol b hb]

end ContactClass
