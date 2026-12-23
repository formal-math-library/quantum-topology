/-
Fields that move a set forward before and after a half twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistDeriv
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Across
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.TimeField
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedBook

/-!
# Forward fields and half twists

In a twist box the direction of the time moves the real axis forward, before and after the half
twist.  So a field that moves a set forward for the old open book can be changed in the box to one
that moves it forward for both open books.

## Main definitions

* `ContactClass.bookAngle τ F`: the angle of the complex function `F`, turned by `τ`.
* `ContactClass.forwardVectors o B π φ x`: the vectors that move a set with the phase `φ` forward.

## Main results

* `ContactClass.IsForward.exists_twist`: the field for both open books.
-/

open Set Function Filter Topology Module ContactOpenBook
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The angle of the complex function `F`, turned by `τ`. -/
def bookAngle (τ : ℝ) (F : M → ℂ) (x : M) : ℂ :=
  Complex.exp (τ * Complex.I) * (F x / (‖F x‖ : ℂ))

/-- The vectors at `x` that move a set with the phase `φ` forward. -/
def forwardVectors [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (B : Set M)
    (π : M → ℂ) (φ : M → ℝ) (x : M) : Set (TangentSpace (𝓡 3) x) :=
  {y | (x ∉ B → (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x y) <
    (conj (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x y)).im) ∧
    (x ∈ B → IsBindingVector o π x y)}

/-- The vectors that move a set forward make a convex set. -/
theorem convex_forwardVectors [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (B : Set M)
    (π : M → ℂ) (φ : M → ℝ) (x : M) : Convex ℝ (forwardVectors o B π φ x) := by
  intro y hy y' hy' a b ha hb hab
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · let d : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x).toLinearMap
    let D : TangentSpace (𝓡 3) x →ₗ[ℝ] ℂ := (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x).toLinearMap
    let l : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ :=
      Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (conj (π x)) ∘ₗ D - d
    exact sub_pos.1 (convex_halfSpace_gt l.isLinear 0 (sub_pos.2 (hy.1 hx)) (sub_pos.2 (hy'.1 hx))
      ha hb hab)
  · obtain ⟨c, hc, rfl⟩ := (hy.2 hx).exists_eq_smul (hy'.2 hx)
    rw [smul_smul, ← add_smul]
    refine (hy.2 hx).smul ?_
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [hab, zero_add, one_mul]
      exact hc
    · positivity

/-- The angle of a function moves like the function. -/
theorem im_conj_bookAngle {F : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (τ : ℝ) {x : M}
    (hx : F x ≠ 0) (y : TangentSpace (𝓡 3) x) :
    (conj (bookAngle τ F x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookAngle τ F) x y)).im =
      (conj (F x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x y)).im / ‖F x‖ ^ 2 := by
  let e : ℂ := Complex.exp (τ * Complex.I)
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => F y / (‖F y‖ : ℂ)) x :=
    ((contDiffAt_unit hx).differentiableAt (by simp)).mdifferentiableAt.comp x
      ((hF x).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp_apply x
    (ContinuousLinearMap.mul ℝ ℂ e).differentiableAt.mdifferentiableAt h1 y
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
  rw [← im_conj_unit_mfderiv hF hx]
  have h3 : conj e * e = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    simp
  have h4 : ∀ u d : ℂ, (conj (e * u) * (e * d)).im = (conj u * d).im := fun u d => by
    rw [map_mul, mul_mul_mul_comm, h3, one_mul]
  exact (congrArg (fun z : ℂ => (conj (bookAngle τ F x) * z).im) h2).trans (h4 _ _)

/-- The function turned by `τ` is a coordinate across its zeros. -/
theorem isAcross_bookAngle {F : M → ℂ} {x : M} (hF : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ F x)
    (hx : F x = 0) (hd : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x)) (τ : ℝ) :
    IsAcross (bookAngle τ F) (fun y => Complex.exp (τ * Complex.I) * F y) x ∧
      ∀ y : TangentSpace (𝓡 3) x, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
        (fun y => Complex.exp (τ * Complex.I) * F y) x y) =
          Complex.exp (τ * Complex.I) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x y) := by
  have h0 := Complex.exp_ne_zero (τ * Complex.I)
  have h1 : ∀ y : TangentSpace (𝓡 3) x, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
      (fun y => Complex.exp (τ * Complex.I) * F y) x y) =
        Complex.exp (τ * Complex.I) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x y) := fun y => by
    have h2 := mfderiv_comp_apply x (ContinuousLinearMap.mul ℝ ℂ
      (Complex.exp (τ * Complex.I))).differentiableAt.mdifferentiableAt
        (hF.mdifferentiableAt (by simp)) y
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
    exact h2
  have h2 := (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (τ * Complex.I))).contDiff (n := ∞)
  refine ⟨⟨h2.contMDiff.contMDiffAt.comp x hF, by rw [hx, mul_zero], fun z => ?_,
    Eventually.of_forall fun y => ?_⟩, h1⟩
  · let z' : ℂ := z
    obtain ⟨y, hy⟩ := hd ((Complex.exp (τ * Complex.I))⁻¹ * z')
    exact ⟨y, (h1 y).trans ((congrArg (fun u : ℂ => Complex.exp (τ * Complex.I) * u) hy).trans
      (mul_inv_cancel_left₀ h0 z'))⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, bookAngle]
    rcases eq_or_ne (F y) 0 with h | h
    · simp [h]
    · have h2 : (‖F y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      field_simp

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {s : M → ℂ}
  {Φ : ℝ × ℂ → M} {ε : ℝ} {χ a : ℝ → ℝ} {φ : M → ℝ} {Γ : Set M} {τ : ℝ}

namespace HalfTwist

/-- Before the half twist the direction of the time moves the real axis forward. -/
theorem IsTwistBox.mem_forwardVectors (hΦ : IsTwistBox o s Φ ε) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    {r : ℝ} (hr : ((0 : ℝ), (r : ℂ)) ∈ box ε) (hφ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (Φ (0, r)) = 0) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ ((0 : ℝ), (r : ℂ)) ((1 : ℝ), (0 : ℂ)) :
      TangentSpace (𝓡 3) (Φ (0, r))) ∈
      forwardVectors o {x | s x = 0} (bookAngle τ s) φ (Φ (0, r)) := by
  have hd := hΦ.dC_eq hs (a := fun _ => 0) (χ := fun _ => 0) (c := 0)
    (fun q hq => (hΦ.apply_eq q hq).trans (by simp [twistModel])) hr
    (by rw [zero_smul]; exact hasFDerivAt_const _ _) (hasDerivAt_const _ _)
  have hsv : s (Φ (0, r)) = ((r ^ 2 - 1 : ℝ) : ℂ) := by
    rw [hΦ.apply_eq _ hr]
    simp
  have hd' : ∀ q : ℝ × ℂ, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (Φ (0, r))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ ((0 : ℝ), (r : ℂ)) q)) =
        q.1 * (Complex.I * ((r ^ 2 - 1 : ℝ) : ℂ)) + 2 * r * q.2 := fun q => by
    refine (hd q).trans ?_
    simp [twistVelocity]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hx' : s (Φ (0, r)) ≠ 0 := hx
    rw [im_conj_bookAngle hs τ hx', hφ]
    have h1 := hd' (1, 0)
    rw [hsv] at hx'
    have h2 := Complex.ofReal_ne_zero.1 hx'
    rw [h1, hsv]
    have h3 : (conj ((r ^ 2 - 1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * (Complex.I * ((r ^ 2 - 1 : ℝ) : ℂ)) +
        2 * r * 0)).im = (r ^ 2 - 1) ^ 2 := by
      rw [Complex.conj_ofReal]
      simp [-Complex.ofReal_sub, -Complex.ofReal_pow]
      ring
    have h4 : (0 : ℝ) < (r ^ 2 - 1) ^ 2 / ‖((r ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real]
      positivity
    exact lt_of_lt_of_eq h4 (congrArg (· / ‖((r ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2) h3.symm)
  · have hx' : s (Φ (0, r)) = 0 := hx
    have hr2 : r ^ 2 - 1 = 0 := Complex.ofReal_eq_zero.1 (hsv.symm.trans hx')
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by simp [h] at hr2
    let e : ℂ := Complex.exp (τ * Complex.I)
    have he : e ≠ 0 := Complex.exp_ne_zero _
    let w : ℂ := (e * (2 * r))⁻¹
    have hw : w ≠ 0 := inv_ne_zero (mul_ne_zero he (mul_ne_zero two_ne_zero hr0))
    have hew : e * (2 * r * w) = 1 := by
      rw [← mul_assoc]
      exact mul_inv_cancel₀ (mul_ne_zero he (mul_ne_zero two_ne_zero hr0))
    have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (Φ (0, r))) := fun z => by
      let z' : ℂ := z
      refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ ((0 : ℝ), (r : ℂ)) ((0 : ℝ), (2 * r : ℂ)⁻¹ * z'),
        (hd' _).trans ?_⟩
      rw [Complex.ofReal_zero, zero_mul, zero_add]
      exact mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero hr0) z'
    obtain ⟨hf, hfd⟩ := isAcross_bookAngle (hs _) hx' hsurj τ
    refine ⟨_, hf, (hfd _).trans ?_, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ ((0 : ℝ), (r : ℂ)) ((0 : ℝ), w),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ ((0 : ℝ), (r : ℂ)) ((0 : ℝ), w * Complex.I), (hfd _).trans ?_,
      (hfd _).trans ?_, isPositiveTriple_of_preservesAt (hΦ.preservesAt _ hr) ?_⟩
    · rw [hd' (1, 0), hr2]
      simp
    · rw [hd' (0, w)]
      simpa using hew
    · rw [hd' (0, w * Complex.I), Complex.ofReal_zero, zero_mul, zero_add]
      linear_combination Complex.I * hew
    · have h1 : Manifold3.realComplexBasis.det ![(1, 0), (0, w), (0, w * Complex.I)] =
          Complex.normSq w := by
        rw [Basis.det_apply, Matrix.det_fin_three]
        simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
          Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
          Complex.normSq_apply]
      rw [h1]
      exact Complex.normSq_pos.2 hw

/-- After the half twist the direction of the time moves the real axis forward. -/
theorem IsTwistBox.mem_forwardVectors_twist [T2Space M] (hΦ : IsTwistBox o s Φ ε)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) (h : IsTwist m ε χ a) (hm : Odd m) (ha : a 0 = m * Real.pi)
    {r : ℝ} (hr : ((0 : ℝ), (r : ℂ)) ∈ box ε) (hφ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (Φ (0, r)) = 0) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ ((0 : ℝ), (r : ℂ)) ((1 : ℝ), (0 : ℂ)) :
      TangentSpace (𝓡 3) (Φ (0, r))) ∈ forwardVectors o {x | twist χ a s Φ ε x = 0}
        (bookAngle τ (twist χ a s Φ ε)) φ (Φ (0, r)) := by
  have hF := hΦ.contMDiff_twist hs h
  obtain ⟨l, hl, hl'⟩ := h.exists_twistModel_eq hm ha r
  have hFx := hΦ.twist_apply χ a hr
  obtain ⟨c, -, -, -, -, hχ⟩ := h.exists_hasFDerivAt_cutoff ((r : ℂ) ^ 2 - 1)
  have hd := hΦ.dC_eq hF (fun q hq => hΦ.twist_apply χ a hq) hr hχ
    (h.contDiff_angle.differentiable (by simp) 0).hasDerivAt (1, 0)
  have hexp : Complex.exp (a 0 * Complex.I) = -1 := by
    obtain ⟨k, rfl⟩ := hm
    rw [ha, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  have ha' : 0 ≤ deriv a 0 := h.monotone_angle.deriv_nonneg
  have hX := h.cutoff_nonneg ‖(r : ℂ) ^ 2 - 1‖
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hx' : twist χ a s Φ ε (Φ (0, r)) ≠ 0 := hx
    have h1 : (r : ℂ) ^ 2 - 1 + χ ‖(r : ℂ) ^ 2 - 1‖ * 2 = l := by
      rw [← hl', twistModel, hexp]
      simp
      norm_num
    have h2 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (twist χ a s Φ ε) (Φ (0, r))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ ((0 : ℝ), (r : ℂ)) ((1 : ℝ), (0 : ℂ)))) =
          ((l + χ ‖(r : ℂ) ^ 2 - 1‖ * deriv a 0 : ℝ) : ℂ) * Complex.I := by
      refine hd.trans ?_
      rw [hexp, twistVelocity]
      push_cast
      simp only [zero_mul, Complex.exp_zero, one_mul, mul_zero, add_zero, Complex.zero_re,
        Complex.ofReal_zero]
      linear_combination Complex.I * h1
    rw [im_conj_bookAngle hF τ hx', hφ, h2, hFx, hl', Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.norm_real]
    exact div_pos (mul_pos hl (add_pos_of_pos_of_nonneg hl (mul_nonneg hX ha')))
      (pow_pos (norm_pos_iff.2 hl.ne') 2)
  · have hx' : twist χ a s Φ ε (Φ (0, r)) = 0 := hx
    rw [hFx, hl'] at hx'
    exact absurd (Complex.ofReal_eq_zero.1 hx') hl.ne'

end HalfTwist

/-- **Forward fields and half twists.**  Let a set with a constant phase in a twist box be the real
axis there.  Then a field that moves it forward can be changed in the box to one that moves it
forward before and after the half twist. -/
theorem IsForward.exists_twist [T2Space M] [CompactSpace M] {N : (x : M) → TangentSpace (𝓡 3) x}
    (hN : IsForward o {x | s x = 0} (bookAngle τ s) Γ φ N) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hΦ : HalfTwist.IsTwistBox o s Φ ε) (h : HalfTwist.IsTwist m ε χ a) (hm : Odd m)
    (ha : a 0 = m * Real.pi) (hΓ : ∀ p ∈ HalfTwist.box ε, Φ p ∈ Γ → p.1 = 0 ∧ p.2.im = 0)
    {l : ℝ} (hφ : ∀ p ∈ HalfTwist.box ε, φ (Φ p) = l) :
    ∃ N', IsForward o {x | s x = 0} (bookAngle τ s) Γ φ N' ∧
      IsForward o {x | HalfTwist.twist χ a s Φ ε x = 0} (bookAngle τ (HalfTwist.twist χ a s Φ ε))
        Γ φ N' ∧ ∀ x ∉ Φ '' HalfTwist.box ε, N' x = N x := by
  set F := HalfTwist.twist χ a s Φ ε with hF
  obtain ⟨hopen, E, hE, hEΦ⟩ := hΦ.exists_timeField
  have hK := hΦ.isClosed_image_twistCore
  have hKbox := image_mono (f := Φ) (HalfTwist.twistCore_subset_box hΦ.pos)
  let t : (x : M) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {y | (x ∉ Φ '' HalfTwist.box ε → y = N x) ∧
      (x ∈ Γ → y ∈ forwardVectors o {x | s x = 0} (bookAngle τ s) φ x ∩
        forwardVectors o {x | F x = 0} (bookAngle τ F) φ x)}
  have ht : ∀ x, Convex ℝ (t x) := fun x y hy y' hy' b c hb hc hbc => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hy.1 hx, hy'.1 hx, ← add_smul, hbc, one_smul]
    · exact ((convex_forwardVectors o _ _ φ x).inter (convex_forwardVectors o _ _ φ x)) (hy.2 hx)
        (hy'.2 hx) hb hc hbc
  obtain ⟨N', hN'⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (TangentSpace (𝓡 3) : M → Type _) t ht fun x₀ => by
      by_cases hx₀ : x₀ ∈ Φ '' HalfTwist.box ε
      · refine ⟨_, hopen.mem_nhds hx₀, E, fun x hx => (hE x hx).contMDiffWithinAt, fun x hx =>
          ⟨fun hx' => absurd hx hx', fun hxΓ => ?_⟩⟩
        obtain ⟨⟨t, ζ⟩, hp, rfl⟩ := hx
        obtain ⟨h1, h2⟩ := hΓ _ hp hxΓ
        obtain rfl : t = 0 := h1
        obtain ⟨r, rfl⟩ : ∃ r : ℝ, ζ = r := ⟨ζ.re, Complex.ext rfl (by simpa using h2)⟩
        have hφl : φ =ᶠ[𝓝 (Φ (0, r))] fun _ => l :=
          eventually_of_mem (hopen.mem_nhds ⟨_, hp, rfl⟩) (forall_mem_image.2 hφ)
        have hφ0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (Φ (0, r)) = 0 := hφl.mfderiv_eq.trans mfderiv_const
        rw [hEΦ _ hp]
        exact ⟨hΦ.mem_forwardVectors hs hp hφ0, hΦ.mem_forwardVectors_twist hs h hm ha hp hφ0⟩
      · refine ⟨_, hK.isOpen_compl.mem_nhds fun h => hx₀ (hKbox h), N, hN.contMDiff.contMDiffOn,
          fun x hx => ⟨fun _ => rfl, fun hxΓ => ?_⟩⟩
        have h1 : F =ᶠ[𝓝 x] s := eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy =>
          hΦ.twist_of_notMem h hy
        have h2 : bookAngle τ F =ᶠ[𝓝 x] bookAngle τ s := h1.mono fun y hy => by
          rw [bookAngle, hy, bookAngle]
        have h3 : N x ∈ forwardVectors o {x | s x = 0} (bookAngle τ s) φ x :=
          ⟨hN.phase_lt x hxΓ, hN.isBindingVector x hxΓ⟩
        refine ⟨h3, fun h4 => ?_, fun h4 => (h3.2 (h1.self_of_nhds.symm.trans h4)).congr h2⟩
        rw [h2.mfderiv_eq, h2.self_of_nhds]
        exact h3.1 fun h5 => h4 (h1.self_of_nhds.trans h5)
  exact ⟨N', ⟨N'.contMDiff, fun x hx => ((hN' x).2 hx).1.1, fun x hx => ((hN' x).2 hx).1.2⟩,
    ⟨N'.contMDiff, fun x hx => ((hN' x).2 hx).2.1, fun x hx => ((hN' x).2 hx).2.2⟩,
    fun x hx => (hN' x).1 hx⟩

end FurtherProofs.ContactClass
