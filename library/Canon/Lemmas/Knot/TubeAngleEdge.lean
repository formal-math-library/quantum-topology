/-
The level sets of the angle of a tube are surfaces with boundary curve the knot.
-/
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Knot.SeifertLevelSet

/-!
# The level of the angle of a tube is a surface with edge the knot

Let `T` be a tube around a knot `K` in `ℝ³` and `ψ` a map to the circle `ℝ / 4π` which, on the
tube of some radius `r > 0` off the core, is twice the angle of the disc coordinate, up to a sign
`σ = ± 1`.  Then a level set `ψ = c` meets that tube in a half-plane ribbon
`arg w = θ₀`, `0 < ‖w‖`, and together with the knot it is a smooth surface with boundary curve
the knot near every point of the knot.

In the coordinates of the tube the ribbon with the knot is given by `Im (e^{-iθ₀} w) = 0`,
`Re (e^{-iθ₀} w) ≥ 0` and the knot by `w = 0`, and the disc coordinate `w` is a smooth function
on the tube whose differential is onto.

## Main results

* `Knot.Tube.isSurfaceWithEdgeAt_of_angleMap`: the level set of such a map, together with the
  knot, is near each point of the knot a smooth surface with boundary curve the knot.
-/

open scoped Manifold ContDiff
open Set

namespace Knot.Tube

/-- A non-zero complex number `w` has the class of `2σ arg w` modulo `4π` equal to the class of
`c`, for a sign `σ = ± 1`, exactly when `e^{-iσc/2} w` is a positive real number, stated as: its
imaginary part vanishes and its real part is not negative. -/
theorem coe_two_mul_arg_eq_iff {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)) = (c : AddCircle (4 * Real.pi)) ↔
      (Complex.exp (-(σ * c / 2 : ℝ) * Complex.I) * w).im = 0 ∧
        0 ≤ (Complex.exp (-(σ * c / 2 : ℝ) * Complex.I) * w).re := by
  have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
  set δ : ℝ := Complex.arg w - σ * c / 2 with hδ
  have hprod : Complex.exp (-(σ * c / 2 : ℝ) * Complex.I) * w =
      (‖w‖ : ℂ) * Complex.exp ((δ : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [hδ]
    push_cast
    ring
  have him : (Complex.exp (-(σ * c / 2 : ℝ) * Complex.I) * w).im = ‖w‖ * Real.sin δ := by
    rw [hprod, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hre : (Complex.exp (-(σ * c / 2 : ℝ) * Complex.I) * w).re = ‖w‖ * Real.cos δ := by
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h1 : (‖w‖ * Real.sin δ = 0 ∧ 0 ≤ ‖w‖ * Real.cos δ) ↔ Real.cos δ = 1 := by
    have h2 := Real.sin_sq_add_cos_sq δ
    constructor
    · rintro ⟨hs, hc⟩
      have hs' : Real.sin δ = 0 := (mul_eq_zero.1 hs).resolve_left hnorm.ne'
      have hc' : 0 ≤ Real.cos δ := (mul_nonneg_iff_of_pos_left hnorm).1 hc
      rw [hs'] at h2
      have h3 : (Real.cos δ - 1) * (Real.cos δ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · linarith
    · intro hc
      rw [hc] at h2
      have hs : Real.sin δ = 0 := by
        have h3 : Real.sin δ ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
      rw [hs, hc]
      exact ⟨mul_zero _, by rw [mul_one]; exact hnorm.le⟩
  rw [him, hre, h1, Real.cos_eq_one_iff, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  rcases hσ with rfl | rfl
  · constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [zsmul_eq_mul] at hn
      rw [hδ]
      push_cast at hn ⊢
      linarith
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [zsmul_eq_mul]
      rw [hδ] at hn
      push_cast at hn ⊢
      linarith
  · constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      rw [zsmul_eq_mul] at hn
      rw [hδ]
      push_cast at hn ⊢
      linarith
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      rw [zsmul_eq_mul]
      rw [hδ] at hn
      push_cast at hn ⊢
      linarith

/-- If a circle-valued map is, near a knot, twice the angle of a tube up to sign, then each of
its level sets, together with the knot, is near the knot a smooth surface with boundary curve the
knot. -/
theorem isSurfaceWithEdgeAt_of_angleMap {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : Tube K) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)} {r : ℝ} (hr : 0 < r)
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ r →
      ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)))
    (c : AddCircle (4 * Real.pi)) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ K.carrier) :
    IsSurfaceWithEdgeAt (K.carrier ∪ {x | ψ x = c}) K.carrier p := by
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : ℝ, (c₀ : AddCircle (4 * Real.pi)) = c :=
    QuotientAddGroup.mk_surjective c
  set e : ℂ := Complex.exp (-(σ * c₀ / 2 : ℝ) * Complex.I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set W : EuclideanSpace ℝ (Fin 3) → ℂ := T.discCoordE 0 with hW
  let Lf : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (e • (1 : ℂ →L[ℝ] ℂ))
  let Lh : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (e • (1 : ℂ →L[ℝ] ℂ))
  have hLf : ∀ z : ℂ, Lf z = (e * z).im := fun z => by simp [Lf]
  have hLh : ∀ z : ℂ, Lh z = (e * z).re := fun z => by simp [Lh]
  set U : Set (EuclideanSpace ℝ (Fin 3)) := T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) r) with hU
  have hUopen : IsOpen U := T.isOpen_image_prod 0 Metric.isOpen_ball
  have hUr : U ⊆ range (T 0) := image_subset_range _ _
  have hmemK : ∀ t : ℝ, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, mem_range_self t⟩
  obtain ⟨t₀, rfl⟩ : ∃ t₀, K 0 t₀ = p := by
    simp only [Link.carrier, mem_iUnion, mem_range] at hp
    obtain ⟨a, t, h⟩ := hp
    exact ⟨t, by rw [← h, Subsingleton.elim a 0]⟩
  have hpU : K 0 t₀ ∈ U := ⟨(t₀, 0), ⟨mem_univ _, Metric.mem_ball_self hr⟩, T.core 0 t₀⟩
  have hWd : DifferentiableAt ℝ W (K 0 t₀) :=
    ((T.contDiffOn_discCoordE 0).contDiffAt
      ((T.isOpen_range 0).mem_nhds (hUr hpU))).differentiableAt (by simp)
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => Lf (W x)) U :=
    contMDiffOn_iff_contDiffOn.2
      (Lf.contDiff.comp_contDiffOn ((T.contDiffOn_discCoordE 0).mono hUr))
  have hh : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => Lh (W x)) U :=
    contMDiffOn_iff_contDiffOn.2
      (Lh.contDiff.comp_contDiffOn ((T.contDiffOn_discCoordE 0).mono hUr))
  have hdf' : fderiv ℝ (fun x => Lf (W x)) (K 0 t₀) = Lf.comp (fderiv ℝ W (K 0 t₀)) :=
    (Lf.hasFDerivAt.comp (K 0 t₀) hWd.hasFDerivAt).fderiv
  have hdh' : fderiv ℝ (fun x => Lh (W x)) (K 0 t₀) = Lh.comp (fderiv ℝ W (K 0 t₀)) :=
    (Lh.hasFDerivAt.comp (K 0 t₀) hWd.hasFDerivAt).fderiv
  have hdf : ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ) (fun x => Lf (W x)) (K 0 t₀) v =
      Lf (fderiv ℝ W (K 0 t₀) v) := by
    intro v
    rw [mfderiv_eq_fderiv, hdf']
    rfl
  have hdh : ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ) (fun x => Lh (W x)) (K 0 t₀) v =
      Lh (fderiv ℝ W (K 0 t₀) v) := by
    intro v
    rw [mfderiv_eq_fderiv, hdh']
    rfl
  obtain ⟨v, hv⟩ := T.exists_fderiv_discCoordE_eq 0 (hUr hpU) (e⁻¹ * Complex.I)
  obtain ⟨w, hw⟩ := T.exists_fderiv_discCoordE_eq 0 (hUr hpU) e⁻¹
  -- the knot and the level set in the coordinates of the tube
  have key : ∀ x ∈ U, (x ∈ K.carrier ↔ W x = 0) ∧
      (W x ≠ 0 → (ψ x = (c₀ : AddCircle (4 * Real.pi)) ↔
        (e * W x).im = 0 ∧ 0 ≤ (e * W x).re)) := by
    rintro _ ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    rw [hW, T.discCoordE_apply]
    refine ⟨⟨fun hK => ?_, ?_⟩, fun hz0 => ?_⟩
    · by_contra hz0
      simp only [Link.carrier, mem_iUnion, mem_range] at hK
      obtain ⟨a, s, h⟩ := hK
      exact T.apply_mem_compl_range 0 t hz0 ⟨s, by rw [← h, Subsingleton.elim a 0]⟩
    · rintro rfl
      rw [T.core]
      exact hmemK t
    · rw [hT t z hz0 (mem_ball_zero_iff.1 hz).le]
      exact coe_two_mul_arg_eq_iff hσ hz0 c₀
  have h1 : Lf (e⁻¹ * Complex.I) ≠ 0 := by
    rw [hLf, mul_inv_cancel_left₀ he0]
    simp
  have h2 : Lf e⁻¹ = 0 := by
    rw [hLf, mul_inv_cancel₀ he0]
    simp
  have h3 : Lh e⁻¹ ≠ 0 := by
    rw [hLh, mul_inv_cancel₀ he0]
    simp
  refine isSurfaceWithEdgeAt_of_levelSet hUopen hpU hf hh (v := v) (w := w) ?_ ?_ ?_ ?_ ?_
  · rw [hdf, hv]
    exact h1
  · rw [hdf, hw]
    exact h2
  · rw [hdh, hw]
    exact h3
  · ext x
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxU⟩
      refine ⟨?_, hxU⟩
      obtain ⟨h1, h2⟩ := key x hxU
      rw [hLf, hLh]
      by_cases hz : W x = 0
      · rw [hz]
        simp
      · rcases hx with hx | hx
        · exact absurd (h1.1 hx) hz
        · exact (h2 hz).1 hx
    · rintro ⟨hx, hxU⟩
      refine ⟨?_, hxU⟩
      obtain ⟨h1, h2⟩ := key x hxU
      rw [hLf, hLh] at hx
      by_cases hz : W x = 0
      · exact Or.inl (h1.2 hz)
      · exact Or.inr ((h2 hz).2 hx)
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxU⟩
      refine ⟨?_, hxU⟩
      rw [hLf, hLh, (key x hxU).1.1 hx]
      simp
    · rintro ⟨hx, hxU⟩
      refine ⟨(key x hxU).1.2 ?_, hxU⟩
      rw [hLf, hLh] at hx
      have h0 : e * W x = 0 := Complex.ext hx.2 hx.1
      exact (mul_eq_zero.1 h0).resolve_left he0

end Knot.Tube
