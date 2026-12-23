/-
Rotations and twists along a circle for a path of framings.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.BlockTurn

/-!
# Rotations and twists for a path of framings

On a path of framings the directions of the circles of a diagram and the normals of the surface
change continuously. If the combing has no zeros on a circle but the base point, the rotations and
the twists along the circle are joined by continuous functions. The total rotation stays the same,
and so do the labels of the crossings.

## Main results

* `continuous_frameVelocity_family`: the velocities of a circle.
* `exists_rotation_path`: rotations and twists along a circle.
* `label_eq_of_path`: the label of a crossing.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open scoped ContDiff Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

section Family

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {X : Type*}
  [TopologicalSpace X] {K : X → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : Circle → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The change of frames takes the velocities of a circle to each other. -/
theorem frameRatio_frameVelocity (F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (τ : ℝ) :
    frameRatio F G (c (Circle.exp τ)) (frameVelocity G c τ) = frameVelocity F c τ := by
  rw [frameRatio_apply, frameVelocity, LinearEquiv.apply_symm_apply]
  rfl

/-- The velocities of a circle in the frames of a path are continuous. -/
theorem continuous_frameVelocity_family {t₀ : X}
    (hK : Continuous fun q : (X × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hF : ∀ t, IsFraming o (K t)) (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s)) :
    Continuous fun q : X × ℝ => frameVelocity (K q.1) c q.2 := by
  have h1 : Continuous fun q : X × ℝ => frameRatio (K t₀) (K q.1) (c (Circle.exp q.2)) :=
    (continuous_frameRatio hK (hF t₀)).comp (continuous_fst.prodMk (hc.continuous.comp
      continuous_snd))
  have h2 : Continuous fun q : X × ℝ => Ring.inverse
      (frameRatio (K t₀) (K q.1) (c (Circle.exp q.2))) := continuous_iff_continuousAt.2 fun q => by
    obtain ⟨u, hu⟩ := isUnit_of_det_pos (det_frameRatio_pos ((hF t₀).2 (c (Circle.exp q.2)))
      ((hF q.1).2 _))
    exact (hu ▸ NormedRing.inverse_continuousAt u : ContinuousAt Ring.inverse _).comp
      h1.continuousAt
  have h3 : Continuous fun τ => frameVelocity (K t₀) c τ := continuous_frameImage (hF t₀) hc 1
  refine (h2.clm_apply (h3.comp continuous_snd)).congr fun q => ?_
  have h4 := Ring.inverse_mul_cancel _ (isUnit_of_det_pos
    (det_frameRatio_pos ((hF t₀).2 (c (Circle.exp q.2))) ((hF q.1).2 _)))
  simp only [Function.comp_apply]
  rw [← frameRatio_frameVelocity (K t₀) (K q.1)]
  exact congrArg (fun A : EndThree => A (frameVelocity (K q.1) c q.2)) h4

end Family

section Angle

variable {a b : ℝ}

/-- Twice an angle with positive or negative cosine is not half an odd number. -/
theorem two_mul_add_half_ne {x y a : ℝ} (h : IsAngle x y a) (hx : x ≠ 0) (z : ℤ) :
    2 * a + 1 / 2 ≠ z := by
  intro hz
  have h1 : 2 * π * a = z * π - π / 2 := by linear_combination π * hz
  have h2 : Real.cos (2 * π * a) = 0 := by
    rw [h1, Real.cos_sub_pi_div_two, Real.sin_int_mul_pi]
  obtain ⟨r, hr, hx', -⟩ := h.exists_pos_mul
  exact hx (by rw [hx', h2, mul_zero])

end Angle

section Path

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {K : ℝ → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : Circle → M}

/-- **Rotations and twists of a path of framings along a circle.** The combing has no zeros on the
circle but the base point, which the first vector leaves in the same way all the time. Then the
rotations of the framings at the ends are joined, with the same total rotation, and so are the
twists, up to an integer. -/
theorem exists_rotation_path (hK : Continuous fun q : (ℝ × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hF : ∀ t, IsFraming o (K t)) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ z, h (c z) = 0)
    (hz : ∀ t, ∀ τ ∈ Ioo 0 (2 * π), ¬IsCombingZero (K t) h (c (Circle.exp τ))) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ t, ∀ τ ∈ Ioo 0 δ, 0 < frameVelocity (K t) c τ 0 ∧ frameVelocity (K t) c (-τ) 0 < 0)
    {σ θ ψ₀ θ' ψ₀' : ℝ} {ϑ ψ ϑ' ψ' : ℝ → ℝ} (hr : IsCircleRotation (K 0) h c σ ϑ ψ θ ψ₀)
    (hr' : IsCircleRotation (K 1) h c σ ϑ' ψ' θ' ψ₀') (hθ : ∃ m : ℤ, θ = m + 1 / 2)
    (hθ' : ∃ m : ℤ, θ' = m + 1 / 2) :
    θ = θ' ∧ ∃ (m : ℤ) (Ω Ψ : ℝ × ℝ → ℝ), ∀ s ∈ Ioo 0 (2 * π),
      (Continuous (fun t => Ω (t, s)) ∧ Continuous fun t => Ψ (t, s)) ∧
      (∀ t, IsAngle (combingTurn (K t) h (c (Circle.exp s)) (frameVelocity (K t) c s)).re
          (combingTurn (K t) h (c (Circle.exp s)) (frameVelocity (K t) c s)).im (Ω (t, s)) ∧
        IsAngle (frameGradient (K t) h (c (Circle.exp s)) 1)
          (frameGradient (K t) h (c (Circle.exp s)) 2) (Ψ (t, s))) ∧
      Ω (0, s) = ϑ s ∧ Ω (1, s) = ϑ' s ∧ Ψ (0, s) = ψ s ∧ Ψ (1, s) = ψ' s + m := by
  have hπ : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨hc, hϑ, hψ, hang, hϑ0, hϑ1, -⟩ := hr
  obtain ⟨-, hϑ', hψ', hang', hϑ0', hϑ1', -⟩ := hr'
  have hD : Convex ℝ ((univ : Set ℝ) ×ˢ Ioo 0 (2 * π)) := convex_univ.prod (convex_Ioo _ _)
  have hDo : IsOpen ((univ : Set ℝ) ×ˢ Ioo 0 (2 * π)) := isOpen_univ.prod isOpen_Ioo
  -- the two fields
  set f : ℝ × ℝ → ℂ := fun x => combingTurn (K x.1) h (c (Circle.exp x.2))
    (frameVelocity (K x.1) c x.2) with hf
  set g : ℝ × ℝ → ℂ := fun x => ⟨frameGradient (K x.1) h (c (Circle.exp x.2)) 1,
    frameGradient (K x.1) h (c (Circle.exp x.2)) 2⟩ with hg
  have hN : ∀ i, Continuous fun x : ℝ × ℝ => frameGradient (K x.1) h (c (Circle.exp x.2)) i :=
    fun i => (continuous_frameGradient_family hh hK i).comp
      (continuous_fst.prodMk (hc.continuous.comp continuous_snd))
  have hV : ∀ i, Continuous fun x : ℝ × ℝ => frameVelocity (K x.1) c x.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_frameVelocity_family (t₀ := 0) hK hF hc)
  have hfc : Continuous f := continuous_complex_mk ((hV 0).mul
    (continuous_finsetSum _ fun i _ => (hN i).pow 2).sqrt)
      (((hV 1).mul (hN 2)).sub ((hV 2).mul (hN 1)))
  have hgc : Continuous g := continuous_complex_mk (hN 1) (hN 2)
  have hf0 : ∀ x ∈ (univ : Set ℝ) ×ˢ Ioo 0 (2 * π), f x ≠ 0 := fun x hx => by
    refine combingTurn_ne_zero (fun h1 => ?_)
      (sum_frameImage_mul_frameGradient hh hc (fun s => h0 _) 1 x.2) (hz x.1 x.2 hx.2)
    have h2 : frameVelocity (K 0) c x.2 = 0 := by
      rw [frameVelocity, LinearEquiv.map_eq_zero_iff] at h1 ⊢
      exact h1
    have h3 := (hang x.2 hx.2).1.2
    simp [h2] at h3
  have hg0 : ∀ x ∈ (univ : Set ℝ) ×ˢ Ioo 0 (2 * π), g x ≠ 0 := fun x hx h1 =>
    hz x.1 x.2 hx.2 ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
  obtain ⟨Ω, hΩ, hΩf, hΩ0⟩ := exists_continuousOn_isAngle hD hDo hfc.continuousOn hf0
    (x₀ := (0, π)) ⟨mem_univ _, hπ⟩ (hang π hπ).1
  obtain ⟨Ψ, hΨ, hΨg, hΨ0⟩ := exists_continuousOn_isAngle hD hDo hgc.continuousOn hg0
    (x₀ := (0, π)) ⟨mem_univ _, hπ⟩ (hang π hπ).2
  have hline : ∀ {φ : ℝ × ℝ → ℝ}, ContinuousOn φ (univ ×ˢ Ioo 0 (2 * π)) → ∀ t : ℝ,
      ContinuousOn (fun τ => φ (t, τ)) (Ioo 0 (2 * π)) := fun hφ t =>
    hφ.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨mem_univ _, hτ⟩
  have htime : ∀ {φ : ℝ × ℝ → ℝ}, ContinuousOn φ (univ ×ˢ Ioo 0 (2 * π)) → ∀ s ∈ Ioo 0 (2 * π),
      Continuous fun t => φ (t, s) := fun hφ s hs =>
    hφ.comp_continuous (Continuous.prodMk_left s) fun t => ⟨mem_univ _, hs⟩
  have hstart : ∀ {φ : ℝ × ℝ → ℝ} {φ₀ : ℝ → ℝ} {m : ℤ},
      (∀ τ ∈ Ioo 0 (2 * π), φ (0, τ) = φ₀ τ + m) → φ (0, π) = φ₀ π →
      ∀ τ ∈ Ioo 0 (2 * π), φ (0, τ) = φ₀ τ := fun hm h1 τ hτ => by
    linarith [hm π hπ, hm τ hτ]
  obtain ⟨_, hm₀⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hline hΩ 0) hϑ
    (fun τ hτ => hΩf (0, τ) ⟨mem_univ _, hτ⟩) fun τ hτ => (hang τ hτ).1
  obtain ⟨_, hk₀⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hline hΨ 0) hψ
    (fun τ hτ => hΨg (0, τ) ⟨mem_univ _, hτ⟩) fun τ hτ => (hang τ hτ).2
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hline hΩ 1) hϑ'
    (fun τ hτ => hΩf (1, τ) ⟨mem_univ _, hτ⟩) fun τ hτ => (hang' τ hτ).1
  obtain ⟨k, hk⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hline hΨ 1) hψ'
    (fun τ hτ => hΨg (1, τ) ⟨mem_univ _, hτ⟩) fun τ hτ => (hang' τ hτ).2
  have hΩ₀ := hstart hm₀ hΩ0
  have hΨ₀ := hstart hk₀ hΨ0
  -- near the base point
  set ε := min δ (2 * π) with hε
  have hε0 : 0 < ε := lt_min hδ Real.two_pi_pos
  have h1 : Ioo 0 ε ⊆ Ioo 0 (2 * π) := Ioo_subset_Ioo_right (min_le_right _ _)
  have h2 : Ioo (2 * π - ε) (2 * π) ⊆ Ioo 0 (2 * π) :=
    Ioo_subset_Ioo_left (by linarith [min_le_right δ (2 * π)])
  have hre : ∀ t, ∀ τ ∈ Ioo 0 (2 * π), frameVelocity (K t) c τ 0 ≠ 0 → (f (t, τ)).re ≠ 0 :=
    fun t τ hτ h3 => by
      refine mul_ne_zero h3 (Real.sqrt_pos.2 ?_).ne'
      rw [Fin.sum_univ_three]
      by_contra h4
      refine hz t τ hτ ⟨?_, ?_⟩ <;>
        nlinarith [sq_nonneg (frameGradient (K t) h (c (Circle.exp τ)) 0),
          sq_nonneg (frameGradient (K t) h (c (Circle.exp τ)) 1),
          sq_nonneg (frameGradient (K t) h (c (Circle.exp τ)) 2)]
  have hfloor : ∀ {J : Set ℝ}, IsPreconnected J → J ⊆ Ioo 0 (2 * π) →
      (∀ t, ∀ τ ∈ J, frameVelocity (K t) c τ 0 ≠ 0) → ∀ τ ∈ J,
      ⌊2 * ϑ τ + 1 / 2⌋ = ⌊2 * (ϑ' τ + m) + 1 / 2⌋ := fun {J} hJ hJs hJ0 τ hτ => by
    rw [← hΩ₀ τ (hJs hτ), ← hm τ (hJs hτ)]
    exact floor_eq_of_isPreconnected (isPreconnected_univ.prod hJ)
      (g := fun x => 2 * Ω x + 1 / 2) (((continuousOn_const.mul
        (hΩ.mono (prod_mono_right hJs)))).add continuousOn_const)
      (fun x hx z => two_mul_add_half_ne (hΩf x ⟨mem_univ _, hJs hx.2⟩)
        (hre x.1 x.2 (hJs hx.2) (hJ0 x.1 x.2 hx.2)) z) (x := (0, τ)) (y := (1, τ))
      ⟨mem_univ _, hτ⟩ ⟨mem_univ _, hτ⟩
  have hm0 : m = 0 := by
    obtain ⟨τ, ⟨h3, h4⟩, h5⟩ := ((hϑ0.eventually (Ioo_mem_nhds (a := -(1 / 4)) (b := 1 / 4)
      (by norm_num) (by norm_num))).and (hϑ0'.eventually (Ioo_mem_nhds (a := -(1 / 4)) (b := 1 / 4)
      (by norm_num) (by norm_num))) |>.and (Ioo_mem_nhdsGT hε0)).exists
    have h6 := hfloor isPreconnected_Ioo h1 (fun t τ hτ =>
      (hl t τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩).1.ne') τ h5
    have h7 : ⌊2 * ϑ τ + 1 / 2⌋ = 0 := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [h3.1], by push_cast; linarith [h3.2]⟩
    have h8 : ⌊2 * (ϑ' τ + m) + 1 / 2⌋ = 2 * m := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [h4.1], by push_cast; linarith [h4.2]⟩
    omega
  subst hm0
  refine ⟨?_, k, Ω, Ψ, fun s hs => ⟨⟨htime hΩ s hs, htime hΨ s hs⟩,
    fun t => ⟨hΩf (t, s) ⟨mem_univ _, hs⟩, hΨg (t, s) ⟨mem_univ _, hs⟩⟩, hΩ₀ s hs,
    (hm s hs).trans (by simp), hΨ₀ s hs, hk s hs⟩⟩
  obtain ⟨p, rfl⟩ := hθ
  obtain ⟨q, rfl⟩ := hθ'
  have hnear : ∀ p : ℤ, Ioo ((p : ℝ) + 1 / 4) (p + 3 / 4) ∈ 𝓝 ((p : ℝ) + 1 / 2) := fun p =>
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨τ, ⟨h3, h4⟩, h5⟩ := ((hϑ1.eventually (hnear p)).and (hϑ1'.eventually (hnear q)) |>.and
    (Ioo_mem_nhdsLT (show 2 * π - ε < 2 * π by linarith))).exists
  have h6 := hfloor isPreconnected_Ioo h2 (fun t τ hτ => by
    have h7 := (hl t (2 * π - τ) ⟨by linarith [hτ.2], by
      linarith [hτ.1, min_le_left δ (2 * π)]⟩).2
    rw [neg_sub, ← frameVelocity_add_two_pi hc, sub_add_cancel] at h7
    exact h7.ne) τ h5
  have h7 : ⌊2 * ϑ τ + 1 / 2⌋ = 2 * p + 1 := Int.floor_eq_iff.2
    ⟨by push_cast; linarith [h3.1], by push_cast; linarith [h3.2]⟩
  have h8 : ⌊2 * (ϑ' τ + (0 : ℤ)) + 1 / 2⌋ = 2 * q + 1 := Int.floor_eq_iff.2
    ⟨by push_cast; linarith [h4.1], by push_cast; linarith [h4.2]⟩
  have h9 : p = q := by omega
  rw [h9]

end Path

section Crossing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {p : M} {V W : VecThree} {a b : ℝ}

/-- Vectors of the surface whose directions differ by no multiple of a half turn are independent. -/
theorem linearIndependent_of_two_mul_ne
    (hV : IsAngle (combingTurn F h p V).re (combingTurn F h p V).im a)
    (hW : IsAngle (combingTurn F h p W).re (combingTurn F h p W).im b)
    (hab : ∀ z : ℤ, 2 * (a - b) ≠ z) : LinearIndependent ℝ ![V, W] := by
  have h1 := isAngle_sub hW hV
  have h2 : (combingTurn F h p V * conj (combingTurn F h p W)).im ≠ 0 := fun h2 => by
    obtain ⟨r, hr, -, h3⟩ := h1.exists_pos_mul
    obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1
      ((mul_eq_zero.1 (h3.symm.trans h2)).resolve_left hr.ne')
    exact hab z (mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hz))
  have h3 : combingTurn F h p W ≠ 0 := fun h3 => h2 (by simp [h3])
  refine LinearIndependent.pair_iff.2 fun r s hrs => ?_
  have h4 : (r : ℂ) * combingTurn F h p V + s * combingTurn F h p W = 0 := by
    rw [← combingTurn_smul_add_smul, hrs]
    apply Complex.ext <;> simp [combingTurn]
  have h5 : r = 0 := by
    have h6 := congrArg (fun z => (z * conj (combingTurn F h p W)).im) h4
    simp only [add_mul, mul_assoc, Complex.mul_conj, zero_mul, Complex.add_im, Complex.zero_im,
      Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, add_zero] at h6
    exact (mul_eq_zero.1 h6).resolve_right h2
  refine ⟨h5, ?_⟩
  rw [h5, Complex.ofReal_zero, zero_mul, zero_add] at h4
  exact_mod_cast (mul_eq_zero.1 h4).resolve_right h3

variable {K : ℝ → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c d : Circle → M} {s u : ℝ}
  {Ω Ω' : ℝ → ℝ}

/-- **The label of a crossing** does not change along a path of framings: the angle between the
two circles never is a multiple of a half turn. -/
theorem label_eq_of_path (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s))
    (hd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => d (Circle.exp s))
    (hc0 : ∀ z, h (c z) = 0) (hd0 : ∀ z, h (d z) = 0)
    (hcd : c (Circle.exp s) = d (Circle.exp u))
    (hz : ∀ t, ¬IsCombingZero (K t) h (c (Circle.exp s))) (hΩ : Continuous Ω) (hΩ' : Continuous Ω')
    (hcΩ : ∀ t, IsAngle (combingTurn (K t) h (c (Circle.exp s)) (frameVelocity (K t) c s)).re
      (combingTurn (K t) h (c (Circle.exp s)) (frameVelocity (K t) c s)).im (Ω t))
    (hdΩ : ∀ t, IsAngle (combingTurn (K t) h (d (Circle.exp u)) (frameVelocity (K t) d u)).re
      (combingTurn (K t) h (d (Circle.exp u)) (frameVelocity (K t) d u)).im (Ω' t)) {n : ℤ}
    (h1 : (n : ℝ) < 2 * (Ω 0 - Ω' 0)) (h2 : 2 * (Ω 0 - Ω' 0) < n + 1) (t : ℝ) :
    (n : ℝ) < 2 * (Ω t - Ω' t) ∧ 2 * (Ω t - Ω' t) < n + 1 := by
  have hind0 : LinearIndependent ℝ ![frameVelocity (K 0) c s, frameVelocity (K 0) d u] :=
    linearIndependent_of_two_mul_ne (hcΩ 0) (hcd ▸ hdΩ 0) fun z hz' => by
      rw [hz'] at h1 h2
      have h3 : n < z := by exact_mod_cast h1
      have h4 : z < n + 1 := by exact_mod_cast h2
      omega
  have hind : ∀ t, LinearIndependent ℝ ![frameVelocity (K t) c s, frameVelocity (K t) d u] :=
    fun t => LinearIndependent.pair_iff.2 fun r r' hr => LinearIndependent.pair_iff.1 hind0 r r' (by
      have h3 := congrArg (frameRatio (K 0) (K t) (c (Circle.exp s))) hr
      rwa [map_add, map_smul, map_smul, frameRatio_frameVelocity, hcd, frameRatio_frameVelocity,
        map_zero] at h3)
  have hne : ∀ t, ∀ z : ℤ, 2 * (Ω t - Ω' t) ≠ z := fun t z hz' => by
    have h3 := im_combingTurn_mul_conj_ne_zero (hind t)
      (sum_frameImage_mul_frameGradient (F := K t) hh hc (fun s => hc0 _) 1 s)
      (by
        rw [hcd]
        exact sum_frameImage_mul_frameGradient (F := K t) hh hd (fun s => hd0 _) 1 u) (hz t)
    refine two_mul_ne_of_isAngle (isAngle_sub (hcΩ t) (hcd ▸ hdΩ t)) h3 (-z) ?_
    push_cast
    linarith
  have h3 := floor_eq_of_isPreconnected isPreconnected_univ
    (continuous_const.mul (hΩ.sub hΩ')).continuousOn (fun t _ z => hne t z) (mem_univ 0)
      (mem_univ t)
  have h4 : ⌊2 * (Ω 0 - Ω' 0)⌋ = n := Int.floor_eq_iff.2 ⟨h1.le, h2⟩
  have h5 := Int.floor_eq_iff.1 (h3.symm.trans h4)
  exact ⟨h5.1.lt_of_ne fun h6 => hne t n h6.symm, h5.2⟩

end Crossing

end FurtherProofs.KuperbergFramed
