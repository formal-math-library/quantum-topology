/-
The turns of a framing along a circle of a surface are kept along paths of framings.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CircleTurns
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedCode

/-!
# Turns along a circle and paths of framings

Along a circle of a surface, off its base point, the velocity has an angle against the combing of a
framing, and the normal of the surface an angle in the plane of the last two vectors of the frame.
At the base point the first vector of the frame is normal to the surface, so neither of the angles
has to have a limit; but their sum or difference has one. So the numbers of turns do not change when
the framing moves.

## Main definitions

* `jointTurn σ F h p V`: a plane vector with the sum or difference of the angles.

## Main results

* `isAngle_jointTurn`, `jointTurn_ne_zero`: this vector, also at the base point.
* `HasTurns.of_path`: the numbers of turns are kept along a path of framings.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology ComplexConjugate Real

namespace FurtherProofs.KuperbergFramed

section Joint

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {p : M}
  {V : EuclideanSpace ℝ (Fin 3)} {σ a b : ℝ}

/-- A plane vector whose angle is, for the sign `σ`, the sum or the difference of the angles of the
normal of the surface `h = 0` and of the tangent vector with the coordinates `V`. -/
noncomputable def jointTurn (σ : ℝ)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) (p : M)
    (V : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  V 0 * ⟨frameGradient F h p 1, frameGradient F h p 2⟩ -
    (σ * √(∑ i, frameGradient F h p i ^ 2) + frameGradient F h p 0 : ℝ) * ⟨V 1, V 2⟩

/-- The product of the two directions. -/
theorem mul_combingTurn (hVN : ∑ i, V i * frameGradient F h p i = 0) :
    ⟨frameGradient F h p 1, frameGradient F h p 2⟩ * combingTurn F h p V =
      (√(∑ i, frameGradient F h p i ^ 2) - frameGradient F h p 0 : ℝ) * jointTurn 1 F h p V := by
  have hs := Real.mul_self_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg (frameGradient F h p i))
  rw [combingTurn, jointTurn]
  set m := √(∑ i, frameGradient F h p i ^ 2)
  rw [Fin.sum_univ_three] at hVN hs
  apply Complex.ext
  · simp
    linear_combination V 1 * hs + frameGradient F h p 1 * hVN
  · simp
    linear_combination V 2 * hs + frameGradient F h p 2 * hVN

/-- The quotient of the two directions. -/
theorem mul_conj_combingTurn (hVN : ∑ i, V i * frameGradient F h p i = 0) :
    ⟨frameGradient F h p 1, frameGradient F h p 2⟩ * conj (combingTurn F h p V) =
      (√(∑ i, frameGradient F h p i ^ 2) + frameGradient F h p 0 : ℝ) *
        jointTurn (-1) F h p V := by
  have hs := Real.mul_self_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg (frameGradient F h p i))
  rw [combingTurn, jointTurn]
  set m := √(∑ i, frameGradient F h p i ^ 2)
  rw [Fin.sum_univ_three] at hVN hs
  apply Complex.ext
  · simp
    linear_combination -V 1 * hs - frameGradient F h p 1 * hVN
  · simp
    linear_combination -V 2 * hs - frameGradient F h p 2 * hVN

/-- A positive multiple of a plane vector has the same angles. -/
theorem isAngle_of_ofReal_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (h : IsAngle (r * z).re (r * z).im a) :
    IsAngle z.re z.im a := by
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨mul_left_cancel₀ hr.ne' (by linear_combination h1), pos_of_mul_pos_right ?_ hr.le⟩
  linear_combination h2

/-- Off the zeros of the combing the first coordinate of the normal is smaller than its norm. -/
theorem abs_frameGradient_lt (hp : ¬IsCombingZero F h p) :
    |frameGradient F h p 0| < √(∑ i, frameGradient F h p i ^ 2) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [sq_abs, Fin.sum_univ_three]
  by_contra! hle
  refine hp ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (frameGradient F h p 1),
    sq_nonneg (frameGradient F h p 2)]

/-- **The angle of the vector** off the zeros of the combing. -/
theorem isAngle_jointTurn (hσ : σ = 1 ∨ σ = -1) (hVN : ∑ i, V i * frameGradient F h p i = 0)
    (hp : ¬IsCombingZero F h p)
    (ha : IsAngle (combingTurn F h p V).re (combingTurn F h p V).im a)
    (hb : IsAngle (frameGradient F h p 1) (frameGradient F h p 2) b) :
    IsAngle (jointTurn σ F h p V).re (jointTurn σ F h p V).im (b + σ * a) := by
  have hm := abs_lt.1 (abs_frameGradient_lt hp)
  have hb' : IsAngle (⟨frameGradient F h p 1, frameGradient F h p 2⟩ : ℂ).re
    (⟨frameGradient F h p 1, frameGradient F h p 2⟩ : ℂ).im b := hb
  rcases hσ with rfl | rfl
  · have h1 := isAngle_complex_mul hb' ha
    rw [mul_combingTurn hVN] at h1
    rw [one_mul]
    exact isAngle_of_ofReal_mul (by linarith) h1
  · have h1 := isAngle_sub ha hb'
    rw [mul_conj_combingTurn hVN] at h1
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact isAngle_of_ofReal_mul (by linarith) h1

/-- **The vector does not vanish**, also at the zeros of the combing where the first vector of the
frame points to the side `σ`. -/
theorem jointTurn_ne_zero (hσ : σ = 1 ∨ σ = -1) (hV : V ≠ 0)
    (hVN : ∑ i, V i * frameGradient F h p i = 0)
    (hp : IsCombingZero F h p → 0 < σ * frameGradient F h p 0) : jointTurn σ F h p V ≠ 0 := by
  by_cases hz : IsCombingZero F h p
  · have h0 := hp hz
    rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at hVN
    have hV0 := (mul_eq_zero.1 hVN).resolve_right (right_ne_zero_of_mul h0.ne')
    have hm : σ * √(∑ i, frameGradient F h p i ^ 2) + frameGradient F h p 0 ≠ 0 := by
      have h1 := Real.sqrt_nonneg (∑ i, frameGradient F h p i ^ 2)
      rcases hσ with rfl | rfl <;> intro h2 <;> linarith
    rw [jointTurn, hV0, Complex.ofReal_zero, zero_mul, zero_sub, neg_ne_zero]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 hm) fun h1 => hV ?_
    ext i
    fin_cases i
    exacts [hV0, congrArg Complex.re h1, congrArg Complex.im h1]
  · have hc := combingTurn_ne_zero hV hVN hz
    have hn : (⟨frameGradient F h p 1, frameGradient F h p 2⟩ : ℂ) ≠ 0 := fun h1 =>
      hz ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
    rcases hσ with rfl | rfl
    · exact right_ne_zero_of_mul ((mul_combingTurn hVN).symm.trans_ne (mul_ne_zero hn hc))
    · exact right_ne_zero_of_mul ((mul_conj_combingTurn hVN).symm.trans_ne
        (mul_ne_zero hn ((map_ne_zero _).2 hc)))

end Joint

/-- **An angle stays near a half turn** as long as the first coordinate of the vector does not
vanish. -/
theorem abs_sub_half_lt {X : Type*} [TopologicalSpace X] {Q : Set X} (hQ : IsPreconnected Q)
    {f g a : X → ℝ} (ha : ContinuousOn a Q) (haf : ∀ x ∈ Q, IsAngle (f x) (g x) (a x))
    (h0 : ∀ x ∈ Q, f x ≠ 0) {k : ℤ} {x₀ x : X} (hx₀ : x₀ ∈ Q) (h1 : |a x₀ - k / 2| < 1 / 4)
    (hx : x ∈ Q) : |a x - k / 2| < 1 / 4 := by
  by_contra! hle
  obtain ⟨y, hy, hya⟩ := hQ.intermediate_value hx₀ hx
    (f := fun x => |a x - k / 2|) (ha.sub continuousOn_const).abs ⟨h1.le, hle⟩
  have hcos : Real.cos (2 * π * a y) = 0 := by
    rw [Real.cos_eq_zero_iff]
    rcases (abs_eq (by norm_num)).1 hya with h2 | h2
    · exact ⟨k, by rw [eq_add_of_sub_eq h2]; ring⟩
    · exact ⟨k - 1, by rw [eq_add_of_sub_eq h2]; push_cast; ring⟩
  have h2 := (haf y hy).1
  rw [hcos, mul_zero] at h2
  refine h0 y hy ((mul_eq_zero.1 h2).resolve_right fun h3 => ?_)
  have h4 := Real.cos_sq_add_sin_sq (2 * π * a y)
  rw [hcos, h3] at h4
  norm_num at h4

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {c : Circle → M} {σ : ℝ}
  {n : ℤ} {Ω ψ : ℝ → ℝ}

/-- **The turns along a circle** are kept along a path of framings. -/
theorem HasTurns.of_path {K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {δ : ℝ}
    (h0 : HasTurns (K 0) h c σ n Ω ψ) (hσ : σ = 1 ∨ σ = -1)
    (hK : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) (hKo : ∀ t, IsFraming o (K t))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s)) (hc0 : ∀ z, h (c z) = 0)
    (hc1 : ∀ τ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ ≠ 0) (hδ : 0 < δ)
    (hb : ∀ t, 0 < σ * frameGradient (K t) h (c 1) 0)
    (hl : ∀ t, ∀ τ ∈ Ioo 0 δ, 0 < frameVelocity (K t) c τ 0 ∧ frameVelocity (K t) c (-τ) 0 < 0)
    (hz : ∀ t, ∀ τ ∈ Ioo 0 (2 * π), ¬IsCombingZero (K t) h (c (Circle.exp τ))) :
    ∃ Ω' ψ', HasTurns (K 1) h c σ n Ω' ψ' := by
  have hπ : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hcirc : Continuous fun τ : ℝ => c (Circle.exp τ) := hc.continuous
  -- the path with a real parameter
  let L : ℝ → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    K (projIcc 0 1 zero_le_one t)
  have hL : Continuous fun q : (ℝ × M) × VecThree =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) :=
    hK.comp (f := fun q : (ℝ × M) × VecThree => ((projIcc 0 1 zero_le_one q.1.1, q.1.2), q.2))
      (((continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)).prodMk continuous_snd)
  have hL0 : L 0 = K 0 := congrArg K (projIcc_left _)
  have hL1 : L 1 = K 1 := congrArg K (projIcc_right _)
  let V : ℝ × ℝ → VecThree := fun x => frameVelocity (L x.1) c x.2
  let N : ℝ × ℝ → Fin 3 → ℝ := fun x => frameGradient (L x.1) h (c (Circle.exp x.2))
  have hN : ∀ i, Continuous fun x => N x i := fun i =>
    (continuous_frameGradient_family hh hL i).comp
      (continuous_fst.prodMk (hcirc.comp continuous_snd))
  have hV : ∀ i, Continuous fun x => V x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_iff_continuousAt.2 fun x =>
      continuousAt_frameImage_family (hKo 0) hL (hc.contMDiffAt.of_le (by simp)) (1 : ℝ) x.1)
  have hm : Continuous fun x => √(∑ i, N x i ^ 2) :=
    (continuous_finsetSum _ fun i _ => (hN i).pow 2).sqrt
  have hVN : ∀ x, ∑ i, V x i * N x i = 0 := fun x =>
    sum_frameImage_mul_frameGradient hh hc (fun s => hc0 _) (1 : ℝ) x.2
  have hV0 : ∀ x, V x ≠ 0 := fun x h1 => hc1 x.2 (ContinuousLinearMap.ext_ring
    ((LinearEquiv.map_eq_zero_iff _).1 h1))
  have hbase : ∀ x : ℝ × ℝ, IsCombingZero (L x.1) h (c (Circle.exp x.2)) → 0 < σ * N x 0 := by
    intro x h1
    obtain ⟨s, hs, h2⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos x.2
    rcases hs.1.eq_or_lt with rfl | h3
    · rw [Circle.exp_zero] at h2
      simp only [N, h2]
      exact hb _
    · rw [h2] at h1
      exact absurd h1 (hz _ s ⟨h3, hs.2⟩)
  -- the three fields
  let T : ℝ × ℝ → ℂ := fun x => combingTurn (L x.1) h (c (Circle.exp x.2)) (V x)
  let R : ℝ × ℝ → ℂ := fun x => ⟨N x 1, N x 2⟩
  let W : ℝ × ℝ → ℂ := fun x => jointTurn σ (L x.1) h (c (Circle.exp x.2)) (V x)
  have hT : Continuous T := continuous_complex_mk ((hV 0).mul hm)
    (((hV 1).mul (hN 2)).sub ((hV 2).mul (hN 1)))
  have hR : Continuous R := continuous_complex_mk (hN 1) (hN 2)
  have hW : Continuous W := ((Complex.continuous_ofReal.comp (hV 0)).mul hR).sub
    ((Complex.continuous_ofReal.comp ((continuous_const.mul hm).add (hN 0))).mul
      (continuous_complex_mk (hV 1) (hV 2)))
  let D : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 (2 * π)
  have hD : Convex ℝ D := convex_univ.prod (convex_Ioo _ _)
  have hDo : IsOpen D := isOpen_univ.prod isOpen_Ioo
  have hzD : ∀ x ∈ D, ¬IsCombingZero (L x.1) h (c (Circle.exp x.2)) := fun x hx => hz _ _ hx.2
  obtain ⟨a, ha, haT, ha0⟩ := exists_continuousOn_isAngle hD hDo hT.continuousOn
    (fun x hx => combingTurn_ne_zero (hV0 x) (hVN x) (hzD x hx)) (x₀ := (0, π)) (a₀ := Ω π)
    ⟨mem_univ _, hπ⟩ (by
      have h1 := h0.isAngle_turn π hπ
      rw [← hL0] at h1
      exact h1)
  obtain ⟨b, hb', hbR, hb0⟩ := exists_continuousOn_isAngle hD hDo hR.continuousOn
    (fun x hx h1 => hzD x hx ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩) (x₀ := (0, π))
    (a₀ := ψ π) ⟨mem_univ _, hπ⟩ (by
      have h1 := h0.isAngle_normal π hπ
      rw [← hL0] at h1
      exact h1)
  have hab : ∀ x ∈ D, IsAngle (W x).re (W x).im (b x + σ * a x) := fun x hx =>
    isAngle_jointTurn hσ (hVN x) (hzD x hx) (haT x hx) (hbR x hx)
  obtain ⟨e, he, heW, he0⟩ := exists_continuousOn_isAngle convex_univ isOpen_univ hW.continuousOn
    (fun x _ => jointTurn_ne_zero hσ (hV0 x) (hVN x) (hbase x)) (mem_univ ((0 : ℝ), π))
    (hab _ ⟨mem_univ _, hπ⟩)
  have hsum : ∀ x ∈ D, b x + σ * a x = e x := fun x hx => by
    obtain ⟨k, hk⟩ := exists_int_forall_eq_add (a := fun x => b x + σ * a x) hD.isPreconnected
      (hb'.add (continuousOn_const.mul ha)) (he.mono (subset_univ _)) hab
      fun x _ => heW x (mem_univ _)
    have h1 := hk (0, π) ⟨mem_univ _, hπ⟩
    have h2 := hk x hx
    linarith
  -- the angles along one framing of the path
  have hline : ∀ {φ : ℝ × ℝ → ℝ}, ContinuousOn φ D → ∀ t,
      ContinuousOn (fun τ => φ (t, τ)) (Ioo 0 (2 * π)) := fun hφ t =>
    hφ.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨mem_univ _, hτ⟩
  have ha₀ : ∀ τ ∈ Ioo 0 (2 * π), a (0, τ) = Ω τ := fun τ hτ => by
    obtain ⟨k, hk⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hline ha 0) h0.continuousOn_turn
      (fun τ hτ => haT (0, τ) ⟨mem_univ _, hτ⟩) fun τ hτ => by
        have h1 := h0.isAngle_turn τ hτ
        rw [← hL0] at h1
        exact h1
    have h1 := hk π hπ
    have h2 := hk τ hτ
    linarith
  have hb₀ : ∀ τ ∈ Ioo 0 (2 * π), b (0, τ) = ψ τ := fun τ hτ => by
    obtain ⟨k, hk⟩ := exists_int_forall_eq_add isPreconnected_Ioo (hline hb' 0)
      h0.continuousOn_normal (fun τ hτ => hbR (0, τ) ⟨mem_univ _, hτ⟩) fun τ hτ => by
        have h1 := h0.isAngle_normal τ hτ
        rw [← hL0] at h1
        exact h1
    have h1 := hk π hπ
    have h2 := hk τ hτ
    linarith
  -- the limits at the base point
  obtain ⟨k, hk⟩ := exists_int_forall_eq_add (isPreconnected_univ (α := ℝ × ℝ))
    (f := fun x => (W x).re) (g := fun x => (W x).im) (a := fun x => e (x.1, x.2 + 2 * π))
    (he.comp (by fun_prop) fun x _ => mem_univ _) he (fun x _ => by
      have h1 := heW (x.1, x.2 + 2 * π) (mem_univ _)
      simp only [W, V, frameVelocity_add_two_pi hc, Circle.exp_add, Circle.exp_two_pi,
        mul_one] at h1
      exact h1) heW
  have hlim : ∀ {l : Filter ℝ} {τ₀ : ℝ}, l ≤ 𝓝 τ₀ → (∀ᶠ τ in l, τ ∈ Ioo 0 (2 * π)) → ∀ t,
      Tendsto (fun τ => b (t, τ) + σ * a (t, τ)) l (𝓝 (e (t, τ₀))) := fun {l τ₀} hl hl' t =>
    ((((continuousOn_univ.1 he).comp (Continuous.prodMk_right t)).tendsto τ₀).mono_left hl).congr'
      (hl'.mono fun τ hτ => (hsum (t, τ) ⟨mem_univ _, hτ⟩).symm)
  have hmem0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (2 * π) := Ioo_mem_nhdsGT Real.two_pi_pos
  have hmem1 : ∀ᶠ τ in 𝓝[<] (2 * π), τ ∈ Ioo 0 (2 * π) := Ioo_mem_nhdsLT Real.two_pi_pos
  have hlim0 := hlim nhdsWithin_le_nhds hmem0
  have hlim1 := hlim nhdsWithin_le_nhds hmem1
  have hkn : (k : ℝ) = σ * (2 * n + 1) := by
    obtain ⟨A, hA0, hA1⟩ := h0.balanced
    have h1 := tendsto_nhds_unique hA0 ((hlim0 0).congr' (hmem0.mono fun τ hτ => by
      rw [ha₀ τ hτ, hb₀ τ hτ]))
    have h2 := tendsto_nhds_unique hA1 ((hlim1 0).congr' (hmem1.mono fun τ hτ => by
      rw [ha₀ τ hτ, hb₀ τ hτ]))
    have h3 := hk (0, 0) (mem_univ _)
    dsimp only at h3
    rw [zero_add] at h3
    linarith
  -- the ends of the angle of the tangent vector
  have hre : ∀ x ∈ D, V x 0 ≠ 0 → (T x).re ≠ 0 := fun x hx h1 =>
    mul_ne_zero h1 ((abs_nonneg _).trans_lt (abs_frameGradient_lt (hzD x hx))).ne'
  have hstrip : ∀ {l : Filter ℝ} {J : Set ℝ} {m : ℤ}, l.NeBot → Convex ℝ J → J ⊆ Ioo 0 (2 * π) →
      (∀ᶠ τ in l, τ ∈ J) → (∀ t, ∀ τ ∈ J, V (t, τ) 0 ≠ 0) → (∀ᶠ τ in l, |Ω τ - m / 2| < 1 / 4) →
      ∀ᶠ τ in l, |a (1, τ) - m / 2| < 1 / 4 := fun {l J m} _ hJ hJD hlJ hJV hΩ => by
    obtain ⟨τ₀, h1, h2⟩ := (hlJ.and hΩ).exists
    rw [← ha₀ τ₀ (hJD h1)] at h2
    have hsub : univ ×ˢ J ⊆ D := prod_mono_right hJD
    exact hlJ.mono fun τ hτ => abs_sub_half_lt (convex_univ.prod hJ).isPreconnected (ha.mono hsub)
      (fun x hx => haT x (hsub hx)) (fun x hx => hre x (hsub hx) (hJV x.1 x.2 hx.2))
      (x₀ := (0, τ₀)) (x := (1, τ)) ⟨mem_univ _, h1⟩ h2 ⟨mem_univ _, hτ⟩
  have hδ' : 0 < min δ (2 * π) := lt_min hδ Real.two_pi_pos
  refine ⟨fun τ => a (1, τ), fun τ => b (1, τ), hline ha 1, hline hb' 1, fun τ hτ => ?_,
    fun τ hτ => ?_, ?_, ?_, e (1, 0), hlim0 1, ?_⟩
  · have h1 := haT (1, τ) ⟨mem_univ _, hτ⟩
    rw [← hL1]
    exact h1
  · have h1 := hbR (1, τ) ⟨mem_univ _, hτ⟩
    rw [← hL1]
    exact h1
  · have h1 := hstrip (m := 0) inferInstance (convex_Ioo 0 (min δ (2 * π)))
      (Ioo_subset_Ioo_right (min_le_right _ _)) (Ioo_mem_nhdsGT hδ')
      (fun t τ hτ => (hl _ τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩).1.ne')
      (by simpa using h0.start)
    simpa using h1
  · have h1 := hstrip (m := 2 * n + 1) inferInstance (convex_Ioo (2 * π - min δ (2 * π)) (2 * π))
      (Ioo_subset_Ioo_left (by linarith [min_le_right δ (2 * π)]))
      (Ioo_mem_nhdsLT (by linarith)) (fun t τ hτ => ?_) (by
        refine h0.stop.mono fun τ hτ => ?_
        push_cast
        rwa [add_div, mul_div_cancel_left₀ _ two_ne_zero])
    · refine h1.mono fun τ hτ => ?_
      push_cast at hτ
      rwa [add_div, mul_div_cancel_left₀ _ two_ne_zero] at hτ
    · have h2 := (hl (projIcc 0 1 zero_le_one t) (2 * π - τ)
        ⟨by linarith [hτ.2], by linarith [hτ.1, min_le_left δ (2 * π)]⟩).2
      rw [← frameVelocity_add_two_pi hc, neg_sub, sub_add_cancel] at h2
      exact h2.ne
  · have h3 := hk (1, 0) (mem_univ _)
    rw [← hkn]
    simp only [zero_add] at h3
    rw [← h3]
    exact hlim1 1

end FurtherProofs.KuperbergFramed
