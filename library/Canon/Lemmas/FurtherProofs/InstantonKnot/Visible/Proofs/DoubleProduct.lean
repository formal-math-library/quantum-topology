/-
The double of a surface bundle over the circle, cut along a fibre, is a product.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate

/-!
# The double of a surface bundle

A map `E` of a closed three-manifold to the circle without critical points is a surface bundle.  The
double of the complement of a fibre is then the product of the surface with the circle, and the
angle of the double is the projection up to a quarter turn.

## Main results

* `FurtherProofs.InstantonKnot.exists_turnRate_eq_one`: a field along which `E` turns at unit
  speed.
* `FurtherProofs.InstantonKnot.isProduct_double`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible Manifold
open Canon.Sutured (turnRate)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {E : N → ℂ}

/-- A map to the circle without critical points has a smooth field along which it turns at unit
speed. -/
theorem exists_turnRate_eq_one [SigmaCompactSpace N] (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E)
    (h1 : ∀ x, ‖E x‖ = 1) (h0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) :
    ∃ X : N → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) ∧
      ∀ x, turnRate X E x = 1 := by
  have hd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x := fun x => hE.mdifferentiableAt (by simp)
  let D : N → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := fun x => mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x
  let t : (x : N) → Set (TangentSpace (𝓡 3) x) := fun x => {v | (conj (E x) * D x v).im = 1}
  have ht : ∀ x, Convex ℝ (t x) := fun x => convex_hyperplane
    (imCLM.comp ((conj (E x) • (1 : ℂ →L[ℝ] ℂ)).comp (D x))).toLinearMap.isLinear 1
  suffices hloc : ∀ x₀ : N, ∃ U ∈ 𝓝 x₀, ∃ s : (x : N) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, s y ∈ t y by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3)
      (TangentSpace (𝓡 3)) (n := ⊤) t ht hloc
    exact ⟨s, s.contMDiff, fun x => (turnRate_eq_im (hd x)).trans (hs x)⟩
  intro x₀
  -- near a point the sine of the angle has a field along which it grows
  let f : N → ℝ := fun y => (conj (E x₀) * E y).im
  let g : N → ℝ := fun y => (conj (E x₀) * E y).re
  have hmul : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => conj (E x₀) * E y :=
    (contDiff_const.mul contDiff_id).contMDiff.comp hE
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := imCLM.contDiff.contMDiff.comp hmul
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := reCLM.contDiff.contMDiff.comp hmul
  have hfd : ∀ y (v : EuclideanSpace ℝ (Fin 3)),
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v : ℝ) = (conj (E x₀) * D y v).im := fun y v => by
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f y
        (imCLM.comp ((conj (E x₀) • (1 : ℂ →L[ℝ] ℂ)).comp (D y))) :=
      imCLM.hasMFDerivAt.comp y ((conj (E x₀) • (1 : ℂ →L[ℝ] ℂ)).hasMFDerivAt.comp y
        (hd y).hasMFDerivAt)
    rw [h2.mfderiv]
    rfl
  have hx₀ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x₀ ≠ 0 := fun h => h0 x₀ <| by
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : (conj (E x₀) * D x₀ v).im = 0 := (hfd x₀ v).symm.trans (by rw [h]; rfl)
    have h3 : (conj (E x₀) * D x₀ v).re = 0 := re_conj_mul_eq_zero h1 (hd x₀).hasMFDerivAt v
    exact (mul_eq_zero.1 (Complex.ext h3 h2)).resolve_left ((map_ne_zero _).2 (norm_pos_iff.1
      (h1 x₀ ▸ one_pos)))
  obtain ⟨U, hU, Z, hZ, hZ1⟩ := exists_local_field_mfderiv_eq_one hf hx₀
  have key : ∀ (y : N) (v : EuclideanSpace ℝ (Fin 3)), (conj (E x₀) * D y v).im = 1 →
      (conj (E y) * D y (g y • v)).im = 1 := fun y v h2 => by
    have h3 : (conj (E y) * D y v).re = 0 := re_conj_mul_eq_zero h1 (hd y).hasMFDerivAt v
    have h4 : E y * conj (E y) = 1 := by rw [mul_conj, normSq_eq_norm_sq, h1]; norm_num
    have h5 : conj (E x₀) * D y v = conj (E x₀) * E y * ((conj (E y) * D y v).im * I) := by
      rw [show ((conj (E y) * D y v).im * I : ℂ) = conj (E y) * D y v from
        Complex.ext (by simp [h3]) (by simp)]
      linear_combination -(conj (E x₀) * D y v) * h4
    rw [map_smul, mul_smul_comm, smul_im, smul_eq_mul, ← h2, h5]
    simp [g]
  exact ⟨U, hU, fun y => g y • Z y, hg.contMDiffOn.smul_section hZ,
    fun y hy => key y (Z y) ((hfd y (Z y)).symm.trans (hZ1 y hy))⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {J : S × ℝ → N} {ρ r : ℝ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The fibre of a collar is immersed. -/
theorem injective_mfderiv_fibre (hJ : IsCollar E J ρ) (s : S) :
    Injective (mfderiv (𝓡 2) (𝓡 3) (fun s => J (s, 0)) s) := by
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, 0)
  have hL : Injective L := ((hJ.isLocalDiffeomorphAt s 0
    ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  have h1 : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun s' : S => (s', (0 : ℝ))) s
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    mfderiv_prod_left (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x₀ := s) (y₀ := (0 : ℝ)) ▸
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 2) (𝓡 3) (fun s => J (s, 0)) s
      (L.comp (ContinuousLinearMap.inl ℝ _ ℝ)) :=
    (hJ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp s h1
  rw [h2.mfderiv]
  exact hL.comp fun v w h => congrArg Prod.fst h

variable [IsManifold (𝓡 2) ∞ S]

omit [T2Space N] in
/-- A map into a double is a local diffeomorphism if its projection is one after a change of the
last coordinate, and this and the height have no common critical points. -/
theorem isLocalDiffeomorph_double {u : N → ℝ} (H : RegularZero 3 u) {F : S × ℝ → N}
    (hF : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F) {f : S × ℝ → H.Double} {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgh : ∀ t, deriv g t = 0 → deriv h t ≠ 0)
    (hfF : ∀ s t, H.proj (f (s, t)) = F (s, g t)) (hfh : ∀ s t, H.height (f (s, t)) = h t) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f := by
  let G : S × ℝ → S × ℝ := fun p => (p.1, g p.2)
  have hG : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G :=
    contMDiff_fst.prodMk (hg.contMDiff.comp contMDiff_snd)
  have hfF' : H.proj ∘ f = F ∘ G := funext fun p => hfF p.1 p.2
  have hfh' : H.height ∘ f = h ∘ Prod.snd := funext fun p => hfh p.1 p.2
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f := by
    refine contMDiffOn_univ.1 (H.contMDiffOn_iff_comp.2 ⟨?_, ?_⟩)
    · exact hfF' ▸ (hF.contMDiff.comp hG).contMDiffOn
    · exact hfh' ▸ (hh.contMDiff.comp contMDiff_snd).contMDiffOn
  rintro ⟨s, t⟩
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (s, t)
  have hL : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (s, t) L :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 ?_
    rintro ⟨v, τ⟩ hv
    let M : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F (G (s, t))
    have hM : Injective M := ((hF (G (s, t))).mfderivToContinuousLinearEquiv (by simp)).injective
    let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) H.proj (f (s, t))
    let Q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H.height (f (s, t))
    have hg' := ((hg.differentiable (by simp)) t).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have hh' := ((hh.differentiable (by simp)) t).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have h1 : M (v, τ * deriv g t) = P (L (v, τ)) := by
      have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G (s, t) _ :=
        (hasMFDerivAt_fst (s, t)).prodMk (hg'.comp (s, t) (hasMFDerivAt_snd (s, t)))
      have h3 := (hF.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t) h2
      have h4 := (H.contMDiff_proj.mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t) hL
      exact DFunLike.congr_fun (hasMFDerivAt_unique h3 (hfF' ▸ h4)) (v, τ)
    have h2 : τ * deriv h t = Q (L (v, τ)) := by
      have h3 := hh'.comp (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (f := (Prod.snd : S × ℝ → ℝ)) (s, t)
        (hasMFDerivAt_snd (s, t))
      have h4 := (H.contMDiff_height.mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t) hL
      exact DFunLike.congr_fun (hasMFDerivAt_unique h3 (hfh' ▸ h4)) (v, τ)
    rw [hv, map_zero] at h1 h2
    have h3 : (v, τ * deriv g t) = 0 := hM (h1.trans (map_zero M).symm)
    refine Prod.ext (show v = 0 from congrArg Prod.fst h3) ?_
    by_contra hτ
    exact hgh t ((mul_eq_zero.1 (congrArg Prod.snd h3)).resolve_left hτ)
      ((mul_eq_zero.1 h2).resolve_left hτ)
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall hf) ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hinj⟩

/-- A unit number has an angle in turns, counted from `i`. -/
theorem exists_mem_Ico_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) 1, z = I * exp ((2 * Real.pi * t : ℝ) * I) := by
  let a := arg (-I * z) / (2 * Real.pi)
  refine ⟨Int.fract a, ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩, ?_⟩
  have h1 := norm_mul_exp_arg_mul_I (-I * z)
  rw [norm_mul, norm_neg, norm_I, hz, one_mul, ofReal_one, one_mul] at h1
  have h2 : 2 * Real.pi * Int.fract a = arg (-I * z) - ⌊a⌋ * (2 * Real.pi) := by
    rw [← Int.self_sub_floor, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    ring
  rw [h2, ofReal_sub, sub_mul, exp_sub, h1, ofReal_mul, ofReal_intCast, mul_assoc,
    show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; rfl,
    exp_int_mul_two_pi_mul_I, div_one, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

variable [CompactSpace N]

/-- **The double of a surface bundle is a product.**  The angle of the double, turned by a quarter,
is the projection to the circle. -/
theorem isProduct_double (hJ : IsCollar E J ρ) (H : IsFold 3 E r)
    (hE : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) : IsProduct S fun y => -I * H.angle y := by
  obtain ⟨X, hX, hturn⟩ := exists_turnRate_eq_one H.contMDiff H.norm_eq_one hE
  obtain ⟨Θ, hΘ, hΘ0, hadd, -, -, hEΘ⟩ := exists_turningFlow H.contMDiff H.norm_eq_one hX hturn
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hr := H.mem_Ioo
  -- the surface bundle is swept out by the fibre
  let j : S → N := fun s => J (s, 0)
  have hj1 : ∀ s, E (j s) = 1 := fun s => by simp [j, hJ.apply_eq s 0 h0]
  have hsweep := isLocalDiffeomorph_sweep (n := 2) hΘ hΘ0 hadd H.contMDiff hEΘ
    (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) (injective_mfderiv_fibre hJ) hj1
  -- the time of the flow and the height
  let c : ℝ → ℝ := fun t => r * Real.cos (2 * Real.pi * t)
  let h : ℝ → ℝ := fun t => -(r * Real.sin (2 * Real.pi * t))
  have hch : ∀ t, h t ^ 2 + c t ^ 2 = r ^ 2 := fun t => by
    simp only [c, h]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have harg : ∀ s t, arg (-E (Θ (c t - Real.pi) (j s))) = c t := fun s t => by
    have h1 : -E (Θ (c t - Real.pi) (j s)) = exp (c t * I) := by
      rw [hEΘ, hj1, mul_one, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one, neg_neg]
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (by linarith [hch t, sq_nonneg (h t)]) hr.1.le :
      |c t| ≤ r)
    rw [h1, arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨by linarith [hr.2], by linarith [hr.2]⟩
  let f : S × ℝ → H.Double := fun p =>
    H.pointOf (Θ (c p.2 - Real.pi) (j p.1)) (h p.2) (by rw [harg, hch])
  have hangle : ∀ s t, H.angle (f (s, t)) = I * exp ((2 * Real.pi * t : ℝ) * I) := fun s t => by
    refine Complex.ext ?_ ?_
    · show h t / r = _
      rw [I_mul_re, exp_ofReal_mul_I_im, neg_div, mul_div_cancel_left₀ _ hr.1.ne']
    · show arg (-E (Θ (c t - Real.pi) (j s))) / r = _
      rw [I_mul_im, exp_ofReal_mul_I_re, harg, mul_div_cancel_left₀ _ hr.1.ne']
  refine ⟨f, ?_, fun s t => ?_, ⟨fun _ _ => mem_univ _, ?_, fun y _ => ?_⟩, fun s t => ?_⟩
  · have hc : ∀ t, HasDerivAt (fun t => c t - Real.pi) (h t * (2 * Real.pi)) t := fun t =>
      ((((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id' t).const_mul (2 * Real.pi))).const_mul
        r).sub_const _).congr_deriv (by simp only [h]; ring)
    have hh : ∀ t, HasDerivAt h (-(c t * (2 * Real.pi))) t := fun t =>
      (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id' t).const_mul (2 * Real.pi))).const_mul
        r).neg.congr_deriv (by simp only [c]; ring)
    have hcos : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * Real.pi * t) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hsin : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * t) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    refine isLocalDiffeomorph_double H.regularZero hsweep ((contDiff_const.mul hcos).sub
      contDiff_const) (contDiff_const.mul hsin).neg (fun t h1 h2 => ?_) (fun _ _ => rfl)
      fun _ _ => rfl
    rw [(hc t).deriv] at h1
    rw [(hh t).deriv] at h2
    have h3 := hch t
    rw [(mul_eq_zero.1 h1).resolve_right Real.two_pi_pos.ne',
      (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_right Real.two_pi_pos.ne'] at h3
    exact pow_ne_zero 2 hr.1.ne' (h3.symm.trans (by norm_num))
  · have h1 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    refine H.regularZero.ext_double ?_ ?_
    · show Θ (c (t + 1) - Real.pi) (j s) = Θ (c t - Real.pi) (j s)
      simp only [c, h1, Real.cos_add_two_pi]
    · show h (t + 1) = h t
      simp only [h, h1, Real.sin_add_two_pi]
  · rintro ⟨s, t⟩ ⟨-, ht⟩ ⟨s', t'⟩ ⟨-, ht'⟩ he
    have h1 := congrArg H.angle he
    rw [hangle, hangle] at h1
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ I_ne_zero h1)
    have h2 : t = t' + k := by
      push_cast at hk
      have h3 : (t : ℂ) = t' + k := mul_right_cancel₀ two_pi_I_ne_zero (by linear_combination hk)
      exact_mod_cast h3
    obtain rfl : k = 0 := by
      have h3 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
      have h4 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
      exact le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h4)) (by exact_mod_cast h3)
    rw [Int.cast_zero, add_zero] at h2
    subst h2
    have h3 : Θ (c t - Real.pi) (j s) = Θ (c t - Real.pi) (j s') := congrArg H.proj he
    have h4 := congrArg (Θ (-(c t - Real.pi))) h3
    rw [← hadd, ← hadd, neg_add_cancel, hΘ0, hΘ0] at h4
    have h5 : (s, (0 : ℝ)) = (s', 0) := hJ.injOn ⟨mem_univ _, h0⟩ ⟨mem_univ _, h0⟩ h4
    exact Prod.ext (show s = s' from congrArg Prod.fst h5) rfl
  · obtain ⟨t, ht, hty⟩ := exists_mem_Ico_eq (H.norm_angle y)
    have h1 : E (Θ (-(c t - Real.pi)) (H.proj y)) = 1 := by
      have h2 : ((-(c t - Real.pi) : ℝ) * I + r * (H.angle y).im * I : ℂ) = Real.pi * I := by
        rw [hty, I_mul_im, exp_ofReal_mul_I_re]
        simp only [c]
        push_cast
        ring
      rw [hEΘ, H.apply_proj, mul_neg, ← exp_add, h2, exp_pi_mul_I, neg_neg]
    obtain ⟨s, hs⟩ := hJ.exists_eq _ (by rw [h1, arg_one, abs_zero]; exact hJ.pos)
    rw [h1, arg_one] at hs
    refine ⟨(s, t), ⟨mem_univ _, ht⟩, H.regularZero.ext_double ?_ ?_⟩
    · show Θ (c t - Real.pi) (j s) = H.proj y
      rw [show j s = _ from hs, ← hadd, add_neg_cancel, hΘ0]
    · have h2 : (H.angle y).re = H.height y / r := rfl
      rw [hty, I_mul_re, exp_ofReal_mul_I_im, eq_div_iff hr.1.ne'] at h2
      show h t = H.height y
      rw [← h2, neg_mul, mul_comm]
  · show -I * H.angle (f (s, t)) = _
    rw [hangle, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    push_cast
    rfl

end FurtherProofs.InstantonKnot
