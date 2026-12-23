/-
A map of the sphere carrying a tube of a knot to the tube of the great circle of the same framing.
-/
import Canon.Lemmas.DehnSurgery.TubeFraming
import Canon.Lemmas.Knot.Solvable.FramingLift
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Analysis.Complex.Tietze

/-!
# The collapse of a knot exterior onto that of the unknot

Let `T` be a positive tube of a knot of the 3-sphere whose parallel has linking number `n` with
the knot.  The knot has a circle-valued map on its exterior which is `e^{i(nt + s)}` at the point
`(t, e^{is})` of the boundary torus.  With an extension of the longitudinal coordinate to a map
into the disc, this gives a map of the sphere which is `T (t, w) ↦ tube n (t, w)` on the closed
tube and carries the exterior of `T` into the exterior of the tube `tube n` of the great circle.

## Main results

* `Knot.Tube.exists_circleMap_framing`: the lift of the circle-valued map with periods `n` and `1`.
* `Kirby.ExoticTrace.exists_sphereMap_framing`: the map of the sphere.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

/-- A circle-valued map on a knot complement whose lift to the torus of a positive tube of framing
`n` has period `n` along the parallel and `1` along the meridian. -/
theorem exists_circleMap_framing
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {n : ℤ}
    (hn : (T.corePair 0).sphereLinkingNumber 0 1 = n) :
    ∃ (u : C(↥(range (K 0))ᶜ, Circle)) (F : C(ℝ × ℝ, ℝ)),
      (∀ t s : ℝ, Circle.exp (F (t, s)) = u ⟨T 0 (t, Complex.exp (s * Complex.I)),
        T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩) ∧
      (∀ t s, F (t + 2 * Real.pi, s) = F (t, s) + n * (2 * Real.pi)) ∧
      ∀ t s, F (t, s + 2 * Real.pi) = F (t, s) + 2 * Real.pi := by
  -- normalise the period along the meridian
  obtain ⟨u, F, hF, hb⟩ : ∃ (u : C(↥(range (K 0))ᶜ, Circle)) (F : C(ℝ × ℝ, ℝ)),
      (∀ t s : ℝ, Circle.exp (F (t, s)) = u ⟨T 0 (t, Complex.exp (s * Complex.I)),
        T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩) ∧
      ∀ t s, F (t, s + 2 * Real.pi) = F (t, s) + 2 * Real.pi := by
    obtain ⟨u, F, hF, hb | hb⟩ := T.exists_circleMap_lift
    · exact ⟨u, F, hF, hb⟩
    · refine ⟨⟨fun x => (u x)⁻¹, u.continuous.inv⟩, ⟨fun p => -F p, F.continuous.neg⟩,
        fun t s => ?_, fun t s => ?_⟩
      · show Circle.exp (-F (t, s)) = (u _)⁻¹
        rw [Circle.exp_neg, hF]
      · show -F (t, s + 2 * Real.pi) = -F (t, s) + 2 * Real.pi
        rw [hb]
        ring
  refine ⟨u, F, hF, ?_, hb⟩
  obtain ⟨a, b, ha, -⟩ := T.exists_periods_lift 0 u F hF
  obtain ⟨hp, hm⟩ := T.winding_eq_of_lift 0 u F hF (a := a) (b := 1) (by simpa using ha 0 0)
    (by simpa using hb 0 0)
  have hk : T.HasFraming 0 n := (T.hasFraming_iff_corePair hT 0 n).2 hn
  let Φ := Abelianization.lift ((Circle.fundamentalGroupEquiv
    (u (T.framingBase 0))).toMonoidHom.comp (FundamentalGroup.map u (T.framingBase 0)))
  have h1 : Φ (T.parallelHomology 0) = Φ (T.meridianHomology 0) ^ n := by
    rw [← map_zpow]
    exact congrArg Φ hk
  simp only [Φ, parallelHomology, meridianHomology, Abelianization.lift_apply_of,
    MonoidHom.coe_comp, comp_apply, MulEquiv.coe_toMonoidHom, hp, hm] at h1
  have h2 : a = n := by
    have h := congrArg Multiplicative.toAdd h1
    rwa [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul, mul_one] at h
  exact fun t s => h2 ▸ ha t s

end Knot.Tube

namespace Kirby.ExoticTrace

/-- A function on a compact space that is constant on the fibres of a map into a normal Hausdorff
space extends through that map. -/
theorem exists_extension_of_fibre {X S Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace S] [T2Space S] [NormalSpace S] [TopologicalSpace Y]
    [TietzeExtension.{0} Y] (p : C(X, S)) (f : C(X, Y))
    (h : ∀ x x', p x = p x' → f x = f x') : ∃ g : C(S, Y), ∀ x, g (p x) = f x := by
  let q : C(X, range p) := ⟨rangeFactorization p, p.continuous.subtype_mk _⟩
  have hq : IsQuotientMap q :=
    IsQuotientMap.of_compact_t2 q.continuous rangeFactorization_surjective
  let g₀ : C(range p, Y) := hq.lift f fun x x' hx => h x x' (congrArg Subtype.val hx)
  obtain ⟨g, hg⟩ := g₀.exists_restrict_eq (isCompact_range p.continuous).isClosed
  refine ⟨g, fun x => ?_⟩
  have h1 := congrArg (fun k : C(range p, Y) => k (q x)) hg
  have h2 : g₀ (q x) = f x :=
    DFunLike.congr_fun (hq.lift_comp f fun x x' hx => h x x' (congrArg Subtype.val hx)) x
  exact h1.trans h2

/-- A pair of complex numbers as a point of four-space. -/
def pairVec (z w : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[z.re, z.im, w.re, w.im]

/-- The norm of a pair. -/
theorem norm_pairVec_sq (z w : ℂ) : ‖pairVec z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [pairVec, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A point of the twisted tube is a normalised pair. -/
theorem tubeFun_eq_smul_pairVec (n : ℤ) (t : ℝ) (w : ℂ) :
    Knot.SphereTube.tubeFun n (t, w) = (Knot.SphereTube.rho (t, w))⁻¹ •
      pairVec (Complex.exp (t * Complex.I)) (Knot.SphereTube.twist n (t, w)) := by
  simp [Knot.SphereTube.tubeFun, pairVec, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The retraction of the plane onto the closed unit disc. -/
def discClamp (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

/-- The retraction is continuous. -/
theorem continuous_discClamp : Continuous discClamp :=
  ((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

/-- The retraction lands in the disc. -/
theorem norm_discClamp_le (z : ℂ) : ‖discClamp z‖ ≤ 1 := by
  have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [discClamp, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h, inv_mul_le_one₀ h]
  exact le_max_right _ _

/-- The retraction fixes the unit circle. -/
theorem discClamp_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : discClamp z = z := by
  simp [discClamp, h]

/-- **The map of the sphere.**  It is `T (t, w) ↦ tube n (t, w)` on the closed tube and carries
the exterior into the exterior. -/
theorem exists_sphereMap_framing
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {n : ℤ}
    (hn : (T.corePair 0).sphereLinkingNumber 0 1 = n) :
    ∃ G : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → G (T 0 (t, w)) = Knot.SphereTube.tube n 0 (t, w)) ∧
      ∀ x, x ∉ T.openTube → G x ∉ (Knot.SphereTube.tube n).openTube := by
  classical
  obtain ⟨u, F, hF, hFa, hFb⟩ := T.exists_circleMap_framing hT hn
  have hθ0 : 0 < 2 * Real.pi := Real.two_pi_pos
  have : CompactSpace ↥(Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  -- the periodic difference, extended to the sphere
  obtain ⟨H, hH⟩ : ∃ H : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ), ∀ t s : ℝ,
      H (T 0 (t, Complex.exp (s * Complex.I))) = F (t, s) - n * t - s := by
    have h1 : ∀ s, Periodic (fun t => F (t, s) - n * t - s) (2 * Real.pi) := fun s t => by
      show F (t + (2 * Real.pi), s) - n * (t + (2 * Real.pi)) - s = F (t, s) - n * t - s
      rw [hFa]
      ring
    have h2 : ∀ t, Periodic (fun s => F (t, s) - n * t - s) (2 * Real.pi) := fun t s => by
      show F (t, s + (2 * Real.pi)) - n * t - (s + (2 * Real.pi)) = F (t, s) - n * t - s
      rw [hFb]
      ring
    have hfib : ∀ t s t' s' : ℝ, T 0 (t, Complex.exp (s * Complex.I)) =
        T 0 (t', Complex.exp (s' * Complex.I)) →
          F (t, s) - n * t - s = F (t', s') - n * t' - s' := fun t s t' s' h => by
      obtain ⟨-, hw, k, hk⟩ := T.injective h
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
      have hs : s = s' + m * (2 * Real.pi) := by
        have := congrArg Complex.im hm
        simpa using this
      obtain rfl : t = t' + k * (2 * Real.pi) := by linarith
      rw [hs]
      exact ((h1 _).int_mul k t').trans ((h2 t').int_mul m s')
    obtain ⟨H, hH⟩ := exists_extension_of_fibre
      (X := ↥(Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
      ⟨fun p => T 0 (p.1.1, Complex.exp (p.1.2 * Complex.I)),
        (T.contMDiff 0).continuous.comp (by fun_prop)⟩
      ⟨fun p => F (p.1.1, p.1.2) - n * p.1.1 - p.1.2, by fun_prop⟩
      fun p p' h => hfib _ _ _ _ h
    refine ⟨H, fun t s => ?_⟩
    have hkt : ∃ t' ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ w, T 0 (t, w) = T 0 (t', w) :=
      ⟨toIcoMod hθ0 0 t, Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hθ0 0 t), fun w => by
        conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hθ0 0 t, zsmul_eq_mul]
        exact T.periodic_int 0 _ _ w⟩
    obtain ⟨t₁, ht₁, htT⟩ := hkt
    let s₁ := toIcoMod hθ0 0 s
    have hs₁ : s₁ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hθ0 0 s)
    have he : T 0 (t, Complex.exp (s * Complex.I)) = T 0 (t₁, Complex.exp (s₁ * Complex.I)) := by
      rw [htT]
      refine congrArg (fun z => T 0 (t₁, z)) (Complex.exp_eq_exp_iff_exists_int.2
        ⟨toIcoDiv hθ0 0 s, ?_⟩)
      conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hθ0 0 s, zsmul_eq_mul]
      simp only [s₁]
      push_cast
      ring
    rw [hfib t s t₁ s₁ he, he]
    exact hH ⟨(t₁, s₁), ht₁, hs₁⟩
  -- the two coordinates of the tube, extended to the sphere
  let p : C(↥(Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun q => T 0 q.1, (T.contMDiff 0).continuous.comp continuous_subtype_val⟩
  have : CompactSpace ↥(Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hred : ∀ t : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 →
      ∃ q : ↥(Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1), p q = T 0 (t, w) ∧ q.1.2 = w ∧
        ∃ k : ℤ, t = q.1.1 + k * (2 * Real.pi) := fun t w hw => by
    refine ⟨⟨(toIcoMod hθ0 0 t, w), Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hθ0 0 t),
      mem_closedBall_zero_iff.2 hw⟩, ?_, rfl, toIcoDiv hθ0 0 t, ?_⟩
    · show T 0 (toIcoMod hθ0 0 t, w) = _
      conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul hθ0 0 t, zsmul_eq_mul]
      exact (T.periodic_int 0 _ _ w).symm
    · rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have hex : ∀ f : C(ℝ × ℂ, ℂ), (∀ t w, f (t + (2 * Real.pi), w) = f (t, w)) →
      ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℂ),
        ∀ t w, ‖w‖ ≤ 1 → g (T 0 (t, w)) = f (t, w) := fun f hf => by
    have hper : ∀ (k : ℤ) t w, f (t + k * (2 * Real.pi), w) = f (t, w) := fun k t w =>
      (show Periodic (fun t => f (t, w)) (2 * Real.pi) from fun t => hf t w).int_mul k t
    obtain ⟨g, hg⟩ := exists_extension_of_fibre p ⟨fun q => f q.1, by fun_prop⟩
      fun q q' h => by
        obtain ⟨-, hw, k, hk⟩ := T.injective h
        show f (q.1.1, q.1.2) = f (q'.1.1, q'.1.2)
        rw [hw, show q.1.1 = q'.1.1 + k * (2 * Real.pi) by linarith, hper]
    refine ⟨g, fun t w hw => ?_⟩
    obtain ⟨q, hq, rfl, k, hk⟩ := hred t w hw
    rw [← hq, hg, hk, hper]
    rfl
  have hcos : Continuous fun q : ℝ × ℂ => Complex.exp (q.1 * Complex.I) := by fun_prop
  obtain ⟨A, hA⟩ := hex ⟨_, hcos⟩ fun t w => by
    show Complex.exp (((t + (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I)
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨B, hB⟩ := hex ⟨_, (Knot.SphereTube.contDiff_twist n).continuous⟩
    fun t w => Knot.SphereTube.twist_add_two_pi n t w
  -- the pair of coordinates on the whole sphere
  have hK : ∀ x, x ∉ T.openTube → x ∈ (range (K 0))ᶜ := by
    rintro x hx ⟨t, rfl⟩
    exact hx (T.core 0 t ▸ (T.apply_mem_openTube_iff).2 (by simp))
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    if hx : x ∈ T.openTube then 1 else (u ⟨x, hK x hx⟩ * Circle.exp (-H x) : Circle)
  have hv : ∀ x, x ∉ T.openTube → ‖v x‖ = 1 := fun x hx => by
    simp only [v, dif_neg hx]
    exact Circle.norm_coe _
  have hvc : ContinuousOn v T.openTubeᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : ↥T.openTubeᶜ =>
        ((u ⟨x, hK x x.2⟩ * Circle.exp (-H x) : Circle) : ℂ) := by fun_prop
    exact this.congr fun x => by
      show _ = v x
      simp only [v, dif_neg (show (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T.openTube
        from x.2)]
  have hvB : ∀ t w, ‖w‖ = 1 → v (T 0 (t, w)) = B (T 0 (t, w)) := fun t w hw => by
    have hmem : T 0 (t, w) ∉ T.openTube := fun h => by
      have := (T.apply_mem_openTube_iff).1 h
      linarith
    have hws : w = Complex.exp (w.arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [hB t w hw.le]
    simp only [v, dif_neg hmem, ContinuousMap.coe_mk]
    have hu : u ⟨T 0 (t, w), hK _ hmem⟩ = Circle.exp (F (t, w.arg)) := by
      rw [hF]
      exact congrArg u (Subtype.ext (congrArg (fun z => T 0 (t, z)) hws))
    have hH' : H (T 0 (t, w)) = F (t, w.arg) - n * t - w.arg :=
      (congrArg (fun z => H (T 0 (t, z))) hws).trans (hH t w.arg)
    rw [hu, hH', ← Circle.exp_add, Circle.coe_exp, Knot.SphereTube.twist]
    conv_rhs => rw [hws, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  let P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) := fun x =>
    if x ∈ T.openTube then pairVec (A x) (B x) else pairVec (discClamp (A x)) (v x)
  have hcl : ∀ x ∈ T.closedTube, ∃ t w, ‖w‖ ≤ 1 ∧ T 0 (t, w) = x := fun x hx => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    exact ⟨t, w, mem_closedBall_zero_iff.1 hw, rfl⟩
  have hPtube : ∀ t w, ‖w‖ ≤ 1 → P (T 0 (t, w)) =
      pairVec (Complex.exp (t * Complex.I)) (Knot.SphereTube.twist n (t, w)) := fun t w hw => by
    simp only [P]
    split_ifs with h
    · rw [hA t w hw, hB t w hw]
      rfl
    · have hw1 : ‖w‖ = 1 := le_antisymm hw (not_lt.1 fun hlt => h (T.apply_mem_openTube_iff.2 hlt))
      rw [hA t w hw, hvB t w hw1, hB t w hw,
        discClamp_of_norm_eq_one (z := ContinuousMap.mk _ hcos (t, w))
          (by exact Complex.norm_exp_ofReal_mul_I t)]
      rfl
  have hPc : Continuous P := by
    have hpv : Continuous fun q : ℂ × ℂ => pairVec q.1 q.2 := by
      unfold pairVec
      fun_prop
    have hcT : IsClosed T.closedTube := by
      have : T.closedTube = range p := by
        refine Subset.antisymm (fun x hx => ?_) ?_
        · obtain ⟨t, w, hw, rfl⟩ := hcl x hx
          obtain ⟨q, hq, -⟩ := hred t w hw
          exact ⟨q, hq⟩
        · rintro _ ⟨q, rfl⟩
          exact mem_iUnion.2 ⟨0, q.1, ⟨trivial, q.2.2⟩, rfl⟩
      rw [this]
      exact (isCompact_range p.continuous).isClosed
    have hcov : T.closedTube ∪ T.openTubeᶜ = univ := eq_univ_of_forall fun x => by
      by_cases h : x ∈ T.openTube
      · obtain ⟨i, q, ⟨-, hq⟩, hqx⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨i, q, ⟨trivial, ball_subset_closedBall hq⟩, hqx⟩)
      · exact Or.inr h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcT T.isOpen_openTube.isClosed_compl
    · refine ((hpv.comp (A.continuous.prodMk B.continuous)).continuousOn).congr fun x hx => ?_
      obtain ⟨t, w, hw, rfl⟩ := hcl x hx
      rw [hPtube t w hw, comp_apply, hA t w hw, hB t w hw]
      rfl
    · refine (hpv.comp_continuousOn ((continuous_discClamp.comp A.continuous).continuousOn.prodMk
        hvc)).congr fun x hx => ?_
      simp only [P, if_neg (show x ∉ T.openTube from hx), comp_apply]
  have hPne : ∀ x, P x ≠ 0 := fun x hx0 => by
    by_cases h : x ∈ T.openTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
      obtain rfl := Subsingleton.elim i 0
      have hw' : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
      have := norm_pairVec_sq (Complex.exp (t * Complex.I)) (Knot.SphereTube.twist n (t, w))
      rw [← hPtube t w hw', hx0, norm_zero, Complex.norm_exp_ofReal_mul_I] at this
      nlinarith [norm_nonneg (Knot.SphereTube.twist n (t, w))]
    · have h1 := norm_pairVec_sq (discClamp (A x)) (v x)
      simp only [P, if_neg h] at hx0
      rw [hx0, norm_zero, hv x h] at h1
      nlinarith [norm_nonneg (discClamp (A x))]
  let G : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun x => ⟨‖P x‖⁻¹ • P x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hPne x))])⟩,
      ((hPc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hPne x)).smul hPc).subtype_mk _⟩
  refine ⟨G, fun t w hw => Subtype.ext ?_, fun x hx hmem => ?_⟩
  · show ‖P (T 0 (t, w))‖⁻¹ • P (T 0 (t, w)) = Knot.SphereTube.tubeFun n (t, w)
    rw [tubeFun_eq_smul_pairVec, hPtube t w hw]
    congr 2
    rw [← Real.sqrt_sq (norm_nonneg (pairVec _ _)), norm_pairVec_sq,
      Complex.norm_exp_ofReal_mul_I, Knot.SphereTube.norm_twist, one_pow]
    rfl
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hmem
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have he' : Knot.SphereTube.tubeFun n (t, w) = ‖P x‖⁻¹ • P x := congrArg Subtype.val he
    simp only [P, if_neg hx] at he'
    have hr : 0 < Knot.SphereTube.rho (t, w) := Knot.SphereTube.rho_pos _
    set c := ‖pairVec (discClamp (A x)) (v x)‖⁻¹ with hc
    rw [tubeFun_eq_smul_pairVec] at he'
    -- compare the squares of the two complex coordinates
    have key : ∀ (a : ℝ) (z z' : ℂ), (a • pairVec z z') 0 ^ 2 + (a • pairVec z z') 1 ^ 2 =
        a ^ 2 * ‖z‖ ^ 2 ∧
        (a • pairVec z z') 2 ^ 2 + (a • pairVec z z') 3 ^ 2 = a ^ 2 * ‖z'‖ ^ 2 := fun a z z' => by
      constructor <;> · simp [pairVec, Complex.sq_norm, Complex.normSq_apply]; ring
    obtain ⟨k1, k2⟩ := key (Knot.SphereTube.rho (t, w))⁻¹ (Complex.exp (t * Complex.I))
      (Knot.SphereTube.twist n (t, w))
    obtain ⟨k3, k4⟩ := key c (discClamp (A x)) (v x)
    rw [he', k3, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one] at k1
    rw [he', k4, Knot.SphereTube.norm_twist, hv x hx, one_pow, mul_one] at k2
    have hd : ‖discClamp (A x)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_discClamp_le _)
    have hr2 : 0 < (Knot.SphereTube.rho (t, w))⁻¹ ^ 2 := by positivity
    have hw2 : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hw' two_ne_zero
    nlinarith [sq_nonneg c]

end Kirby.ExoticTrace

end
