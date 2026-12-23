/-
The velocities of symmetries of maps of the half plane, moved by symmetries and along arcs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Oriented

/-!
# Velocities of symmetries

The velocities of the affine symmetries of a map and of the scalings of its covectors are linear in
the parameters, are carried to such velocities by the symmetries, and are continuous along smooth
arcs.

## Main results

* `KnotContact.HalfMap.symmetryField_add_smul`, `KnotContact.HalfMap.symmetryField_move`
* `KnotContact.IsCrossing.move`: velocities that cross the symmetries do so after a symmetry.
* `KnotContact.IsSmoothArcAt.continuousAt_arcVelocity`,
  `KnotContact.IsSmoothArcAt.continuousAt_symmetryField`
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

variable {S : Subgroup ℝˣ} {u : HalfMap}

/-- The velocities of the symmetries are linear in the parameters. -/
theorem HalfMap.symmetryField_add_smul (u : HalfMap) (a b c a' b' c' r : ℝ) :
    u.symmetryField (a + r * a') (b + r * b') (c + r * c') =
      u.symmetryField a b c + r • u.symmetryField a' b' c' := by
  funext z
  have h : ((a + r * a' : ℝ) : ℂ) * z + ((b + r * b' : ℝ) : ℂ) =
      (a * z + b) + r • (a' * z + b' : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [Pi.add_apply, Pi.smul_apply, HalfMap.symmetryField, HalfMap.symmetryField,
    HalfMap.symmetryField, h, map_add, map_smul]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, smul_add, add_smul, mul_smul]
    abel

/-- The velocities of the symmetries of a map that is moved by a symmetry. -/
theorem HalfMap.symmetryField_move {g : SL(2, ℝ)} (hg : g 1 0 = 0) (c : ℝ) {z : ℍ}
    (hu : DifferentiableAt ℝ u.toComplex (g • z : ℍ)) (a b d : ℝ) :
    (HalfMap.move g c u).symmetryField a b d z =
      ((u.symmetryField a ((g • I : ℍ).im * b - a * (g • I : ℍ).re) d (g • z)).1,
        c • (u.symmetryField a ((g • I : ℍ).im * b - a * (g • I : ℍ).re) d (g • z)).2) := by
  set α := (g • I : ℍ).im with hα
  set β := (g • I : ℍ).re with hβ
  have hgz (z : ℍ) : ((g • z : ℍ) : ℂ) = α * z + β := coe_smul_of_apply_eq_zero hg z
  have h1 : HasFDerivAt (fun w : ℂ => (α * w + β : ℂ)) (α • ContinuousLinearMap.id ℝ ℂ) z := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) (z : ℂ)).const_smul α).add_const (β : ℂ)
  have h2 : (HalfMap.move g c u).toComplex =ᶠ[𝓝 (z : ℂ)] fun w =>
      ((u.toComplex (α * w + β)).1, c • (u.toComplex (α * w + β)).2) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
    have h3 := HalfMap.toComplex_coe (HalfMap.move g c u) ⟨w, hw⟩
    refine h3.trans ?_
    rw [← hgz ⟨w, hw⟩, HalfMap.toComplex_coe]
    rfl
  have h3 := hu.hasFDerivAt
  rw [hgz] at h3
  have h4 := h3.comp (z : ℂ) h1
  have h5 := (h4.fst.prodMk (h4.snd.const_smul c)).congr_of_eventuallyEq h2
  have h6 : α • ((a * z + b : ℂ)) = a * (α * z + β : ℂ) + ((α * b - a * β : ℝ) : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    ring
  have h7 : (HalfMap.move g c u) z = ((u (g • z)).1, c • (u (g • z)).2) := rfl
  rw [HalfMap.symmetryField, h5.fderiv, HalfMap.symmetryField, hgz, ← h6, h7]
  generalize (a * z + b : ℂ) = y
  rw [ContinuousLinearMap.map_smul_of_tower]
  refine Prod.ext ?_ ?_
  · simp
  · simp [smul_comm c]

variable {γ : ℝ → HalfMap} {t₀ : ℝ}

/-- The velocities of an arc and of the symmetries as values of one derivative. -/
theorem IsSmoothArcAt.fderiv_eq (h : IsSmoothArcAt γ t₀) (z : ℍ) :
    let Ψ := fun q : ℝ × ℂ => (γ q.1).toComplex q.2
    ContDiffAt ℝ 1 Ψ (t₀, z) ∧ arcVelocity γ t₀ z = fderiv ℝ Ψ (t₀, z) (1, 0) ∧
      ∀ a b c : ℝ, (γ t₀).symmetryField a b c z =
        fderiv ℝ Ψ (t₀, z) (0, a * z + b) + (0, c • (γ t₀ z).2) := by
  intro Ψ
  obtain ⟨U, hU, hsm⟩ := h
  have hz : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have h1 : ContDiffAt ℝ 1 Ψ (t₀, z) := hsm.contDiffAt (prod_mem_nhds hU hz)
  have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨h1, ?_, fun a b c => ?_⟩
  · have h3 := (h2.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk
      (hasDerivAt_const t₀ (z : ℂ)))).deriv
    rw [← h3, arcVelocity]
    exact congrArg (deriv · t₀) (funext fun s => ((γ s).toComplex_coe z).symm)
  · rw [HalfMap.symmetryField]
    have h3 := (h2.comp (z : ℂ) (hasFDerivAt_prodMk_right t₀ (z : ℂ))).fderiv
    exact congrArg (· + _) (DFunLike.congr_fun h3 _)

/-- The velocities of an arc are continuous. -/
theorem IsSmoothArcAt.continuousAt_arcVelocity (h : IsSmoothArcAt γ t₀) (z : ℍ) :
    ContinuousAt (fun q : ℝ × ℍ => arcVelocity γ q.1 q.2) (t₀, z) := by
  have h1 := ContinuousAt.comp (f := fun q : ℝ × ℍ => (q.1, (q.2 : ℂ))) (x := (t₀, z))
    ((h.fderiv_eq z).1.continuousAt_fderiv one_ne_zero)
    (continuous_fst.prodMk (continuous_coe.comp continuous_snd)).continuousAt
  exact (h1.clm_apply (continuousAt_const (y := ((1 : ℝ), (0 : ℂ))))).congr
    ((continuousAt_fst.eventually h.eventually).mono fun q hq => (hq.fderiv_eq q.2).2.1.symm)

/-- The velocities of the symmetries are continuous along an arc. -/
theorem IsSmoothArcAt.continuousAt_symmetryField (h : IsSmoothArcAt γ t₀) (a b c : ℝ) (z : ℍ) :
    ContinuousAt (fun q : ℝ × ℝ × ℍ => (γ q.1).symmetryField a q.2.1 c q.2.2) (t₀, b, z) := by
  have h0 : ContinuousAt (fun q : ℝ × ℝ × ℍ => (q.1, (q.2.2 : ℂ))) (t₀, b, z) :=
    (continuous_fst.prodMk (continuous_coe.comp continuous_snd.snd)).continuousAt
  have h1 := ContinuousAt.comp (x := (t₀, b, z)) (h.fderiv_eq z).1.continuousAt h0
  have h2 := ContinuousAt.comp (x := (t₀, b, z))
    ((h.fderiv_eq z).1.continuousAt_fderiv one_ne_zero) h0
  have h3 : Continuous fun q : ℝ × ℝ × ℍ => ((0 : ℝ), (a * q.2.2 + q.2.1 : ℂ)) :=
    continuous_const.prodMk ((continuous_const.mul (continuous_coe.comp continuous_snd.snd)).add
      (Complex.continuous_ofReal.comp continuous_snd.fst))
  refine ((h2.clm_apply h3.continuousAt).add ((continuousAt_const (y := (0 : Space))).prodMk
    (h1.snd.const_smul c))).congr ((continuousAt_fst.eventually h.eventually).mono fun q hq => ?_)
  refine Eq.trans ?_ ((hq.fderiv_eq q.2.2).2.2 a q.2.1 c).symm
  rw [← HalfMap.toComplex_coe]
  rfl

/-- Velocities that cross the symmetries do so after a symmetry. -/
theorem IsCrossing.move {V : ℍ → Phase} (hV : IsCrossing S u V) {g : SL(2, ℝ)} (hg : g 1 0 = 0)
    {c : ℝ} (hc : c ≠ 0) (hu : ∀ z : ℍ, DifferentiableAt ℝ u.toComplex z) :
    IsCrossing S (HalfMap.move g c u) fun z => ((V (g • z)).1, c • (V (g • z)).2) := by
  intro a b d e hS h
  obtain ⟨ha, hb, hd, he⟩ := hV a ((g • I : ℍ).im * b - a * (g • I : ℍ).re) d e hS
    (funext fun y => by
      have h1 := congrFun h (g⁻¹ • y)
      rw [Pi.add_apply, Pi.smul_apply, HalfMap.symmetryField_move hg c (hu _), smul_inv_smul,
        Pi.zero_apply, Prod.smul_mk, Prod.mk_add_mk, smul_comm e, ← smul_add] at h1
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      exact Prod.ext h2 ((smul_eq_zero.1 h3).resolve_left hc))
  refine ⟨ha, ?_, hd, he⟩
  rw [ha, zero_mul, sub_zero] at hb
  exact (mul_eq_zero.1 hb).resolve_left (g • I : ℍ).im_pos.ne'

/-- Smooth arcs consist of differentiable maps. -/
theorem IsSmoothArcAt.differentiableAt (h : IsSmoothArcAt γ t₀) (z : ℍ) :
    DifferentiableAt ℝ (γ t₀).toComplex z :=
  ((h.fderiv_eq z).1.differentiableAt one_ne_zero).comp (z : ℂ) (f := fun w => (t₀, w))
    (by fun_prop)

/-- A function on the half plane that is moved by the symmetries `z ↦ im w * z + re w` and scaled by
the powers of a number. -/
theorem continuous_moved {f : ℍ → Phase} (hf : Continuous f) {a : ℝ} (ha : 0 < a) :
    Continuous fun q : (ℍ × ℝ) × ℍ =>
      ((f (q.1.1.toSL2R • q.2)).1, a ^ q.1.2 • (f (q.1.1.toSL2R • q.2)).2) := by
  have h1 : Continuous fun q : (ℍ × ℝ) × ℍ => q.1.1.toSL2R • q.2 :=
    (continuous_toSL2R.comp continuous_fst.fst).smul continuous_snd
  exact (hf.comp h1).fst.prodMk ((continuous_const.rpow continuous_fst.snd
    fun _ => .inl ha.ne').smul (hf.comp h1).snd)

/-- A map that is moved by symmetries depends continuously on them. -/
theorem HalfMap.continuous_move_rpow (u : HalfMap) {a : ℝ} (ha : 0 < a) :
    Continuous fun q : ℍ × ℝ => HalfMap.move q.1.toSL2R (a ^ q.2) u :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_moved u.continuous ha)

/-- The velocity of an arc that is moved by symmetries depends continuously on them. -/
theorem IsSmoothArcAt.continuous_arcVelocity_move (h : IsSmoothArcAt γ t₀) {a : ℝ} (ha : 0 < a)
    (z : ℍ) : Continuous fun q : ℍ × ℝ => ((arcVelocity γ t₀ (q.1.toSL2R • z)).1,
      a ^ q.2 • (arcVelocity γ t₀ (q.1.toSL2R • z)).2) := by
  have h1 : Continuous (arcVelocity γ t₀) := continuous_iff_continuousAt.2 fun y =>
    (h.continuousAt_arcVelocity y).comp (f := fun y => (t₀, y)) (by fun_prop)
  exact (continuous_moved h1 ha).comp (f := fun q : ℍ × ℝ => (q, z))
    (continuous_id.prodMk continuous_const)

/-- The velocities of the symmetries of a map that is moved depend continuously on the motion. -/
theorem IsSmoothArcAt.continuous_symmetryField_move (h : IsSmoothArcAt γ t₀) {a : ℝ} (ha : 0 < a)
    (b c d : ℝ) (z : ℍ) : Continuous fun q : ℍ × ℝ =>
      (HalfMap.move q.1.toSL2R (a ^ q.2) (γ t₀)).symmetryField b c d z := by
  have h1 : Continuous fun y : ℝ × ℍ => (γ t₀).symmetryField b y.1 d y.2 :=
    continuous_iff_continuousAt.2 fun y => (h.continuousAt_symmetryField _ y.1 _ y.2).comp
      (f := fun y : ℝ × ℍ => (t₀, y.1, y.2)) (by fun_prop)
  have h2 : Continuous fun q : ℍ × ℝ => (q.1.im * c - b * q.1.re, q.1.toSL2R • z) :=
    ((by fun_prop : Continuous fun q : ℍ × ℝ => q.1.im * c - b * q.1.re)).prodMk
      ((continuous_toSL2R.comp continuous_fst).smul continuous_const)
  have h3 := h1.comp h2
  refine (h3.fst.prodMk ((continuous_const.rpow continuous_snd
    fun _ => .inl ha.ne').smul h3.snd)).congr fun q => ?_
  rw [HalfMap.symmetryField_move (by simp) _ (h.differentiableAt _), toSL2R_smul_I]
  rfl

end KnotContact

end
