/-
The full turn of a disc in the flat torus.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.FramingWinding
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The full turn of a disc in the flat torus

A small disc about the point `0` of the torus `ℝ² / ℤ²` is turned by one full turn, and a collar
of its boundary circle takes up the difference.  The diffeomorphism at the end of the turn is the
identity near `0`, and it is isotopic to the identity through diffeomorphisms which fix `0`.  But
there is no isotopy during which the differentials at `0` keep the direction of the vector `(1, 0)`.

The obstruction is a winding number.  Under an isotopy which fixes `0` the circle `s ↦ (s, 0)`
becomes a family of closed curves, which lift to curves in the plane from the origin to `(1, 0)`.
These do not return to the origin, and divided by `s` they have a direction for `s = 0` as well,
that of their velocity.  If this direction is kept, then the angle by which the direction of the
curve turns between its two ends does not depend on the time.

## Main results

* `Manifold.FlatTorus.exists_fullTurn`: the full turn and its two properties.
* `Manifold.FlatTorus.exists_continuousMap_lift`: maps from simply connected spaces to the torus
  lift to `ℝᵈ`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.FlatTorus

/-! ### The turns of a small disc -/

/-- Two points of `ℝᵈ` at a distance less than one with the same image in the torus agree. -/
theorem eq_of_proj_eq_of_norm_sub_lt {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (h : proj x = proj y) (hd : ‖y - x‖ < 1) : x = y := by
  ext i
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h i
  have h1 : |y i - x i| < 1 := (PiLp.norm_apply_le (y - x) i).trans_lt hd
  rw [hn, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
  rw [h1, Int.cast_zero, sub_eq_zero] at hn
  exact hn.symm

/-- The angle by which the point `x` of the plane moves in a full turn of a small disc about the
origin: `2π` near the origin and `0` for `‖x‖² ≥ 1 / 6`. -/
def turnAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.pi * Real.smoothTransition (2 - 12 * ‖x‖ ^ 2)

/-- The angle is smooth. -/
theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))

/-- The angle is a full turn near the origin. -/
theorem turnAngle_of_le {x : EuclideanSpace ℝ (Fin 2)} (h : ‖x‖ ^ 2 ≤ 1 / 12) :
    turnAngle x = 2 * Real.pi := by
  rw [turnAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The angle vanishes outside a small disc. -/
theorem turnAngle_of_ge {x : EuclideanSpace ℝ (Fin 2)} (h : 1 / 6 ≤ ‖x‖ ^ 2) :
    turnAngle x = 0 := by
  rw [turnAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The **twist of a small disc** about the origin by `s` turns. -/
def smallTwist (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  circleTurn (Circle.exp (s * turnAngle x)) x

/-- The twists of the disc preserve the norm. -/
theorem norm_smallTwist (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖smallTwist s x‖ = ‖x‖ := by
  rw [smallTwist, circleTurn_apply, LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe,
    one_mul, LinearIsometryEquiv.norm_map]

/-- The twist by `-s` turns is inverse to the twist by `s` turns. -/
theorem smallTwist_neg_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smallTwist s (smallTwist (-s) x) = x := by
  have h : turnAngle (smallTwist (-s) x) = turnAngle x := by
    rw [turnAngle, norm_smallTwist, turnAngle]
  rw [smallTwist, h, smallTwist, circleTurn_apply, circleTurn_apply,
    LinearIsometryEquiv.symm_apply_apply, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_mul,
    add_neg_cancel, Circle.exp_zero, Circle.coe_one, one_mul, LinearIsometryEquiv.apply_symm_apply]

/-- The twist by no turn is the identity. -/
theorem smallTwist_zero (x : EuclideanSpace ℝ (Fin 2)) : smallTwist 0 x = x := by
  rw [smallTwist, zero_mul, Circle.exp_zero, circleTurn_one, LinearEquiv.refl_apply]

/-- Outside a small disc the twists are the identity. -/
theorem smallTwist_of_ge (s : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (h : 1 / 6 ≤ ‖x‖ ^ 2) :
    smallTwist s x = x := by
  rw [smallTwist, turnAngle_of_ge h, mul_zero, Circle.exp_zero, circleTurn_one,
    LinearEquiv.refl_apply]

/-- Near the origin the twist by one turn is the identity. -/
theorem smallTwist_one_of_le {x : EuclideanSpace ℝ (Fin 2)} (h : ‖x‖ ^ 2 ≤ 1 / 12) :
    smallTwist 1 x = x := by
  rw [smallTwist, turnAngle_of_le h, one_mul, Circle.exp_two_pi, circleTurn_one,
    LinearEquiv.refl_apply]

/-- The twists are smooth in the number of turns and the point together. -/
theorem contDiff_smallTwist :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => smallTwist p.1 p.2 := by
  have h (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 * turnAngle p.2 :=
    contDiff_fst.mul (contDiff_turnAngle.comp contDiff_snd)
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  simp only [smallTwist, circleTurn_exp, contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc.mul (h 0)).sub (hs.mul (h 1))
  · exact (hs.mul (h 0)).add (hc.mul (h 1))

/-- The twists of an open disc about the origin are smooth in the number of turns and the point
together. -/
theorem contMDiff_of_eq_smallTwist {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {k : ℝ → U → U} (hk : ∀ s x, (k s x : EuclideanSpace ℝ (Fin 2)) = smallTwist s x) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × U => k p.1 p.2 := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × U => (p.1, (p.2 : EuclideanSpace ℝ (Fin 2))) :=
    contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
  exact (ContMDiff.subtypeVal_comp_iff U _).1
    ((contDiff_smallTwist.comp_contMDiff h).congr fun p => hk _ _)

/-- The twists of the plane about the origin give a smooth family of diffeomorphisms of the torus
which starts at the identity. -/
theorem exists_turns : ∃ T : ℝ → FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => T p.1 p.2) ∧
    T 0 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ ∧
    ∀ s x, ‖x‖ ≤ 1 / 2 → T s (proj x) = proj (smallTwist s x) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 (1 / 2), Metric.isOpen_ball⟩
  have hU : ∀ x, x ∈ U ↔ ‖x‖ < 1 / 2 := fun x => mem_ball_zero_iff
  have : Nonempty U := ⟨⟨0, (hU 0).2 (by simp)⟩⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → U → U, ∀ s x, (k s x : EuclideanSpace ℝ (Fin 2)) = smallTwist s x :=
    ⟨fun s x => ⟨smallTwist s x, (hU _).2 (by rw [norm_smallTwist]; exact (hU _).1 x.2)⟩,
      fun _ _ => rfl⟩
  have hkk : ∀ s z, k s (k (-s) z) = z := fun s z => Subtype.ext (by
    rw [hk, hk, smallTwist_neg_apply])
  have hks := contMDiff_of_eq_smallTwist hk
  have hls : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × U => k (-p.1) p.2 :=
    hks.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  let C : Set U := ((↑) : U → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.closedBall 0 (5 / 12)
  have hC : IsCompact C := by
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 12) ⊆ U := fun x hx =>
      (hU x).2 ((mem_closedBall_zero_iff.1 hx).trans_lt (by norm_num))
    refine Subtype.isCompact_iff.2 ?_
    rw [show ((↑) : U → EuclideanSpace ℝ (Fin 2)) '' C = _ from Subtype.image_preimage_coe _ _,
      inter_eq_right.2 hsub]
    exact isCompact_closedBall 0 _
  have hq : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (proj ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))) :=
    fun x => (isLocalDiffeomorph_subtype_val U x).comp (𝓡 2) _ (isLocalDiffeomorph_proj ∞ _)
  obtain ⟨T, hT, hT0, hTk, hTC⟩ := exists_diffeomorph_family_implant (I := 𝓡 2) (fun x y h =>
    Subtype.ext (eq_of_proj_eq_of_norm_sub_lt h ((norm_sub_le _ _).trans_lt (by
      linarith [(hU _).1 x.2, (hU _).1 y.2])))) hq hC hks hls hkk
    (fun s z => by simpa using hkk (-s) z)
    (fun z => Subtype.ext (by rw [hk, smallTwist_zero])) fun s z hz => Subtype.ext (by
      have h : 5 / 12 < ‖(z : EuclideanSpace ℝ (Fin 2))‖ :=
        not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
      rw [hk, smallTwist_of_ge s (by nlinarith)])
  refine ⟨T, hT, Diffeomorph.ext hT0, fun s x hx => ?_⟩
  rcases hx.lt_or_eq with h | h
  · have := hTk s ⟨x, (hU x).2 h⟩
    rwa [hk] at this
  · rw [smallTwist_of_ge s (by rw [h]; norm_num)]
    refine hTC s _ ?_
    rintro ⟨z, hz, hzx⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    have := eq_of_proj_eq_of_norm_sub_lt hzx ((norm_sub_le _ _).trans_lt (by linarith))
    rw [← this] at h
    linarith

/-! ### Lifts and angles -/

/-- A path of unit complex numbers from `1` to `1` which can be deformed into the constant path has
a continuous angle that vanishes at both ends. -/
theorem exists_angle_of_deformation (c : C(ℝ × ℝ, Circle)) (h0 : ∀ s, c (0, s) = 1)
    (hl : ∀ t, c (t, 0) = 1) (hr : ∀ t, c (t, 1) = 1) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ θ 1 = 0 ∧ ∀ s, Circle.exp (θ s) = c (1, s) := by
  obtain ⟨Θ, ⟨hΘ0, hΘ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c (0, 0) 0
    (by rw [h0, Circle.exp_zero])
  have hconst : ∀ g : ℝ → ℝ × ℝ, Continuous g → (∀ t, c (g t) = 1) → ∀ a b,
      Θ (g a) = Θ (g b) := fun g hg h =>
    Circle.isCoveringMap_exp.const_of_comp (Θ.continuous.comp hg) fun a b =>
      ((congrFun hΘ (g a)).trans (h a)).trans ((congrFun hΘ (g b)).trans (h b)).symm
  refine ⟨fun s => Θ (1, s), Θ.continuous.comp (by fun_prop), ?_, ?_, fun s => congrFun hΘ _⟩
  · exact (hconst (fun t => (t, 0)) (by fun_prop) hl 1 0).trans hΘ0
  · exact (hconst (fun t => (t, 1)) (by fun_prop) hr 1 0).trans
      ((hconst (fun s => (0, s)) (by fun_prop) h0 1 0).trans hΘ0)

/-- A continuous map to the torus lifts to `ℝᵈ`. -/
theorem exists_continuousMap_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {d : ℕ} (f : C(A, FlatTorus d)) {a : A}
    {x : EuclideanSpace ℝ (Fin d)} (h : proj x = f a) :
    ∃ F : C(A, EuclideanSpace ℝ (Fin d)), F a = x ∧ ∀ b, proj (F b) = f b := by
  have hp := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hi : ∀ i, ∃ F : C(A, ℝ), F a = x i ∧ ∀ b, (F b : AddCircle (1 : ℝ)) = f b i := fun i => by
    obtain ⟨F, ⟨h0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨fun b => f b i, (continuous_apply i).comp f.continuous⟩ a (x i) (congrFun h i)
    exact ⟨F, h0, congrFun hF⟩
  choose F h0 hF using hi
  exact ⟨⟨fun b => WithLp.toLp 2 fun i => F i b, by fun_prop⟩, PiLp.ext h0,
    fun b => funext fun i => hF i b⟩

/-- A continuous map to `ℝᵈ` is smooth as soon as its image in the torus is. -/
theorem contDiff_of_contMDiff_proj {d : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A → EuclideanSpace ℝ (Fin d)} (hF : Continuous F)
    (h : ContMDiff 𝓘(ℝ, A) (𝓡 d) ∞ fun a => proj (F a)) : ContDiff ℝ ∞ F := by
  refine contMDiff_iff_contDiff.1 fun a => ?_
  have hp := isLocalDiffeomorph_proj (d := d) ∞ (F a)
  refine (hp.localInverse_contMDiffAt.comp a (h a)).congr_of_eventuallyEq ?_
  filter_upwards [hF.continuousAt.eventually hp.localInverse_eventuallyEq_left] with b hb
  exact hb.symm

/-- The first vector of the standard basis of the plane. -/
abbrev e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

variable {G : ℝ → FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2}

/-- The points `(n, 0)` with integers `n` lie over the neutral element of the torus. -/
theorem proj_intCast_smul (n : ℤ) : proj ((n : ℝ) • e₁) = 0 := by
  rw [← proj_zero, eq_comm, proj_eq_proj_iff]
  intro i
  fin_cases i
  · exact ⟨n, by simp⟩
  · exact ⟨0, by simp⟩

/-- The images of the circle `s ↦ (s, 0)` under a smooth family of diffeomorphisms of the torus
which fix `0`, lifted to the plane. -/
theorem exists_lift_family
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × FlatTorus 2 => G p.1 p.2)
    (h0 : ∀ t, G t 0 = 0) (hid : G 0 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) :
    ∃ H : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ H ∧
      (∀ t s, proj (H (t, s)) = G t (proj (s • e₁))) ∧ (∀ s, H (0, s) = s • e₁) ∧
      (∀ (t : ℝ) (n : ℤ), H (t, n) = (n : ℝ) • e₁) ∧ ∀ t s, s ≠ 0 → H (t, s) ≠ 0 := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun p : ℝ × ℝ => G p.1 (proj (p.2 • e₁)) :=
    hG.comp (contDiff_fst.contMDiff.prodMk
      ((contMDiff_proj ∞).comp (contDiff_snd.smul contDiff_const).contMDiff))
  obtain ⟨H, hH0, hH⟩ := exists_continuousMap_lift
    ⟨fun p : ℝ × ℝ => G p.1 (proj (p.2 • e₁)), hs.continuous⟩ (a := (0, 0)) (x := 0) (by
      simp [proj_zero, h0])
  have hsep : IsSeparatedMap (proj (d := 2)) := T2Space.isSeparatedMap _
  have hinj : IsLocallyInjective (proj (d := 2)) := isLocalHomeomorph_proj.isLocallyInjective
  have hH1 : ∀ s, H (0, s) = s • e₁ := congrFun (hsep.eq_of_comp_eq hinj (g₁ := fun s => H (0, s))
    (by fun_prop) (by fun_prop) (funext fun s => by
      rw [Function.comp_apply, Function.comp_apply, hH]; simp [hid]) 0 (by simp [hH0]))
  have hHn : ∀ (t : ℝ) (n : ℤ), H (t, n) = (n : ℝ) • e₁ := fun t n => (hsep.const_of_comp hinj
    (g := fun t => H (t, (n : ℝ))) (by fun_prop) (fun a b => by
      simp [hH, proj_intCast_smul, h0]) t 0).trans (hH1 n)
  refine ⟨H, contDiff_of_contMDiff_proj H.continuous (hs.congr fun p => hH p), fun t s => hH _, hH1,
    hHn, fun t s hs h => hs ?_⟩
  have h1 := hH (t, s)
  rw [h, proj_zero] at h1
  have h2 : proj (s • e₁) = 0 := (G t).injective (h1.symm.trans (h0 t).symm)
  rw [← proj_zero, eq_comm, proj_eq_proj_iff] at h2
  obtain ⟨n, hn⟩ := h2 0
  have hsn : s = n := by simpa using hn
  rw [hsn, hHn] at h
  simpa [hsn] using h

/-- The quotient of a smooth function which vanishes for `s = 0` by `s`. -/
theorem exists_smul_eq_of_zero {H : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (h0 : ∀ t, H (t, 0) = 0) : ∃ K : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), Continuous K ∧
      (∀ t s, s • K (t, s) = H (t, s)) ∧ ∀ t, HasDerivAt (fun s => H (t, s)) (K (t, 0)) 0 := by
  let ψ : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun p u => fderiv ℝ H (p.1, u * p.2) (0, 1)
  have hψ : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    ((hH.fderiv_right (by simp)).comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))).clm_apply contDiff_const
  have hder : ∀ t s, HasDerivAt (fun s => H (t, s)) (fderiv ℝ H (t, s) (0, 1)) s := fun t s =>
    ((hH.differentiable (by simp)) (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  refine ⟨fun p => ∫ u in (0 : ℝ)..1, ψ p u, (contDiff_intervalIntegral_of_contDiff hψ).continuous,
    fun t s => ?_, fun t => ?_⟩
  · have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => H (t, u * s)) (s • ψ (t, s) u) u :=
      fun u _ => (hder t (u * s)).scomp u (h := fun u => u * s) (h' := s) (by
        simpa using (hasDerivAt_id u).mul_const s)
    rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp [h0]
    · exact ((hψ.continuous.comp (continuous_const.prodMk continuous_id)).const_smul s
        ).intervalIntegrable 0 1
  · have := hder t 0
    simpa [ψ] using this

/-- The velocity of a lifted curve. -/
theorem mfderiv_apply_of_hasDerivAt {f : FlatTorus 2 → FlatTorus 2}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f 0) {h : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v w : EuclideanSpace ℝ (Fin 2)} (hh : HasDerivAt h w 0)
    (hfh : ∀ s : ℝ, proj (h s) = f (proj (s • v))) :
    mfderiv (𝓡 2) (𝓡 2) f (0 : FlatTorus 2) v = w := by
  have hp : ∀ x : EuclideanSpace ℝ (Fin 2), HasMFDerivAt (𝓡 2) (𝓡 2) (proj (d := 2)) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := fun x =>
    mfderiv_proj x ▸ ((contMDiff_proj 1 x).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hv : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h0 : proj ((0 : ℝ) • v) = 0 := by rw [zero_smul, proj_zero]
  have h1 := HasMFDerivAt.comp (0 : ℝ) (hp _) hh.hasFDerivAt.hasMFDerivAt
  have h2 := HasMFDerivAt.comp (0 : ℝ) (h0 ▸ hf.hasMFDerivAt)
    (HasMFDerivAt.comp (0 : ℝ) (hp _) hv.hasFDerivAt.hasMFDerivAt)
  rw [show proj ∘ h = f ∘ proj ∘ fun s : ℝ => s • v from funext hfh] at h1
  have h3 : (1 : ℝ) • w = mfderiv (𝓡 2) (𝓡 2) f (proj ((0 : ℝ) • v)) ((1 : ℝ) • v) :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) (hasMFDerivAt_unique h1 h2)
  rw [one_smul, one_smul, h0] at h3
  exact h3.symm

/-- **Angles of a deformation of vectors.**  Let `K t s` be non-zero vectors of the plane, on the
positive ray of `e₁` for `t = 0`, for `s = 0` and for `s = 1`.  Then the vectors `K 1 s` have a
continuous angle which vanishes at both ends. -/
theorem exists_angle_of_sameRay {K : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hK : Continuous K)
    (hne : ∀ p, K p ≠ 0) (h : ∀ t s, t = 0 ∨ s = 0 ∨ s = 1 → SameRay ℝ (K (t, s)) e₁) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ θ 1 = 0 ∧
      ∀ s, K (1, s) = ‖K (1, s)‖ • !₂[Real.cos (θ s), Real.sin (θ s)] := by
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hφ : ∀ r x y : ℝ, φ (r • !₂[x, y]) = r * (x + y * Complex.I) := fun r x y => by
    simp [φ, mul_add]
  let c : C(ℝ × ℝ, Circle) :=
    ⟨fun p => ⟨φ (K p) / (‖K p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hne p])⟩,
      Continuous.subtype_mk ((φ.continuous.comp hK).div (Complex.continuous_ofReal.comp hK.norm)
        fun p => by simp [hne p]) _⟩
  have hc : ∀ t s, t = 0 ∨ s = 0 ∨ s = 1 → c (t, s) = 1 := fun t s hts => Subtype.ext (by
    have h1 : ‖K (t, s)‖ • e₁ = K (t, s) := by simpa using SameRay.norm_smul_eq (h t s hts)
    have h2 : φ (K (t, s)) = ‖K (t, s)‖ := by
      conv_lhs => rw [← h1]
      simp [φ]
    change φ (K (t, s)) / (‖K (t, s)‖ : ℂ) = 1
    rw [h2, div_self]
    simp [hne])
  obtain ⟨θ, hθ, h0, h1, hθc⟩ := exists_angle_of_deformation c (fun s => hc 0 s (Or.inl rfl))
    (fun t => hc t 0 (Or.inr (Or.inl rfl))) (fun t => hc t 1 (Or.inr (Or.inr rfl)))
  refine ⟨θ, hθ, h0, h1, fun s => φ.injective ?_⟩
  have h2 : Complex.exp (θ s * Complex.I) = φ (K (1, s)) / (‖K (1, s)‖ : ℂ) :=
    congrArg Subtype.val (hθc s)
  rw [hφ, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, h2, mul_div_cancel₀]
  simp [hne]

/-- **A full turn cannot be undone while a direction is kept.** -/
theorem false_of_isotopy_of_turn
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × FlatTorus 2 => G p.1 p.2)
    (h0 : ∀ t, G t 0 = 0) (hid : G 0 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞)
    (hray : ∀ t, SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) (G t) 0 e₁ : EuclideanSpace ℝ (Fin 2)) e₁)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hτ : Continuous τ)
    (hτn : ∀ x, ‖τ x‖ = ‖x‖) (hturn : ∀ x, ‖x‖ ≤ 1 / 2 → G 1 (proj x) = proj (τ x))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : φ 0 = 2 * Real.pi) (hφ1 : φ (1 / 2) = 0)
    (hτφ : ∀ s : ℝ, τ (s • e₁) = s • !₂[Real.cos (φ s), Real.sin (φ s)]) : False := by
  obtain ⟨H, hH, hHG, hH0, hHn, hHne⟩ := exists_lift_family hG h0 hid
  obtain ⟨K, hK, hKH, hKd⟩ := exists_smul_eq_of_zero hH fun t => by simpa using hHn t 0
  have hK0 : ∀ t, mfderiv (𝓡 2) (𝓡 2) (G t) 0 e₁ = K (t, 0) := fun t =>
    mfderiv_apply_of_hasDerivAt ((G t).mdifferentiable (by simp) _) (hKd t) (hHG t)
  have hne : ∀ p, K p ≠ 0 := by
    rintro ⟨t, s⟩ h
    by_cases hs : s = 0
    · rw [hs, ← hK0] at h
      have h1 : (e₁ : EuclideanSpace ℝ (Fin 2)) = 0 :=
        ((G t).mfderivToContinuousLinearEquiv (by simp) 0).map_eq_zero_iff.1 h
      simp at h1
    · exact hHne t s hs (by rw [← hKH, h, smul_zero])
  have hH1 : ∀ t, H (t, 1) = e₁ := fun t => by simpa using hHn t 1
  obtain ⟨θ, hθ, hθ0, hθ1, hKθ⟩ := exists_angle_of_sameRay hK hne fun t s hts => by
    by_cases hs : s = 0
    · rw [hs, ← hK0]
      exact hray t
    · have h1 : K (t, s) = e₁ := by
        rcases hts with rfl | h | rfl
        · exact smul_right_injective _ hs ((hKH 0 s).trans (hH0 s))
        · exact absurd h hs
        · simpa [hH1] using hKH t 1
      rw [h1]
  have hsep : IsSeparatedMap (proj (d := 2)) := T2Space.isSeparatedMap _
  have hinj : IsLocallyInjective (proj (d := 2)) := isLocalHomeomorph_proj.isLocallyInjective
  have hcH : Continuous fun s : ℝ => H (1, s) := hH.continuous.comp (by fun_prop)
  have hτ0 : τ 0 = 0 := norm_eq_zero.1 (by rw [hτn, norm_zero])
  have hl : EqOn (fun s => H (1, s)) (fun s => τ (s • e₁)) (Icc 0 (1 / 2)) := by
    refine hsep.eqOn_of_comp_eqOn hinj isPreconnected_Icc hcH.continuousOn
      (by fun_prop) (fun s hs => ?_) (a := 0) (by simp) (by simpa [hτ0] using hHn 1 0)
    exact (hHG 1 s).trans (hturn _ (by simpa [norm_smul, abs_of_nonneg hs.1] using hs.2))
  have hr : EqOn (fun s => H (1, s)) (fun s => τ ((s - 1) • e₁) + e₁) (Icc (1 / 2) 1) := by
    refine hsep.eqOn_of_comp_eqOn hinj isPreconnected_Icc hcH.continuousOn
      (by fun_prop) (fun s hs => ?_) (a := 1) (by norm_num) (by simp [hτ0, hH1])
    have h1 : (s - 1) • e₁ + e₁ = s • e₁ := by rw [sub_smul, one_smul, sub_add_cancel]
    have h2 : ‖(s - 1) • e₁‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hs.2), PiLp.norm_single,
        norm_one]
      linarith [hs.1]
    rw [Function.comp_apply, Function.comp_apply, hHG, proj_add_single_one, ← hturn _ h2, ← h1,
      proj_add_single_one]
  have hθφ : EqOn θ (fun s => φ s - 2 * Real.pi) (Icc 0 (1 / 2)) := by
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hθ.continuousOn
      (by fun_prop) (fun s hs => ?_) (a := 0) (by simp) (by simp [hθ0, hφ0])
    rw [Function.comp_apply, Function.comp_apply, Circle.exp_sub_two_pi]
    by_cases h0s : s = 0
    · rw [h0s, hθ0, hφ0, Circle.exp_zero, Circle.exp_two_pi]
    · have h1 : K (1, s) = !₂[Real.cos (φ s), Real.sin (φ s)] :=
        smul_right_injective _ h0s ((hKH 1 s).trans ((hl hs).trans (hτφ s)))
      have h2 : ‖K (1, s)‖ = 1 := by
        rw [h1, EuclideanSpace.norm_eq]
        simp
      have h3 := hKθ s
      rw [h2, one_smul, h1] at h3
      have h4 := congrFun (congrArg WithLp.ofLp h3)
      refine Circle.ext ?_
      rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I]
      have h5 : Real.cos (φ s) = Real.cos (θ s) := h4 0
      have h6 : Real.sin (φ s) = Real.sin (θ s) := h4 1
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← h5, ← h6, Complex.ofReal_cos,
        Complex.ofReal_sin]
  have h1 : θ (1 / 2) = -(2 * Real.pi) := by
    simpa only [hφ1, zero_sub] using hθφ (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  obtain ⟨s, hs, hsθ⟩ : -Real.pi ∈ θ '' Icc (1 / 2) 1 :=
    intermediate_value_Icc (by norm_num) hθ.continuousOn
      (by rw [h1, hθ1]; constructor <;> linarith [Real.pi_pos])
  have h2 : s * K (1, s) 0 = τ ((s - 1) • e₁) 0 + 1 := by
    simpa using congrFun (congrArg WithLp.ofLp ((hKH 1 s).trans (hr hs))) 0
  have h3 : |τ ((s - 1) • e₁) 0| ≤ 1 - s := by
    refine (PiLp.norm_apply_le (τ ((s - 1) • e₁)) 0).trans ?_
    rw [hτn, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hs.2), PiLp.norm_single,
      norm_one]
    linarith
  have h4 : K (1, s) 0 = -‖K (1, s)‖ := by
    simpa [hsθ] using congrFun (congrArg WithLp.ofLp (hKθ s)) 0
  nlinarith [norm_nonneg (K (1, s)), neg_abs_le (τ ((s - 1) • e₁) 0), hs.1]

/-- The twist by one turn on the first axis. -/
theorem smallTwist_one_smul (s : ℝ) : smallTwist 1 (s • e₁) =
    s • !₂[Real.cos (turnAngle (s • e₁)), Real.sin (turnAngle (s • e₁))] := by
  rw [smallTwist, one_mul, circleTurn_exp]
  ext i
  fin_cases i <;> simp [mul_comm]

/-- **The full turn of a disc in the torus.**  There is a smooth family `T` of diffeomorphisms of
the torus `ℝ² / ℤ²` which fix the point `0` and preserve the orientation, from the identity to a
diffeomorphism `T 1` whose differential at `0` is the identity.  But no smooth family of
diffeomorphisms which fix `0`, and whose differentials at `0` keep the direction of the vector
`(1, 0)`, joins the identity to `T 1`. -/
theorem exists_fullTurn : ∃ T : ℝ → FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => T p.1 p.2) ∧
    T 0 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ ∧ (∀ t, T t 0 = 0) ∧
    (∀ t, (orientation 2).Preserves (orientation 2) (T t)) ∧
    mfderiv (𝓡 2) (𝓡 2) (T 1) 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
    ¬ ∃ G : ℝ → FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => G p.1 p.2) ∧
      G 0 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ ∧ G 1 = T 1 ∧ ∀ t, G t 0 = 0 ∧
        SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) (G t) 0 (EuclideanSpace.single 0 1) :
          EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) := by
  obtain ⟨T, hT, hT0, hTt⟩ := exists_turns
  refine ⟨T, hT, hT0, fun t => ?_, Orientation.preserves_of_diffeomorph_family _ T hT hT0, ?_, ?_⟩
  · have h : smallTwist t 0 = 0 := norm_eq_zero.1 (by rw [norm_smallTwist, norm_zero])
    simpa [proj_zero, h] using hTt t 0 (by simp)
  · have h : T 1 =ᶠ[𝓝 (0 : FlatTorus 2)] id := by
      have hc : ∀ᶠ x : EuclideanSpace ℝ (Fin 2) in 𝓝 0, ‖x‖ < 1 / 4 :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
      rw [← proj_zero, ← isLocalHomeomorph_proj.map_nhds_eq, EventuallyEq, eventually_map]
      filter_upwards [hc] with x hx
      rw [hTt 1 x (by linarith), smallTwist_one_of_le (by nlinarith [norm_nonneg x]), id]
    rw [h.mfderiv_eq, mfderiv_id]
    rfl
  · rintro ⟨G, hG, hG0, hG1, h⟩
    refine false_of_isotopy_of_turn hG (fun t => (h t).1) hG0 (fun t => (h t).2)
      (contDiff_smallTwist.continuous.comp (Continuous.prodMk_right 1)) (norm_smallTwist 1)
      (fun x hx => hG1 ▸ hTt 1 x hx) (φ := fun s => turnAngle (s • e₁))
      (contDiff_turnAngle.continuous.comp (by fun_prop)) (turnAngle_of_le (by simp))
      (turnAngle_of_ge (by simp [norm_smul]; norm_num)) smallTwist_one_smul

end Manifold.FlatTorus
