import Canon.Lemmas.Knot.FrameTwist
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeIsotopyExtension
import Canon.Lemmas.Knot.TubeStraighten
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SolidTorusSpread
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeShrink
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeUnique
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Uniqueness of tubes, ambient form

Two tubes `A` and `B` of the same link in a Hausdorff smooth 3-manifold differ by a twist, possibly
a reflection of the discs, and a diffeomorphism of the manifold: there are integers `k i`, signs and
a diffeomorphism `Ξ` with `Ξ (A i (t, e^{i k i t} w)) = B i (t, w)` on the solid tori `‖w‖ ≤ 1`, and
`Ξ` preserves every orientation of the manifold
(`FurtherProofs.DInvariant.Knot.Tube.exists_diffeomorph_twist`). So the solid tori, the boundary
tori, the exterior, the meridians and, up to the twist, the parallels of the two tubes correspond
under an orientation-preserving diffeomorphism of the manifold.

The families of embeddings of the solid torus that join the two tubes are those of
`FurtherProofs.DInvariant.Knot.Tube.exists_twist_isotopicOff`: a radial shrinking of `B`, the
straightening of the change of coordinates along the core, and the deformation of a loop of frames
to a rotation (`FurtherProofs.DInvariant.Knot.Tube.exists_isCoreFamily_change`). Each is a core
family `Γ`. The open solid torus `S¹ × ℂ` is an open subset of a 3-dimensional vector space
(`FurtherProofs.DInvariant.Knot.torusModel`), so the isotopy extension theorem for tubes
(`Knot.exists_diffeomorph_family_of_tubeFamily`) gives a smooth family of diffeomorphisms of that
space, starting at the identity, all the identity outside a larger solid torus, whose end carries `Γ
0` to `Γ 1` on the solid torus of radius `1`
(`FurtherProofs.DInvariant.Knot.IsCoreFamily.exists_diffeomorph_family_torusModel`). Each member
of the family is carried into the manifold through the tube and extended by the identity
(`FurtherProofs.DInvariant.Knot.Tube.exists_homeomorph_of_torusModel`); the resulting maps depend
smoothly on the time and the point (`FurtherProofs.DInvariant.Knot.Tube.contMDiff_of_torusModel`),
so they are diffeomorphisms that preserve orientation, the family starting at the identity
(`FurtherProofs.DInvariant.Knot.Tube.exists_diffeomorph_of_isCoreFamily`). -/

open scoped Manifold ContDiff

open Set Metric

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

/-! ### The solid torus as an open subset of a vector space -/

/-- The open solid torus `S¹ × ℂ`, parametrized by `ℝ × ℂ`, as an open subset of the
3-dimensional space `ℝ × ℂ`: the point `(t, w)` goes to `(Im w, exp (Re w + i t))`.  The image
is the set of the points whose second coordinate does not vanish. -/
def torusModel (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.2.im, Complex.exp ((p.2.re : ℂ) + (p.1 : ℂ) * Complex.I))

/-- The second coordinate of a point of the model of the solid torus does not vanish. -/
theorem torusModel_snd_ne_zero (p : ℝ × ℂ) : (torusModel p).2 ≠ 0 := Complex.exp_ne_zero _

/-- The model of the solid torus is `2π`-periodic in the circle coordinate. -/
theorem torusModel_add (t : ℝ) (w : ℂ) : torusModel (t + 2 * Real.pi, w) = torusModel (t, w) := by
  unfold torusModel
  refine Prod.ext rfl ?_
  show Complex.exp ((w.re : ℂ) + ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((w.re : ℂ) + (t : ℂ) * Complex.I)
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- Two points have the same image in the model of the solid torus exactly if they have the same
disc coordinate and their circle coordinates differ by a multiple of `2π`. -/
theorem torusModel_eq_iff {p q : ℝ × ℂ} :
    torusModel p = torusModel q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  unfold torusModel
  rw [Prod.mk.injEq, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨him, k, hk⟩
    have hre := congrArg Complex.re hk
    have him' := congrArg Complex.im hk
    simp at hre him'
    exact ⟨Complex.ext hre him, k, by linarith⟩
  · rintro ⟨h2, k, hk⟩
    refine ⟨by rw [h2], k, ?_⟩
    rw [h2, show p.1 = q.1 + k * (2 * Real.pi) by linarith]
    push_cast
    ring

/-- The point of the model with second coordinate `z ≠ 0` and first coordinate `y`. -/
theorem torusModel_arg_log {z : ℂ} (hz : z ≠ 0) (y : ℝ) :
    torusModel (Complex.arg z, ⟨Real.log ‖z‖, y⟩) = (y, z) := by
  unfold torusModel
  refine Prod.ext rfl ?_
  show Complex.exp (((Real.log ‖z‖ : ℝ) : ℂ) + (Complex.arg z : ℂ) * Complex.I) = z
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz)]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The model of the solid torus is smooth. -/
theorem contDiff_torusModel : ContDiff ℝ ∞ torusModel := by
  unfold torusModel
  refine (Complex.imCLM.contDiff.comp contDiff_snd).prodMk (Complex.contDiff_exp.comp ?_)
  exact (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

/-- The differential of the model of the solid torus is injective. -/
theorem fderiv_torusModel_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ torusModel p) := by
  set ℓ : ℝ × ℂ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) with hℓ
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.2.re : ℂ) + (q.1 : ℂ) * Complex.I) ℓ p :=
    ℓ.hasFDerivAt
  have h2 := h1.cexp
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => q.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have h : HasFDerivAt torusModel _ p := h3.prodMk h2
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hv3 : ℓ v = 0 := by
    have : Complex.exp ((p.2.re : ℂ) + (p.1 : ℂ) * Complex.I) • ℓ v = 0 := hv2
    rwa [smul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] at this
  have hv4 : (v.2.re : ℂ) + (v.1 : ℂ) * Complex.I = 0 := hv3
  have hre := congrArg Complex.re hv4
  have him := congrArg Complex.im hv4
  simp at hre him
  have hv1' : v.2.im = 0 := hv1
  exact Prod.ext him (Complex.ext hre hv1')

/-- The differential of the model of the solid torus is bijective. -/
theorem mfderiv_torusModel_bijective (p : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) torusModel p) := by
  rw [mfderiv_eq_fderiv]
  have hinj := fderiv_torusModel_injective p
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ torusModel p).toLinearMap)).1 hinj⟩

/-- A bijection of `ℝ × ℂ` that fixes every point outside the image in the model of a solid
torus preserves the complement of the axis. -/
theorem snd_ne_zero_iff_of_torusModel (ψ : (ℝ × ℂ) ≃ (ℝ × ℂ)) {R : ℝ}
    (hψ : ∀ e, e ∉ torusModel '' (univ ×ˢ closedBall (0 : ℂ) R) → ψ e = e) (e : ℝ × ℂ) :
    e.2 ≠ 0 ↔ (ψ e).2 ≠ 0 := by
  have key : ∀ e' : ℝ × ℂ, e'.2 = 0 → ψ e' = e' := fun e' he' =>
    hψ e' fun ⟨p, _, hp⟩ => torusModel_snd_ne_zero p (by rw [hp]; exact he')
  constructor
  · intro he h0
    have h1 := key _ h0
    rw [ψ.injective h1] at h0
    exact he h0
  · intro he h0
    rw [key e h0] at he
    exact he h0

/-! ### Core families extend to diffeomorphisms of the model -/

/-- The disc coordinates of the members of a core family for the times in `[0, 1]` are bounded
on the solid torus of radius `1`. -/
theorem IsCoreFamily.exists_norm_snd_lt {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ) :
    ∃ R : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ‖(Γ u (t, w)).2‖ < R := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hc : Continuous fun x : ℝ × ℝ × ℂ => (Γ x.1 x.2).2 :=
    continuous_snd.comp hΓ.contDiff.continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C + 1, fun u hu t w hw => ?_⟩
  obtain ⟨t₀, ht₀, k, rfl⟩ := Tube.exists_mem_Icc_add_int_mul t
  rw [hΓ.map_add_int]
  have := hC (u, t₀, w) ⟨hu, ht₀, mem_closedBall_zero_iff.2 hw⟩
  show ‖(Γ u (t₀, w)).2‖ < C + 1
  linarith

/-- **Ambient extension of a core family, in the model.**  For a core family `Γ` there is a
family `ψ s` of diffeomorphisms of `ℝ × ℂ`, smooth in `(s, e)` and starting at the identity,
whose member `ψ 1` carries the image in the model of the solid torus of radius `1` under `Γ 0` to
its image under `Γ 1`, as parametrized; every `ψ s` is the identity outside the image of a solid
torus of some radius `R`. -/
theorem IsCoreFamily.exists_diffeomorph_family_torusModel {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : IsCoreFamily Γ) :
    ∃ (ψ : ℝ → (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)) (R : ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞ ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → ψ 1 (torusModel (Γ 0 p)) = torusModel (Γ 1 p)) ∧
      ∀ s e, e ∉ torusModel '' (univ ×ˢ closedBall (0 : ℂ) R) → ψ s e = e := by
  obtain ⟨R, hR⟩ := hΓ.exists_norm_snd_lt
  have hR0 : 0 < R :=
    (norm_nonneg _).trans_lt (hR 0 ⟨le_rfl, zero_le_one⟩ 0 0 (by simp))
  set W : Set (ℝ × ℂ) :=
    {e | e.2 ≠ 0} ∩ (fun e : ℝ × ℂ => e.1 ^ 2 + Real.log ‖e.2‖ ^ 2) ⁻¹' Iio (R ^ 2) with hWdef
  have hW : IsOpen W := by
    have h0 : IsOpen {e : ℝ × ℂ | e.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine ContinuousOn.isOpen_inter_preimage ?_ h0 isOpen_Iio
    refine (continuous_fst.pow 2).continuousOn.add (ContinuousOn.pow ?_ 2)
    exact Real.continuousOn_log.comp (continuous_norm.comp continuous_snd).continuousOn
      fun e he => by simpa using he
  have hmemW : ∀ p : ℝ × ℂ, ‖p.2‖ < R → torusModel p ∈ W := by
    intro p hp
    refine ⟨torusModel_snd_ne_zero p, ?_⟩
    show p.2.im ^ 2 + Real.log ‖Complex.exp ((p.2.re : ℂ) + (p.1 : ℂ) * Complex.I)‖ ^ 2 < R ^ 2
    rw [Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Real.log_exp]
    have h1 : p.2.im ^ 2 + p.2.re ^ 2 = ‖p.2‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h1]
    exact pow_lt_pow_left₀ hp (norm_nonneg _) two_ne_zero
  have hWsub : W ⊆ torusModel '' (univ ×ˢ closedBall (0 : ℂ) R) := by
    rintro ⟨y, z⟩ ⟨hz, hlt⟩
    refine ⟨(Complex.arg z, ⟨Real.log ‖z‖, y⟩), ⟨mem_univ _, ?_⟩, torusModel_arg_log hz y⟩
    rw [mem_closedBall_zero_iff]
    have h1 : ‖(⟨Real.log ‖z‖, y⟩ : ℂ)‖ ^ 2 = y ^ 2 + Real.log ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h2 : ‖(⟨Real.log ‖z‖, y⟩ : ℂ)‖ ^ 2 < R ^ 2 := by
      rw [h1]
      exact hlt
    exact (lt_of_pow_lt_pow_left₀ 2 hR0.le h2).le
  have hΓu : ∀ u, ContDiff ℝ ∞ (Γ u) := fun u =>
    hΓ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψ, hψc, hψ0, hψ1, hψW⟩ := exists_diffeomorph_family_of_tubeFamily (ι := Unit)
    (E := ℝ × ℂ) (F := ℂ) (K := fun u _ p => torusModel (Γ u p))
    (fun _ => contDiff_torusModel.comp hΓ.contDiff)
    (fun u _ t x => by rw [hΓ.map_add, torusModel_add]) (ε := 2) (r := 1) one_pos one_lt_two
    (fun u _ _ _ s t x y _ _ h => by
      obtain ⟨h2, h1⟩ := torusModel_eq_iff.1 h
      obtain ⟨h3, h4⟩ := hΓ.inj u (s, x) (t, y) h2 h1
      exact ⟨rfl, h3, h4⟩)
    (fun u _ _ t x _ => by
      have hd1 : DifferentiableAt ℝ (Γ u) (t, x) := (hΓu u).differentiable (by simp) _
      have hd2 : DifferentiableAt ℝ torusModel (Γ u (t, x)) :=
        contDiff_torusModel.differentiable (by simp) _
      have hcomp : fderiv ℝ (fun p => torusModel (Γ u p)) (t, x) =
          (fderiv ℝ torusModel (Γ u (t, x))).comp (fderiv ℝ (Γ u) (t, x)) :=
        fderiv_comp (t, x) hd2 hd1
      have hinj : Function.Injective (fderiv ℝ (fun p => torusModel (Γ u p)) (t, x)) := by
        rw [hcomp]
        exact (fderiv_torusModel_injective _).comp (hΓ.fderiv_inj u (t, x))
      exact ⟨(LinearEquiv.ofInjectiveEndo
        (fderiv ℝ (fun p => torusModel (Γ u p)) (t, x) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
          hinj).toContinuousLinearEquiv, by ext v <;> rfl⟩)
    hW (fun u hu _ t x hx => hmemW _ (hR u hu t x hx))
  exact ⟨ψ, R, hψc, hψ0, fun p hp => hψ1 () p.1 p.2 hp,
    fun s e he => hψW s e fun heW => he (hWsub heW)⟩

/-! ### From the model into a tube -/

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **Homeomorphisms of the model, carried into a tube.**  Let `ψ i` be homeomorphisms of
`ℝ × ℂ`, one for each component of a tube `T`, each the identity outside the image in the model
of a solid torus of some radius `R i`.  Then there is a homeomorphism of the ambient manifold
which, on the image of each parametrization `T i`, is `ψ i` read through `T i` and the model:
it sends `T i p` to `T i q` whenever `ψ i` sends the point of the model given by `p` to the point
given by `q`, and it is the identity outside the images under the `T i` of the solid tori of
radii `R i`. -/
theorem exists_homeomorph_of_torusModel [T2Space M] (T : Tube L)
    (ψ : Fin n → (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) (R : Fin n → ℝ)
    (hψ : ∀ i e, e ∉ torusModel '' (univ ×ˢ closedBall (0 : ℂ) (R i)) → ψ i e = e) :
    ∃ Ξ : M ≃ₜ M,
      (∀ i (p q : ℝ × ℂ), ψ i (torusModel p) = torusModel q → Ξ (T i p) = T i q) ∧
      ∀ x, x ∉ ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i)) → Ξ x = x := by
  classical
  -- the model: the complement of the axis
  let V : Type := {e : ℝ × ℂ // e.2 ≠ 0}
  let j : Fin n × V → M := fun y =>
    T y.1 (Complex.arg y.2.1.2, ⟨Real.log ‖y.2.1.2‖, y.2.1.1⟩)
  have hjT : ∀ (i : Fin n) (p : ℝ × ℂ) (h : (torusModel p).2 ≠ 0),
      j (i, ⟨torusModel p, h⟩) = T i p := by
    intro i p h
    have e1 : torusModel (Complex.arg (torusModel p).2,
        ⟨Real.log ‖(torusModel p).2‖, (torusModel p).1⟩) = torusModel p := torusModel_arg_log h _
    obtain ⟨h2, k, hk⟩ := torusModel_eq_iff.1 e1
    exact T.apply_eq_iff.2 ⟨rfl, h2, k, hk⟩
  have hjc : Continuous j := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    have hu : ∀ e : V, ‖e.1.2 / (‖e.1.2‖ : ℂ)‖ = 1 := fun e => by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 e.2)]
    have hnc : Continuous fun e : V => (‖e.1.2‖ : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_norm.comp (continuous_snd.comp continuous_subtype_val))
    have h1 : Continuous fun e : V =>
        (((⟨e.1.2 / (‖e.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (hu e)⟩ : Circle),
          (⟨Real.log ‖e.1.2‖, e.1.1⟩ : ℂ)) : Circle × ℂ) := by
      refine Continuous.prodMk ?_ ?_
      · exact Continuous.subtype_mk ((continuous_snd.comp continuous_subtype_val).div hnc
          fun e => by simpa using e.2) _
      · have hlog : Continuous fun e : V => Real.log ‖e.1.2‖ :=
          Real.continuousOn_log.comp_continuous
            (continuous_norm.comp (continuous_snd.comp continuous_subtype_val))
            fun e => by simpa using e.2
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (hlog.prodMk (continuous_fst.comp continuous_subtype_val))
    have h2 := (T.continuous_apply_int_mul_arg i 1).comp h1
    refine h2.congr fun e => ?_
    show T i (((1 : ℤ) : ℝ) * Complex.arg (e.1.2 / (‖e.1.2‖ : ℂ)), _) = T i (Complex.arg e.1.2, _)
    have h3 : e.1.2 / (‖e.1.2‖ : ℂ) = ((‖e.1.2‖⁻¹ : ℝ) : ℂ) * e.1.2 := by
      push_cast
      rw [div_eq_inv_mul]
    rw [h3, Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 e.2)), Int.cast_one, one_mul]
  have hjinj : Function.Injective j := by
    rintro ⟨i, e⟩ ⟨i', e'⟩ h
    obtain ⟨rfl, h2, k, hk⟩ := T.injective h
    have e1 : torusModel (Complex.arg e.1.2, ⟨Real.log ‖e.1.2‖, e.1.1⟩) =
        torusModel (Complex.arg e'.1.2, ⟨Real.log ‖e'.1.2‖, e'.1.1⟩) :=
      torusModel_eq_iff.2 ⟨h2, k, hk⟩
    rw [torusModel_arg_log e.2, torusModel_arg_log e'.2] at e1
    exact Prod.ext rfl (Subtype.ext e1)
  have hjo : IsOpenMap j := by
    intro W hW
    have e1 : j '' W = ⋃ i : Fin n,
        T i '' ((fun p : ℝ × ℂ => ((i, ⟨torusModel p, torusModel_snd_ne_zero p⟩) : Fin n × V)) ⁻¹'
          W) := by
      ext x
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨i, e⟩, hy, rfl⟩
        refine ⟨i, (Complex.arg e.1.2, ⟨Real.log ‖e.1.2‖, e.1.1⟩), ?_, rfl⟩
        have e2 : ((i, ⟨torusModel (Complex.arg e.1.2, ⟨Real.log ‖e.1.2‖, e.1.1⟩),
            torusModel_snd_ne_zero _⟩) : Fin n × V) = (i, e) :=
          Prod.ext rfl (Subtype.ext (torusModel_arg_log e.2 _))
        rw [e2]
        exact hy
      · rintro ⟨i, p, hp, rfl⟩
        exact ⟨_, hp, hjT i p _⟩
    rw [e1]
    refine isOpen_iUnion fun i => T.isOpenMap i _ (hW.preimage ?_)
    exact continuous_const.prodMk (contDiff_torusModel.continuous.subtype_mk _)
  have hj : Topology.IsOpenEmbedding j := .of_continuous_injective_isOpenMap hjc hjinj hjo
  -- the homeomorphisms preserve the complement of the axis
  have hV : ∀ i (e : ℝ × ℂ), e.2 ≠ 0 ↔ (ψ i e).2 ≠ 0 := fun i e =>
    snd_ne_zero_iff_of_torusModel (ψ i).toEquiv (hψ i) e
  let Ψ : Fin n × V ≃ₜ Fin n × V :=
    { toFun := fun y => (y.1, (ψ y.1).subtype (hV y.1) y.2)
      invFun := fun y => (y.1, ((ψ y.1).subtype (hV y.1)).symm y.2)
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
        continuous_const.prodMk ((ψ i).subtype (hV i)).continuous
      continuous_invFun := continuous_prod_of_discrete_left.2 fun i =>
        continuous_const.prodMk ((ψ i).subtype (hV i)).symm.continuous }
  -- the compact set outside which they are the identity
  let K : Fin n → Set (ℝ × ℂ) := fun i =>
    torusModel '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) (R i))
  have hK : ∀ i, IsCompact (K i) := fun i =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image contDiff_torusModel.continuous
  have hKeq : ∀ i, torusModel '' (univ ×ˢ closedBall (0 : ℂ) (R i)) ⊆ K i := by
    rintro i _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Icc_add_int_mul t
    exact ⟨(t₀, w), ⟨ht₀, hw⟩, torusModel_eq_iff.2 ⟨rfl, -k, by push_cast; ring⟩⟩
  let C : Set (Fin n × V) := ⋃ i, ({i} : Set (Fin n)) ×ˢ (Subtype.val ⁻¹' K i)
  have hC : IsCompact C := by
    refine isCompact_iUnion fun i => isCompact_singleton.prod ?_
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    have : K i ∩ {e : ℝ × ℂ | e.2 ≠ 0} = K i :=
      inter_eq_left.2 fun e ⟨p, _, hp⟩ => by
        rw [← hp]
        exact torusModel_snd_ne_zero p
    rw [this]
    exact hK i
  have hΨ : ∀ y, y ∉ C → Ψ y = y := by
    rintro ⟨i, e⟩ hy
    have he : e.1 ∉ torusModel '' (univ ×ˢ closedBall (0 : ℂ) (R i)) := fun h =>
      hy (mem_iUnion.2 ⟨i, rfl, hKeq i h⟩)
    exact Prod.ext rfl (Subtype.ext (hψ i e.1 he))
  obtain ⟨Ξ, hΞ, hΞ'⟩ := Knot.exists_homeomorph_of_isOpenEmbedding hj Ψ hC hΨ
  refine ⟨Ξ, fun i p q hpq => ?_, fun x hx => ?_⟩
  · rw [← hjT i p (torusModel_snd_ne_zero p), hΞ, ← hjT i q (torusModel_snd_ne_zero q)]
    congr 1
    exact Prod.ext rfl (Subtype.ext hpq)
  · by_cases hxr : x ∈ range j
    · obtain ⟨⟨i, e⟩, rfl⟩ := hxr
      rw [hΞ, hΨ]
      intro hy
      obtain ⟨i', hi'⟩ := mem_iUnion.1 hy
      obtain ⟨hi, he⟩ : i = i' ∧ e.1 ∈ K i' := hi'
      subst hi
      obtain ⟨p, hp, hpe⟩ := he
      refine hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, hp.2⟩, ?_⟩)
      have h1 : j (i, e) = j (i, ⟨torusModel p, torusModel_snd_ne_zero p⟩) := by
        congr 2
        exact Subtype.ext hpe.symm
      rw [h1, hjT]
    · exact hΞ' x hxr

/-- **Smoothness of maps read through a tube and the model.**  Let `ψ i s` be maps of the model
`ℝ × ℂ`, smooth in `(s, e)`, that preserve the complement of the axis, and let `Ξ s` be maps of
the ambient manifold which on the image of each `T i` are `ψ i s` read through `T i` and the
model, and the identity outside the images of solid tori of radii `R i`.  Then `Ξ s x` is
smooth in `(s, x)`. -/
theorem contMDiff_of_torusModel [T2Space M] (T : Tube L) {ψ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hψ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => ψ i p.1 p.2)
    (hψV : ∀ i s (e : ℝ × ℂ), e.2 ≠ 0 → (ψ i s e).2 ≠ 0) {R : Fin n → ℝ} {Ξ : ℝ → M → M}
    (hΞ : ∀ s i (p q : ℝ × ℂ), ψ i s (torusModel p) = torusModel q → Ξ s (T i p) = T i q)
    (hΞR : ∀ s x, x ∉ ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i)) → Ξ s x = x) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ξ p.1 p.2 := by
  rintro ⟨s₀, x₀⟩
  by_cases hx₀ : x₀ ∈ ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i))
  · -- inside a tube: read through the tube and the model
    obtain ⟨i, p₀, -, rfl⟩ := mem_iUnion.1 hx₀
    set e₀ : ℝ × ℂ := ψ i s₀ (torusModel p₀) with he₀
    have he₀2 : e₀.2 ≠ 0 := hψV i s₀ _ (torusModel_snd_ne_zero p₀)
    set q₀ : ℝ × ℂ := (Complex.arg e₀.2, ⟨Real.log ‖e₀.2‖, e₀.1⟩) with hq₀
    have hq₀e : torusModel q₀ = e₀ := torusModel_arg_log he₀2 _
    -- local right inverses of the model and of the tube
    obtain ⟨σ, -, hσ2, hσ3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      (contDiff_torusModel.contMDiff.contMDiffAt (x := q₀)) (mfderiv_torusModel_bijective q₀)
    obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      ((T.contMDiff_self i) p₀) (T.mfderiv_self_bijective i p₀)
    rw [hq₀e] at hσ2 hσ3
    -- the composite
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
        (fun p : ℝ × M => (p.1, torusModel (ρ p.2))) (s₀, T i p₀) := by
      have ha : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => p.1)
          (s₀, T i p₀) := contMDiffAt_fst
      have hb : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => p.2)
          (s₀, T i p₀) := contMDiffAt_snd
      have h := contDiff_torusModel.contMDiff.contMDiffAt (x := ρ (T i p₀))
      exact ha.prodMk (h.comp (s₀, T i p₀) (hρ2.comp (s₀, T i p₀) hb))
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun p : ℝ × ℝ × ℂ => ψ i p.1 p.2) :=
      Link.contMDiff_prod_self_iff_contDiff.2 (hψ i)
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun p : ℝ × M => ψ i p.1 (torusModel (ρ p.2))) (s₀, T i p₀) :=
      h2.contMDiffAt.comp (s₀, T i p₀) h1
    have h3val : ψ i s₀ (torusModel (ρ (T i p₀))) = e₀ := by rw [hρ1]
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun p : ℝ × M => σ (ψ i p.1 (torusModel (ρ p.2)))) (s₀, T i p₀) :=
      ContMDiffAt.comp_of_eq hσ2 h3 h3val
    have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × M => T i (σ (ψ i p.1 (torusModel (ρ p.2))))) (s₀, T i p₀) :=
      ((T.contMDiff_self i) _).comp (s₀, T i p₀) h4
    refine h5.congr_of_eventuallyEq ?_
    have hev1 : ∀ᶠ p : ℝ × M in nhds (s₀, T i p₀), T i (ρ p.2) = p.2 :=
      (continuousAt_snd (p := (s₀, T i p₀))).eventually hρ3
    have hev2 : ∀ᶠ p : ℝ × M in nhds (s₀, T i p₀),
        torusModel (σ (ψ i p.1 (torusModel (ρ p.2)))) = ψ i p.1 (torusModel (ρ p.2)) := by
      have hc : ContinuousAt (fun p : ℝ × M => ψ i p.1 (torusModel (ρ p.2))) (s₀, T i p₀) :=
        h3.continuousAt
      rw [← h3val] at hσ3
      exact hc.eventually hσ3
    filter_upwards [hev1, hev2] with p hp1 hp2
    show Ξ p.1 p.2 = _
    nth_rewrite 1 [← hp1]
    exact hΞ p.1 i _ _ hp2.symm
  · -- outside the compact solid tori: the identity
    have hK : IsClosed (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i))) :=
      (isCompact_iUnion fun i => T.isCompact_image_closedBall i (R i)).isClosed
    have hopen : IsOpen {p : ℝ × M | p.2 ∈ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i)))ᶜ} :=
      hK.isOpen_compl.preimage continuous_snd
    refine (contMDiff_snd.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx₀] with p hp
    exact hΞR p.1 p.2 hp

/-- **Isotopy extension in a tube, by a family.**  Let `Γ i` be a core family for each component
of a tube `T` of a link in a Hausdorff smooth 3-manifold.  A smooth family of diffeomorphisms of
the manifold starts at the identity and ends at one that carries the image under `T i` of the solid
torus `Γ i 0 (‖w‖ ≤ 1)` onto the image of `Γ i 1 (‖w‖ ≤ 1)`, as parametrized; all its members fix
every point outside some solid tori `T i (ℝ × closedBall 0 (R i))`. -/
theorem exists_diffeomorph_family_of_isCoreFamily [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (T : Tube L) {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ i, IsCoreFamily (Γ i)) :
    ∃ (Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (R : Fin n → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Φ 1 (T i (Γ i 0 p)) = T i (Γ i 1 p)) ∧
      ∀ s x, x ∉ ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i)) → Φ s x = x := by
  choose ψ R hψc hψ0 hψ1 hψR using fun i => (hΓ i).exists_diffeomorph_family_torusModel
  -- for each time, the homeomorphism of the manifold
  choose Ξ hΞ hΞR using fun s : ℝ =>
    T.exists_homeomorph_of_torusModel (fun i => (ψ i s).toHomeomorph) R fun i => hψR i s
  have hV : ∀ i s (e : ℝ × ℂ), e.2 ≠ 0 ↔ (ψ i s e).2 ≠ 0 := fun i s e =>
    snd_ne_zero_iff_of_torusModel (ψ i s).toEquiv (hψR i s) e
  -- the family is smooth
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ξ p.1 p.2 :=
    T.contMDiff_of_torusModel hψc (fun i s e => (hV i s e).1) (fun s i p q h => hΞ s i p q h) hΞR
  -- the inverses are smooth
  have hinv : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (Ξ s).symm := by
    intro s
    have h := T.contMDiff_of_torusModel (ψ := fun i _ => (ψ i s).symm) (R := R)
      (Ξ := fun _ => (Ξ s).symm)
      (fun i => (contMDiff_iff_contDiff.1 (ψ i s).symm.contMDiff).comp contDiff_snd)
      (fun i _ e he => by
        refine (hV i s _).2 ?_
        rwa [(ψ i s).apply_symm_apply])
      (fun _ i p q h => by
        rw [Homeomorph.symm_apply_eq]
        refine (hΞ s i q p ?_).symm
        show (ψ i s) (torusModel q) = torusModel p
        rw [← h, (ψ i s).apply_symm_apply])
      (fun _ x hx => by rw [Homeomorph.symm_apply_eq, hΞR s x hx])
    exact h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  let Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := fun s =>
    { toEquiv := (Ξ s).toEquiv
      contMDiff_toFun := hsm.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)
      contMDiff_invFun := hinv s }
  have hΦ0 : Φ 0 = Diffeomorph.refl (𝓡 3) M ∞ := by
    ext x
    show Ξ 0 x = x
    by_cases hx : x ∈ ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i))
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
      refine hΞ 0 i p p ?_
      show (ψ i 0) (torusModel p) = torusModel p
      rw [hψ0]
      rfl
    · exact hΞR 0 x hx
  exact ⟨Φ, R, hsm, hΦ0, fun i p hp => hΞ 1 i _ _ (hψ1 i p hp), hΞR⟩

/-- **Isotopy extension in a tube, with support.** The diffeomorphism of
`FurtherProofs.DInvariant.Knot.Tube.exists_diffeomorph_of_isCoreFamily` fixes every point outside
the solid tori `T i (ℝ × ℂ)`. -/
theorem exists_diffeomorph_of_isCoreFamily_supported [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (T : Tube L) {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ i, IsCoreFamily (Γ i)) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Ξ) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Ξ (T i (Γ i 0 p)) = T i (Γ i 1 p)) ∧
      ∀ x, (∀ i p, T i p ≠ x) → Ξ x = x := by
  obtain ⟨Φ, R, hsm, hΦ0, hΦ1, hΦR⟩ := T.exists_diffeomorph_family_of_isCoreFamily hΓ
  refine ⟨Φ 1, fun o => o.preserves_of_diffeomorph_family Φ hsm hΦ0 1, hΦ1,
    fun x hx => hΦR 1 x ?_⟩
  simp only [mem_iUnion, mem_image, not_exists, not_and]
  exact fun i p _ => hx i p

/-- **Isotopy extension in a tube.**  Let `Γ i` be a core family for each component of a tube
`T` of a link in a Hausdorff smooth 3-manifold.  There is a diffeomorphism `Ξ` of the manifold,
preserving every orientation, that carries the image under `T i` of the solid torus
`Γ i 0 (‖w‖ ≤ 1)` onto the image of the solid torus `Γ i 1 (‖w‖ ≤ 1)`, as parametrized.  It is
the end of a smooth family of diffeomorphisms that starts at the identity. -/
theorem exists_diffeomorph_of_isCoreFamily [T2Space M] [IsManifold (𝓡 3) ∞ M] (T : Tube L)
    {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ i, IsCoreFamily (Γ i)) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Ξ) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Ξ (T i (Γ i 0 p)) = T i (Γ i 1 p) :=
  let ⟨Ξ, ho, h, _⟩ := T.exists_diffeomorph_of_isCoreFamily_supported hΓ
  ⟨Ξ, ho, h⟩

/-- **The change of tube, by core families.**  For two tubes `A` and `B` of a link and a
component `i`, a radial shrinking of `B` reads `A ∘ G` for an embedding `G` of the solid torus
fixing the core; there are an integer `k`, a sign `ε` and two core families, of which the first
ends at `G` and the second joins the start of the first to the twisted, possibly reflected,
solid torus `(t, e^{ikt} w)` or `(t, e^{ikt} conj w)`. -/
theorem exists_isCoreFamily_change (A B : Tube L) (i : Fin n) :
    ∃ (S : ℝ) (G : ℝ × ℂ → ℝ × ℂ) (k : ℤ) (ε : Bool) (Γ₃ Γ₄ : ℝ → ℝ × ℂ → ℝ × ℂ), 0 ≤ S ∧
      IsCoreFamily (fun _ : ℝ => G) ∧
      (∀ p : ℝ × ℂ, A i (G p) = B i (p.1, radialShrink S p.2)) ∧
      (ε = true ↔ ∀ t, 0 < coreDet G t) ∧ IsCoreFamily Γ₃ ∧ IsCoreFamily Γ₄ ∧
      (∀ p, Γ₃ 1 p = G p) ∧ (∀ p, Γ₄ 0 p = Γ₃ 0 p) ∧
      ∀ p : ℝ × ℂ, Γ₄ 1 p = (p.1, Complex.exp (k * p.1 * Complex.I) *
        (if ε then p.2 else (starRingEnd ℂ) p.2)) := by
  obtain ⟨S, G, hS, hG, hAG⟩ := A.exists_isCoreFamily_lift B i
  obtain ⟨Γ₃, a, b, hΓ₃, hΓ₃1, ha, hb, hpa, hpb, hdet, hne, hΓ₃0⟩ :=
    exists_isCoreFamily_straighten hG
  obtain ⟨Γ₄, k, ε, hΓ₄, hΓ₄0, hΓ₄1, hε⟩ := exists_isCoreFamily_frame_twist_sign ha hb hpa hpb
    (fun t => by rw [hdet]; exact hne t)
  refine ⟨S, G, k, ε, Γ₃, Γ₄, hS, hG, hAG, ?_, hΓ₃, hΓ₄, hΓ₃1, fun p => ?_, hΓ₄1⟩
  · rw [hε]
    simp only [hdet]
  · rw [hΓ₄0, hΓ₃0]

/-- **Uniqueness of tubes, ambient form.**  Let `A` and `B` be tubes of the same link in a
Hausdorff smooth 3-manifold.  There are integers `k i`, signs `ε i` and a diffeomorphism `Ξ` of
the manifold, preserving every orientation, that carries the solid tori of `A`, twisted `k i`
times and reflected when `ε i = false`, onto the solid tori of `B`, as parametrized: for
`‖w‖ ≤ 1`, `Ξ (A i (t, e^{i k i t} w)) = B i (t, w)`, with `conj w` in place of `w` when
`ε i = false`.  Moreover a radial shrinking of `B i` reads `A i ∘ G i` for an embedding `G i` of
the solid torus fixing the core, and `ε i = true` exactly if the derivative of `G i` across the
core has positive determinant. -/
theorem exists_diffeomorph_twist [T2Space M] [IsManifold (𝓡 3) ∞ M] (A B : Tube L) :
    ∃ (S : Fin n → ℝ) (G : Fin n → ℝ × ℂ → ℝ × ℂ) (k : Fin n → ℤ) (ε : Fin n → Bool)
      (Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M), (∀ i, 0 ≤ S i) ∧ (∀ i, IsCoreFamily (fun _ : ℝ => G i)) ∧
      (∀ i (p : ℝ × ℂ), A i (G i p) = B i (p.1, radialShrink (S i) p.2)) ∧
      (∀ i, ε i = true ↔ ∀ t, 0 < coreDet (G i) t) ∧
      (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Ξ) ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Ξ (A i (t, Complex.exp (k i * t * Complex.I) *
          (if ε i then w else (starRingEnd ℂ) w))) = B i (t, w) := by
  choose S G k ε Γ₃ Γ₄ hS hG hAG hε hΓ₃ hΓ₄ h3G h43 h4 using A.exists_isCoreFamily_change B
  obtain ⟨Ξ₄, hΞ₄o, hΞ₄⟩ := A.exists_diffeomorph_of_isCoreFamily hΓ₄
  obtain ⟨Ξ₃, hΞ₃o, hΞ₃⟩ := A.exists_diffeomorph_of_isCoreFamily hΓ₃
  obtain ⟨Ξ₁, hΞ₁o, hΞ₁⟩ := B.exists_diffeomorph_of_isCoreFamily fun i =>
    isCoreFamily_radialShrink (hS i)
  refine ⟨S, G, k, ε, Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm), hS, hG, hAG, hε, fun o => ?_,
    fun i t w hw => ?_⟩
  · exact (hΞ₄o o).diffeomorph_symm.diffeomorph_trans
      ((hΞ₃o o).diffeomorph_trans (hΞ₁o o).diffeomorph_symm)
  · show Ξ₁.symm (Ξ₃ (Ξ₄.symm _)) = _
    have e4 := hΞ₄ i (t, w) hw
    rw [h4, h43] at e4
    have e1 := hΞ₁ i (t, w) hw
    simp only [Real.smoothTransition.zero, mul_zero, radialShrink_zero_left,
      Real.smoothTransition.one, mul_one] at e1
    rw [← e4, Ξ₄.symm_apply_apply, hΞ₃ i (t, w) hw, h3G, hAG, ← e1, Ξ₁.symm_apply_apply]

end Tube

end FurtherProofs.DInvariant.Knot
