/-
Holomorphic curves with boundary on the toric brane of ℂ³.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve

/-!
# Holomorphic curves on the toric brane

A holomorphic function with real boundary values is locally constant.  So the holomorphic curves in
`ℂ³` with boundary on the toric brane lie in the first axis.

## Main definitions and results

* `FurtherProofs.OoguriVafa.holomorphicFunctions`: the holomorphic functions on a surface.
* `FurtherProofs.OoguriVafa.isLocallyConstant_of_im_eq_zero`: real boundary values.
* `FurtherProofs.OoguriVafa.snd_eq_zero_of_isHolomorphic`: curves on the toric brane.
-/

open Manifold Set SkeinCount SkeinCount.ToricDisc SkeinsOnBranes.Flat
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

variable (S) in
/-- The **holomorphic functions** on a Riemann surface with boundary. -/
def holomorphicFunctions : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f ∧ ∀ p,
    curveDeriv (E := ℂ) f p (EuclideanSpace.single 0 1) =
      Complex.I * curveDeriv (E := ℂ) f p (EuclideanSpace.single 1 1)}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun p => by
    have h : curveDeriv (E := ℂ) (f + g) p = curveDeriv (E := ℂ) f p + curveDeriv (E := ℂ) g p :=
      (((hf.1 p).mdifferentiableAt (by simp)).hasMFDerivAt.add
        ((hg.1 p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h, add_apply, add_apply, hf.2, hg.2, mul_add]⟩
  mul_mem' {f g} hf hg := ⟨contDiff_mul.contMDiff.comp (hf.1.prodMk_space hg.1), fun p => by
    have h : curveDeriv (E := ℂ) (f * g) p =
        f p • curveDeriv (E := ℂ) g p + g p • curveDeriv (E := ℂ) f p :=
      (((hf.1 p).mdifferentiableAt (by simp)).hasMFDerivAt.mul
        ((hg.1 p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    simp only [h, add_apply, smul_apply, hf.2, hg.2, smul_eq_mul]
    ring⟩
  algebraMap_mem' c := ⟨contMDiff_const, fun p => by
    have h : curveDeriv (E := ℂ) (fun _ : S => c) p = 0 := mfderiv_const
    refine Eq.trans (b := 0) ?_ ?_
    exacts [DFunLike.congr_fun h _, by
      exact ((congrArg (Complex.I * ·) (DFunLike.congr_fun h _)).trans (mul_zero _)).symm]⟩

/-- Locally constant functions are holomorphic. -/
theorem mem_holomorphicFunctions_of_isLocallyConstant {f : S → ℂ} (hf : IsLocallyConstant f) :
    f ∈ holomorphicFunctions S := by
  have h : ∀ p, f =ᶠ[nhds p] fun _ => f p := (IsLocallyConstant.iff_eventually_eq f).1 hf
  refine ⟨fun p => contMDiffAt_const.congr_of_eventuallyEq (h p), fun p => ?_⟩
  have h0 : curveDeriv (E := ℂ) f p = 0 := (h p).mfderiv_eq.trans mfderiv_const
  rw [h0]
  simp

/-- **Holomorphic functions with real boundary values are locally constant.** -/
theorem isLocallyConstant_of_im_eq_zero [BorderedRiemannSurface S] [CompactSpace S] {f : S → ℂ}
    (hf : f ∈ holomorphicFunctions S) (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (f p).im = 0) :
    IsLocallyConstant f := by
  let A : ℂ →L[ℝ] Fin 3 → ℂ := .pi fun _ => .id ℝ ℂ
  have hA : ∀ p v, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => A (f p)) p v =
      A (curveDeriv (E := ℂ) f p v) := fun p v => DFunLike.congr_fun
    ((A.hasFDerivAt (x := f p)).hasMFDerivAt.comp p
      ((hf.1 p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  refine (isLocallyConstant_of_mapsTo_real (f := fun p => A (f p)) (fun p hp =>
    ⟨WithLp.toLp 2 fun _ => (f p).re, funext fun k => Complex.ext rfl (hb p hp).symm⟩)
    (A.contDiff.contMDiff.comp hf.1) fun p => ?_).comp fun z => z 0
  exact (hA p _).trans ((congrArg A (hf.2 p)).trans (congrArg mulI (hA p _).symm))

/-- The points of the toric brane. -/
theorem exists_of_mem_range_torus {x : ℂ × ℂ × ℂ} (hx : x ∈ range torus) :
    ∃ z w : ℂ, ‖z‖ = 1 ∧ x = (z * √(1 + ‖w‖ ^ 2), w, conj (z * w)) := by
  obtain ⟨m, rfl⟩ := hx
  refine ⟨horizontal m.1 / ‖horizontal m.1‖, level m.1, ?_, rfl⟩
  rw [norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 (mem_thickening_punctured.1 m.2))]

variable {u : BareMap (range torus)}

/-- The coordinates of a holomorphic curve in `ℂ³` are holomorphic functions. -/
theorem comp_mem_holomorphicFunctions (hu : u.IsHolomorphic fun _ => acs 0)
    (A : ℂ × ℂ × ℂ →L[ℂ] ℂ) : (fun q => A (u.toFun q)) ∈ holomorphicFunctions u.carrier := by
  have hA : ∀ q v, curveDeriv (E := ℂ) (fun q => A (u.toFun q)) q v =
      A (curveDeriv (E := ℂ × ℂ × ℂ) u.toFun q v) := fun q v => DFunLike.congr_fun
    (((A.restrictScalars ℝ).hasFDerivAt (x := u.toFun q)).hasMFDerivAt.comp q
      ((hu.1 q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  refine ⟨(A.restrictScalars ℝ).contDiff.contMDiff.comp hu.1, fun q => ?_⟩
  have h1 : curveDeriv (E := ℂ × ℂ × ℂ) u.toFun q (EuclideanSpace.single 0 1) =
      Complex.I • curveDeriv (E := ℂ × ℂ × ℂ) u.toFun q (EuclideanSpace.single 1 1) := by
    refine (hu.2 q).trans ((structureMap_apply _ _ _).trans ?_)
    simp [Prod.smul_def]
    exact ⟨rfl, rfl, rfl⟩
  rw [hA, hA, h1, map_smul, smul_eq_mul]

/-- **Holomorphic curves with boundary on the toric brane** lie in the first axis. -/
theorem snd_eq_zero_of_isHolomorphic (hu : u.IsHolomorphic fun _ => acs 0) (p : u.carrier) :
    (u.toFun p).2 = 0 := by
  let a : u.carrier → ℂ := fun q => (u.toFun q).1
  let b : u.carrier → ℂ := fun q => (u.toFun q).2.1
  let b' : u.carrier → ℂ := fun q => (u.toFun q).2.2
  have ha : a ∈ holomorphicFunctions u.carrier :=
    comp_mem_holomorphicFunctions hu (.fst ℂ ℂ (ℂ × ℂ))
  have hb : b ∈ holomorphicFunctions u.carrier :=
    comp_mem_holomorphicFunctions hu ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ ℂ (ℂ × ℂ)))
  have hb' : b' ∈ holomorphicFunctions u.carrier :=
    comp_mem_holomorphicFunctions hu ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ ℂ (ℂ × ℂ)))
  -- the length of the first coordinate is constant on the boundary of each component
  obtain ⟨t, ht, ht0, hbd⟩ : ∃ t : u.carrier → ℝ, IsLocallyConstant t ∧ (∀ q, t q ≠ 0) ∧
      ∀ q ∈ (𝓡∂ 2).boundary u.carrier,
        (a * b') q = t q * conj (b q) ∧ (a * b) q = t q * conj (b' q) := by
    have h : ∀ q ∈ (𝓡∂ 2).boundary u.carrier, ∃ t : ℝ, 1 ≤ t ∧ (a * b * b') q = (t ^ 3 - t : ℝ) ∧
        (a * b') q = t * conj (b q) ∧ (a * b) q = t * conj (b' q) := fun q hq => by
      obtain ⟨z, w, hz, h⟩ := exists_of_mem_range_torus (u.mapsTo_boundary hq)
      have h1 : a q = z * √(1 + ‖w‖ ^ 2) := congrArg Prod.fst h
      have h2 : b q = w := congrArg (fun x => x.2.1) h
      have h3 : b' q = conj (z * w) := congrArg (fun x => x.2.2) h
      have hz' : z * conj z = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      have hw : w * conj w = √(1 + ‖w‖ ^ 2) ^ 2 - 1 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast
        ring
      refine ⟨√(1 + ‖w‖ ^ 2), Real.one_le_sqrt.2 (by nlinarith [norm_nonneg w]), ?_, ?_, ?_⟩ <;>
        simp only [Pi.mul_apply, h1, h2, h3, map_mul, Complex.conj_conj]
      · push_cast
        linear_combination (√(1 + ‖w‖ ^ 2) * w * conj w : ℂ) * hz' + (√(1 + ‖w‖ ^ 2) : ℂ) * hw
      · linear_combination (√(1 + ‖w‖ ^ 2) * conj w : ℂ) * hz'
      · ring
    have hinj : InjOn (fun t : ℝ => ((t ^ 3 - t : ℝ) : ℂ)) (Ici 1) := fun s hs t ht h => by
      have h1 : s ^ 3 - s = t ^ 3 - t := Complex.ofReal_injective h
      have h2 : (s - t) * (s ^ 2 + s * t + t ^ 2 - 1) = 0 := by linear_combination h1
      have h3 : 0 < s ^ 2 + s * t + t ^ 2 - 1 := by nlinarith [mem_Ici.1 hs, mem_Ici.1 ht]
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3.ne')
    let T : ℂ → ℝ := fun x =>
      max 1 (Function.invFunOn (fun t : ℝ => ((t ^ 3 - t : ℝ) : ℂ)) (Ici 1) x)
    refine ⟨fun q => T ((a * b * b') q), (isLocallyConstant_of_im_eq_zero
      (mul_mem (mul_mem ha hb) hb') fun q hq => ?_).comp T,
      fun q => (one_pos.trans_le (le_max_left _ _)).ne', fun q hq => ?_⟩
    · obtain ⟨t, -, h1, -⟩ := h q hq
      exact (congrArg Complex.im h1).trans (Complex.ofReal_im _)
    · obtain ⟨t, ht, h1, h2⟩ := h q hq
      have h3 : T ((a * b * b') q) = t := by
        rw [h1]
        exact (congrArg (max 1) (hinj.leftInvOn_invFunOn (mem_Ici.2 ht))).trans (max_eq_right ht)
      rwa [← h3] at h2
  have key : ∀ f ∈ holomorphicFunctions u.carrier, ∀ g ∈ holomorphicFunctions u.carrier,
      (∀ q ∈ (𝓡∂ 2).boundary u.carrier, g q = t q * conj (f q)) →
        ∀ q ∈ connectedComponent p, f q = f p ∧ g q = g p := fun f hf g hg hfg q hq => by
    have ht' := mem_holomorphicFunctions_of_isLocallyConstant (ht.comp ((↑) : ℝ → ℂ))
    have h1 := isLocallyConstant_of_im_eq_zero (add_mem (mul_mem ht' hf) hg) fun q hq => by
      simp [hfg q hq]
    have h2 := isLocallyConstant_of_im_eq_zero
      (Subalgebra.smul_mem _ (sub_mem (mul_mem ht' hf) hg) Complex.I) fun q hq => by
        simp [hfg q hq]
    have e : ∀ {Y : Type} {f : u.carrier → Y}, IsLocallyConstant f → f q = f p := fun h =>
      h.apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent
    have e1 : t q * f q + g q = t p * f p + g p := e h1
    have e2 : t q * f q - g q = t p * f p - g p := mul_left_cancel₀ Complex.I_ne_zero (e h2)
    rw [e ht] at e1 e2
    exact ⟨mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ht0 p))
      (by linear_combination (e1 + e2) / 2), by linear_combination (e1 - e2) / 2⟩
  by_contra h0
  obtain ⟨q, hq, hne⟩ := u.isBare p
  obtain ⟨h1, h2⟩ := key b hb (a * b') (mul_mem ha hb') (fun q hq => (hbd q hq).1) q hq
  obtain ⟨h3, h4⟩ := key b' hb' (a * b) (mul_mem ha hb) (fun q hq => (hbd q hq).2) q hq
  refine hne (Prod.ext ?_ (Prod.ext h1 h3))
  simp only [Pi.mul_apply, h1, h3] at h2 h4
  rcases not_and_or.1 fun h : b p = 0 ∧ b' p = 0 => h0 (Prod.ext h.1 h.2) with h | h
  exacts [mul_right_cancel₀ h h4, mul_right_cancel₀ h h2]

end FurtherProofs.OoguriVafa
