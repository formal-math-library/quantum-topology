/-
Closed one-forms given in a frame are exact over a perfect fundamental group.
-/
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Topology.CircleLiftPerfect

/-!
# Closed one-forms over a perfect fundamental group

A closed real one-form with components `a` in the frame gives the flat connection `a i`, fixed by
the gauge transformation `i`, hence gauge trivial: `a i = g⁻¹ dg`.  The complex part of `g` is a
map to the circle with a logarithm, and that logarithm is a primitive of `a`.

* `InstantonFloer.Closed.exists_frameDeriv_eq_of_frameCurl_eq_zero`: the primitive.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The complex part `re + imI i` of a quaternion. -/
def complexPart : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.re, q.imI⟩
      map_add' := fun p q => by apply Complex.ext <;> simp
      map_smul' := fun c q => by apply Complex.ext <;> simp }

/-- The part `imJ + imK i` of a quaternion that is left by the complex part. -/
def complexRest : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.imJ, q.imK⟩
      map_add' := fun p q => by apply Complex.ext <;> simp
      map_smul' := fun c q => by apply Complex.ext <;> simp }

/-- The two parts of the product with a multiple of `i`. -/
theorem complexPart_mul_i (q : ℍ[ℝ]) (c : ℝ) (u : ℍ[ℝ]) (hu : u.re = 0 ∧ u.imI = c ∧ u.imJ = 0 ∧ u.imK = 0) :
    complexPart (q * u) = c • (Complex.I * complexPart q) ∧
      complexRest (q * u) = c • (-Complex.I * complexRest q) := by
  constructor
  · apply Complex.ext
    · show (q * u).re = _
      simp [complexPart, Quaternion.re_mul, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
      ring
    · show (q * u).imI = _
      simp [complexPart, Quaternion.imI_mul, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
      ring
  · apply Complex.ext
    · show (q * u).imJ = _
      simp [complexRest, Quaternion.imJ_mul, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
      ring
    · show (q * u).imK = _
      simp [complexRest, Quaternion.imK_mul, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
      ring

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {x₀ : M}

/-- **Closed one-forms are exact over a perfect fundamental group.**  A one-form with smooth
components `a` in the frame and `da = 0` is the derivative of a smooth function. -/
theorem exists_frameDeriv_eq_of_frameCurl_eq_zero
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) {a : Fin 3 → M → ℝ}
    (ha : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a k))
    (hcl : ∀ k x, Manifold.frameCurl e.isFrame a k x = 0) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ k x, Manifold.frameDeriv e.toFun k f x = a k x := by
  obtain ⟨u, hu⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  have hup : u.re = 0 ∧ u.imI = 1 ∧ u.imJ = 0 ∧ u.imK = 0 := by
    rw [hu]
    exact ⟨rfl, rfl, rfl, rfl⟩
  let L : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let A : Form M := fun k x => a k x • u
  have hA : IsConnection A := fun k =>
    ⟨(L.contDiff.comp_contMDiff (ha k) : _), fun x => by simp [A, hup.1]⟩
  have hd : ∀ b k x, e.deriv b (A k) x = Manifold.frameDeriv e.toFun b (a k) x • u := by
    intro b k x
    simp only [OrientedFrame.deriv, Manifold.frameDeriv]
    change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (L ∘ a k) x _ = _
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt ((ha k x).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hflat : starCurvature e A = 0 := by
    funext k x
    have h := congrArg (· • u) (hcl k x)
    simp only [Manifold.frameCurl, sub_smul, Finset.sum_smul, zero_smul] at h
    simp only [starCurvature, hd, Pi.zero_apply, A, smul_smul, Ring.lie_def, smul_mul_assoc,
      mul_smul_comm]
    rw [mul_comm (a (k + 1) x), sub_self, add_zero]
    simpa only [smul_smul] using h
  have hunorm : ‖u‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self u
    rw [Quaternion.normSq_def', hup.1, hup.2.1, hup.2.2.1, hup.2.2.2] at h
    nlinarith [norm_nonneg u]
  have hu0 : u ≠ 0 := fun h => by simp [h] at hunorm
  have hirr : ¬ IsIrreducible e A := by
    intro h
    have hfix : gaugeTransform e (fun _ => u) A = A := by
      funext k x
      have h0 : e.deriv k (fun _ => u) x = 0 := by
        simp only [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
        rfl
      simp only [gaugeTransform, A, h0, mul_zero, add_zero, mul_smul_comm, smul_mul_assoc,
        inv_mul_cancel₀ hu0, one_mul]
    rcases h (fun _ => u) ⟨contMDiff_const, fun _ => hunorm⟩ hfix with h1 | h1
    · have := congrArg (fun q : ℍ[ℝ] => q.imI) (congrFun h1 x₀)
      simp [hup.2.1] at this
    · have := congrArg (fun q : ℍ[ℝ] => q.imI) (congrFun h1 x₀)
      simp [hup.2.1] at this
  obtain ⟨g, ⟨hgs, hgn⟩, hg⟩ := exists_eq_gaugeTransform_zero hπ hA hflat hirr
  -- normalise the gauge transformation at the base point
  set q : M → ℍ[ℝ] := fun x => (g x₀)⁻¹ * g x with hq
  let Lc : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ] (g x₀)⁻¹
  have hqs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q := Lc.contDiff.comp_contMDiff hgs
  have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hgn x
  have hqd : ∀ k x, e.deriv k q x = q x * (a k x • u) := by
    intro k x
    have h1 := deriv_clm_comp e Lc ((hgs x).mdifferentiableAt (by simp)) k
    have h2 : a k x • u = (g x)⁻¹ * e.deriv k g x := by
      have h3 := congrFun (congrFun hg k) x
      simp only [gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add] at h3
      exact h3
    refine h1.trans ?_
    rw [h2, hq]
    simp only [Lc, ContinuousLinearMap.mul_apply']
    rw [mul_assoc, mul_inv_cancel_left₀ (hne x)]
  set z : M → ℂ := fun x => complexPart (q x) with hz
  set w : M → ℂ := fun x => complexRest (q x) with hw
  have hzs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z := complexPart.contDiff.comp_contMDiff hqs
  have hws : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w := complexRest.contDiff.comp_contMDiff hqs
  have hder : ∀ k x, Manifold.frameDeriv e.toFun k z x = a k x • (Complex.I * z x) ∧
      Manifold.frameDeriv e.toFun k w x = a k x • (-Complex.I * w x) := by
    intro k x
    have hm := ((hqs x).mdifferentiableAt (by simp))
    have hu' : (a k x • u).re = 0 ∧ (a k x • u).imI = a k x ∧ (a k x • u).imJ = 0 ∧
        (a k x • u).imK = 0 := by
      simp [hup.1, hup.2.1, hup.2.2.1, hup.2.2.2]
    have h := complexPart_mul_i (q x) (a k x) (a k x • u) hu'
    rw [deriv_clm_comp e complexPart hm, deriv_clm_comp e complexRest hm, hqd]
    exact h
  -- the second part has constant modulus, so it vanishes
  have hext : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : M → W} (x : M),
      (∀ k, Manifold.frameDeriv e.toFun k φ x = 0) → mfderiv (𝓡 3) 𝓘(ℝ, W) φ x = 0 := by
    intro W _ _ φ x h
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := (Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) v).symm
    rw [hv, map_sum]
    refine (Finset.sum_eq_zero fun k _ => ?_).trans rfl
    rw [map_smul, e.isFrame.toBasisAt_coe]
    have h0 : mfderiv (𝓡 3) 𝓘(ℝ, W) φ x (e.toFun k x) = 0 := h k
    rw [h0]
    exact smul_zero (A := W) _
  have hwN : ∀ x, Complex.normSq (w x) = 0 := by
    let N : M → ℝ := fun x => (w x).re * (w x).re + (w x).im * (w x).im
    have hre : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => (w y).re) x := fun x =>
      ((Complex.reCLM.contDiff.comp_contMDiff hws) x).mdifferentiableAt (by simp)
    have him : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => (w y).im) x := fun x =>
      ((Complex.imCLM.contDiff.comp_contMDiff hws) x).mdifferentiableAt (by simp)
    have hN : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ) N x := fun x =>
      ((hre x).mul (hre x)).add ((him x).mul (him x))
    have hNd : ∀ x k, Manifold.frameDeriv e.toFun k N x = 0 := by
      intro x k
      have h := ((hre x).hasMFDerivAt.mul' (hre x).hasMFDerivAt).add
        ((him x).hasMFDerivAt.mul' (him x).hasMFDerivAt)
      have hL : ∀ (L : ℂ →L[ℝ] ℝ),
          mfderiv (𝓡 3) 𝓘(ℝ) (fun y => L (w y)) x (e.toFun k x) =
            L (a k x • (-Complex.I * w x)) := by
        intro L
        rw [← (hder k x).2]
        change mfderiv (𝓡 3) 𝓘(ℝ) (L ∘ w) x _ = _
        rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt ((hws x).mdifferentiableAt (by simp)),
          mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        rfl
      refine (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (e.toFun k x)) h.mfderiv).trans ?_
      have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (w y).re) x (e.toFun k x)) = _ :=
        hL Complex.reCLM
      have h2 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (w y).im) x (e.toFun k x)) = _ :=
        hL Complex.imCLM
      change ((w x).re * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (w y).re) x (e.toFun k x)) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (w y).re) x (e.toFun k x)) * (w x).re) +
        ((w x).im * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (w y).im) x (e.toFun k x)) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (w y).im) x (e.toFun k x)) * (w x).im) = (0 : ℝ)
      rw [h1, h2]
      simp
      ring
    intro x
    have hc := Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
      (fun y _ => hN y) (fun y _ => hext y (hNd y)) (mem_univ x) (mem_univ x₀)
    have h0 : w x₀ = 0 := by
      simp only [hw, hq, inv_mul_cancel₀ (hne x₀)]
      apply Complex.ext <;> simp [complexRest]
    rw [Complex.normSq_apply]
    exact hc.trans (by simp [N, h0])
  have hznorm : ∀ x, ‖z x‖ = 1 := by
    intro x
    have hqn : ‖q x‖ = 1 := by rw [hq, norm_mul, norm_inv, hgn, hgn, inv_one, one_mul]
    have h1 := Quaternion.normSq_eq_norm_mul_self (q x)
    rw [hqn, Quaternion.normSq_def'] at h1
    have h2 := hwN x
    rw [Complex.normSq_apply] at h2
    change (q x).imJ * (q x).imJ + (q x).imK * (q x).imK = 0 at h2
    have h3 : Complex.normSq (z x) = 1 := by
      rw [Complex.normSq_apply]
      change (q x).re * (q x).re + (q x).imI * (q x).imI = 1
      linarith
    rw [Complex.norm_def, h3, Real.sqrt_one]
  -- the logarithm
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨G, hG⟩ := Circle.exists_lift_of_perfect hπ
    ⟨fun x => (⟨z x, mem_sphere_zero_iff_norm.2 (hznorm x)⟩ : Circle),
      hzs.continuous.subtype_mk _⟩
  have hG' : ∀ x, z x = Complex.exp ((G x : ℝ) * Complex.I) := fun x =>
    (congrArg Subtype.val (hG x)).trans (Circle.coe_exp _)
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ G := by
    have hπ0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h := Manifold.contMDiff_of_contMDiff_exp (𝓡 3) (g := fun x => G x / (2 * Real.pi))
      (G.continuous.div_const _) (by
        have heq : (fun x => Complex.exp (2 * Real.pi * ((G x / (2 * Real.pi) : ℝ) : ℂ) *
            Complex.I)) = z := funext fun x => by
          rw [hG' x]
          push_cast
          field_simp
        rw [heq]
        exact hzs)
    have h2 := ((contDiff_id (𝕜 := ℝ) (E := ℝ)).mul contDiff_const).comp_contMDiff h
      (g := fun t : ℝ => t * (2 * Real.pi))
    exact h2.congr fun x => by simp [div_mul_cancel₀ (G x) hπ0]
  refine ⟨G, hGs, fun k x => ?_⟩
  have hGd := ((hGs x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((G x : ℂ) * Complex.I) * Complex.I) (G x) := by
    simpa using (((hasDerivAt_id (G x)).ofReal_comp).mul_const Complex.I).cexp
  have hcomp := hexp.hasFDerivAt.hasMFDerivAt.comp x hGd.hasMFDerivAt
  have hfun : ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ∘ G) = z :=
    funext fun y => (hG' y).symm
  rw [hfun] at hcomp
  have h1 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℂ => L (e.toFun k x)) hcomp.mfderiv
  have h2 : Manifold.frameDeriv e.toFun k z x =
      Manifold.frameDeriv e.toFun k G x • (z x * Complex.I) := by
    rw [hG' x]
    exact h1
  rw [(hder k x).1, mul_comm (z x)] at h2
  have h3 : Complex.I * z x ≠ 0 := mul_ne_zero Complex.I_ne_zero fun h0 => by
    simpa [h0] using hznorm x
  exact (smul_left_injective ℝ h3 h2).symm

end InstantonFloer.Closed

end
