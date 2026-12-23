/-
The equation of holomorphic maps near a given map, at one point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The equation near a map, at one point

A map near `u` is a section `ζ` in the bent charts along `u`.  The chain rule turns its equation to
one for `ζ`, whose linearisation at `ζ = 0` has the official term of order zero, up to the defect of
`u`; and the coefficients commute with the scalings of the covectors.

## Main results

* `KnotContact.hasFDerivAt_nearby`, `KnotContact.contDiffAt_nearby`: the charts are smooth.
* `KnotContact.equation_nearby`: the equation of a section and that of its map.
* `KnotContact.linearTerm_eq`: the linearised equation.
* `KnotContact.holomorphic_comp_iff`: motions of the domain.
* `KnotContact.terms_scaleFibre`: the coefficients and the scalings of the covectors.
-/

open Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase} {x X Y : Phase}
  {u : ℂ → Phase} {z : ℂ}

/-- The covectors that are not zero form an open set. -/
theorem isOpen_fibre_ne_zero : IsOpen {x : Phase | x.2 ≠ 0} :=
  isOpen_ne.preimage continuous_snd

/-- The charts have their centre at the point. -/
theorem nearby_zero : nearby N J x 0 = x := by
  simp [nearby, bend]

/-- The frame is smooth where the structure is. -/
theorem contDiffAt_complexFrame (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (complexFrame J) x :=
  contDiffAt_const.add ((hJ.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hx)).clm_comp
    contDiffAt_const)

/-- The bent charts have the derivative `(1 + DN (x + P v) - DN (x)) P`. -/
theorem hasFDerivAt_nearby (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) {v : Vec}
    (hv : (x + complexFrame J x v).2 ≠ 0) : HasFDerivAt (nearby N J x)
      (complexFrame J x + (fderiv ℝ N (x + complexFrame J x v) - fderiv ℝ N x).comp
        (complexFrame J x)) v := by
  have h₁ : HasFDerivAt (fun v => x + complexFrame J x v) (complexFrame J x) v :=
    (complexFrame J x).hasFDerivAt.const_add x
  have h₂ := ((hN.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hv)).differentiableAt
    (by simp)).hasFDerivAt.comp v h₁
  have h₃ := h₁.add ((h₂.sub_const (N x)).sub ((fderiv ℝ N x).comp (complexFrame J x)).hasFDerivAt)
  refine h₃.congr_fderiv ?_
  rw [ContinuousLinearMap.sub_comp]

/-- At their centre the charts have the derivative of the frame. -/
theorem hasFDerivAt_nearby_zero (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) :
    HasFDerivAt (nearby N J x) (complexFrame J x) 0 := by
  simpa using hasFDerivAt_nearby (J := J) (v := 0) hN (by simpa using hx)

/-- The real part of a complex multiple. -/
theorem horizontalRe_smul (τ : ℂ) (ζ : Vec) :
    horizontalRe (τ • ζ) = τ.re • horizontalRe ζ - τ.im • horizontalIm ζ := by
  refine Prod.ext (PiLp.ext fun i => ?_) (by simp [horizontalRe, horizontalIm])
  simp [horizontalRe, horizontalIm]

/-- The imaginary part of a complex multiple. -/
theorem horizontalIm_smul (τ : ℂ) (ζ : Vec) :
    horizontalIm (τ • ζ) = τ.re • horizontalIm ζ + τ.im • horizontalRe ζ := by
  refine Prod.ext (PiLp.ext fun i => ?_) (by simp [horizontalRe, horizontalIm])
  simp [horizontalRe, horizontalIm]

/-- The frame is complex linear. -/
theorem complexFrame_smul (hJ : ∀ v, J x (J x v) = -v) (τ : ℂ) (ζ : Vec) :
    complexFrame J x (τ • ζ) = turn J x τ (complexFrame J x ζ) := by
  simp only [complexFrame, turn, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, horizontalRe_smul, horizontalIm_smul, map_add, map_smul, hJ]
  module

/-- At the given map the first coefficient is the complex number `τ`. -/
theorem leadTerm_zero (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hx : x.2 ≠ 0)
    (hJ : ∀ v, J x (J x v) = -v) (hi : (complexFrame J x).IsInvertible) (τ : ℂ) (ζ : Vec) :
    leadTerm N J x τ 0 ζ = τ • ζ := by
  rw [leadTerm, (hasFDerivAt_nearby_zero hN hx).fderiv, nearby_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← complexFrame_smul hJ,
    hi.inverse_apply_self]

/-- At the given map the second coefficient is the defect of the map. -/
theorem lowTerm_zero (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) (τ : ℂ) :
    lowTerm N J x X Y τ 0 = (complexFrame J x).inverse (X + turn J x τ Y) := by
  rw [lowTerm, (hasFDerivAt_nearby_zero hN hx).fderiv, nearby_zero,
    show (fun y => nearby N J y 0) = id from funext fun y => nearby_zero, fderiv_id]
  rfl

/-- The bent charts depend smoothly on the point and on the vector. -/
theorem contDiffAt_nearby (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) {v : Vec}
    (hv : (x + complexFrame J x v).2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : Phase × Vec => nearby N J a.1 a.2) (x, v) := by
  have hP : ContDiffAt ℝ ∞ (fun a : Phase × Vec => complexFrame J a.1 a.2) (x, v) :=
    ((contDiffAt_complexFrame hJ hx).comp (x, v) contDiffAt_fst).clm_apply contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun a : Phase × Vec => a.1 + complexFrame J a.1 a.2) (x, v) :=
    contDiffAt_fst.add hP
  have hNx := hN.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hx)
  have hNv := hN.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hv)
  have h₁ : ContDiffAt ℝ ∞ (fun a : Phase × Vec => N (a.1 + complexFrame J a.1 a.2)) (x, v) :=
    ContDiffAt.comp (g := N) (x, v) hNv hs
  have h₂ : ContDiffAt ℝ ∞ (fun a : Phase × Vec => fderiv ℝ N a.1 (complexFrame J a.1 a.2))
      (x, v) := ((hNx.fderiv_right (m := ∞) (by simp)).comp (x, v) contDiffAt_fst).clm_apply hP
  exact hs.add ((h₁.sub (hNx.comp (x, v) contDiffAt_fst)).sub h₂)

/-- The derivative of the bent charts is the sum of that in the point and that in the vector. -/
theorem fderiv_nearby_apply (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) {v : Vec}
    (hv : (x + complexFrame J x v).2 ≠ 0) (a : Phase) (b : Vec) :
    fderiv ℝ (fun a : Phase × Vec => nearby N J a.1 a.2) (x, v) (a, b) =
      fderiv ℝ (fun y => nearby N J y v) x a + fderiv ℝ (nearby N J x) v b := by
  have h := ((contDiffAt_nearby hN hJ hx hv).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (fun y => nearby N J y v) _ x :=
    HasFDerivAt.comp (g := fun a : Phase × Vec => nearby N J a.1 a.2) (f := fun y => (y, v)) x h
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have h₂ : HasFDerivAt (nearby N J x) _ v :=
    HasFDerivAt.comp (g := fun a : Phase × Vec => nearby N J a.1 a.2) (f := fun b => (x, b)) v h
      ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  rw [h₁.fderiv, h₂.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- **The equation** of a section and that of its map. -/
theorem equation_nearby (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    {ζ : ℂ → Vec} (hz : z ∈ upperHalf) (hu : DifferentiableWithinAt ℝ u upperHalf z)
    (hζ : DifferentiableWithinAt ℝ ζ upperHalf z) (h0 : (u z).2 ≠ 0)
    (h1 : (u z + complexFrame J (u z) (ζ z)).2 ≠ 0)
    (hi : (fderiv ℝ (nearby N J (u z)) (ζ z)).IsInvertible) (τ : ℂ) :
    fderivWithin ℝ (fun y => nearby N J (u y) (ζ y)) upperHalf z 1 +
        turn J (nearby N J (u z) (ζ z)) τ
          (fderivWithin ℝ (fun y => nearby N J (u y) (ζ y)) upperHalf z Complex.I) =
      fderiv ℝ (nearby N J (u z)) (ζ z) (fderivWithin ℝ ζ upperHalf z 1 +
        leadTerm N J (u z) τ (ζ z) (fderivWithin ℝ ζ upperHalf z Complex.I) +
        lowTerm N J (u z) (fderivWithin ℝ u upperHalf z 1) (fderivWithin ℝ u upperHalf z Complex.I)
          τ (ζ z)) := by
  have h := ((contDiffAt_nearby hN hJ h0 h1).differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivWithinAt (fun y => nearby N J (u y) (ζ y)) _ upperHalf z :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := fun a : Phase × Vec => nearby N J a.1 a.2)
      (f := fun y => (u y, ζ y)) z h (hu.hasFDerivWithinAt.prodMk hζ.hasFDerivWithinAt)
  rw [h₂.fderivWithin (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderiv_nearby_apply hN hJ h0 h1, leadTerm, lowTerm, map_add, hi.self_apply_inverse]
  abel

/-- For small vectors the charts stay off the zero covectors. -/
theorem eventually_fibre_ne_zero (J : Phase → Phase →L[ℝ] Phase) (hx : x.2 ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : Vec), (x + complexFrame J x v).2 ≠ 0 := by
  have hc : Continuous fun v => x + complexFrame J x v := by fun_prop
  exact hc.continuousAt.eventually (isOpen_fibre_ne_zero.mem_nhds (by simpa using hx))

/-- The derivative in the point of the bent charts, as a function of the vector. -/
theorem hasFDerivAt_fderiv_nearby (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hx : x.2 ≠ 0) (a : Phase) :
    HasFDerivAt (fun v => fderiv ℝ (fun y => nearby N J y v) x a)
      (fderiv ℝ (complexFrame J) x a) 0 := by
  set G : Phase × Vec → Phase := fun a => nearby N J a.1 a.2 with hG
  have h0 : ∀ {y : Phase}, y.2 ≠ 0 → (y + complexFrame J y 0).2 ≠ 0 := fun hy => by simpa using hy
  have hGs : ContDiffAt ℝ ∞ G (x, 0) := contDiffAt_nearby hN hJ hx (h0 hx)
  have hd := ((hGs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (fun v => fderiv ℝ G (x, v)) _ 0 :=
    HasFDerivAt.comp (g := fderiv ℝ G) (f := fun b => (x, b)) 0 hd
      ((hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0))
  have h₂ : HasFDerivAt (fun y => fderiv ℝ G (y, 0)) _ x :=
    HasFDerivAt.comp (g := fderiv ℝ G) (f := fun y => (y, 0)) x hd
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x))
  have hsymm : IsSymmSndFDerivAt ℝ G (x, 0) := hGs.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  have h₃ : HasFDerivAt (fun v => fderiv ℝ G (x, v) (a, 0)) _ 0 :=
    h₁.clm_apply (hasFDerivAt_const (a, 0) 0)
  refine (h₃.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [eventually_fibre_ne_zero J hx] with v hv
    rw [fderiv_nearby_apply hN hJ hx hv, map_zero, add_zero]
  · ext1 h
    have h₄ : HasFDerivAt (fun y => fderiv ℝ G (y, 0) (0, h)) _ x :=
      h₂.clm_apply (hasFDerivAt_const (0, h) x)
    have h₅ : HasFDerivAt (fun y => complexFrame J y h) _ x :=
      ((contDiffAt_complexFrame hJ hx).differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hasFDerivAt_const h x)
    have h₆ : (fun y => fderiv ℝ G (y, 0) (0, h)) =ᶠ[𝓝 x] fun y => complexFrame J y h := by
      filter_upwards [isOpen_fibre_ne_zero.mem_nhds hx] with y hy
      rw [fderiv_nearby_apply hN hJ hy (h0 hy), map_zero, zero_add,
        (hasFDerivAt_nearby_zero hN hy).fderiv]
    have h₇ := congrArg (fun A : Phase →L[ℝ] Phase => A a)
      (h₄.unique (h₅.congr_of_eventuallyEq h₆))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.id_apply] at h₇ ⊢
    rw [← h₇]
    exact hsymm.eq _ _

/-- The linearised equation at a map has the official term of order zero, but for a multiple of the
defect of the map. -/
theorem linearTerm_eq (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (hz : z ∈ upperHalf) (hu : DifferentiableWithinAt ℝ u upperHalf z) (h0 : (u z).2 ≠ 0)
    (hi : (complexFrame J (u z)).IsInvertible) (h : Vec) :
    linearTerm N J u z h = linearPotential J u upperHalf z h -
      (complexFrame J (u z)).inverse (fderiv ℝ (fderiv ℝ N) (u z) (complexFrame J (u z) h)
        (fderivWithin ℝ u upperHalf z 1 + J (u z) (fderivWithin ℝ u upperHalf z Complex.I))) := by
  set x := u z with hx
  set X := fderivWithin ℝ u upperHalf z 1 with hX
  set Y := fderivWithin ℝ u upperHalf z Complex.I with hY
  set P := complexFrame J x with hP
  have hturn : ∀ y, turn J y Complex.I = J y := fun y =>
    ContinuousLinearMap.ext fun v => by simp [turn]
  have hNx := hN.contDiffAt (isOpen_fibre_ne_zero.mem_nhds h0)
  have hJx := (hJ.contDiffAt (isOpen_fibre_ne_zero.mem_nhds h0)).differentiableAt (by simp)
  have hn0 := hasFDerivAt_nearby_zero (J := J) hN h0
  -- the derivative of the bent charts in the vector
  have hD : HasFDerivAt (fderiv ℝ (nearby N J x)) ((ContinuousLinearMap.compL ℝ Vec Phase
      Phase).flip P ∘L (fderiv ℝ (fderiv ℝ N) x ∘L P)) 0 := by
    have h₁ : HasFDerivAt (fun v => x + P v) P 0 := P.hasFDerivAt.const_add x
    have h₂ := ((hNx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h₃ : HasFDerivAt (fun v => fderiv ℝ N (x + P v)) (fderiv ℝ (fderiv ℝ N) x ∘L P) 0 :=
      HasFDerivAt.comp (g := fderiv ℝ N) 0 (by simpa using h₂) h₁
    refine (((((ContinuousLinearMap.compL ℝ Vec Phase Phase).flip P).hasFDerivAt.comp 0
      (h₃.sub_const (fderiv ℝ N x))).const_add P)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_fibre_ne_zero J h0] with v hv
    exact (hasFDerivAt_nearby hN hv).fderiv
  -- the right-hand side
  have hE := hasFDerivAt_fderiv_nearby hN hJ h0
  have hJv : HasFDerivAt (fun v => J (nearby N J x v)) ((fderiv ℝ J x).comp P) 0 :=
    HasFDerivAt.comp (g := J) 0 (by rw [nearby_zero]; exact hJx.hasFDerivAt) hn0
  have hR : HasFDerivAt (fun v => fderiv ℝ (fun y => nearby N J y v) x X +
      J (nearby N J x v) (fderiv ℝ (fun y => nearby N J y v) x Y)) _ 0 :=
    (hE X).add (hJv.clm_apply (hE Y))
  have hi0 : (fderiv ℝ (nearby N J x) 0).IsInvertible := by rwa [hn0.fderiv]
  have hg : DifferentiableAt ℝ (lowTerm N J x X Y Complex.I) 0 := by
    have h₁ : DifferentiableAt ℝ (fun v => (fderiv ℝ (nearby N J x) v).inverse) 0 :=
      ((hi0.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp 0 hD.differentiableAt
    have h₂ := h₁.clm_apply hR.differentiableAt
    exact h₂.congr_of_eventuallyEq (.of_forall fun v => by simp only [lowTerm, hturn])
  have hmul : (fun v => fderiv ℝ (nearby N J x) v (lowTerm N J x X Y Complex.I v)) =ᶠ[𝓝 0]
      fun v => fderiv ℝ (fun y => nearby N J y v) x X +
        J (nearby N J x v) (fderiv ℝ (fun y => nearby N J y v) x Y) := by
    obtain ⟨e, he⟩ := hi0
    have h₁ := he ▸ ContinuousLinearEquiv.nhds e
    filter_upwards [hD.continuousAt.eventually h₁] with v hv
    simp only [lowTerm, hturn]
    exact ContinuousLinearMap.IsInvertible.self_apply_inverse hv _
  have h₁ := congrArg (fun A : Vec →L[ℝ] Phase => A h)
    ((hD.clm_apply hg.hasFDerivAt).unique (hR.congr_of_eventuallyEq hmul))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, hn0.fderiv, lowTerm_zero hN h0, hturn, nearby_zero,
    fderiv_fun_id, ContinuousLinearMap.id_apply, ← hP, hi.self_apply_inverse] at h₁
  have hPu : fderivWithin ℝ (fun w => complexFrame J (u w)) upperHalf z =
      (fderiv ℝ (complexFrame J) x).comp (fderivWithin ℝ u upperHalf z) :=
    (((contDiffAt_complexFrame hJ h0).differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt
      z hu.hasFDerivWithinAt).fderivWithin (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)
  rw [linearTerm, ← hi.inverse_apply_self (fderiv ℝ _ 0 h), eq_sub_of_add_eq h₁, map_sub,
    linearPotential, hPu]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply, add_assoc,
    ← hx, ← hX, ← hY, ← hP]

/-- A motion of the domain turns the equation for a complex structure of the domain to the standard
one. -/
theorem holomorphic_comp_iff {φ ψ : ℂ → ℂ} {w : ℂ → Phase} {τ : ℂ} (hz : z ∈ upperHalf)
    (hφ : DifferentiableWithinAt ℝ φ upperHalf z) (hψ : DifferentiableWithinAt ℝ ψ upperHalf (φ z))
    (hinv : ∀ᶠ y in 𝓝[upperHalf] z, φ y ∈ upperHalf ∧ ψ (φ y) = y)
    (hmap : ∀ᶠ y in 𝓝[upperHalf] φ z, ψ y ∈ upperHalf)
    (hw : DifferentiableWithinAt ℝ w upperHalf z) (hJ : ∀ v, J (w z) (J (w z) v) = -v)
    (hτ : fderivWithin ℝ φ upperHalf z 1 + τ * fderivWithin ℝ φ upperHalf z Complex.I = 0) :
    fderivWithin ℝ w upperHalf z 1 + turn J (w z) τ (fderivWithin ℝ w upperHalf z Complex.I) = 0 ↔
      fderivWithin ℝ (fun y => w (ψ y)) upperHalf (φ z) 1 +
        J (w z) (fderivWithin ℝ (fun y => w (ψ y)) upperHalf (φ z) Complex.I) = 0 := by
  have hz' := hinv.self_of_nhdsWithin hz
  set L := fderivWithin ℝ φ upperHalf z with hL
  set M := fderivWithin ℝ ψ upperHalf (φ z) with hM
  have hu := ScaledHalfPlane.uniqueDiffOn_upperHalf
  have hML : ∀ ζ, M (L ζ) = ζ := fun ζ => by
    have h₁ : HasFDerivWithinAt (ψ ∘ φ) (M.comp L) upperHalf z :=
      hψ.hasFDerivWithinAt.comp_of_tendsto z hφ.hasFDerivWithinAt
        (tendsto_nhdsWithin_iff.2 ⟨hφ.continuousWithinAt, hinv.mono fun y hy => hy.1⟩)
    have h₂ : HasFDerivWithinAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ ℂ) upperHalf z :=
      (hasFDerivWithinAt_id z upperHalf).congr_of_eventuallyEq (hinv.mono fun y hy => hy.2) hz'.2
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A ζ) ((hu z hz).eq h₁ h₂)
  set T := fderivWithin ℝ (fun y => w (ψ y)) upperHalf (φ z) with hT
  have hTM : T = (fderivWithin ℝ w upperHalf z).comp M := by
    have h₁ : HasFDerivWithinAt w (fderivWithin ℝ w upperHalf z) upperHalf (ψ (φ z)) := by
      rw [hz'.2]
      exact hw.hasFDerivWithinAt
    have h₂ : HasFDerivWithinAt (w ∘ ψ) ((fderivWithin ℝ w upperHalf z).comp M) upperHalf (φ z) :=
      h₁.comp_of_tendsto (φ z) hψ.hasFDerivWithinAt
        (tendsto_nhdsWithin_iff.2 ⟨hψ.continuousWithinAt, hmap⟩)
    exact h₂.fderivWithin (hu _ hz'.1)
  have hW : ∀ ζ, fderivWithin ℝ w upperHalf z ζ = T (L ζ) := fun ζ => by
    rw [hTM, ContinuousLinearMap.comp_apply, hML]
  have hTζ : ∀ ζ : ℂ, T ζ = ζ.re • T 1 + ζ.im • T Complex.I := fun ζ => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  set b := L Complex.I with hb
  have hL1 : L 1 = -(τ * b) := eq_neg_of_add_eq_zero_left hτ
  have hb0 : b ≠ 0 := fun h => Complex.I_ne_zero (by rw [← hML Complex.I, ← hb, h, map_zero])
  have hτ0 : τ.im ≠ 0 := fun h => by
    have h₁ : τ = (τ.re : ℂ) := Complex.ext rfl (by simpa using h)
    have h₂ : L (1 + τ.re • Complex.I) = 0 := by
      rw [map_add, map_smul, hL1, ← hb, Complex.real_smul, ← h₁, neg_add_cancel]
    have h₃ := congrArg Complex.re (hML (1 + τ.re • Complex.I))
    rw [h₂, map_zero] at h₃
    simp at h₃
  set j := J (w z) with hj
  set S := T 1 + j (T Complex.I) with hS
  have key : fderivWithin ℝ w upperHalf z 1 +
      turn J (w z) τ (fderivWithin ℝ w upperHalf z Complex.I) = τ.im • (b.im • S + b.re • j S) := by
    rw [hW, hW, hL1, ← hb, hTζ (-(τ * b)), hTζ b]
    simp only [turn, hS, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      ← hj, hJ, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
    module
  rw [key, smul_eq_zero_iff_right hτ0]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, smul_zero, smul_zero, add_zero]⟩
  have h₁ : (b.im ^ 2 + b.re ^ 2) • S = 0 := by
    have h₂ : (b.im ^ 2 + b.re ^ 2) • S = b.im • (b.im • S + b.re • j S) -
        b.re • j (b.im • S + b.re • j S) := by
      simp only [map_add, map_smul, hJ]
      module
    rw [h₂, h, map_zero, smul_zero, smul_zero, sub_zero]
  refine (smul_eq_zero_iff_right fun h₂ => hb0 ?_).1 h₁
  exact Complex.ext (by simp; nlinarith [sq_nonneg b.im, sq_nonneg b.re])
    (by simp; nlinarith [sq_nonneg b.im, sq_nonneg b.re])

variable {T : Compactness.Target} {c : ℝ} {τ : ℂ} {v : Vec}

/-- The scalings of the covectors, as linear isomorphisms. -/
theorem exists_equiv_scaleFibre (hc : c ≠ 0) :
    ∃ e : Phase ≃L[ℝ] Phase, (∀ y, e y = scaleFibre c y) ∧ ∀ y, e.symm y = scaleFibre c⁻¹ y :=
  ⟨(ContinuousLinearEquiv.refl ℝ Space).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)), fun _ => rfl, fun _ => rfl⟩

/-- The scalings of the covectors carry the complex frames to each other. -/
theorem complexFrame_scaleFibre (hc : c ≠ 0) (x : Phase) (v : Vec) :
    complexFrame T.acs (scaleFibre c x) v = scaleFibre c (complexFrame (T.scale c).acs x v) := by
  have h₁ : Compactness.fibreScaling c (horizontalIm v) = horizontalIm v :=
    Prod.ext rfl (smul_zero c)
  have h₂ : scaleFibre c (horizontalRe v) = horizontalRe v := Prod.ext rfl (smul_zero c)
  obtain ⟨e, he, he'⟩ := exists_equiv_scaleFibre hc
  simp only [complexFrame, Compactness.Target.scale, add_apply, ContinuousLinearMap.comp_apply, h₁]
  rw [← he (_ + _), map_add, he, he, h₂, show ∀ y, Compactness.fibreScaling c⁻¹ y =
    scaleFibre c⁻¹ y from fun _ => rfl, ← he', ← he (e.symm _), e.apply_symm_apply]

/-- The derivative of the displacements commutes with the scalings of the covectors. -/
theorem fderiv_scaleFibre_apply (hN : IsRetraction L N) (hc : 0 < c) (hx : x.2 ≠ 0) (y : Phase) :
    fderiv ℝ N (scaleFibre c x) (scaleFibre c y) = scaleFibre c (fderiv ℝ N x y) := by
  obtain ⟨e, he, -⟩ := exists_equiv_scaleFibre hc.ne'
  have h : N ∘ e =ᶠ[𝓝 x] e ∘ N := by
    filter_upwards [isOpen_fibre_ne_zero.mem_nhds hx] with y hy
    rw [Function.comp_apply, Function.comp_apply, he, he, hN.map_scale y hy c hc]
  have h₁ := congrArg (fun A : Phase →L[ℝ] Phase => A y) h.fderiv_eq
  rw [e.comp_right_fderiv, e.comp_fderiv] at h₁
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he] using h₁

/-- The charts commute with the scalings of the covectors. -/
theorem nearby_scaleFibre (hN : IsRetraction L N) (hc : 0 < c) (hx : x.2 ≠ 0)
    (hv : (x + complexFrame (T.scale c).acs x v).2 ≠ 0) :
    nearby N T.acs (scaleFibre c x) v = scaleFibre c (nearby N (T.scale c).acs x v) := by
  obtain ⟨e, he, -⟩ := exists_equiv_scaleFibre hc.ne'
  rw [nearby, nearby, complexFrame_scaleFibre hc.ne', bend, bend, fderiv_scaleFibre_apply hN hc hx,
    hN.map_scale x hx c hc]
  simp only [← he, ← map_add]
  rw [he (x + _), hN.map_scale _ hv c hc]
  simp only [← he, ← map_add, ← map_sub]

/-- The derivatives of the charts in the vector commute with the scalings of the covectors. -/
theorem fderiv_nearby_scaleFibre {e : Phase ≃L[ℝ] Phase} (he : ∀ y, e y = scaleFibre c y)
    (hN : IsRetraction L N) (hc : 0 < c) (hx : x.2 ≠ 0)
    (hv : (x + complexFrame (T.scale c).acs x v).2 ≠ 0) :
    fderiv ℝ (nearby N T.acs (scaleFibre c x)) v =
      (e : Phase →L[ℝ] Phase).comp (fderiv ℝ (nearby N (T.scale c).acs x) v) := by
  have hc' : Continuous fun v => x + complexFrame (T.scale c).acs x v := by fun_prop
  have h : nearby N T.acs (scaleFibre c x) =ᶠ[𝓝 v] e ∘ nearby N (T.scale c).acs x := by
    filter_upwards [hc'.continuousAt.eventually (isOpen_fibre_ne_zero.mem_nhds hv)] with y hy
    rw [nearby_scaleFibre hN hc hx hy, Function.comp_apply, he]
  rw [h.fderiv_eq, e.comp_fderiv]

/-- The derivatives of the charts in the point commute with the scalings of the covectors. -/
theorem fderiv_nearby_scaleFibre_apply {e : Phase ≃L[ℝ] Phase} (he : ∀ y, e y = scaleFibre c y)
    (hN : IsRetraction L N) (hT : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0}) (hc : 0 < c) (hx : x.2 ≠ 0)
    (hv : (x + complexFrame (T.scale c).acs x v).2 ≠ 0) (X : Phase) :
    fderiv ℝ (fun y => nearby N T.acs y v) (scaleFibre c x) (scaleFibre c X) =
      e (fderiv ℝ (fun y => nearby N (T.scale c).acs y v) x X) := by
  have hx' : (scaleFibre c x).2 ≠ 0 := smul_ne_zero hc.ne' hx
  have hv' : (scaleFibre c x + complexFrame T.acs (scaleFibre c x) v).2 ≠ 0 := by
    rw [complexFrame_scaleFibre hc.ne', ← he, ← he, ← map_add, he]
    exact smul_ne_zero hc.ne' hv
  have hc' : ContinuousAt (fun y => y + complexFrame T.acs y v) (e x) := by
    rw [he]
    exact continuousAt_id.add ((contDiffAt_complexFrame hT hx').continuousAt.clm_apply
      continuousAt_const)
  have h : (fun y => nearby N T.acs y v) ∘ e =ᶠ[𝓝 x]
      e ∘ fun y => nearby N (T.scale c).acs y v := by
    filter_upwards [isOpen_fibre_ne_zero.mem_nhds hx,
      (hc'.comp e.continuous.continuousAt).eventually (isOpen_fibre_ne_zero.mem_nhds (by
        rw [Function.comp_apply, he]; exact hv'))] with y hy hy'
    rw [Function.comp_apply, Function.comp_apply, he, nearby_scaleFibre hN hc hy, he]
    intro h0
    refine hy' ?_
    rw [Function.comp_apply, he, complexFrame_scaleFibre hc.ne', ← he, ← he, ← map_add, he]
    exact (congrArg (c • ·) h0).trans (smul_zero c)
  have h₁ := congrArg (fun A : Phase →L[ℝ] Phase => A X) h.fderiv_eq
  rw [e.comp_right_fderiv, e.comp_fderiv] at h₁
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he] using h₁

/-- The coefficients do not change when the covectors are scaled. -/
theorem terms_scaleFibre (hN : IsRetraction L N) (hT : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0})
    (hc : 0 < c) (hx : x.2 ≠ 0) (hv : (x + complexFrame (T.scale c).acs x v).2 ≠ 0) :
    leadTerm N T.acs (scaleFibre c x) τ v = leadTerm N (T.scale c).acs x τ v ∧
      lowTerm N T.acs (scaleFibre c x) (scaleFibre c X) (scaleFibre c Y) τ v =
        lowTerm N (T.scale c).acs x X Y τ v := by
  obtain ⟨e, he, he'⟩ := exists_equiv_scaleFibre hc.ne'
  have hD := fderiv_nearby_scaleFibre he hN hc hx hv
  have hE := fderiv_nearby_scaleFibre_apply he hN hT hc hx hv
  have hturn : ∀ n y, turn T.acs (scaleFibre c n) τ (e y) = e (turn (T.scale c).acs n τ y) := by
    intro n y
    have h : e ((T.scale c).acs n y) = T.acs (scaleFibre c n) (e y) := by
      rw [show (T.scale c).acs n y = scaleFibre c⁻¹ (T.acs (scaleFibre c n) (scaleFibre c y))
        from rfl, ← he', e.apply_symm_apply, he]
    simp only [turn, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, h]
  constructor
  · rw [leadTerm, leadTerm, hD, nearby_scaleFibre hN hc hx hv,
      ContinuousLinearMap.inverse_equiv_comp]
    ext1 ζ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hturn,
      e.symm_apply_apply]
  · rw [lowTerm, lowTerm, hD, nearby_scaleFibre hN hc hx hv, ContinuousLinearMap.inverse_equiv_comp,
      hE, hE, hturn, ← map_add, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply]

end KnotContact

end
