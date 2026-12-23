/-
Regular discs of the symplectisation and of the cotangent bundle of the sphere.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Basic
import Canon.Lemmas.KnotContact.SphereDisc.Frames
import Canon.Lemmas.KnotContact.SphereDisc.Glue
import Canon.Lemmas.KnotContact.SphereDisc.Scalar

/-!
# Regular discs

A disc of the symplectisation is regular exactly if its lines are a regular disc in the cotangent
bundle of the sphere: the components of the linearised equation off the contact planes are the
equation of a complex function with real boundary values, which is onto.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)
open Bornology (cobounded)

noncomputable section

namespace KnotContact

open Compactness

/-- Functions of the imaginary part, times functions that decay. -/
theorem IsExpDecaying.smul_im {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) {g : ℂ → Vec}
    (hg : IsExpDecaying σ g) (hs : ContDiffOn ℝ ∞ g {w ∈ endStrip | R ≤ σ * w.re}) {c : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ c) : IsExpDecaying σ fun w => c w.im • g w := by
  let L : ℂ →L[ℝ] Vec →L[ℝ] Vec := ContinuousLinearMap.lsmul ℝ ℂ
  exact ((isEndBounded_im hσ hc.contDiffOn).clm_comp L).clm_apply hσ hg
    (hs.mono fun _ hw => ⟨hw.1, le_of_lt hw.2⟩)

theorem contDiff_exp_re : ContDiff ℝ ∞ fun w : ℂ => Real.exp w.re :=
  Real.contDiff_exp.comp Complex.reCLM.contDiff

theorem exp_re_smul_exp_im (w : ℂ) :
    (Real.exp w.re : ℂ) * conj (Complex.exp (w.im * I)) = conj (Complex.exp w) := by
  rw [← Complex.exp_conj, ← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact Complex.ext (by simp) (by simp)

theorem exp_im_mul_conj_exp (w : ℂ) :
    Complex.exp (w.im * I) * conj (Complex.exp w) = (Real.exp w.re : ℝ) := by
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact Complex.ext (by simp) (by simp)

/-- The linearised equation is local. -/
theorem linearisedAlong_congr {J : Phase → Phase →L[ℝ] Phase} {k : ℕ} {x : Fin k → ℝ}
    {u u' V V' : ℂ → Phase} (hu : ∀ z ∈ puncturedHalf x, u z = u' z)
    (hV : ∀ z ∈ puncturedHalf x, V z = V' z) {z : ℂ} (hz : z ∈ puncturedHalf x) :
    linearisedAlong J u V z = linearisedAlong J u' V' z := by
  have h := puncturedHalf_mem_nhdsWithin hz
  rw [linearisedAlong, linearisedAlong, (eventuallyEq_of_mem h hu).fderivWithin_eq (hu z hz),
    (eventuallyEq_of_mem h hV).fderivWithin_eq (hV z hz), hu z hz, hV z hz]

namespace IsConicalDisc

variable {J : Phase → Phase →L[ℝ] Phase} {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {k : ℕ}
  {x : Fin k → ℝ} {U u : ℂ → Phase} {a : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ}
  (D : IsConicalDisc J B x U a ℓ) {S : ℝ → Submodule ℝ Phase} {z : ℂ}

include D

section

variable (hu : ∀ z ∈ puncturedHalf x, u z = orientedLine (U z))

include hu

theorem fderivWithin_line (hz : z ∈ puncturedHalf x) : fderivWithin ℝ u upperHalf z =
    (fderiv ℝ orientedLine (U z)).comp (fderivWithin ℝ U upperHalf z) :=
  fderivWithin_orientedLine hz (differentiableWithinAt_half D.isDisc.contDiffOn hz)
    (D.isDisc.fibre_ne_zero z hz) hu

/-- The linearised equation of the lines along the disc. -/
theorem linearisedAlong_line (hl : IsLifted J) {V W : ℂ → Phase}
    (hW : ContDiffOn ℝ ∞ W (puncturedHalf x))
    (hV : ∀ z ∈ puncturedHalf x, V z = fderiv ℝ orientedLine (U z) (W z))
    (hz : z ∈ puncturedHalf x) : linearisedAlong (sphereStructure J) u V z =
      fderiv ℝ orientedLine (U z) (linearisedAlong J U W z) := by
  rw [linearisedAlong_congr hu hV hz]
  exact D.cylindrical.linearisedAlong_orientedLine hl hz.1
    (differentiableWithinAt_half D.isDisc.contDiffOn hz) (D.isDisc.fibre_ne_zero z hz)
    (D.isDisc.holomorphic z hz) (differentiableWithinAt_half hW hz)

end

/-! ### Linear maps along a disc that do not see the scale of covectors -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : Option (Fin k)} {R : ℝ}

/-- Velocities of points in the complex frame. -/
theorem isExpDecaying_inverse {L : Phase → F →L[ℝ] Phase} (hL : ContDiffOn ℝ ∞ L {y | y.2 ≠ 0})
    (hs : ∀ (c : ℝ) (y : Phase), 0 < c → ∀ v, L (scaleFibre c y) v = scaleFibre c (L y v))
    {f : ℂ → F} (hf : IsExpDecaying (endSign e) f)
    (hfs : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ endSign e * w.re}) :
    IsExpDecaying (endSign e) fun w => (complexFrame J (U (endPoint x e w))).inverse
      (L (U (endPoint x e w)) (f w)) := by
  have hT := D.isComplex
  refine D.isExpDecaying_apply (A := fun y => (complexFrame J y).inverse.comp (L y))
    ((hT.contDiffOn_inverse contDiffOn_id fun _ h => h).clm_comp hL)
    (fun c y hc hy => ContinuousLinearMap.ext fun v => ?_) hf hfs
  exact (congrArg _ (hs c y hc v)).trans
    (hT.inverse_scaleFibre D.isInvariant hc hy _)

/-- Sections in the complex frame. -/
theorem isExpDecaying_frame {L : Phase → Phase →L[ℝ] F} (hL : ContDiffOn ℝ ∞ L {y | y.2 ≠ 0})
    (hs : ∀ (c : ℝ) (y : Phase), 0 < c → y.2 ≠ 0 → ∀ v, L (scaleFibre c y) (scaleFibre c v) = L y v)
    {f : ℂ → Vec} (hf : IsExpDecaying (endSign e) f)
    (hfs : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ endSign e * w.re}) :
    IsExpDecaying (endSign e) fun w => L (U (endPoint x e w))
      (complexFrame J (U (endPoint x e w)) (f w)) := by
  have hT := D.isComplex
  refine D.isExpDecaying_apply (A := fun y => (L y).comp (complexFrame J y))
    (hL.clm_comp hT.contDiffOn_frame) (fun c y hc hy => ContinuousLinearMap.ext fun v => ?_) hf hfs
  exact (congrArg _ ((D.isInvariant c y hc hy).2 v)).trans
    (hs c y hc hy _)

/-- The linearised equation of a section in the complex frame. -/
theorem frame_dbarOperator {ξ : ℂ → Vec} (h0 : ∀ z ∉ puncturedHalf x, ξ z = 0)
    (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) (hz : z ∈ puncturedHalf x) :
    complexFrame J (U z)
        (dbarOperator x ((conicalTarget J B).potential U) ξ z) =
      linearisedAlong J U (fun z => complexFrame J (U z) (ξ z)) z := by
  have hT := D.isComplex
  have h1 : (conicalTarget J B).field x U
      (fun z => complexFrame J (U z) (ξ z)) = ξ := by
    ext1 z
    by_cases hz : z ∈ puncturedHalf x
    · exact (if_pos hz).trans ((hT.isInvertible (D.isDisc.fibre_ne_zero z hz)).inverse_apply_self _)
    · exact (if_neg hz).trans (h0 z hz).symm
  have h2 := hT.dbarOperator_field hz (differentiableWithinAt_half D.isDisc.contDiffOn hz)
    (D.isDisc.fibre_ne_zero z hz) (differentiableWithinAt_half
      (f := fun z => complexFrame J (U z) (ξ z))
      ((hT.contDiffOn_frame.comp D.isDisc.contDiffOn D.isDisc.fibre_ne_zero).clm_apply hξ) hz)
  rw [h1] at h2
  rw [h2]
  exact (hT.isInvertible (D.isDisc.fibre_ne_zero z hz)).self_apply_inverse _

/-- The velocity of the disc along a vector field of the domain. -/
theorem frame_smul_translationField (hz : z ∈ puncturedHalf x) (c : ℂ) :
    complexFrame J (U z)
        (c • (conicalTarget J B).translationField x U z) =
      fderivWithin ℝ U upperHalf z c := by
  have hT := D.isComplex
  have h1 := congrFun (D.isDisc.field_fderivWithin hT fun _ => c) z
  rw [← h1, FramedTarget.field, if_pos hz]
  exact (hT.isInvertible (D.isDisc.fibre_ne_zero z hz)).self_apply_inverse _

/-- A regular disc of the symplectisation has regular lines. -/
theorem isSphereRegular_of_isFreelyRegular (hl : IsLifted J)
    (hu : ∀ z ∈ puncturedHalf x, u z = orientedLine (U z))
    (hlift : ∀ s : ℝ, (∀ i, s ≠ x i) →
      S s = sheetTangent B (U s))
    (h : (conicalTarget J B).IsFreelyRegular x U) :
    IsSphereRegular S (sphereStructure J) x u := by
  intro f hf
  have hT := D.isComplex
  have h0 := D.isDisc.fibre_ne_zero
  have hfs (e) : ∃ R, ContDiffOn ℝ ∞ (fun w => Real.exp w.re • f (endPoint x e w))
      {w ∈ endStrip | R ≤ endSign e * w.re} := by
    obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hf.contDiffOn e
    exact ⟨R, contDiff_exp_re.contDiffOn.smul hR⟩
  have hFs : ContDiffOn ℝ ∞ ((conicalTarget J B).field x U fun z =>
      contactLift (U z) (f z)) (puncturedHalf x) := hT.contDiffOn_field D.isDisc.contDiffOn
    h0 ((contDiffOn_contactLift.comp D.isDisc.contDiffOn h0).clm_apply hf.contDiffOn)
  obtain ⟨ξ, ⟨⟨hξ0, hξ, hξb⟩, hξe⟩, hξf⟩ := h ((conicalTarget J B).field x U fun z =>
    contactLift (U z) (f z)) (mem_discTargets_iff.2 ⟨fun z hz => if_neg hz, hFs, fun e => by
    obtain ⟨R, hR⟩ := hfs e
    obtain ⟨R₁, hR₁⟩ := exists_mapsTo_endPoint x e
    obtain ⟨R₂, hR₂⟩ := exists_contDiffOn_comp_endPoint hFs e
    have h1 := (D.isExpDecaying_inverse contDiffOn_contactLift (fun c y hc v =>
      contactLift_scaleFibre hc y v) (hf.decay e) hR).congr (R := R₁) (g := fun w =>
        Real.exp w.re • (conicalTarget J B).field x U (fun z =>
          contactLift (U z) (f z)) (endPoint x e w)) fun w hw hw' => by
      rw [FramedTarget.field, if_pos (hR₁ ⟨hw, hw'⟩), map_smul, map_smul]
      rfl
    refine (h1.smul_im (endSign_eq e) (contDiff_exp_re.contDiffOn.smul hR₂)
      (c := fun θ => conj (Complex.exp (θ * I))) ?_).congr (R := 0) fun w _ _ => ?_
    · exact Complex.conjCLE.contDiff.comp (Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const))
    · rw [← exp_re_smul_exp_im, mul_comm, mul_smul]
      rfl⟩)
  have hWs : ContDiffOn ℝ ∞ (fun z => complexFrame J (U z) (ξ z))
      (puncturedHalf x) := (hT.contDiffOn_frame.comp D.isDisc.contDiffOn h0).clm_apply hξ
  refine ⟨fun z => fderiv ℝ orientedLine (U z) (complexFrame J (U z) (ξ z)),
    ⟨(contDiffOn_fderiv_orientedLine.comp D.isDisc.contDiffOn h0).clm_apply hWs, fun z hz => ?_,
      fun s hs => ?_, fun e => ?_⟩, fun z hz => ?_⟩
  · rw [hu z hz]
    exact fderiv_orientedLine_mem (h0 z hz) _
  · rw [hlift s hs]
    obtain ⟨v, hv⟩ := hξb s hs
    have hs' : (s : ℂ) ∈ puncturedHalf x :=
      ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    refine ⟨v, congrArg (fderiv ℝ orientedLine (U s)) ?_⟩
    rw [← hv]
    exact ((hT.isInvertible (h0 s hs')).self_apply_inverse _).symm
  · obtain ⟨a, b, c, h1⟩ := hξe e
    obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint (f := fun z => ξ z -
      automorphismField a b c z • (conicalTarget J B).translationField x U z) (hξ.sub
        ((contDiff_automorphismField a b c).contDiffOn.smul
          (D.isDisc.contDiffOn_translationField hT))) e
    obtain ⟨R₁, hR₁⟩ := exists_mapsTo_endPoint x e
    refine ⟨a, b, c, (D.isExpDecaying_frame contDiffOn_fderiv_orientedLine (fun c y hc hy v =>
      fderiv_orientedLine_scaleFibre hc hy v) h1 hR).congr (R := R₁) fun w hw hw' => ?_⟩
    have hz := hR₁ ⟨hw, hw'⟩
    rw [map_sub, map_sub, D.frame_smul_translationField hz, D.fderivWithin_line hu hz]
    rfl
  · rw [D.linearisedAlong_line hu hl hWs (fun _ _ => rfl) hz, ← D.frame_dbarOperator hξ0 hξ hz, hξf,
      FramedTarget.field, if_pos hz]
    have h1 := hf.mem z hz
    rw [hu z hz] at h1
    exact (congrArg _ ((hT.isInvertible (h0 z hz)).self_apply_inverse _)).trans
      (fderiv_orientedLine_contactLift (h0 z hz) h1)

/-- In the complex frame the components off the contact planes are complex linear. -/
theorem heightForm_frame_smul (hz : z ∈ puncturedHalf x) (a : ℂ) (ζ : Vec) :
    heightForm (U z) (complexFrame J (U z) (a • ζ)) =
      a * heightForm (U z) (complexFrame J (U z) ζ) := by
  have hT := D.isComplex
  have h0 := D.isDisc.fibre_ne_zero z hz
  have h1 : a • ζ = a.re • ζ + a.im • I • ζ := by
    conv_lhs => rw [← Complex.re_add_im a, add_smul, mul_smul]
    simp
  have h2 : complexFrame J (U z) (I • ζ) = J (U z) (complexFrame J (U z) ζ) :=
    hT.map_I_smul _ h0 ζ
  rw [h1, map_add, map_smul, map_smul, h2, map_add, map_smul, map_smul,
    D.cylindrical.heightForm_map h0]
  conv_rhs => rw [← Complex.re_add_im a]
  simp only [Complex.real_smul]
  ring

/-- **The equation off the contact planes** is that of a complex function, and can be solved. -/
theorem exists_solution_of_fderiv_orientedLine (hl : IsLifted J) {G : ℂ → Vec}
    (hG : G ∈ discTargets x) (h : ∀ z ∈ puncturedHalf x,
      fderiv ℝ orientedLine (U z) (complexFrame J (U z) (G z)) = 0) :
    ∃ ξ ∈ (conicalTarget J B).freeSections x U,
      dbarOperator x ((conicalTarget J B).potential U) ξ = G := by
  have hT := D.isComplex
  have h0 := D.isDisc.fibre_ne_zero
  obtain ⟨hG0, hGs, hGe⟩ := mem_discTargets_iff.1 hG
  obtain ⟨g, hg, hgr, hge, hgρ⟩ := exists_scalar_solution (x := x)
    (g := fun z => heightForm (U z) (complexFrame J (U z) (G z)))
    ((contDiffOn_heightForm.comp D.isDisc.contDiffOn h0).clm_apply
      ((hT.contDiffOn_frame.comp D.isDisc.contDiffOn h0).clm_apply hGs)) fun e => by
    obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hGs e
    obtain ⟨R₁, hR₁⟩ := exists_mapsTo_endPoint x e
    refine (D.isExpDecaying_frame contDiffOn_heightForm (fun c y hc _ v =>
      heightForm_scaleFibre hc y v) (hGe e) (contDiff_conj_exp.contDiffOn.smul hR)).congr (R := R₁)
        fun w hw hw' => ?_
    rw [D.heightForm_frame_smul (hR₁ ⟨hw, hw'⟩)]
  have hWs : ContDiffOn ℝ ∞ (fun z => heightVector (U z) (g z)) (puncturedHalf x) :=
    (contDiffOn_heightVector.comp D.isDisc.contDiffOn h0).clm_apply hg
  refine ⟨(conicalTarget J B).field x U fun z => heightVector (U z) (g z),
    ⟨FramedTarget.field_mem_boundarySections D.isDisc hT hWs fun s hs => ?_, fun e => ?_⟩, ?_⟩
  · have hκ := D.hasEndSpeeds
    obtain ⟨v, hv⟩ := hκ.radial_mem s hs
    refine ⟨(g s).re • v, ?_⟩
    rw [map_smul, hv, heightVector_apply, hgr s hs, zero_smul, Prod.smul_mk, smul_zero]
  · obtain ⟨ρ, hρ⟩ := hgρ e
    have hκ := D.growth_ne_zero e
    have h1 : ContDiffOn ℝ ∞ (fun z => heightVector (U z) (g z - ρ))
        (puncturedHalf x) :=
      (contDiffOn_heightVector.comp D.isDisc.contDiffOn h0).clm_apply (hg.sub contDiffOn_const)
    have h2 : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ U upperHalf z
        (z - (e.elim 0 x : ℝ)) + -(ℓ e / Real.pi) • ((0 : Space), (U z).2))
          (puncturedHalf x) :=
      ((contDiffOn_fderivWithin D.isDisc.contDiffOn).clm_apply
        (contDiffOn_id.sub contDiffOn_const)).add
          ((contDiffOn_const.prodMk D.isDisc.contDiffOn.snd).const_smul _)
    obtain ⟨R₁, hR₁⟩ := exists_mapsTo_endPoint x e
    have h3 := isExpDecaying_add_smul (e := e) (hT.contDiffOn_field D.isDisc.contDiffOn h0 h1)
      (hT.contDiffOn_field D.isDisc.contDiffOn h0 h2) (by
        obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hg e
        refine (D.isExpDecaying_inverse contDiffOn_heightVector (fun c y hc v =>
          heightVector_scaleFibre hc y v) hρ (hR.sub contDiffOn_const)).congr (R := R₁)
            fun w hw hw' => if_pos (hR₁ ⟨hw, hw'⟩)) (by
        have hσ : endSign e ≠ 0 := by rcases endSign_eq e with h | h <;> simp [h]
        obtain ⟨R, hR, hu⟩ := D.isDisc.exists_contDiffOn_exp (e.elim 0 x) hσ
        have hU : IsCylinderMap _ (ℓ e / Real.pi) := D.isCylinderMap e
        refine ((hT.isInvariantFrame D.isInvariant).isExpDecaying_velocity hU
          (endSign_eq e) hu (D.asymptotic e) 1 (-(ℓ e / Real.pi))
            (isExpDecaying_zero (endSign e)) contDiffOn_const).congr (R := R₁) fun w hw hw' => ?_
        have h3 : endPoint x e w - (e.elim 0 x : ℝ) =
            Complex.exp w * ((1 : ℝ) + 0) := by simp [endPoint]
        rw [FramedTarget.field, if_pos (hR₁ ⟨hw, hw'⟩), h3, one_mul, add_neg_cancel, zero_smul,
          sub_zero]
        rfl) (-(ρ / (ℓ e / Real.pi)))
    refine ⟨-(ρ / (ℓ e / Real.pi)) * e.elim 0 x, ρ / (ℓ e / Real.pi), 0, h3.congr (R := R₁)
      fun w hw hw' => ?_⟩
    have hz := hR₁ ⟨hw, hw'⟩
    set z := endPoint x e w
    set κ := ℓ e / Real.pi
    have h4 : automorphismField (-(ρ / κ) * e.elim 0 x) (ρ / κ) 0 z =
        (ρ / κ) • (z - (e.elim 0 x : ℝ)) := by
      rw [automorphismField, Complex.real_smul]
      push_cast
      ring
    have h5 : heightVector (U z) ρ = ρ • ((0 : Space), (U z).2) := by
      simp [heightVector_apply]
    have h6 := congrFun (D.isDisc.field_fderivWithin hT fun _ =>
      automorphismField (-(ρ / κ) * e.elim 0 x) (ρ / κ) 0 z) z
    rw [← h6]
    simp only [FramedTarget.field, if_pos hz]
    rw [← map_sub, ← map_smul, ← map_add, h4, map_smul, map_sub (heightVector _), h5]
    congr 1
    match_scalars <;> field_simp
    ring
  · ext1 z
    by_cases hz : z ∈ puncturedHalf x
    · have h1 : linearisedAlong J U (fun z => heightVector (U z) (g z)) z =
          complexFrame J (U z) (G z) := by
        have h2 := D.linearisedAlong_line (fun _ _ => rfl) hl (V := fun _ => 0) hWs
          (fun z hz => (fderiv_orientedLine_heightVector (h0 z hz) _).symm) hz
        rw [eq_heightVector (h0 z hz) (h z hz), ← hge z hz,
          ← D.cylindrical.heightForm_linearisedAlong hz.1
            (differentiableWithinAt_half D.isDisc.contDiffOn hz) (h0 z hz)
            (D.isDisc.holomorphic z hz) (differentiableWithinAt_half hg hz)]
        refine eq_heightVector (h0 z hz) (h2.symm.trans ?_)
        simp [linearisedAlong]
      rw [hT.dbarOperator_field hz (differentiableWithinAt_half D.isDisc.contDiffOn hz) (h0 z hz)
        (differentiableWithinAt_half hWs hz)]
      exact (congrArg _ h1).trans ((hT.isInvertible (h0 z hz)).inverse_apply_self _)
    · exact (if_neg hz).trans (hG0 z hz).symm

/-- Sums of sections that move the ends. -/
theorem add_mem_freeSections {ξ η : ℂ → Vec}
    (hξ : ξ ∈ (conicalTarget J B).freeSections x U)
    (hη : η ∈ (conicalTarget J B).freeSections x U) :
    ξ + η ∈ (conicalTarget J B).freeSections x U := by
  have hT := D.isComplex
  have ht := D.isDisc.contDiffOn_translationField (T := conicalTarget J B) hT
  refine ⟨add_mem hξ.1 hη.1, fun e => ?_⟩
  obtain ⟨a, b, c, h1⟩ := hξ.2 e
  obtain ⟨a', b', c', h2⟩ := hη.2 e
  refine ⟨a + a', b + b', c + c', (isExpDecaying_add_smul (f := fun z => ξ z -
    automorphismField a b c z • (conicalTarget J B).translationField x U z)
      (g := fun z => η z - automorphismField a' b' c' z •
        (conicalTarget J B).translationField x U z)
    (hξ.1.2.1.sub ((contDiff_automorphismField a b c).contDiffOn.smul ht))
    (hη.1.2.1.sub ((contDiff_automorphismField a' b' c').contDiffOn.smul ht)) h1 h2 1).congr
      (R := 0) fun w _ _ => ?_⟩
  have h3 (z : ℂ) : automorphismField (a + a') (b + b') (c + c') z =
      automorphismField a b c z + automorphismField a' b' c' z := by
    simp only [automorphismField]
    push_cast
    ring
  rw [h3, one_smul, Pi.add_apply]
  module

/-- **Contact vectors** with given motions of the lines. -/
theorem field_contactLift_mem {V : ℂ → Phase} (hV : ContDiffOn ℝ ∞ V (puncturedHalf x))
    (hb : ∀ s : ℝ, (∀ i, s ≠ x i) → V s ∈ sheetTangent B (U s))
    (he : ∀ e, IsExpDecaying (endSign e) fun w => V (endPoint x e w)) :
    (conicalTarget J B).field x U (fun z => contactLift (U z) (V z)) ∈
        (conicalTarget J B).freeSections x U ∧
      dbarOperator x ((conicalTarget J B).potential U)
        ((conicalTarget J B).field x U fun z => contactLift (U z) (V z)) ∈
          discTargets x := by
  have hT := D.isComplex
  have h0 := D.isDisc.fibre_ne_zero
  have hW : ContDiffOn ℝ ∞ (fun z => contactLift (U z) (V z)) (puncturedHalf x) :=
    (contDiffOn_contactLift.comp D.isDisc.contDiffOn h0).clm_apply hV
  have h1 (e) : IsExpDecaying (endSign e) fun w => (conicalTarget J B).field x U
      (fun z => contactLift (U z) (V z)) (endPoint x e w) := by
    obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hV e
    obtain ⟨R₁, hR₁⟩ := exists_mapsTo_endPoint x e
    exact (D.isExpDecaying_inverse contDiffOn_contactLift (fun c y hc v =>
      contactLift_scaleFibre hc y v) (he e) hR).congr (R := R₁)
        fun w hw hw' => if_pos (hR₁ ⟨hw, hw'⟩)
  refine ⟨⟨FramedTarget.field_mem_boundarySections D.isDisc hT hW fun s hs => ?_,
    fun e => ⟨0, 0, 0, (h1 e).congr (R := 0) fun w _ _ => ?_⟩⟩,
      D.dbarOperator_mem_discTargets (hT.contDiffOn_field D.isDisc.contDiffOn h0 hW) h1⟩
  · obtain ⟨K, hK, hs'⟩ := D.boundary s hs
    have h2 := hb s hs
    rw [sheetTangent, hK] at h2
    show _ ∈ range (B (U s))
    rw [hK]
    exact contactLift_mem_range hs'.self_of_nhds h2
  · simp [automorphismField]

/-- **Velocities** along fields of the domain that are automorphisms near the ends. -/
theorem field_fderivWithin_mem {C : ℂ → ℂ} (hC : ContDiff ℝ ∞ C) (hr : ∀ s : ℝ, (C s).im = 0)
    {a b c : Option (Fin k) → ℝ}
    (h : ∀ e, ∀ᶠ z in endNhds x e, C z = automorphismField (a e) (b e) (c e) z) :
    (conicalTarget J B).field x U (fun z => fderivWithin ℝ U upperHalf z (C z)) ∈
        (conicalTarget J B).freeSections x U ∧
      dbarOperator x ((conicalTarget J B).potential U)
        ((conicalTarget J B).field x U fun z =>
          fderivWithin ℝ U upperHalf z (C z)) ∈ discTargets x := by
  have hT := D.isComplex
  have h0 := D.isDisc.fibre_ne_zero
  have hW : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ U upperHalf z (C z))
      (puncturedHalf x) := (contDiffOn_fderivWithin D.isDisc.contDiffOn).clm_apply hC.contDiffOn
  have key {a b c : ℝ} {z : ℂ} (h : ∀ᶠ y in 𝓝 z, C y = automorphismField a b c y)
      (hz : z ∈ puncturedHalf x) :
      dbarOperator x ((conicalTarget J B).potential U)
        ((conicalTarget J B).field x U fun z =>
          fderivWithin ℝ U upperHalf z (C z)) z = 0 := by
    have h3 : DifferentiableAt ℂ (automorphismField a b c) z := by
      unfold automorphismField
      fun_prop
    exact D.isDisc.dbarOperator_velocity hT hz (h3.hasDerivAt.congr_of_eventuallyEq h)
  refine ⟨⟨FramedTarget.field_mem_boundarySections D.isDisc hT hW fun s hs => ?_, fun e =>
    ⟨a e, b e, c e, ?_⟩⟩, mem_discTargets_of_eq_zero (fun z hz => if_neg hz)
      (contDiffOn_dbarOperator (hT.contDiffOn_potential D.isDisc.contDiffOn h0)
        (hT.contDiffOn_field D.isDisc.contDiffOn h0 hW)) (fun i =>
          (Eventually.eventually_nhds (h (some i))).mono fun z => key) ?_⟩
  · have hκ := D.hasEndSpeeds
    exact hκ.fderivWithin_mem hs (hr s)
  · obtain ⟨R, hR⟩ := exists_forall_of_endNhds (h e)
    refine (isExpDecaying_zero _).congr (R := R) fun w hw hw' => sub_eq_zero.2 ?_
    exact (congrFun (D.isDisc.field_fderivWithin hT C) _).trans (congrArg (· • _) (hR w hw'))
  · obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 (h none)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with z hz
    exact key (by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
        using hR (le_of_lt hy))

/-- A disc of the symplectisation with regular lines is regular. -/
theorem isFreelyRegular_of_isSphereRegular (hl : IsLifted J)
    (hu : ∀ z ∈ puncturedHalf x, u z = orientedLine (U z))
    (hlift : ∀ s : ℝ, (∀ i, s ≠ x i) →
      S s = sheetTangent B (U s))
    (h : IsSphereRegular S (sphereStructure J) x u) :
    (conicalTarget J B).IsFreelyRegular x U := by
  intro F hF
  have hT := D.isComplex
  have h0 := D.isDisc.fibre_ne_zero
  obtain ⟨hF0, hFs, hFe⟩ := mem_discTargets_iff.1 hF
  have hus : ContDiffOn ℝ ∞ u (puncturedHalf x) :=
    ContDiffOn.congr (f := fun z => orientedLine (U z)) (fun z hz =>
      (contDiffAt_orientedLine (h0 z hz)).comp_contDiffWithinAt z (D.isDisc.contDiffOn z hz)) hu
  have hs := (contDiffOn_fderiv_orientedLine.comp D.isDisc.contDiffOn h0).clm_apply
    ((hT.contDiffOn_frame.comp D.isDisc.contDiffOn h0).clm_apply hFs)
  obtain ⟨V, hV, hVF⟩ := h (fun z => fderiv ℝ orientedLine (U z)
    (complexFrame J (U z) (F z))) ⟨hs, fun z hz => by
        rw [hu z hz]
        exact fderiv_orientedLine_mem (h0 z hz) _, fun e => by
      obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hFs e
      have h1 := (hFe e).smul_im (endSign_eq e) (contDiff_conj_exp.contDiffOn.smul hR)
        (c := fun θ => Complex.exp (θ * I))
        (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
      refine (D.isExpDecaying_frame contDiffOn_fderiv_orientedLine (fun c y hc hy v =>
        fderiv_orientedLine_scaleFibre hc hy v) h1 (R := R) ?_).congr (R := 0) fun w _ _ => ?_
      · exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
          Complex.imCLM.contDiff).mul contDiff_const)).contDiffOn.smul
            (contDiff_conj_exp.contDiffOn.smul hR)
      · rw [smul_smul, exp_im_mul_conj_exp, Complex.coe_smul, map_smul, map_smul]⟩
  choose a b c hc using hV.ends
  obtain ⟨C, hC, hCr, hCe⟩ := exists_field_eq D.isDisc.strictMono.injective
    (q := fun e => automorphismField (a e) (b e) (c e)) (fun e => contDiff_automorphismField _ _ _)
      fun e s => by simp [automorphismField, ← Complex.ofReal_pow]
  obtain ⟨h1, h2⟩ := D.field_fderivWithin_mem hC hCr hCe
  obtain ⟨h3, h4⟩ := D.field_contactLift_mem
    (V := fun z => V z - fderivWithin ℝ u upperHalf z (C z))
    (hV.contDiffOn.sub ((contDiffOn_fderivWithin hus).clm_apply hC.contDiffOn)) (fun s hs => by
      have hs' : (s : ℂ) ∈ puncturedHalf x :=
        ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
      have hκ := D.hasEndSpeeds
      rw [D.fderivWithin_line hu hs']
      exact Submodule.sub_mem _ (hlift s hs ▸ hV.boundary s hs)
        (fderiv_orientedLine_mem_sheetTangent (hκ.fderivWithin_mem hs (hCr s)))) fun e => by
    obtain ⟨R, hR⟩ := exists_forall_of_endNhds (hCe e)
    exact (hc e).congr (R := R) fun w _ hw => by rw [hR w hw]
  have h5 := D.add_mem_freeSections h3 h1
  obtain ⟨ξ, hξ, hξF⟩ := D.exists_solution_of_fderiv_orientedLine hl
    ((discTargetSpace x).sub_mem hF ((discTargetSpace x).add_mem h4 h2))
      fun z hz => by
    have h6 (z : ℂ) (hz : z ∈ puncturedHalf x) : V z = fderiv ℝ orientedLine (U z)
        (complexFrame J (U z) (((conicalTarget J B).field x U (fun z =>
          contactLift (U z) (V z - fderivWithin ℝ u upperHalf z (C z))) +
            (conicalTarget J B).field x U fun z =>
              fderivWithin ℝ U upperHalf z (C z)) z)) := by
      have h7 (v : Phase) : complexFrame J (U z) (((conicalTarget J B).frame (U z)).inverse
          v) = v := (hT.isInvertible (h0 z hz)).self_apply_inverse v
      rw [Pi.add_apply, FramedTarget.field, FramedTarget.field, if_pos hz, if_pos hz, map_add, h7,
        h7, map_add, fderiv_orientedLine_contactLift (h0 z hz), D.fderivWithin_line hu hz]
      · exact (sub_add_cancel _ _).symm
      · rw [← hu z hz]
        refine Submodule.sub_mem _ (hV.mem z hz) ?_
        rw [D.fderivWithin_line hu hz, hu z hz]
        exact fderiv_orientedLine_mem (h0 z hz) _
    rw [← dbarOperator_add h3.1.2.1 h1.1.2.1, Pi.sub_apply, map_sub, map_sub,
      D.frame_dbarOperator h5.1.1 h5.1.2.1 hz, ← hVF z hz]
    exact sub_eq_zero.2 (D.linearisedAlong_line hu hl
      ((hT.contDiffOn_frame.comp D.isDisc.contDiffOn h0).clm_apply h5.1.2.1) h6 hz)
  refine ⟨_, D.add_mem_freeSections h5 hξ, ?_⟩
  rw [dbarOperator_add h5.1.2.1 hξ.1.2.1, dbarOperator_add h3.1.2.1 h1.1.2.1, hξF, add_sub_cancel]

/-- **A disc of the symplectisation is regular** exactly if its lines are regular. -/
theorem isRegular_iff_isSphereRegular (hl : IsLifted J)
    (hu : ∀ z ∈ puncturedHalf x, u z = orientedLine (U z))
    (hlift : ∀ s : ℝ, (∀ i, s ≠ x i) →
      S s = sheetTangent B (U s)) :
    ((conicalTarget J B).problem x U
        ((complexFrame J (a none)).inverse (0, (a none).2))).IsRegular ↔
      IsSphereRegular S (sphereStructure J) x u :=
  D.isRegular_iff_isFreelyRegular.trans ⟨D.isSphereRegular_of_isFreelyRegular hl hu hlift,
    D.isFreelyRegular_of_isSphereRegular hl hu hlift⟩

end IsConicalDisc

end KnotContact

end
