/-
A band that is pierced by a third circle: the Hopf slide beside the opposite of the third circle.
-/
import Canon.Lemmas.Kirby.HopfTriple
import Canon.Lemmas.Kirby.SlideLinking
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The Hopf slide along a band that a third circle pierces

The rotation `(z, w) ↦ (-z, w)` carries the complex Hopf link with a third circle to a link whose
third circle `t ↦ (-4i/7, e^{it}) / √(1 + 16/49)` meets the band `Kirby.hopfBand 0`, at the
parameter `(4/7, 1/2)`.  The band sum along this band still misses the third circle, and the link
in which it replaces the second circle is isotopic to the link before: its linking number with
the third circle is not the sum of the linking numbers of the two curves that are summed.  So a
handle slide has to forbid that the band meets the components of the link that are kept.

## Main results

* `Kirby.piercedHopf`, `Kirby.piercedSlide`: the link and the link after the band sum.
* `Kirby.isotopic_piercedSlide`: the two links are isotopic.
* `Kirby.sphereLinkingNumber_piercedHopf_zero_two`: the first and the third circle have linking
  number `1`.
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube Real

noncomputable section

namespace Kirby

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The rotation `(z, w) ↦ (-z, w)` of `ℝ⁴ = ℂ²`. -/
def halfTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) π

/-- The half turn changes the signs of the first two coordinates. -/
theorem halfTurn_apply (x : EuclideanSpace ℝ (Fin 4)) :
    halfTurn x = !₂[-x 0, -x 1, x 2, x 3] := by
  unfold halfTurn
  ext k
  fin_cases k <;> simp [InnerProductGeometry.coordRotation_apply]

/-- The half turn shifts the circle coordinate of the tube of the first great circle by `π`. -/
theorem halfTurn_tubeFun (t : ℝ) (v : ℂ) : halfTurn (tubeFun 0 (t, v)) = tubeFun 0 (t + π, v) := by
  rw [halfTurn_apply]
  ext k
  fin_cases k <;> simp [tubeFun, twist, rho]

/-- The half turn negates the disc coordinate of the tube of the second great circle. -/
theorem halfTurn_coTubeFun (t : ℝ) (v : ℂ) : halfTurn (coTubeFun (t, v)) = coTubeFun (t, -v) := by
  rw [halfTurn_apply, coTubeFun, coTubeFun, Manifold.swapPairs_apply, Manifold.swapPairs_apply]
  ext k
  fin_cases k <;> simp [tubeFun, twist, rho]

/-- The complex Hopf link with a third circle, turned by `(z, w) ↦ (-z, w)`: the band `hopfBand 0`
meets its third circle. -/
def piercedHopf : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  tripleHopf.rotate halfTurn

/-- The tube of the turned link, the orientations of its components being kept. -/
def piercedTube : Knot.Tube (piercedHopf.reorient fun _ => false) :=
  ((tripleTube 0).rotate halfTurn).reorientFalse

/-- The first solid torus of the turned tube is that of the complex Hopf link, shifted by `π`
along the circle. -/
theorem piercedTube_zero (t : ℝ) (w : ℂ) : piercedTube 0 (t, w) = hopfTube' 0 0 (t + π, w) := by
  apply Subtype.ext
  change halfTurn (tripleTubeFun 0 0 (t, w)) = hopfTubeFun 0 0 (t + π, w)
  rw [tripleTubeFun_zero, hopfTubeFun_zero]
  exact halfTurn_tubeFun t _

/-- The second circle is not moved by the half turn. -/
theorem piercedHopf_one : piercedHopf 1 = complexHopf 1 := by
  funext t
  apply Subtype.ext
  change halfTurn ((tripleHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)) = _
  rw [tripleHopf_one, coe_complexHopf_one_eq_coTubeFun, halfTurn_coTubeFun, neg_zero]

/-- The first circle is shifted by `π` along itself. -/
theorem piercedHopf_zero (t : ℝ) : piercedHopf 0 t = complexHopf 0 (t + π) := by
  apply Subtype.ext
  change halfTurn ((tripleHopf 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)) = _
  rw [tripleHopf_zero, coe_complexHopf_zero, coe_complexHopf_zero, halfTurn_apply]
  ext k
  fin_cases k <;> simp

/-- The point at the parameter `t` of the third circle. -/
theorem coe_piercedHopf_two (t : ℝ) :
    ((piercedHopf 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (t, -tripleCentre) := by
  change halfTurn ((tripleHopf 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_tripleHopf_two, halfTurn_coTubeFun]

/-- No stage of the isotopy that undoes the Hopf slide meets the third circle. -/
theorem unslideFun_ne_piercedHopf_two {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (α t : ℝ) :
    unslideFun u α ≠ coTubeFun (t, -tripleCentre) := by
  intro h
  have h1 : (u : ℂ) * slideDisc α = -tripleCentre := (coTubeFun_injective h).1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  unfold slideDisc tripleCentre at hre him
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, mul_one,
    neg_zero, cos_neg, sin_neg] at hre him
  have hc : cos (π * stadiumY α) = 0 := by
    rcases mul_eq_zero.1 hre with h0 | h0
    · rw [h0] at him
      norm_num at him
    · rcases mul_eq_zero.1 h0 with h2 | h2
      · rw [h2] at him
        norm_num at him
      · exact h2
  have hs : sin (π * stadiumY α) = 1 := by
    have hsq := sin_sq_add_cos_sq (π * stadiumY α)
    rw [hc] at hsq
    have hpos : 0 < sin (π * stadiumY α) := by
      by_contra hle
      nlinarith [mul_nonneg (mul_nonneg hu.1 (stadiumX_nonneg α)) (neg_nonneg.2 (not_lt.1 hle))]
    nlinarith
  obtain ⟨k, hk⟩ := sin_eq_one_iff.1 hs
  have hY := stadiumY_mem_Ioo α
  have hk' : π * stadiumY α = π * (1 / 2 + 2 * k) := by rw [← hk]; ring
  have hy : stadiumY α = 1 / 2 + 2 * k := mul_left_cancel₀ pi_ne_zero hk'
  have h0 : (0 : ℝ) < k := by linarith [hY.1]
  have h2 : (k : ℝ) < 1 := by linarith [hY.2]
  have h0' : 0 < k := by exact_mod_cast h0
  have h2' : k < 1 := by exact_mod_cast h2
  omega

/-- The stage `u` of the isotopy: the second circle is replaced by the stage `u` of the isotopy
that undoes the Hopf slide. -/
def piercedStage (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  piercedHopf.replaceComponent 1 (unslideKnot u hu) fun k hk s t h => by
    revert hk h
    refine forall_fin_three
      (P := fun k => k ≠ 1 → unslideKnot u hu 0 s = piercedHopf k t → False) ?_ ?_ ?_ k
    · intro _ h
      rw [piercedHopf_zero] at h
      exact unslideFun_ne_complexHopf_zero u s _ (congrArg Subtype.val h)
    · intro h _
      exact h rfl
    · intro _ h
      have h' := congrArg Subtype.val h
      rw [coe_piercedHopf_two] at h'
      exact unslideFun_ne_piercedHopf_two hu s t h'

/-- The link in which the second circle has been replaced by its band sum with the parallel of the
first one along the band `hopfBand 0`, which the third circle pierces. -/
def piercedSlide : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  piercedStage 1 (Set.right_mem_Icc.2 zero_le_one)

/-- The first and the third circle are kept. -/
theorem piercedSlide_of_ne {l : Fin 3} (hl : l ≠ 1) : piercedSlide l = piercedHopf l := by
  funext t
  unfold piercedSlide piercedStage
  rw [Knot.Link.replaceComponent_of_ne _ _ _ hl]

/-- The new component is that of the Hopf slide. -/
theorem piercedSlide_one : piercedSlide 1 = hopfSlide 0 1 := by
  funext α
  apply Subtype.ext
  unfold piercedSlide piercedStage
  rw [Knot.Link.replaceComponent_self]
  exact (coe_hopfSlide_zero_one α).symm

/-- The link after the band sum is isotopic to the link before it. -/
theorem isotopic_piercedSlide : piercedSlide.IsotopicB piercedHopf := by
  classical
  set F : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 := fun u =>
    if h : u ∈ Set.Icc (0 : ℝ) 1 then piercedStage u h else piercedHopf with hFdef
  have hFu : ∀ u (h : u ∈ Set.Icc (0 : ℝ) 1), F u = piercedStage u h := fun u h => dif_pos h
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (Set.codRestrict (fun p : ℝ × ℝ => unslideFun p.1 p.2)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) fun p => unslideFun_mem_sphere p.1 p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_codRestrict_sphere contDiff_unslideFun _
  have hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : ℝ × ℝ => F p.1 i p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    intro i
    rcases eq_or_ne i 1 with rfl | hi
    · refine hG.contMDiffOn.congr fun p hp => ?_
      simp only [hFu p.1 hp.1, piercedStage, Knot.Link.replaceComponent_self]
      rfl
    · have h0 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => piercedHopf i p.2 :=
        (piercedHopf.contMDiff i).comp contMDiff_snd
      refine h0.contMDiffOn.congr fun p hp => ?_
      simp only [hFu p.1 hp.1, piercedStage, Knot.Link.replaceComponent_of_ne _ _ _ hi]
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have h10 : (F 1).IsotopicB (F 0) :=
    Knot.Link.isotopic_of_contMDiffOn_family Set.ordConnected_Icc hF m1 m0
  rw [hFu 1 m1, hFu 0 m0] at h10
  refine h10.trans (Knot.Link.IsotopicB.symm ?_)
  refine Knot.Link.isotopic_of_reparam (fun i => if i = 1 then unslideAngle 0 else id)
    (fun i => ?_) (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)
  · rcases eq_or_ne i 1 with rfl | hi
    · rw [if_pos rfl]
      have hX := contDiff_stadiumX
      have hY := contDiff_stadiumY
      have hS := contDiff_stadiumStep
      unfold unslideAngle
      exact (((contDiff_const.mul hY).mul (contDiff_const.sub hX)).add
        (contDiff_const.mul hS)).add (contDiff_const.mul (contDiff_const.mul (hX.sub hY)))
    · simpa [hi] using contDiff_id
  · rcases eq_or_ne i 1 with rfl | hi
    · simpa using deriv_unslideAngle_zero_pos t
    · simp [hi]
  · rcases eq_or_ne i 1 with rfl | hi
    · simpa using unslideAngle_add_two_pi 0 t
    · simp [hi]
  · rcases eq_or_ne i 1 with rfl | hi
    · apply Subtype.ext
      simp only [piercedStage, Knot.Link.replaceComponent_self]
      rw [piercedHopf_one, coe_complexHopf_one_eq_coTubeFun]
      change unslideFun 0 t = _
      unfold unslideFun
      simp
    · simp only [piercedStage, Knot.Link.replaceComponent_of_ne _ _ _ hi, if_neg hi, id]

/-- The stage `u` of the motion of the second circle of the complex Hopf link to the third
circle of `Kirby.tripleHopf`, as a knot. -/
def movedCircle (u : ℝ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  ((tube 0).sectionLink fun _ => (u : ℂ) * tripleCentre).rotate Manifold.swapPairs

/-- The first and the third circle, together with all stages of the motion between the second
and the third circle: a link for every stage. -/
def movedHopf (u : ℝ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  complexHopf.replaceComponent 1 (movedCircle u) fun k hk s t h => by
    have h0 : k = 0 := by omega
    subst h0
    have h' : coTubeFun (s, (u : ℂ) * tripleCentre) =
        ((complexHopf 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) := congrArg Subtype.val h
    have h2 : ‖wCoord (coTubeFun (s, (u : ℂ) * tripleCentre))‖ = 0 := by
      rw [h', coe_complexHopf_zero]
      simp [wCoord]
      rfl
    rw [norm_wCoord_coTubeFun] at h2
    exact (inv_pos.2 (rho_pos _)).ne' h2

/-- The first and the third circle of `Kirby.tripleHopf` have linking number `1`. -/
theorem sphereLinkingNumber_tripleHopf_zero_two : tripleHopf.sphereLinkingNumber 2 0 = 1 := by
  have hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun p : ℝ × ℝ => movedHopf p.1 i p.2) (Set.univ ×ˢ Set.univ) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h0 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => complexHopf 0 p.2 :=
        (complexHopf.contMDiff 0).comp contMDiff_snd
      refine h0.contMDiffOn.congr fun p _ => ?_
      simp only [movedHopf, Knot.Link.replaceComponent_of_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
    · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => coTubeFun (p.2, (p.1 : ℂ) * tripleCentre) :=
        contDiff_coTubeFun.comp (contDiff_snd.prodMk
          ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
      have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
          (Set.codRestrict (fun p : ℝ × ℝ => coTubeFun (p.2, (p.1 : ℂ) * tripleCentre))
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) fun p => coTubeFun_mem_sphere _) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contMDiff_codRestrict_sphere hc _
      refine hG.contMDiffOn.congr fun p _ => ?_
      simp only [movedHopf, Knot.Link.replaceComponent_self]
      exact Subtype.ext rfl
  have h := (Knot.Link.isotopic_of_contMDiffOn_family Set.ordConnected_univ hF (Set.mem_univ 1)
    (Set.mem_univ 0)).sphereLinkingNumber_eq 1 0
  have h1 : movedHopf 1 = tripleHopf.sublink ⟨![0, 2], by decide⟩ := by
    refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
    · simp only [movedHopf, Knot.Link.replaceComponent_of_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
      exact (congrFun tripleHopf_zero t).symm
    · simp only [movedHopf, Knot.Link.replaceComponent_self]
      apply Subtype.ext
      change coTubeFun (t, ((1 : ℝ) : ℂ) * tripleCentre) =
        ((tripleHopf 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      rw [coe_tripleHopf_two, Complex.ofReal_one, one_mul]
  have h2 : movedHopf 0 = complexHopf := by
    refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
    · simp only [movedHopf, Knot.Link.replaceComponent_of_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
    · simp only [movedHopf, Knot.Link.replaceComponent_self]
      apply Subtype.ext
      change coTubeFun (t, ((0 : ℝ) : ℂ) * tripleCentre) = _
      rw [coe_complexHopf_one_eq_coTubeFun, Complex.ofReal_zero, zero_mul]
  rw [h1, h2, Knot.Link.sphereLinkingNumber_sublink, sphereLinkingNumber_complexHopf'] at h
  exact h

/-- The turned link is isotopic to the link before the turn. -/
theorem isotopic_piercedHopf : tripleHopf.IsotopicB piercedHopf :=
  tripleHopf.isotopic_rotate_coordRotation (i := (0 : Fin 4)) (j := 1) (by decide) π

/-- The first and the third circle of the turned link have linking number `1`. -/
theorem sphereLinkingNumber_piercedHopf_zero_two : piercedHopf.sphereLinkingNumber 2 0 = 1 := by
  rw [← isotopic_piercedHopf.sphereLinkingNumber_eq, sphereLinkingNumber_tripleHopf_zero_two]

/-- The first two circles of the turned link have linking number `1`. -/
theorem sphereLinkingNumber_piercedHopf : piercedHopf.sphereLinkingNumber 1 0 = 1 := by
  rw [← isotopic_piercedHopf.sphereLinkingNumber_eq, sphereLinkingNumber_tripleHopf]

/-- The first circle and its parallel in the turned tube have linking number `0`. -/
theorem sphereLinkingNumber_corePair_piercedTube :
    (piercedTube.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  have e : piercedTube.corePair 0 = ((tripleTube' 0).corePair 0).rotate halfTurn :=
    Knot.Link.ext fun j t => rfl
  rw [e, halfTurn, ← (((tripleTube' 0).corePair 0).isotopic_rotate_coordRotation (i := (0 : Fin 4)) (j := 1)
    (by decide) π).sphereLinkingNumber_eq, sphereLinkingNumber_corePair_tripleTube']

/-- The second component of the turned link is the second circle of the complex Hopf link. -/
theorem component_one_piercedHopf :
    (piercedHopf.reorient fun _ => false).component 1 =
      (complexHopf.reorient fun _ => false).component 1 :=
  Knot.Link.ext fun _ t => congrFun piercedHopf_one t

/-- The new component, as a knot, is that of the Hopf slide. -/
theorem component_one_piercedSlide : piercedSlide.component 1 = (hopfSlide 0).component 1 :=
  Knot.Link.ext fun _ t => congrFun piercedSlide_one t

/-- The parallel in the turned tube is the parallel of the complex Hopf link, shifted by `π`. -/
theorem parallel_piercedTube_apply (t : ℝ) :
    piercedTube.parallel 0 0 t = (hopfTube' 0).parallel 0 0 (t + π) :=
  piercedTube_zero t 1

/-- The parallel in the turned tube has the carrier of the parallel of the complex Hopf link. -/
theorem carrier_parallel_piercedTube :
    (piercedTube.parallel 0).carrier = ((hopfTube' 0).parallel 0).carrier := by
  rw [carrier_knot, carrier_knot]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + π, (parallel_piercedTube_apply t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - π, by rw [parallel_piercedTube_apply, sub_add_cancel]⟩

/-- The new component is a band sum along the band. -/
theorem isBandSum_piercedSlide :
    IsBandSum (hopfBand 0) ((piercedHopf.reorient fun _ => false).component 1)
      (piercedTube.parallel 0) (piercedSlide.component 1) := by
  rw [component_one_piercedHopf, component_one_piercedSlide]
  exact (isBandSum_hopfSlide 0).of_carrier_eq rfl carrier_parallel_piercedTube rfl

/-- The new component runs in the direction of the second circle. -/
theorem piercedSlide_codirected_left (s t : ℝ)
    (hst : piercedSlide.component 1 0 s = (piercedHopf.reorient fun _ => false).component 1 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (piercedSlide.component 1 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((piercedHopf.reorient fun _ => false).component 1 0) t
        (1 : ℝ) := by
  revert hst
  rw [component_one_piercedHopf, component_one_piercedSlide]
  exact hopfSlide_codirected_left 0 s t

/-- The new component runs in the direction of the parallel. -/
theorem piercedSlide_codirected_right (s t : ℝ)
    (hst : piercedSlide.component 1 0 s = piercedTube.parallel 0 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (piercedSlide.component 1 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (piercedTube.parallel 0 0) t (1 : ℝ) := by
  revert hst
  rw [component_one_piercedSlide]
  intro hst
  rw [parallel_piercedTube_apply] at hst
  obtain ⟨r, hr, he⟩ := hopfSlide_codirected_right 0 s (t + π) hst
  refine ⟨r, hr, ?_⟩
  have e : piercedTube.parallel 0 0 = fun t => (hopfTube' 0).parallel 0 0 (t + π) :=
    funext parallel_piercedTube_apply
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) ((hopfTube' 0).parallel 0 0) (t + π) :=
    (((hopfTube' 0).parallel 0).contMDiff 0).mdifferentiableAt (by simp)
  have h := mfderiv_comp_reparam_apply (I := 𝓡 3) (g := fun x : ℝ => x + π) hd
    ((hasDerivAt_id t).add_const π)
  rw [e]
  refine he.trans ?_
  exact congrArg (r • ·) (h.trans (one_smul ℝ _)).symm

/-- The band does not enter the open solid torus around the first circle. -/
theorem hopfBand_notMem_openTube_pierced {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    hopfBand 0 p ∉ piercedTube 0 '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  rintro ⟨⟨t, w⟩, hw, h⟩
  exact hopfBand_notMem_openTube 0 hp
    ⟨(t + π, w), ⟨Set.mem_univ _, hw.2⟩, (piercedTube_zero t w).symm.trans h⟩

end Kirby
