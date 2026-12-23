/-
Strands of one banded point moved in the surface along the cylinder.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingChart
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle

/-!
# Moved strands

The strands of one banded point move in the surface, each parallel to the interval of the point,
while the levels of the cylinder over the surface go from one end to the other.  They make a tangle
which runs through the cylinder and permutes the strands.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.movedStrip`: the band of a moving strand.

## Main results

* `FurtherTheorems.GraphLikeBasis.isThroughSystem_movedStrip`
-/

noncomputable section

open BordismB Filter Function Set GilmerMasbaum Manifold FurtherNotions.PointAction
open Skein (endGerm productEnd)
open WRT (BandedPoints)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.GraphLikeBasis

/-! ### The levels of a band -/

/-- The levels of a band which runs from the lower to the upper edge of the strip of pictures, at
unit speed near the edges. -/
def runLevel (s : ℝ) : ℝ := -24 + s + 47 * Real.smoothTransition (2 * s - 1 / 2)

theorem contDiff_runLevel : ContDiff ℝ ∞ runLevel :=
  (contDiff_const.add contDiff_id).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem deriv_runLevel_pos (s : ℝ) : 0 < deriv runLevel s := by
  have h0 := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (2 * s - 1 / 2)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => 2 * s - 1 / 2) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 / 2)
  have h3 : HasDerivAt (fun s => Real.smoothTransition (2 * s - 1 / 2))
      (deriv Real.smoothTransition (2 * s - 1 / 2) * 2) s :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) s h0 h2
  have hd : HasDerivAt runLevel (1 + 47 * (deriv Real.smoothTransition (2 * s - 1 / 2) * 2)) s :=
    ((hasDerivAt_id s).const_add (-24 : ℝ)).add (h3.const_mul 47)
  rw [hd.deriv]
  have := Real.smoothTransition.monotone.deriv_nonneg (x := 2 * s - 1 / 2)
  positivity

theorem runLevel_of_le {s : ℝ} (hs : s ≤ 1 / 4) : runLevel s = -24 + s := by
  rw [runLevel, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem runLevel_one_sub {s : ℝ} (hs : s ≤ 1 / 4) : runLevel (1 - s) = 24 - s := by
  rw [runLevel, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem strictMono_runLevel : StrictMono runLevel := strictMono_of_deriv_pos deriv_runLevel_pos

theorem runLevel_zero : runLevel 0 = -24 := by simpa using runLevel_of_le (s := 0) (by norm_num)

theorem runLevel_one : runLevel 1 = 24 := by simpa using runLevel_one_sub (s := 0) (by norm_num)

theorem runLevel_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : runLevel s ∈ Icc (-24 : ℝ) 24 :=
  ⟨runLevel_zero.symm.le.trans (strictMono_runLevel.monotone hs.1),
    (strictMono_runLevel.monotone hs.2).trans runLevel_one.le⟩

/-! ### Moving strips -/

section Strip

variable {S : ClosedOrientedManifold 2} {θ : ℝ → ℝ} {e : EuclideanSpace ℝ (Fin 2) → S.carrier}
  {w : ℝ} {ξ η : ℝ → ℝ}

/-- The point of the surface with the coordinates `e` over which the transversal `t` of a moving
strip is at the level `v`. -/
def stripPoint (w : ℝ) (ξ η : ℝ → ℝ) (v t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(ξ v - w * t - 3) / (3 / 2), η v]

/-- The band in the cylinder over a surface with the coordinates `e` which moves parallel to the
first axis: at the level `v` its middle is at the place `ξ v`, off the axis by `η v`. -/
def movedStrip (θ : ℝ → ℝ) (e : EuclideanSpace ℝ (Fin 2) → S.carrier) (w : ℝ) (ξ η : ℝ → ℝ)
    (q : ℝ × ℝ) : (cylinder S).carrier :=
  (cylinderDiffeomorph S).symm (projIcc 0 1 zero_le_one (θ (runLevel q.1)),
    e (stripPoint w ξ η (runLevel q.1) q.2))

/-- The level and the point of a point of a moving strip. -/
theorem movedStrip_coords (hθ : IsPictureLevels θ 1) {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    ((cylinderDiffeomorph S (movedStrip θ e w ξ η q)).1 : ℝ) = θ (runLevel q.1) ∧
      (cylinderDiffeomorph S (movedStrip θ e w ξ η q)).2 =
        e (stripPoint w ξ η (runLevel q.1) q.2) := by
  rw [movedStrip, Diffeomorph.apply_symm_apply]
  exact ⟨by rw [projIcc_of_mem _ (hθ.bounds.2.2.2 _ (runLevel_mem hq))], rfl⟩

theorem contDiff_stripPoint (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => stripPoint w ξ η (runLevel q.1) q.2 := by
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => runLevel q.1 := contDiff_runLevel.comp contDiff_fst
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact ((((hξ.comp hl).sub (contDiff_const.mul contDiff_snd)).sub contDiff_const).div_const _)
  · exact hη.comp hl

/-- A moving strip is smooth. -/
theorem contMDiffOn_movedStrip (hθ : IsPictureLevels θ 1) (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (movedStrip θ e w ξ η)
      (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
      (fun q : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one (θ (runLevel q.1)))
      (Icc 0 1 ×ˢ Icc (-1) 1) :=
    contMDiffOn_projIcc.comp
      (hθ.smooth.comp (contDiff_runLevel.comp contDiff_fst)).contMDiff.contMDiffOn
      fun q hq => hθ.bounds.2.2.2 _ (runLevel_mem hq.1)
  exact (cylinderDiffeomorph S).symm.contMDiff.comp_contMDiffOn
    (h1.prodMk (he.comp (contDiff_stripPoint hξ hη).contMDiff).contMDiffOn)

/-- A moving strip is immersed. -/
theorem injective_mfderivWithin_movedStrip (hθ : IsPictureLevels θ 1)
    (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e) (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η)
    (hw : w ≠ 0) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (movedStrip θ e w ξ η)
      (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  have hud : UniqueDiffWithinAt ℝ R q :=
    ((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) q hq
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) R q := hud.uniqueMDiffWithinAt
  have hc := (contMDiffOn_movedStrip (w := w) hθ he.contMDiff hξ hη q hq).mdifferentiableWithinAt
    (by simp)
  set d := cylinderDiffeomorph S
  have hlev : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ (fun z : (cylinder S).carrier => ((d z).1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp d.contMDiff)
  have hpt : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ (fun z : (cylinder S).carrier => (d z).2) :=
    contMDiff_snd.comp d.contMDiff
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv1 : v.1 = 0 := by
    have hD : HasFDerivWithinAt (fun q : ℝ × ℝ => θ (runLevel q.1))
        ((deriv θ (runLevel q.1) * deriv runLevel q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) R q :=
      ((((hθ.smooth.differentiable (by simp) _).hasDerivAt.comp q.1
        (contDiff_runLevel.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt q
          (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).hasFDerivWithinAt)
    have e1 := (mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ))
      (f := (fun q : ℝ × ℝ => θ (runLevel q.1)))
      (f₁ := (fun z => ((d z).1 : ℝ)) ∘ movedStrip θ e w ξ η)
      (fun q hq => (movedStrip_coords hθ hq.1).1) (movedStrip_coords hθ hq.1).1).trans
      (mfderivWithin_eq_fderivWithin.trans (hD.fderivWithin hud))
    have e2 := mfderiv_comp_mfderivWithin q (hlev.mdifferentiableAt (by simp)) hc hu
    have e3 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) (e1.symm.trans e2)
    have e4 : (deriv θ (runLevel q.1) * deriv runLevel q.1) * v.1 = 0 :=
      e3.trans ((congrArg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => ((d z).1 : ℝ))
        (movedStrip θ e w ξ η q)) hv).trans (map_zero (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ)
          (fun z => ((d z).1 : ℝ)) (movedStrip θ e w ξ η q))))
    exact (mul_eq_zero.1 e4).resolve_left (mul_ne_zero
      (hθ.deriv_neg _ (runLevel_mem hq.1)).ne (deriv_runLevel_pos _).ne')
  have hG := contDiff_stripPoint (w := w) hξ hη
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun q => stripPoint w ξ η (runLevel q.1) q.2 with hGdef
  have hGv : fderiv ℝ G q v = 0 := by
    have e1 := (mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2) (s := R) (x := q) (f := e ∘ G)
      (f₁ := (fun z => (d z).2) ∘ movedStrip θ e w ξ η)
      (fun q hq => (movedStrip_coords hθ hq.1).2) (movedStrip_coords hθ hq.1).2).trans
      (mfderivWithin_eq_mfderiv hu (((he.contMDiff _).mdifferentiableAt (by simp)).comp q
        (hG.contMDiff.mdifferentiableAt (by simp))))
    rw [mfderiv_comp q ((he.contMDiff _).mdifferentiableAt (by simp))
      (hG.contMDiff.mdifferentiableAt (by simp))] at e1
    have e2 := mfderiv_comp_mfderivWithin q (hpt.mdifferentiableAt (by simp)) hc hu
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      L = mfderiv (𝓡 2) (𝓡 2) e (G q) := ⟨_, rfl⟩
    have hLi : Injective L := hL ▸ ((he _).mfderivToContinuousLinearEquiv (by simp)).injective
    refine hLi (Eq.trans ?_ (map_zero L).symm)
    have e3 := congrArg (fun M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => M v) (e1.symm.trans e2)
    rw [hL]
    refine Eq.trans ?_ (e3.trans ((congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun z => (d z).2)
      (movedStrip θ e w ξ η q)) hv).trans (map_zero (mfderiv (𝓡∂ (2 + 1)) (𝓡 2)
        (fun z => (d z).2) (movedStrip θ e w ξ η q)))))
    show _ = mfderiv (𝓡 2) (𝓡 2) e (G q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) G q v)
    rw [mfderiv_eq_fderiv]
    rfl
  have h0 : HasFDerivAt (fun q : ℝ × ℝ => G q 0)
      ((3 / 2 : ℝ)⁻¹ • (deriv (ξ ∘ runLevel) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        w • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have h1 := (((hξ.comp contDiff_runLevel).differentiable (by simp)
      q.1).hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).sub
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul w)
    refine ((h1.sub_const 3).mul_const (3 / 2 : ℝ)⁻¹).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun q => by simp [hGdef, stripPoint, div_eq_mul_inv]
  have h2 : fderiv ℝ G q v 0 = (3 / 2 : ℝ)⁻¹ * (deriv (ξ ∘ runLevel) q.1 * v.1 - w * v.2) :=
    congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v)
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp q
        (hG.differentiable (by simp) q).hasFDerivAt).unique h0)
  have h3 : w * v.2 = 0 := by
    rw [hGv, hv1] at h2
    simpa using h2
  exact Prod.ext hv1 ((mul_eq_zero.1 h3).resolve_left hw)

/-- A moving strip meets the boundary in its ends. -/
theorem movedStrip_mem_boundary_iff (hθ : IsPictureLevels θ 1) {q : ℝ × ℝ}
    (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    movedStrip θ e w ξ η q ∈ (𝓡∂ (2 + 1)).boundary (cylinder S).carrier ↔ q.1 = 0 ∨ q.1 = 1 := by
  rw [(cylinder S).boundary_eq, mem_union,
    mem_inCollar_image_iff_of_cylinder (cylinder S) (cylinderDiffeomorph S) (fun _ => rfl),
    mem_outCollar_image_iff_of_cylinder (cylinder S) (cylinderDiffeomorph S) (fun _ => rfl),
    (movedStrip_coords hθ hq).1]
  obtain ⟨e1, e2, hanti, -⟩ := hθ.bounds
  have hl := runLevel_mem hq
  have h0 : runLevel q.1 = -24 ↔ q.1 = 0 := by
    rw [← runLevel_zero, strictMono_runLevel.injective.eq_iff]
  have h1 : runLevel q.1 = 24 ↔ q.1 = 1 := by
    rw [← runLevel_one, strictMono_runLevel.injective.eq_iff]
  rw [← h0, ← h1, ← e1, ← e2, hanti.injOn.eq_iff hl (right_mem_Icc.2 (by norm_num)),
    hanti.injOn.eq_iff hl (left_mem_Icc.2 (by norm_num)), or_comm]

end Strip

/-! ### The strands of one point -/

section Strands

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The half width of the strands of a cable of `n` over the interval. -/
def halfWidth (n : ℕ) : ℝ := 3 / (4 * n)

theorem halfWidth_pos {n : ℕ} (r : Fin n) : 0 < halfWidth n := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 r.pos
  unfold halfWidth
  positivity

theorem strandPlace_eq {n : ℕ} (r : Fin n) (t : ℝ) :
    strandPlace n r t = strandPlace n r 0 + halfWidth n * t := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  simp only [strandPlace, Skein.cableStrand, halfWidth]
  field_simp
  ring

theorem cable_finSigmaFinEquiv (i : Fin P.count) (r : Fin (P.colour i)) (t : ℝ) :
    P.cable (finSigmaFinEquiv ⟨i, r⟩) t = P.interval i (Skein.cableStrand _ r t) :=
  congrArg (fun x : Σ i, Fin (P.colour i) => P.interval x.1 (Skein.cableStrand _ x.2 t))
    (finSigmaFinEquiv.symm_apply_apply ⟨i, r⟩)

variable {i : Fin P.count} {θ : ℝ → ℝ} {e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
  {ξ η : Fin (P.colour i) → ℝ → ℝ} {π : Equiv.Perm (Fin (P.colour i))}

/-- Where a strand is in its place, a moving strip is in the strip of pictures. -/
theorem movedStrip_eq_pictureChart (hθ : IsPictureLevels θ 1)
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, e !₂[t, 0] = P.interval i t) {r r' : Fin (P.colour i)} {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hξ : ξ r (runLevel q.1) = strandPlace _ r' 0)
    (hη : η r (runLevel q.1) = 0) :
    movedStrip θ e (halfWidth (P.colour i)) (ξ r) (η r) q =
      pictureChart P θ i (strandPlace _ r' (-q.2), runLevel q.1) := by
  obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) hθ i
    (p := (strandPlace _ r' (-q.2), runLevel q.1)) (runLevel_mem hq.1)
  obtain ⟨m1, m2⟩ := movedStrip_coords (e := e) (w := halfWidth (P.colour i)) (ξ := ξ r) (η := η r)
    hθ hq.1
  refine cylinder_ext (m1.trans c1.symm) (m2.trans (Eq.trans ?_ c2.symm))
  rw [← he _ (window_arg_mem (strandPlace_mem r' ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩)),
    stripPoint, hξ, hη, strandPlace_eq r' (-q.2), mul_neg, ← sub_eq_add_neg]

variable (hP : ∀ l, l = i) (hθ : IsPictureLevels θ 1) (hes : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e)
  (hei : Injective e) (he : ∀ t ∈ Icc (-1 : ℝ) 1, e !₂[t, 0] = P.interval i t)
  (hξ : ∀ r, ContDiff ℝ ∞ (ξ r)) (hη : ∀ r, ContDiff ℝ ∞ (η r))
  (hbot : ∀ r, ∀ v ≤ -21, ξ r v = strandPlace _ (π r) 0 ∧ η r v = 0)
  (htop : ∀ r, ∀ v, 21 ≤ v → ξ r v = strandPlace _ r 0 ∧ η r v = 0)
  (hdis : ∀ v r r', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
    ξ r v - halfWidth (P.colour i) * t = ξ r' v - halfWidth (P.colour i) * t' →
      η r v = η r' v → r = r')
include hP hθ hes hei he hξ hη hbot htop hdis

omit hP hes hei hξ hη hdis in
/-- Near the ends the moving strips are strands, run through backwards. -/
theorem exists_movedStrip_collar : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ r, ∀ s ∈ Icc (0 : ℝ) δ,
    ∀ t ∈ Icc (-1 : ℝ) 1,
      movedStrip θ e (halfWidth (P.colour i)) (ξ r) (η r) (s, t) =
        (cylinder S.surface).outCollar
          (halfLineMk (1 * s), P.cable (finSigmaFinEquiv ⟨i, π r⟩) (-t)) ∧
      movedStrip θ e (halfWidth (P.colour i)) (ξ r) (η r) (1 - s, t) =
        (cylinder S.surface).inCollar
          (halfLineMk (1 * s), P.cable (finSigmaFinEquiv ⟨i, r⟩) (-t)) := by
  obtain ⟨δ, hδ, hδ4, hcol⟩ := exists_pictureChart_collar (P := P) (θ := fun _ => θ) fun _ => hθ
  refine ⟨δ, hδ, hδ4, fun r s hs t ht => ⟨?_, ?_⟩⟩
  · have hl := runLevel_of_le (hs.2.trans hδ4)
    obtain ⟨h1, h2⟩ := hbot r (runLevel s) (by linarith [hs.2])
    refine (movedStrip_eq_pictureChart hθ he ⟨⟨hs.1, by linarith [hs.2]⟩, ht⟩ h1 h2).trans ?_
    rw [hl, (hcol i _ s hs).1, strandPlace_arg, cable_finSigmaFinEquiv]
  · have hl := runLevel_one_sub (hs.2.trans hδ4)
    obtain ⟨h1, h2⟩ := htop r (runLevel (1 - s)) (by linarith [hs.2])
    refine (movedStrip_eq_pictureChart hθ he
      ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ht⟩ h1 h2).trans ?_
    rw [hl, (hcol i _ s hs).2, strandPlace_arg, cable_finSigmaFinEquiv]

/-- **Moved strands run through the cylinder**: at every level their places in the surface are
disjoint, and near the ends they are strands of the only banded point. -/
theorem isThroughSystem_movedStrip :
    IsThroughSystem P P (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier))
      fun r => movedStrip θ e (halfWidth (P.colour i)) (ξ r) (η r) := by
  obtain ⟨δ, hδ, hδ4, hcol⟩ := exists_movedStrip_collar (ξ := ξ) (η := η) (π := π) hθ he hbot htop
  set a := fun r => movedStrip θ e (halfWidth (P.colour i)) (ξ r) (η r) with ha
  set f : Fin (P.colour i) → Fin P.strandCount := fun r => finSigmaFinEquiv ⟨i, r⟩ with hf
  have hout : ∀ r, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, a r (s, t) =
      (cylinder S.surface).outCollar (halfLineMk (1 * s), P.cable (f (π r)) (-t)) :=
    fun r s hs t ht => (hcol r s hs t ht).1
  have hin : ∀ r, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, a r (1 - s, t) =
      (cylinder S.surface).inCollar (halfLineMk (1 * s), P.cable (f r) (-t)) :=
    fun r s hs t ht => (hcol r s hs t ht).2
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) δ := left_mem_Icc.2 hδ.le
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hfs : ∀ x : Fin P.strandCount, ∃ r, f r = x := fun x => by
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain rfl := hP l
    exact ⟨r, rfl⟩
  have hio : ∀ p q, (cylinder S.surface).outCollar p ≠ (cylinder S.surface).inCollar q :=
    fun p q h => disjoint_left.1 (cylinder S.surface).disjoint_range ⟨q, rfl⟩ ⟨p, h⟩
  refine ⟨⟨⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩, fun j => j.elim0, fun r => contMDiffOn_movedStrip hθ hes.contMDiff (hξ r)
    (hη r), fun r q hq => injective_mfderivWithin_movedStrip hθ hes (hξ r) (hη r) ?_ hq,
    fun r r' q hq q' hq' h => ?_, fun j => j.elim0, fun r q hq => ⟨mem_univ _, ?_⟩,
    fun r => ⟨Fin.castAdd _ (f (π r)), Fin.natAdd _ (f r), fun t ht => ⟨?_, ?_⟩⟩, fun x => ?_⟩,
    δ, hδ, fun r ε s hs => ⟨fun l hl t ht => ?_, fun l hl t ht => ?_⟩⟩
  · exact (halfWidth_pos r).ne'
  · obtain ⟨c1, c2⟩ := movedStrip_coords (e := e) (w := halfWidth (P.colour i)) (ξ := ξ r)
      (η := η r) hθ hq.1
    obtain ⟨d1, d2⟩ := movedStrip_coords (e := e) (w := halfWidth (P.colour i)) (ξ := ξ r')
      (η := η r') hθ hq'.1
    rw [show movedStrip θ e _ (ξ r) (η r) q = movedStrip θ e _ (ξ r') (η r') q' from h] at c1 c2
    have e1 : q.1 = q'.1 := strictMono_runLevel.injective
      (hθ.bounds.2.2.1.injOn (runLevel_mem hq.1) (runLevel_mem hq'.1) (c1.symm.trans d1))
    have e2 := hei (c2.symm.trans d2)
    rw [← e1] at e2
    have x0 : (ξ r (runLevel q.1) - halfWidth (P.colour i) * q.2 - 3) / (3 / 2) =
        (ξ r' (runLevel q.1) - halfWidth (P.colour i) * q'.2 - 3) / (3 / 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e2
    have x1 : η r (runLevel q.1) = η r' (runLevel q.1) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e2
    obtain rfl := hdis _ r r' q.2 hq.2 q'.2 hq'.2 (by linarith) x1
    exact ⟨rfl, Prod.ext e1 (mul_left_cancel₀ (halfWidth_pos r).ne' (by linarith))⟩
  · rw [Skein.regionBoundary_univ_eq_boundary]
    exact movedStrip_mem_boundary_iff hθ hq.1
  · rw [Fin.append_left, hout r 0 h0 t ht, mul_zero]
  · rw [Fin.append_right, ← sub_zero (1 : ℝ), hin r 0 h0 t ht, mul_zero]
  · refine Fin.addCases (fun x => ?_) (fun x => ?_) x
    · obtain ⟨r, rfl⟩ := hfs x
      refine ⟨π.symm r, Or.inl ?_⟩
      rw [Fin.append_left, hout _ 0 h0 0 h0', mul_zero, neg_zero, Equiv.apply_symm_apply]
    · obtain ⟨r, rfl⟩ := hfs x
      refine ⟨r, Or.inr ?_⟩
      rw [Fin.append_right, ← sub_zero (1 : ℝ), hin r 0 h0 0 h0', mul_zero]
  · cases ε
    · have h1 := hl t ht
      rw [Skein.endGerm_false, hout r 0 h0 _ (hneg t ht), neg_neg, mul_zero] at h1
      rw [Skein.endGerm_false, hout r s hs _ (hneg t ht), neg_neg, productEnd,
        (Prod.mk.inj ((cylinder S.surface).injective_outCollar h1)).2]
    · have h1 := hl t ht
      rw [Skein.endGerm_true, hin r 0 h0 t ht] at h1
      exact absurd h1.symm (hio _ _)
  · cases ε
    · have h1 := hl t ht
      rw [Skein.endGerm_false, hout r 0 h0 _ (hneg t ht)] at h1
      exact absurd h1 (hio _ _)
    · have h1 := hl t ht
      rw [Skein.endGerm_true, hin r 0 h0 t ht, mul_zero] at h1
      rw [Skein.endGerm_true, hin r s hs t ht, productEnd,
        (Prod.mk.inj ((cylinder S.surface).injective_inCollar h1)).2]

omit hes hei hξ hη hdis in
/-- **Moved strands are a tangle which runs through the cylinder.** -/
theorem isThrough_movedStrip (h : IsThroughSystem P P
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier))
      fun r => movedStrip θ e (halfWidth (P.colour i)) (ξ r) (η r)) :
    IsThrough P P (cylinder S.surface)
      (Skein.arcSet fun r => movedStrip θ e (halfWidth (P.colour i)) (ξ r) (η r)) := by
  obtain ⟨δ, hδ, hδ4, hcol⟩ := exists_movedStrip_collar (ξ := ξ) (η := η) (π := π) hθ he hbot htop
  have hd : δ ∈ Icc (0 : ℝ) δ := right_mem_Icc.2 hδ.le
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hpos : 0 < collarProfile δ := div_pos hδ (by linarith)
  have hle : ∀ {x : ℝ}, 0 ≤ x → collarProfile x ≤ x := fun hx => div_le_self hx (by linarith)
  have hdδ : halfLineCoord (halfLineMk (1 * δ)) = δ := by
    rw [one_mul, halfLineCoord_mk_of_nonneg hδ.le]
  have hI : ∀ s ∈ Icc (0 : ℝ) δ, s ∈ Icc (0 : ℝ) 1 ∧ 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨⟨hs.1, by linarith [hs.2]⟩, by linarith [hs.2], by linarith [hs.1]⟩
  have hanti : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' →
      θ (runLevel s') < θ (runLevel s) := fun s hs s' hs' hlt =>
    hθ.bounds.2.2.1 (runLevel_mem hs) (runLevel_mem hs') (strictMono_runLevel hlt)
  have hfs : ∀ x : Fin P.strandCount, ∃ r, finSigmaFinEquiv ⟨i, r⟩ = x := fun x => by
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain rfl := hP l
    exact ⟨r, rfl⟩
  refine ⟨⟨0, _, _, _, h.param, ?_⟩, ⟨collarProfile δ, hpos, fun q hq => ⟨?_, ?_⟩⟩,
    ⟨collarProfile δ, hpos, fun q hq => ⟨?_, ?_⟩⟩⟩
  · rw [eq_comm, union_eq_right]
    exact fun x ⟨j, _⟩ => j.elim0
  · rintro ⟨r, s, t, hs0, hs1, ht, hq'⟩
    have l1 := (movedStrip_coords (e := e) (w := halfWidth (P.colour i)) (ξ := ξ r) (η := η r)
      hθ (q := (s, t)) ⟨hs0, hs1⟩).1
    have l2 := (movedStrip_coords (e := e) (w := halfWidth (P.colour i)) (ξ := ξ r) (η := η r)
      hθ (q := (1 - δ, 0)) (hI δ hd).2).1
    rw [show movedStrip θ e _ (ξ r) (η r) (s, t) = _ from hq'] at l1
    rw [(hcol r δ hd 0 h0).2] at l2
    have l3 := (cylinderInCollar_fst q).symm.trans l1
    have l4 := (cylinderInCollar_fst _).symm.trans l2
    rw [hdδ] at l4
    have hs : 1 - s ∈ Icc (0 : ℝ) δ := by
      refine ⟨by linarith, not_lt.1 fun hlt => ?_⟩
      have := hanti s ⟨hs0, hs1⟩ _ (hI δ hd).2 (by linarith)
      linarith [hle (halfLineCoord_nonneg q.1)]
    have := (hcol r (1 - s) hs t (abs_le.1 ht)).2
    rw [sub_sub_cancel] at this
    rw [← (Prod.mk.inj ((cylinder S.surface).injective_inCollar (this.symm.trans hq'))).2]
    exact ⟨_, -t, abs_le.1 (by rwa [abs_neg]), rfl⟩
  · rintro ⟨x, t, ht, hx⟩
    obtain ⟨r, rfl⟩ := hfs x
    have hc : halfLineCoord q.1 ∈ Icc (0 : ℝ) δ := ⟨halfLineCoord_nonneg _, (hq.trans_le
      (hle hδ.le)).le⟩
    refine ⟨r, 1 - halfLineCoord q.1, -t, (hI _ hc).2.1, (hI _ hc).2.2, ?_, ?_⟩
    · rw [abs_neg]; exact abs_le.2 ht
    · refine (hcol r _ hc (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩).2.trans ?_
      rw [one_mul, halfLineMk_coord, neg_neg, hx]
  · rintro ⟨r, s, t, hs0, hs1, ht, hq'⟩
    have l1 := (movedStrip_coords (e := e) (w := halfWidth (P.colour i)) (ξ := ξ r) (η := η r)
      hθ (q := (s, t)) ⟨hs0, hs1⟩).1
    have l2 := (movedStrip_coords (e := e) (w := halfWidth (P.colour i)) (ξ := ξ r) (η := η r)
      hθ (q := (δ, 0)) (hI δ hd).1).1
    rw [show movedStrip θ e _ (ξ r) (η r) (s, t) = _ from hq'] at l1
    rw [(hcol r δ hd 0 h0).1] at l2
    have l3 := (cylinderOutCollar_fst q).symm.trans l1
    have l4 := (cylinderOutCollar_fst _).symm.trans l2
    rw [hdδ] at l4
    have hs : s ∈ Icc (0 : ℝ) δ := by
      refine ⟨hs0, not_lt.1 fun hlt => ?_⟩
      have := hanti δ (hI δ hd).1 s ⟨hs0, hs1⟩ hlt
      linarith [hle (halfLineCoord_nonneg q.1)]
    rw [← (Prod.mk.inj ((cylinder S.surface).injective_outCollar
      ((hcol r s hs t (abs_le.1 ht)).1.symm.trans hq'))).2]
    exact ⟨_, -t, abs_le.1 (by rwa [abs_neg]), rfl⟩
  · rintro ⟨x, t, ht, hx⟩
    obtain ⟨r, rfl⟩ := hfs x
    have hc : halfLineCoord q.1 ∈ Icc (0 : ℝ) δ := ⟨halfLineCoord_nonneg _, (hq.trans_le
      (hle hδ.le)).le⟩
    refine ⟨π.symm r, halfLineCoord q.1, -t, (hI _ hc).1.1, (hI _ hc).1.2, ?_, ?_⟩
    · rw [abs_neg]; exact abs_le.2 ht
    · refine (hcol _ _ hc (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩).1.trans ?_
      rw [one_mul, halfLineMk_coord, neg_neg, Equiv.apply_symm_apply, hx]

end Strands

end FurtherTheorems.GraphLikeBasis
