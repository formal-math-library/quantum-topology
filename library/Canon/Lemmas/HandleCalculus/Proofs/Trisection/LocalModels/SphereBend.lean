/-
A bend of a hemisphere splits the three-sphere into solid tori.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.TubeBend
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.Meridian
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.SphereWalls
import Canon.Lemmas.Manifold3.SmoothHeegaard

/-!
# The bent hemisphere

Let a function `D` of compact support be such that on the slice `x₃ = 0` the negative side of
`x₂ + D` is a bend of the half space, with a regular zero level.  Then the restriction of
`p₃ + sphereLift D` to the equator of the four-sphere cuts the three-sphere along a regular level
into two handlebodies of genus one.

## Main definitions and results

* `HandleCalculus.Trisect.bendPoint`, `HandleCalculus.Trisect.bendBump`: the bend.
* `HandleCalculus.Trisect.bendBump_reflect`, `HandleCalculus.Trisect.bendBump_eq_zero`.
* `HandleCalculus.Trisect.isBend_bendBump`: it is a bend of the half space.
* `HandleCalculus.Trisect.equatorFun`: the restriction to the equator.
* `HandleCalculus.Trisect.isSmoothHandlebody_equatorFun`: its sides.
-/

noncomputable section

open Set Filter Metric Trisection.SphereTrisection HandleCalculus.SphereExample
open Canon Canon.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Four-space is the product of three-space and the line of the last coordinate. -/
private def spaceSplit : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 0, x 1, x 2], x 3)
      invFun := fun p => !₂[p.1 0, p.1 1, p.1 2, p.2]
      map_add' := fun x y => Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
      map_smul' := fun c x => Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun p => Prod.ext (by ext i; fin_cases i <;> rfl) rfl }

private theorem spaceSplit_apply (x : EuclideanSpace ℝ (Fin 4)) :
    spaceSplit x = (!₂[x 0, x 1, x 2], x 3) := rfl

private theorem spaceSplit_symm_apply (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spaceSplit.symm p = !₂[p.1 0, p.1 1, p.1 2, p.2] := rfl

/-- The coordinates of the model of a bend in the slice `x₃ = 0`. -/
def bendPoint (x : EuclideanSpace ℝ (Fin 4)) : Space := (flatCoord 1 (-1)).symm !₂[x 2, x 0, x 1]

/-- The difference of the model with a birth and the regular model. -/
def bendBump (x : EuclideanSpace ℝ (Fin 4)) : ℝ := height 1 (-1) 0 (bendPoint x) - x 2

/-- The point of the slice with given coordinates of the model of a bend. -/
def slicePoint (p : Space) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 1, p 2, flat 1 (-1) p, 0]

/-- The function of the three-sphere whose sides are the bent hemispheres. -/
def equatorFun (D : EuclideanSpace ℝ (Fin 4) → ℝ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  (meridian q 0 : EuclideanSpace ℝ (Fin 5)) 3 + sphereLift D (meridian q 0)

theorem contDiff_bendPoint : ContDiff ℝ ∞ bendPoint :=
  (contDiff_flatCoord_symm 1 (-1)).comp
    (contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop)

theorem contDiff_bendBump : ContDiff ℝ ∞ bendBump :=
  ((contDiff_height 1 (-1) 0).comp contDiff_bendPoint).sub
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff

theorem bendPoint_slicePoint (p : Space) : bendPoint (slicePoint p) = p := by
  rw [bendPoint, Homeomorph.symm_apply_eq]
  ext i
  fin_cases i <;> simp [slicePoint]

theorem flat_bendPoint (x : EuclideanSpace ℝ (Fin 4)) : flat 1 (-1) (bendPoint x) = x 2 := by
  rw [← flatCoord_apply_zero, bendPoint, Homeomorph.apply_symm_apply]
  rfl

theorem slicePoint_bendPoint {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 = 0) :
    slicePoint (bendPoint x) = x := by
  ext i
  fin_cases i <;> simp [slicePoint, flat_bendPoint, hx] <;> simp [bendPoint]

/-- The bend is invariant under the reflection of the first coordinate. -/
theorem bendBump_reflect {x y : EuclideanSpace ℝ (Fin 4)} (h0 : y 0 ^ 2 = x 0 ^ 2)
    (h1 : y 1 = x 1) (h2 : y 2 = x 2) : bendBump y = bendBump x := by
  have e : ∀ z : EuclideanSpace ℝ (Fin 4), bendPoint z 0 =
      cubicRoot (z 2 - (1 * z 0 ^ 2 + -1 * z 1 ^ 2)) ∧ bendPoint z 1 = z 0 ∧
        bendPoint z 2 = z 1 := fun z => by simp [bendPoint]
  have hn : ‖bendPoint y‖ ^ 2 = ‖bendPoint x‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, e, h0, h1, h2]
  simp [bendBump, height, coeff, cutoff, hn, e, h0, h1, h2]

/-- The bend vanishes outside a box. -/
theorem bendBump_eq_zero {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 46 < |x 0| ∨ 46 < |x 1| ∨ 40000 < |x 2|) : bendBump x = 0 := by
  rw [bendBump, height_zero_eq_flat _ _ ?_, flat_bendPoint, sub_self]
  by_contra! h
  have hsum : bendPoint x 0 ^ 2 + bendPoint x 1 ^ 2 + bendPoint x 2 ^ 2 < 2116 := by
    have := h
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at this
    linarith
  have h0 : |bendPoint x 0| < 46 := abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  have h1 : |bendPoint x 1| < 46 := abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  have h2 : |bendPoint x 2| < 46 := abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  rcases hx with hx | hx | hx
  · exact absurd h1 (by simp [bendPoint]; linarith)
  · exact absurd h2 (by simp [bendPoint]; linarith)
  · have hf := flat_bendPoint x
    rw [flat] at hf
    obtain ⟨a1, a2⟩ := abs_lt.1 h0
    rcases lt_abs.1 hx with hx | hx <;>
      nlinarith [pow_le_pow_left₀ (abs_nonneg (bendPoint x 0)) h0.le 3, abs_pow (bendPoint x 0) 3,
        le_abs_self (bendPoint x 0 ^ 3), neg_abs_le (bendPoint x 0 ^ 3)]

/-- The coordinates of the model of a bend on three-space. -/
def bendCoord : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space where
  toFun q := bendPoint (spaceSplit.symm (q, 0))
  invFun p := (spaceSplit (slicePoint p)).1
  left_inv q := by
    dsimp only
    rw [slicePoint_bendPoint (by simp [spaceSplit_symm_apply])]
    simp
  right_inv p := by
    have h : spaceSplit (slicePoint p) = ((spaceSplit (slicePoint p)).1, 0) :=
      Prod.ext rfl (by simp [spaceSplit_apply, slicePoint])
    dsimp only
    rw [← h, ContinuousLinearEquiv.symm_apply_apply, bendPoint_slicePoint]
  contMDiff_toFun :=
    (contDiff_bendPoint.comp (spaceSplit.symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const))).contMDiff
  contMDiff_invFun := by
    refine (spaceSplit.contDiff.fst.comp (contDiff_piLp' 2 fun i => ?_)).contMDiff
    have := contDiff_flat (1 : ℝ) (-1)
    fin_cases i <;> simp [slicePoint] <;> fun_prop

theorem bendHeight_bendCoord (q : EuclideanSpace ℝ (Fin 3)) :
    height 1 (-1) 0 (bendCoord q) = q 2 + bendBump (spaceSplit.symm (q, 0)) ∧
      flat 1 (-1) (bendCoord q) = q 2 := by
  have e : bendCoord q = bendPoint (spaceSplit.symm (q, 0)) := rfl
  constructor <;> simp [e, bendBump, flat_bendPoint, spaceSplit_symm_apply]

/-- In three-space the bend is a bend of the half space. -/
theorem isBend_bendBump : Bridge.Stable.IsBend {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0}
    {q | q 2 + bendBump (spaceSplit.symm (q, 0)) < 0} := by
  refine ⟨bendCoord.toHomeomorph.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ bendCoord.contMDiff.contMDiffOn
      bendCoord.symm.contMDiff.contMDiffOn, by simp, fun q _ => ?_, fun q hq => absurd trivial hq⟩
  obtain ⟨h₁, h₂⟩ := bendHeight_bendCoord q
  exact ⟨iff_of_eq (congrArg (· < 0) h₂.symm), iff_of_eq (congrArg (· < 0) h₁.symm)⟩

/-- Zero is a regular value of the bend in three-space. -/
theorem fderiv_bendBump_ne_zero (q : EuclideanSpace ℝ (Fin 3))
    (hq : q 2 + bendBump (spaceSplit.symm (q, 0)) = 0) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q 2 + bendBump (spaceSplit.symm (q, 0))) q ≠ 0 :=
    by
  intro he
  refine Bridge.Stable.fderiv_height_ne_zero ((bendHeight_bendCoord q).1.trans hq) ?_
  set G := fun q : EuclideanSpace ℝ (Fin 3) => q 2 + bendBump (spaceSplit.symm (q, 0))
  have hG : ContDiff ℝ ∞ G :=
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.add
    (contDiff_bendBump.comp (spaceSplit.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)))
  have e : height 1 (-1) 0 = G ∘ bendCoord.symm := funext fun p => by
    conv_lhs => rw [← bendCoord.apply_symm_apply p]
    exact (bendHeight_bendCoord _).1
  rw [e, fderiv_comp (g := G) _ (hG.differentiable (by simp) _)
    (bendCoord.symm.contMDiff.contDiff.differentiable (by simp) _),
    bendCoord.symm_apply_apply, he, ContinuousLinearMap.zero_comp]

/-- The chart of the three-sphere about a bend. -/
def sliceChart (p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereRay (pole 1 (one_pow 2) (spaceSplit.symm (p, 0)))

theorem meridian_sliceChart (p : EuclideanSpace ℝ (Fin 3)) :
    meridian (sliceChart p) 0 = pole 1 (one_pow 2) (spaceSplit.symm (p, 0)) := by
  have h4 : (pole 1 (one_pow 2) (spaceSplit.symm (p, 0)) : EuclideanSpace ℝ (Fin 5)) 4 = 0 := by
    simp [pole, poleVal, spaceSplit_symm_apply]
  conv_lhs => rw [← h4]
  exact meridian_sphereRay (by simp [h4])

theorem contMDiff_equatorFun {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hD : ContDiff ℝ ∞ D) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (equatorFun D) := fun q => by
  have hq := contMDiffAt_meridian_equator q (h := 0) (by norm_num)
  exact ((contMDiff_sphere_proj 3 _).comp q hq).add
    ((contMDiff_sphereLift_const hD hR _).comp q hq)

theorem isLocalDiffeomorph_sliceChart : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ sliceChart := by
  intro p
  have hlt : ∀ p : EuclideanSpace ℝ (Fin 3),
      |(pole 1 (one_pow 2) (spaceSplit.symm (p, 0)) : EuclideanSpace ℝ (Fin 5)) 4| < 1 :=
    fun p => by simp [pole, poleVal, spaceSplit_symm_apply]
  have hzero : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (meridian q 0 : EuclideanSpace ℝ (Fin 5)) 4 = 0 := fun q => meridian_four q (by norm_num)
  have hcont : ContMDiff (𝓡 3) (𝓡 4) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => meridian q 0 := fun q =>
    contMDiffAt_meridian_equator q (by norm_num)
  refine ⟨{
    toFun := sliceChart
    invFun := fun q => (spaceSplit (poleInv 1 (meridian q 0))).1
    source := univ
    target := (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => meridian q 0) ⁻¹'
      (poleDiffeo 1 (one_pow 2)).target
    map_source' := fun p _ => ?_
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun p _ => ?_
    right_inv' := fun q hq => ?_
    open_source := isOpen_univ
    open_target := (poleDiffeo 1 (one_pow 2)).open_target.preimage hcont.continuous
    contMDiffOn_toFun := fun p _ => ((contMDiffAt_sphereRay (hlt p)).comp p
      ((contMDiff_pole (one_pow 2)).comp (spaceSplit.symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)).contMDiff p)).contMDiffWithinAt
    contMDiffOn_invFun := spaceSplit.contDiff.fst.contMDiff.comp_contMDiffOn
      ((poleDiffeo 1 (one_pow 2)).contMDiffOn_invFun.comp hcont.contMDiffOn fun q hq => hq) },
    mem_univ _, fun _ _ => rfl⟩
  · rw [mem_preimage, meridian_sliceChart]
    exact (poleDiffeo 1 (one_pow 2)).map_source' (mem_univ _)
  · show (spaceSplit (poleInv 1 (meridian (sliceChart p) 0))).1 = p
    rw [meridian_sliceChart, poleInv_pole, ContinuousLinearEquiv.apply_symm_apply]
  · show sphereRay (pole 1 _ (spaceSplit.symm ((spaceSplit (poleInv 1 (meridian q 0))).1, 0))) = q
    have h : spaceSplit (poleInv 1 (meridian q 0)) =
        ((spaceSplit (poleInv 1 (meridian q 0))).1, 0) :=
      Prod.ext rfl (by simp [spaceSplit_apply, poleInv, hzero q])
    rw [← h, ContinuousLinearEquiv.symm_apply_apply, pole_poleInv (one_pow 2) hq,
      sphereRay_meridian q (by norm_num)]

theorem injective_sliceChart : Function.Injective sliceChart := fun p p' h => by
  have := congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (spaceSplit (poleInv 1 (meridian q 0))).1) h
  simpa [meridian_sliceChart, poleInv_pole] using this

variable {D : EuclideanSpace ℝ (Fin 4) → ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem equatorFun_sliceChart (hD : ∀ q, q 2 + D (spaceSplit.symm (q, 0)) = G q)
    (p : EuclideanSpace ℝ (Fin 3)) :
    equatorFun D (sliceChart p) = 2 / capDen (spaceSplit.symm (p, 0)) * G p ∧
      (sliceChart p : EuclideanSpace ℝ (Fin 4)) 3 =
        2 / capDen (spaceSplit.symm (p, 0)) * p 2 := by
  have h3 : (pole 1 (one_pow 2) (spaceSplit.symm (p, 0)) : EuclideanSpace ℝ (Fin 5)) 3 =
      2 / capDen (spaceSplit.symm (p, 0)) * p 2 := by
    simp [pole, poleVal, spaceSplit_symm_apply]; ring
  refine ⟨?_, ?_⟩
  · rw [equatorFun, meridian_sliceChart, sphereLift_pole, h3, ← hD]
    ring
  · rw [← h3, ← meridian_sliceChart, coe_meridian (mem_sphere_zero_iff_norm.1
      (sliceChart p).2) (by norm_num)]
    simp

/-- Off the chart the function is the height of the hemisphere, and is zero. -/
theorem equatorFun_of_notMem {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : q ∉ range sliceChart) :
    equatorFun D q = 0 ∧ (q : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      meridian q 0 = pole (-1) (by norm_num) 0 := by
  have hm : meridian q 0 = pole (-1) (by norm_num) 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ : meridian q 0 ∈ range (pole 1 (one_pow 2)) := by
      rw [range_pole]; exact hne
    have hx3 : x 3 = 0 := by
      have h := meridian_four q (h := 0) (by norm_num)
      rw [← hx] at h
      simpa [pole, poleVal, (capDen_pos x).ne'] using h
    refine hq ⟨(spaceSplit x).1, ?_⟩
    have h : spaceSplit x = ((spaceSplit x).1, 0) := Prod.ext rfl hx3
    rw [sliceChart, ← h, ContinuousLinearEquiv.symm_apply_apply, hx,
      sphereRay_meridian q (by norm_num)]
  have h3 : (meridian q 0 : EuclideanSpace ℝ (Fin 5)) 3 = (q : EuclideanSpace ℝ (Fin 4)) 3 := by
    rw [coe_meridian (mem_sphere_zero_iff_norm.1 q.2) (by norm_num)]; simp
  refine ⟨?_, ?_, hm⟩
  · rw [equatorFun, sphereLift, hm]; simp [pole, poleVal, capDen]
  · rw [← h3, hm]; simp [pole, poleVal]

/-- Zero is a regular value on the equator. -/
theorem mfderiv_equatorFun_ne_zero (hDs : ContDiff ℝ ∞ D) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) (hD : ∀ q, q 2 + D (spaceSplit.symm (q, 0)) = G q)
    (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h0 : equatorFun D q = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (equatorFun D) q ≠ 0 := by
  intro he
  have hA := contMDiff_equatorFun hDs hR
  have hι : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => spaceSplit.symm (p, (0 : ℝ)) :=
    spaceSplit.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  by_cases hq : q ∈ range sliceChart
  · obtain ⟨p, rfl⟩ := hq
    obtain ⟨heq, -⟩ := equatorFun_sliceChart hD p
    have hc : 2 / capDen (spaceSplit.symm (p, 0)) ≠ 0 := (div_pos two_pos (capDen_pos _)).ne'
    have hp : G p = 0 := (mul_eq_zero.1 (heq ▸ h0)).resolve_left hc
    have hchain := mfderiv_eq_zero_of_comp (c := 0) (G := equatorFun D)
      ((hA _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_sliceChart p).mdifferentiableAt (by simp))
      (fun p => (equatorFun_sliceChart hD p).1.trans (add_zero _).symm) he
    rw [mfderiv_eq_fderiv] at hchain
    have hcd : DifferentiableAt ℝ (fun p => 2 / capDen (spaceSplit.symm (p, 0))) p := by
      have hd : ContDiff ℝ ∞ fun p => 2 / capDen (spaceSplit.symm (p, 0)) := by
        refine contDiff_const.div ?_ fun z => (capDen_pos _).ne'
        have : ContDiff ℝ ∞ capDen := by unfold capDen; fun_prop
        exact this.comp hι
      exact hd.differentiable (by simp) p
    have hGd : DifferentiableAt ℝ G p := by
      rw [← funext hD]
      exact ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.add
        (hDs.comp hι)).differentiable (by simp) p
    refine hreg p hp ?_
    have hprod := (hcd.hasFDerivAt.fun_mul hGd.hasFDerivAt).fderiv
    rw [hp, zero_smul, add_zero] at hprod
    exact (smul_eq_zero.1 (hprod.symm.trans hchain)).resolve_left hc
  · obtain ⟨-, -, hm⟩ := equatorFun_of_notMem (D := D) hq
    -- near the point missed by the chart the function is the height of the hemisphere
    set γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t =>
      sphereRay (pole (-1) (by norm_num) (t • EuclideanSpace.single 2 1)) with hγdef
    have hγ0 : γ 0 = q := by
      simp [hγdef, ← hm, sphereRay_meridian]
    have hlt : |(pole (-1) (by norm_num) ((0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 5)) 4| < 1 := by simp [pole, poleVal]
    have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞
        fun t : ℝ => t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) :=
      (contDiff_id.smul contDiff_const).contMDiff
    have hpole : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ fun t : ℝ =>
        pole (-1) (by norm_num) (t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) :=
      (contMDiff_pole (s := -1) (by norm_num)).comp hline
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 :=
      (ContMDiffAt.comp (g := sphereRay) (f := fun t : ℝ =>
        pole (-1) (by norm_num) (t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 0
        (contMDiffAt_sphereRay hlt) (hpole 0)).mdifferentiableAt (by simp)
    have hmer : ∀ t, meridian (γ t) 0 =
        pole (-1) (by norm_num) (t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := fun t => by
      have h4 : (pole (-1) (by norm_num) (t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 5)) 4 = 0 := by simp [pole, poleVal]
      simp only [hγdef]
      rw [← h4]
      exact meridian_sphereRay (by simp [h4])
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 4) =>
        1 + (pole (-1) (by norm_num) z : EuclideanSpace ℝ (Fin 5)) 0 :=
      continuous_const.add ((EuclideanSpace.proj 0).continuous.comp
        (continuous_subtype_val.comp (contMDiff_pole (s := -1) (by norm_num)).continuous))
    have hev : (fun t => equatorFun D (γ t)) =ᶠ[𝓝 0] fun t => 2 * t / (1 + t ^ 2) := by
      filter_upwards [((hc.comp hline.continuous).tendsto 0).eventually
        (eventually_lt_nhds (show _ < 2 / (1 + R ^ 2) from
          (by simp [pole, poleVal, capDen] : _ = (0 : ℝ)).trans_lt (by positivity)))] with t ht
      have h0' : sphereLift D (pole (-1) (by norm_num)
          (t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) = 0 := sphereLift_eq_zero hR ht
      rw [equatorFun, hmer, h0']
      simp [pole, poleVal, capDen]
      ring
    have hd : HasDerivAt (fun t => equatorFun D (γ t)) 2 0 := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      refine (((hasDerivAt_id (0 : ℝ)).const_mul 2).div ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
        (by norm_num)).congr_deriv ?_
      norm_num
    have h1 := mfderiv_eq_zero_of_comp (c := 0) (A := fun t => equatorFun D (γ t))
      ((hA _).mdifferentiableAt (by simp)) hγd (fun _ => (add_zero _).symm) (hγ0.symm ▸ he)
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h1
    have h2 : (1 : ℝ) • (2 : ℝ) = 0 := DFunLike.congr_fun h1 (1 : ℝ)
    norm_num at h2

/-- **The bent hemispheres are solid tori.** -/
theorem isSmoothHandlebody_equatorFun (hDs : ContDiff ℝ ∞ D) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) (hD : ∀ q, q 2 + D (spaceSplit.symm (q, 0)) = G q)
    (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0)
    (hG : Bridge.Stable.IsBend {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0} {q | G q < 0}) :
    Manifold3.IsSmoothHandlebody 1 {q | equatorFun D q ≤ 0} ∧
      Manifold3.IsSmoothHandlebody 1 {q | 0 ≤ equatorFun D q} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  let S : ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := (Manifold.sphereOrientation 3).toOther }
  have : ConnectedSpace S.carrier := hconn
  have base : Manifold3.IsSmoothHeegaardSplitting (M := S.carrier) 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} := by
    simpa [EuclideanSpace.inner_single_right, inner_neg_right] using
      Manifold3.isSmoothHeegaardSplitting_hemispheres ⟨-EuclideanSpace.single 3 1, by simp⟩
  obtain ⟨N, hN, -, hcompl⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting base
  obtain ⟨e, he, het, hes, hee⟩ := Bridge.Stable.exists_chart_of_isLocalDiffeomorph
    isLocalDiffeomorph_sliceChart injective_sliceChart
  have hlow : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x ∈ N.middle.lowSide ↔ (x : EuclideanSpace ℝ (Fin 4)) 3 < 0) := fun x => by
    rw [← not_iff_not, not_lt]
    exact Set.ext_iff.1 hcompl x
  have hbend : Bridge.Stable.IsBend (M := S.carrier) N.middle.lowSide
      {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | equatorFun D q < 0} := by
    obtain ⟨ψ, hψ, hball, hin, hout⟩ := hG
    have hee' : ∀ p, e (sliceChart p) = p := fun p => by
      rw [← hee, e.right_inv (het ▸ mem_univ p)]
    have hsign : ∀ p, (sliceChart p ∈ N.middle.lowSide ↔ p 2 < 0) ∧
        (equatorFun D (sliceChart p) < 0 ↔ G p < 0) := fun p => by
      have hc : 0 < 2 / capDen (spaceSplit.symm (p, 0)) := div_pos two_pos (capDen_pos _)
      obtain ⟨h1, h2⟩ := equatorFun_sliceChart hD p
      rw [hlow, h1, h2, mul_neg_iff, mul_neg_iff]
      simp [hc, hc.le]
    refine ⟨e.trans ψ, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · exact (contMDiffOn_of_mem_maximalAtlas hψ).comp
          ((contMDiffOn_of_mem_maximalAtlas he).mono fun x hx => hx.1) fun x hx => hx.2
      · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono fun x hx => hx.1) fun x hx => hx.2
    · exact fun y hy => ⟨hball hy, het ▸ mem_univ _⟩
    · obtain ⟨p, rfl⟩ : x ∈ range sliceChart := hes ▸ hx.1
      have hp : p ∈ ψ.source := hee' p ▸ hx.2
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hee']
      exact ⟨(hsign p).1.trans (hin p hp).1, (hsign p).2.trans (hin p hp).2⟩
    · by_cases hxe : x ∈ range sliceChart
      · obtain ⟨p, rfl⟩ := hxe
        have hp : p ∉ ψ.source := fun hp => by
          refine hx ⟨?_, ?_⟩
          · show sliceChart p ∈ e.source
            rw [hes]
            exact mem_range_self p
          · show e (sliceChart p) ∈ ψ.source
            rwa [hee']
        exact (hsign p).2.trans ((hout p hp).trans (hsign p).1.symm)
      · obtain ⟨h1, h2, -⟩ := equatorFun_of_notMem (D := D) hxe
        show equatorFun D x < 0 ↔ x ∈ N.middle.lowSide
        rw [hlow, h1, h2]
  obtain ⟨N', hN', hmove⟩ := hbend.exists_node (Relation.ReflTransGen.refl)
  obtain ⟨d, -, hd, hdcl, -⟩ := Bridge.Stable.exists_isIsotopyEnd_of_isFlowMovable hmove
  have hsplit := (Bridge.isSmoothHeegaardSplitting_node N').image d.symm
  rw [show N'.genus = 1 by omega, ← hdcl, ← hd, ← image_compl_eq (f := ⇑d) d.bijective, image_image,
    image_image] at hsplit
  simp only [Diffeomorph.symm_apply_apply, image_id'] at hsplit
  have hA := contMDiff_equatorFun hDs hR
  have hclos : closure {q | equatorFun D q < 0} = {q | equatorFun D q ≤ 0} := by
    refine Subset.antisymm (closure_lt_subset_le hA.continuous continuous_const) fun q hq => ?_
    have hq' : equatorFun D q ≤ 0 := hq
    rcases hq'.lt_or_eq with h | h
    · exact subset_closure h
    by_contra hnot
    refine mfderiv_equatorFun_ne_zero hDs hR hD hreg q h ?_
    set ch := chartAt (EuclideanSpace ℝ (Fin 3)) q
    have hmf := ((hA q).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).mfderiv
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hmf
    refine hmf.trans (IsLocalMin.fderiv_eq_zero ?_)
    have hev : ∀ᶠ y in 𝓝 q, ¬ equatorFun D y < 0 :=
      (not_frequently.1 fun hf => hnot (mem_closure_iff_frequently.2 hf))
    filter_upwards [(ch.tendsto_symm (mem_chart_source _ q)).eventually hev] with z hz
    show equatorFun D (ch.symm (ch q)) ≤ equatorFun D (ch.symm z)
    rw [ch.left_inv (mem_chart_source _ q), h]
    exact not_lt.1 hz
  refine ⟨hclos ▸ hsplit.isSmoothHandlebody_fst, ?_⟩
  have he : {q | 0 ≤ equatorFun D q} = {q | equatorFun D q < 0}ᶜ := by ext q; simp
  exact he ▸ hsplit.isSmoothHandlebody_snd

end HandleCalculus.Trisect

end
