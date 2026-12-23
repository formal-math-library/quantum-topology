/-
The product of a torus with the circle, with any odd bundle, is odd on a torus of orbits.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Split
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ThreeTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.GenericLevel
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Products of a torus with the circle

The product of a torus with the circle has coordinates on three circles, the third of which is that
of the surface.  If the bundle is even on the fibres of the first coordinate, then it is odd on
those of its quotient by the third, and these are tori of orbits of another rotation.

## Main results

* `InstantonKnot.Marked.isTwistedProduct_of_isOdd`: coordinates on three circles, one of them odd.
* `InstantonKnot.Marked.IsProductOf.isTwistedProduct`: products of genus one are twisted.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

namespace Marked

variable {A : Marked}
  (G : ((Circle × Circle) × Circle) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod (𝓡 1), 𝓡 3⟯ A.Y)

/-- The first coordinate, turned by `z`. -/
private theorem contMDiff_turn (z : Circle) :
    ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => z * (G.symm y).1.1 :=
  contMDiff_const.mul (contMDiff_fst.comp (contMDiff_fst.comp G.symm.contMDiff))

/-- The fibres of the first coordinate are regular. -/
private theorem mfderiv_turn_ne_zero {z : Circle} {y : A.Y}
    (hy : ((z * (G.symm y).1.1 : Circle) : ℂ) = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => ((z * (G.symm y).1.1 : Circle) : ℂ)) y ≠ 0 := fun h0 => by
  let γ : ℝ → A.Y := fun t => G ((Circle.exp t * (G.symm y).1.1, (G.symm y).1.2), (G.symm y).2)
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ := G.contMDiff.comp
    (((contMDiff_circleExp.mul contMDiff_const).prodMk contMDiff_const).prodMk contMDiff_const)
  have hγ0 : γ 0 = y := by simp [γ]
  have h1 (t) : (z * (G.symm (γ t)).1.1 : Circle) = Circle.exp t := by
    have h2 : z * (G.symm y).1.1 = 1 := Circle.ext hy
    simp only [γ, G.symm_apply_apply]
    rw [mul_left_comm, h2, mul_one]
  have h2 := ((isCircleMap_coe (contMDiff_turn G z)).contMDiff.mdifferentiable (by simp)
    (γ 0)).hasMFDerivAt.comp (0 : ℝ) (hγ.mdifferentiable (by simp) 0).hasMFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have h4 : (fun y => ((z * (G.symm y).1.1 : Circle) : ℂ)) ∘ γ = fun t : ℝ =>
      Complex.exp (t * Complex.I) := funext fun t => congrArg ((↑) : Circle → ℂ) (h1 t)
  rw [h4, hγ0, h0] at h2
  have h5 : HasFDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) (0 : ℝ →L[ℝ] ℂ) 0 :=
    h2.hasFDerivAt
  exact Complex.I_ne_zero (h3.unique h5.hasDerivAt)

/-- The fibres of the first coordinate are tori. -/
private theorem isOfType_turn (z : Circle) :
    Surface.IsOfType {y | ((z * (G.symm y).1.1 : Circle) : ℂ) = 1} 1 0 0 := by
  have h (y : {y | ((z * (G.symm y).1.1 : Circle) : ℂ) = 1}) : z⁻¹ = (G.symm y).1.1 :=
    inv_eq_of_mul_eq_one_right (Circle.ext y.2)
  have h1 (p : Circle × Circle) :
      G ((z⁻¹, p.1), p.2) ∈ {y | ((z * (G.symm y).1.1 : Circle) : ℂ) = 1} := by
    rw [mem_ofPred_eq, G.symm_apply_apply, mul_inv_cancel]
    rfl
  have h2 := G.symm.continuous
  refine Surface.isOfType_torus.of_homeomorph
    { toFun := fun p => ⟨_, h1 p⟩
      invFun := fun y => ((G.symm y).1.2, (G.symm y).2)
      left_inv := fun p => by simp only [G.symm_apply_apply]
      right_inv := fun y => Subtype.ext ?_
      continuous_toFun := (G.continuous.comp (by fun_prop)).subtype_mk _
      continuous_invFun := by fun_prop }
  simp only [h y]
  exact G.apply_symm_apply y

/-- **Coordinates on three circles** make a manifold a twisted product if the third is that of the
surface and the bundle is odd on the fibres of the first. -/
theorem isTwistedProduct_of_isOdd (hA : IsOddSurface A.curve A.surface 1)
    (hG : ∀ p, A.surface (G p) = p.2) (h : IsOdd A.curve fun y => ((G.symm y).1.1 : ℂ)) :
    A.IsTwistedProduct 1 := by
  obtain ⟨n, c, m, hc, hm, hodd⟩ := h
  obtain ⟨α, -, hα⟩ := hc.exists_isTransverseCurve
    (isCircleMap_coe (contMDiff_fst.comp (contMDiff_fst.comp G.symm.contMDiff))) one_pos
  set z := Circle.exp (-α) with hz
  have hzα : Complex.exp (-α * Complex.I) = z := by rw [Circle.coe_exp, Complex.ofReal_neg]
  rw [hzα] at hα
  have hs (y) : A.surface y = (G.symm y).2 := by rw [← hG, G.apply_symm_apply]
  refine ⟨hA, fun b y => G ((G.symm y).1, b * (G.symm y).2), ?_,
    fun y => (z * (G.symm y).1.1 : Circle), ⟨isCircleMap_coe (contMDiff_turn G z),
      fun y => mfderiv_turn_ne_zero G, isOfType_turn G z, hα, ?_⟩,
    fun b y => (congrArg (fun p : (Circle × Circle) × Circle => ((z * p.1.1 : Circle) : ℂ))
      (G.symm_apply_apply ((G.symm y).1, b * (G.symm y).2)) :)⟩
  · refine ⟨⟨fun _ => mapsTo_univ _ _, fun y _ => ?_, fun b c y _ => ?_, fun b y _ h => ?_,
      ContMDiff.contMDiffOn ?_⟩, fun b y => ?_⟩
    · rw [one_mul]
      exact G.apply_symm_apply y
    · rw [G.symm_apply_apply, mul_assoc]
    · exact mul_eq_right.1 (congrArg Prod.snd
        ((G.symm_apply_apply _).symm.trans (congrArg G.symm h)))
    · have h1 := G.symm.contMDiff.comp (contMDiff_snd (I := 𝓡 1) (M := Circle))
      exact G.contMDiff.comp ((contMDiff_fst.comp h1).prodMk
        (contMDiff_fst.mul (contMDiff_snd.comp h1)))
    · rw [hG, hs]
      rfl
  · have h2 (k) : HasDegree (fun _ => (z : ℂ)) (fun t => c k (Circle.exp (2 * Real.pi * t))) 0 :=
      ⟨fun _ => -α / (2 * Real.pi), continuous_const, fun _ => by simp, fun _ => by
        rw [← hzα]
        push_cast
        field_simp⟩
    refine (hc.odd_ncard_iff (isCircleMap_coe (contMDiff_turn G z)) hα
      fun k => (h2 k).mul (hm k)).2 ?_
    simpa using hodd

/-- **The products of a torus with the circle are twisted**, for some rotation. -/
theorem IsProductOf.isTwistedProduct (hA : A.IsProductOf 1) : A.IsTwistedProduct 1 := by
  obtain ⟨hA, act, hact⟩ := hA
  obtain ⟨S, _, _, _, _, _, _, o, F, ⟨e⟩, hF, -, -⟩ :=
    hact.exists_diffeomorph (isConnected_iff_connectedSpace.2 hA.isOfType.connectedSpace)
  obtain ⟨ψ, -⟩ := Surface.exists_diffeomorph_of_isOfType (Manifold.FlatTorus.orientation 2) o
    (Surface.isOfType_torus.of_homeomorph Manifold.FlatTorus.circleProd.toHomeomorph.symm)
    (hA.isOfType.of_homeomorph e.symm)
  let G := ((Manifold.FlatTorus.circleProd.symm.trans ψ).prodCongr
    (Diffeomorph.refl (𝓡 1) Circle ∞)).trans F
  have hG (p) : A.surface (G p) = p.2 := hF _
  obtain ⟨n, c, h1, h2, h3, h4⟩ := hA.isTransverseCurve
  have hc : IsCircles A.curve c := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
  have hx (G : ((Circle × Circle) × Circle) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod (𝓡 1), 𝓡 3⟯ A.Y) :
      IsCircleMap fun y => ((G.symm y).1.1 : ℂ) :=
    isCircleMap_coe (contMDiff_fst.comp (contMDiff_fst.comp G.symm.contMDiff))
  choose m hm using fun k => exists_hasDegree_circle (hx G) (c k)
  by_cases hodd : Odd (∑ k, m k)
  · exact isTwistedProduct_of_isOdd G hA hG ⟨n, c, m, hc, hm, hodd⟩
  let K : ((Circle × Circle) × Circle) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod (𝓡 1),
      ((𝓡 1).prod (𝓡 1)).prod (𝓡 1)⟯ ((Circle × Circle) × Circle) :=
    { toFun := fun p => ((p.1.1 * p.2, p.1.2), p.2)
      invFun := fun p => ((p.1.1 * p.2⁻¹, p.1.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := (((contMDiff_fst.comp contMDiff_fst).mul contMDiff_snd).prodMk
        (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd
      contMDiff_invFun := (((contMDiff_fst.comp contMDiff_fst).mul
        ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd }
  choose r hr using fun k => exists_hasDegree_circle (hx (K.trans G)) (c k)
  choose q hq using fun k => exists_hasDegree_circle hA.toIsCircleMap (c k)
  have h5 (k) : m k = r k + q k := (hm k).unique <| by
    have h7 (y) : ((G.symm y).1.1 : ℂ) = ((K.trans G).symm y).1.1 * A.surface y := by
      have h8 : A.surface y = (G.symm y).2 := (congrArg _ (G.apply_symm_apply y).symm).trans (hG _)
      have h9 : (G.symm y).1.1 = ((K.trans G).symm y).1.1 * (G.symm y).2 :=
        (inv_mul_cancel_right _ _).symm
      rw [h8, ← Circle.coe_mul, ← h9]
    simpa only [h7] using (hr k).mul (hq k)
  have h6 := (hc.odd_ncard_iff hA.toIsCircleMap hA.isTransverseCurve hq).1 hA.odd_ncard
  refine isTwistedProduct_of_isOdd (K.trans G) hA (fun p => hG _) ⟨n, c, r, hc, hr, ?_⟩
  simp only [h5, Finset.sum_add_distrib] at hodd
  grind

end Marked

end FurtherProofs.InstantonKnot
