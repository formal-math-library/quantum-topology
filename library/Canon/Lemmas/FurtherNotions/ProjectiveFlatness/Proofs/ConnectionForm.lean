/-
The connection form of a smooth flat section of the projectivised Verlinde bundle.
-/
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.Proofs.SmoothSections

/-!
# The connection form of a flat section

A smooth section of the Verlinde bundle that is covariantly constant in the projectivised bundle is
multiplied by the covariant derivatives with the values of a one-form.  In global coordinates of
Teichmüller space this is a smooth one-form.

## Main results

* `FurtherNotions.ProjectiveFlatness.exists_connectionForm`: the one-form.
-/

open FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherNotions.ProjectiveFlatness

/-- A function with complex values on a coordinate space that is smooth along smooth curves is
smooth. -/
theorem contDiff_of_curves {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (h : ∀ c : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ ∞ c → ContDiff ℝ ∞ (f ∘ c)) :
    ContDiff ℝ ∞ f := by
  have key : ∀ r : ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ fun z => r (f z) := fun r =>
    contDiffOn_univ.1 (LowDimensionalTopology.Boman.contDiffOn_of_curves isOpen_univ fun c hc _ =>
      r.contDiff.comp (h c hc))
  have h3 := (Complex.ofRealCLM.contDiff.comp (key Complex.reCLM)).add
    ((Complex.ofRealCLM.contDiff.comp (key Complex.imCLM)).mul (contDiff_const (c := Complex.I)))
  convert h3 using 1
  funext z
  exact (Complex.re_add_im (f z)).symm

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The velocity of the lift of a curve of the coordinate space is that of the lift of the line
with the velocity of the curve. -/
theorem markingVelocity_lift (C : TeichmullerCoordinates g N) {y : ℝ → EuclideanSpace ℝ (Fin N)}
    {y' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hy : HasDerivAt y y' t) (x : Fin g × Fin 2)
    (i j : Fin 2) : markingVelocity (fun τ => C.lift (y τ)) t x i j =
      fderiv ℝ (fun z => (markedGenerator (C.lift z) x).1 i j) (y t) y' :=
  (((C.contDiff_lift x i j).differentiable (by simp) (y t)).hasFDerivAt.comp_hasDerivAt t hy).deriv

/-- **The connection form of a smooth flat section**: along every path of markings the covariant
derivative of the section is the section times the value of a smooth one-form of the coordinates. -/
theorem exists_connectionForm (hu : Q.IsConnectionForm k u) (C : TeichmullerCoordinates g N)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) (hSf : Q.IsFlatSection k u S) :
    ∃ a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ, ContDiff ℝ ∞ a ∧
      ∀ c, IsSmoothMarkingCurve c → ∀ (t : ℝ) p, HasDerivAt (fun τ => S (c τ) p)
        (u (c t) (markingVelocity c t) (S (c t)) p +
          a (C.coord (c t)) (C.dcoord (c t) (markingVelocity c t)) * S (c t) p) t := by
  set s : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ := fun y => S (C.lift y) with hs
  set U : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ := fun v y =>
    u (C.lift y) (markingVelocity (fun τ : ℝ => C.lift (y + τ • v)) 0) (s y) with hU
  have hc : ∀ {y : ℝ → EuclideanSpace ℝ (Fin N)}, ContDiff ℝ ∞ y →
      IsSmoothMarkingCurve fun τ => C.lift (y τ) := fun hy =>
    ⟨fun _ => C.isTeichmullerPoint_lift _, fun x i j => (C.contDiff_lift x i j).comp hy⟩
  have hsk : ∀ y, s y ∈ Q.smoothSections k := fun y => (hS.1 _ (C.isTeichmullerPoint_lift y)).1
  have hj : ∀ {y : ℝ → EuclideanSpace ℝ (Fin N)}, ContDiff ℝ ∞ y →
      ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × IrrTotal Q => s (y q.1) q.2 := fun hy =>
    (hS.2.2 _ (isSmoothMarkingFamily_const (hc hy))).comp
      (((contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
  have hsp : ∀ p, ContDiff ℝ ∞ fun y => s y p := fun p => contDiff_of_curves fun y hy =>
    contMDiff_iff_contDiff.1 ((hj hy).comp (contMDiff_id.prodMk (contMDiff_const (c := p))))
  have hline : ∀ y v : EuclideanSpace ℝ (Fin N), HasDerivAt (fun τ : ℝ => y + τ • v) v 0 :=
    fun y v => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  -- the operators are linear and smooth
  have hUl : ∀ y p (a b : ℝ) v w, U (a • v + b • w) y p = a * U v y p + b * U w y p := by
    intro y p a b v w
    have h0 : ∀ v : EuclideanSpace ℝ (Fin N), C.lift (y + (0 : ℝ) • v) = C.lift y := by simp
    have h := hu.linear_velocity _ _ _ (C.isSmoothMarkingCurve_line y (a • v + b • w))
      (C.isSmoothMarkingCurve_line y v) (C.isSmoothMarkingCurve_line y w) 0
      ((h0 _).trans (h0 _).symm) ((h0 _).trans (h0 _).symm) a b (by
        funext x
        ext i j
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
          markingVelocity_lift C (hline y _), map_add, map_smul, zero_smul, add_zero]) (s y)
            (hsk y) p
    simpa only [h0] using h
  have hUs : ∀ v p, ContDiff ℝ ∞ fun y => U v y p := fun v p => contDiff_of_curves fun y hy => by
    have h := hu.smooth_velocity (fun τ σ => C.lift (y τ + σ • v))
      (fun τ => C.isSmoothMarkingCurve_line _ _) (fun x i j => (C.contDiff_lift x i j).comp
        ((hy.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))
      (fun τ => s (y τ)) (fun τ => hsk _) (hj hy)
    simpa [Function.comp_def, hU] using
      contMDiff_iff_contDiff.1 (h.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))
  -- the one-form, from the values at a point where the section does not vanish
  have hne : ∀ y, ∃ p, s y p ≠ 0 := fun y =>
    Function.ne_iff.1 (hSf.1 _ (C.isTeichmullerPoint_lift y)).2
  choose P hP using hne
  let A (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℂ :=
    { toFun v := (fderiv ℝ (fun z => s z (P y)) y v - U v y (P y)) / s y (P y)
      map_add' v w := by
        have h := hUl y (P y) 1 1 v w
        simp only [one_smul, Complex.ofReal_one, one_mul] at h
        rw [map_add, h]
        ring
      map_smul' a v := by
        have h := hUl y (P y) a 0 v 0
        simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul] at h
        rw [map_smul, h, RingHom.id_apply, Complex.real_smul, Complex.real_smul]
        ring }
  have hA : ∀ y v p, fderiv ℝ (fun z => s z p) y v = U v y p + A y v * s y p := fun y v p => by
    obtain ⟨b, hb⟩ := hSf.2.2 _ (C.isSmoothMarkingCurve_line y v) 0
    have h1 : ∀ p, fderiv ℝ (fun z => s z p) y v = U v y p + b * s y p := fun p => by
      have h2 := ((hsp p).differentiable (by simp) (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (hline y v)
      simpa only [zero_smul, add_zero] using h2.unique (hb p)
    have h3 : A y v = b := by
      change (fderiv ℝ (fun z => s z (P y)) y v - U v y (P y)) / s y (P y) = b
      rw [h1, add_sub_cancel_left, mul_div_cancel_right₀ _ (hP y)]
    rw [h1, h3]
  refine ⟨fun y => (A y).toContinuousLinearMap, contDiff_clm_apply_iff.2 fun v =>
    contDiff_iff_contDiffAt.2 fun y₀ => ?_, fun c hc' t p => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ (fun z => s z (P y₀)) y v - U v y (P y₀)) *
        (s y (P y₀))⁻¹) y₀ :=
      ((((hsp _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
        (hUs v _)).contDiffAt.mul ((hsp _).contDiffAt.inv (hP y₀))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hsp (P y₀)).continuous.continuousAt.eventually_ne (hP y₀)] with y hy
    change A y v = _
    rw [hA, add_sub_cancel_left, mul_inv_cancel_right₀ hy]
  · have hy := C.hasDerivAt_coord hc' t
    have hcc := hc (C.contDiff_coord hc'.1 hc'.2)
    have h1 := ((hsp p).differentiable (by simp) (C.coord (c t))).hasFDerivAt.comp_hasDerivAt t hy
    have h2 : ∀ τ, S (c τ) = s (C.coord (c τ)) := fun τ =>
      hS.2.1 _ _ (C.same_lift_coord _ (hc'.1 τ))
    have h3 : markingVelocity (fun τ => C.lift (C.coord (c τ))) t = markingVelocity
        (fun τ : ℝ => C.lift (C.coord (c t) + τ • C.dcoord (c t) (markingVelocity c t))) 0 := by
      funext x
      ext i j
      rw [markingVelocity_lift C hy, markingVelocity_lift C (hline _ _), zero_smul, add_zero]
    refine (h1.congr_of_eventuallyEq (.of_forall fun τ => congrFun (h2 τ) p)).congr_deriv ?_
    rw [hA, h2 t, hu.congr_marking _ c hcc hc' (fun τ => C.same_lift_coord _ (hc'.1 τ)) t _
      (hsk _), h3]
    rfl

end FurtherNotions.ProjectiveFlatness

end
