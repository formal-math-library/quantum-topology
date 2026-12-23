/-
The first Kirby move by a curl put beside a link of Euclidean 3-space.
-/
import Canon.Kirby.BlowUp
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.Diagram.ConsKnot
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A curl beside a link

The curl `t ↦ (cos t, sin 2t, sin t)` and its mirror image bound the embedded discs
`w ↦ (re w, 2 re w · im w, ± im w)`.  Every link of `ℝ³` lies on one side of a plane
`x = c`; a curl moved far enough in the direction of the first coordinate lies on the other
side with its disc, so that the link together with the moved curl, with framing `1`, or with
its mirror image, with framing `-1`, arises from the link by the first Kirby move.

* `Kirby.curlDisc`: the discs.
* `Kirby.isSplitUnknot_consKnot`: a knot that bounds a disc which, moved, misses a link is an
  unknotted and unlinked component of the link formed by the moved knot and the link.
* `Kirby.exists_isBlowUp_curl`: the vectors by which the curl can be moved.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kirby

open Real

/-! ### The discs -/

/-- The disc `w ↦ (re w, 2 re w · im w, ε im w)`, whose boundary circle is the curl
`t ↦ (cos t, sin 2t, ε sin t)`. -/
def curlDisc (ε : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[w.re, 2 * w.re * w.im, ε * w.im]

/-- The disc of the curl is a smooth map. -/
theorem contDiff_curlDisc (ε : ℝ) : ContDiff ℝ ∞ (curlDisc ε) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact (contDiff_const.mul Complex.reCLM.contDiff).mul Complex.imCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff

/-- The linear map `(x, y, z) ↦ x + ε⁻¹ z i`, a left inverse of the disc of the curl. -/
def curlDiscInv (ε : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (ε⁻¹ • EuclideanSpace.proj (2 : Fin 3)).smulRight Complex.I

/-- The map `Kirby.curlDiscInv` is a left inverse of the disc of the curl. -/
theorem curlDiscInv_curlDisc {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    curlDiscInv ε (curlDisc ε w) = w := by
  apply Complex.ext
  · simp [curlDiscInv, curlDisc]
  · simp [curlDiscInv, curlDisc, hε]

/-- The disc of the curl is an injective map. -/
theorem curlDisc_injective {ε : ℝ} (hε : ε ≠ 0) : Function.Injective (curlDisc ε) :=
  Function.LeftInverse.injective (curlDiscInv_curlDisc hε)

/-- The differential of the disc of the curl is injective at every point. -/
theorem fderiv_curlDisc_injective {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    Function.Injective (fderiv ℝ (curlDisc ε) w) := by
  have h1 : HasFDerivAt (curlDiscInv ε ∘ curlDisc ε)
      ((curlDiscInv ε).comp (fderiv ℝ (curlDisc ε) w)) w :=
    (curlDiscInv ε).hasFDerivAt.comp w
      ((contDiff_curlDisc ε).differentiable (by simp) w).hasFDerivAt
  rw [show curlDiscInv ε ∘ curlDisc ε = id from funext (curlDiscInv_curlDisc hε)] at h1
  have h3 := h1.unique (hasFDerivAt_id w)
  have hx : ∀ x, curlDiscInv ε (fderiv ℝ (curlDisc ε) w x) = x := fun x =>
    congrArg (fun L : ℂ →L[ℝ] ℂ => L x) h3
  intro x y hxy
  rw [← hx x, ← hx y, hxy]

/-- The boundary circle of the disc of the curl. -/
theorem curlDisc_exp (ε t : ℝ) :
    curlDisc ε (Complex.exp (t * Complex.I)) = !₂[cos t, sin (2 * t), ε * sin t] := by
  rw [curlDisc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_two_mul]
  congr 2
  ext i
  fin_cases i <;> simp
  ring

/-! ### Unknotted and unlinked new components -/

section ConsKnot

variable {n : ℕ} {J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {a : EuclideanSpace ℝ (Fin 3)} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {h3 : ∀ i s t, J 0 s + a ≠ K i t}

/-- A knot that bounds an embedded disc which, moved by the vector `a`, misses the link `K` is
an unknotted and unlinked component of the link formed by the moved knot and `K`. -/
theorem isSplitUnknot_consKnot {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (hinj : Set.InjOn d (Metric.closedBall 0 1))
    (hder : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ d w))
    (hb : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = J 0 t)
    (hmiss : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∀ i t, d w + a ≠ K i t) :
    IsSplitUnknot (J.consKnot a K h3) 0 := by
  refine ⟨fun w => d w + a, (hd.add contDiff_const).contMDiff,
    fun x hx y hy hxy => hinj hx hy (add_right_cancel hxy), fun w hw => ?_, fun t => ?_,
    fun j hj t => ?_⟩
  · rw [mfderiv_eq_fderiv, fderiv_add_const]
    exact hder w hw
  · rw [Knot.Link.consKnot_zero]
    show d (Complex.exp (t * Complex.I)) + a = J 0 t + a
    rw [hb]
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    rw [Knot.Link.consKnot_succ]
    rintro ⟨w, hw, hwt⟩
    exact hmiss w hw i t hwt

/-- The link `K` with a new unknotted and unlinked component of framing `1` or `-1` arises from
`K` by the first Kirby move, whatever the framings of the components of `K`. -/
theorem isBlowUp_consKnot (hsplit : IsSplitUnknot (J.consKnot a K h3) 0) (f : Fin n → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    IsBlowUp (⟨K, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      ⟨J.consKnot a K h3, Fin.cons ε f⟩ :=
  ⟨0, Fin.succEmb n, by rw [Fin.coe_succEmb, Fin.range_succ], Knot.Link.sublink_consKnot J a K h3,
    fun i => Fin.cons_succ (α := fun _ => ℤ) ε f i, hε, hsplit⟩

end ConsKnot

/-! ### The curl beside a link -/

/-- Every link of `ℝ³` lies on one side of a plane `x = c`. -/
theorem exists_apply_zero_lt {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ c : ℝ, ∀ i t, K i t 0 < c := by
  have hb : ∀ i, ∃ M : ℝ, ∀ t, K i t 0 ≤ M := fun i => by
    have hper : Function.Periodic (fun t => K i t 0) (2 * π) := fun t => by
      simp only [K.periodic i t]
    have hcont : Continuous fun t => K i t 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (K.contDiff i).continuous
    obtain ⟨M, hM⟩ :=
      (Function.Periodic.compact_of_continuous hper (by positivity) hcont).bddAbove
    exact ⟨M, fun t => hM (Set.mem_range_self t)⟩
  choose M hM using hb
  refine ⟨∑ i, |M i| + 1, fun i t => ?_⟩
  have h1 : |M i| ≤ ∑ j, |M j| :=
    Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [hM i t, le_abs_self (M i)]

/-- **The first Kirby move by a curl.**  For a link `K` of `ℝ³` with vertical projection `D`
there is a vector `a` such that the curl and its mirror image, moved by `a`, do not meet `K`,
their vertical projections do not meet `D`, and `K` together with the moved curl, with framing
`1`, or with its moved mirror image, with framing `-1`, arises from `K` by the first Kirby
move, whatever the framings of the components of `K`. -/
theorem exists_isBlowUp_curl {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf K) :
    ∃ a : EuclideanSpace ℝ (Fin 3),
      (∀ i s t, Knot.curlDiagram 0 s + Diagram.vertProj a ≠ D i t) ∧
      ∃ (h3 : ∀ i s t, Knot.curl 0 s + a ≠ K i t)
        (h3' : ∀ i s t, Knot.curl.mirror 0 s + a ≠ K i t),
        (∀ f : Fin n → ℤ,
          IsBlowUp (⟨K, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
            ⟨Knot.curl.consKnot a K h3, Fin.cons 1 f⟩) ∧
        ∀ f : Fin n → ℤ,
          IsBlowUp (⟨K, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
            ⟨Knot.curl.mirror.consKnot a K h3', Fin.cons (-1) f⟩ := by
  obtain ⟨c, hc⟩ := exists_apply_zero_lt K
  -- the discs, moved by `(c + 1, 0, 0)`, lie in the half-space `x ≥ c`
  have hdisc : ∀ (ε : ℝ) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) 1 → ∀ i t,
      curlDisc ε w + !₂[c + 1, 0, 0] ≠ K i t := by
    intro ε w hw i t heq
    have h0 := congrFun (congrArg (⇑) heq) 0
    simp [curlDisc] at h0
    have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (by simpa using hw)
    linarith [hc i t, neg_abs_le w.re]
  have hcurl : ∀ t : ℝ, curlDisc 1 (Complex.exp (t * Complex.I)) = Knot.curl 0 t := fun t => by
    rw [curlDisc_exp, one_mul]
    rfl
  have hmirror : ∀ t : ℝ, curlDisc (-1) (Complex.exp (t * Complex.I)) = Knot.curl.mirror 0 t :=
    fun t => by
      rw [curlDisc_exp]
      show _ = Knot.mirrorMap (Knot.curlCurve t)
      rw [Knot.mirrorMap_apply]
      ext i
      fin_cases i <;> simp [Knot.curlCurve]
  have h3 : ∀ i s t, Knot.curl 0 s + !₂[c + 1, 0, 0] ≠ K i t := fun i s t => by
    rw [← hcurl s]
    exact hdisc 1 _ (by simp [Complex.norm_exp_ofReal_mul_I]) i t
  have h3' : ∀ i s t, Knot.curl.mirror 0 s + !₂[c + 1, 0, 0] ≠ K i t := fun i s t => by
    rw [← hmirror s]
    exact hdisc (-1) _ (by simp [Complex.norm_exp_ofReal_mul_I]) i t
  refine ⟨!₂[c + 1, 0, 0], fun i s t heq => ?_, h3, h3', fun f => ?_, fun f => ?_⟩
  · rw [hD.1 i t, show Knot.curlDiagram 0 s = !₂[cos s, sin (2 * s)] from Knot.vertProj_curl 0 s]
      at heq
    have h0 := congrFun (congrArg (⇑) heq) 0
    simp [Diagram.vertProj] at h0
    linarith [hc i t, neg_one_le_cos s]
  · exact isBlowUp_consKnot (isSplitUnknot_consKnot (contDiff_curlDisc 1)
      (curlDisc_injective one_ne_zero).injOn (fun w _ => fderiv_curlDisc_injective one_ne_zero w)
      hcurl (hdisc 1)) f (Or.inl rfl)
  · exact isBlowUp_consKnot (isSplitUnknot_consKnot (contDiff_curlDisc (-1))
      (curlDisc_injective (by norm_num)).injOn
      (fun w _ => fderiv_curlDisc_injective (by norm_num) w) hmirror (hdisc (-1))) f (Or.inr rfl)

end Kirby
