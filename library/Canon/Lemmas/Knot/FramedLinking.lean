/-
The linking integral of a framed link with its push-off along the field.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.NormalBand

/-!
# The linking integral of a framed link with its push-off

A component of a framed link in `ℝ³` and its push-off by a small amount `ε` along the field are
two disjoint closed curves, and their Gauss linking integral (`4π` times the self-linking number
of the framing) does not change along an isotopy of framed links.  This distinguishes framings on
one and the same knot: the plane circle with a field that makes one full turn around it is not
isotopic, as a framed knot, to the plane circle with a horizontal field.

## Main definitions and results

* `Knot.FramedLink.pushoff`: the push-off of a component along the field.
* `Knot.FramedLink.IsotopicB.exists_pos_forall_linkingIntegral_pushoff_eq`: isotopic framed links
  have the same linking integrals of components with their small push-offs.
* `Knot.FramedLink.linkingIntegral_pushoff_eq_zero_of_flat`: a horizontal field on a link in a
  horizontal plane gives linking integral `0`.
* `Knot.twistedUnknot`, `Knot.linkingIntegral_pushoff_twistedUnknot_neg`: the plane circle with a
  field that turns once around it, and the sign of its linking integral.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace FramedLink

variable {n : ℕ}

/-- The push-off of the `i`-th component of a framed link by `ε` along its field: the curve
`t ↦ L i t + ε • L.framing i t`. -/
def pushoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : FramedLink F n) (i : Fin n)
    (ε : ℝ) (t : ℝ) : F :=
  L.toFun i t + ε • L.framing i t

/-- **The linking integral with the push-off is an invariant of framed isotopy.**  If two framed
links in `ℝ³` are isotopic as framed links, then for all small `ε > 0` the Gauss linking integral
of a component with its push-off by `ε` along the field is the same for both. -/
theorem IsotopicB.exists_pos_forall_linkingIntegral_pushoff_eq
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) (K.pushoff i ε) =
        linkingIntegral (K'.toFun i) (K'.pushoff i ε) := by
  obtain ⟨G, hG1, hG2, rfl, rfl⟩ := h
  have hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).toFun i p.2 := fun i =>
    (hG1 i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).framing i p.2 := fun i =>
    (hG2 i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₀, hε₀, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u i => (G u).toFun i) (v := fun u i => (G u).framing i) Real.two_pi_pos hc hv
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing i)
    (fun u _ i j s t h => (G u).toLink.injective h)
    (fun u _ i t => (LinearIndependent.pair_iff' ((G u).toLink.deriv_ne_zero i t)).2
      fun a h => (G u).not_tangent i t a h.symm)
  refine ⟨ε₀, hε₀, fun ε hε hεle i => ?_⟩
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => (G (Real.smoothTransition p.1)).toFun i p.2 :=
    ((hG1 i).comp hsm).of_le ENat.LEInfty.out
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => (G (Real.smoothTransition p.1)).toFun i p.2 +
      ε • (G (Real.smoothTransition p.1)).framing i p.2 :=
    (((hG1 i).comp hsm).add (((hG2 i).comp hsm).const_smul ε)).of_le ENat.LEInfty.out
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => (G (Real.smoothTransition u)).toFun i s)
    (g₂ := fun u t => (G (Real.smoothTransition u)).toFun i t +
      ε • (G (Real.smoothTransition u)).framing i t) h1 h2
    (fun u => (G _).toLink.periodic i)
    (fun u t => by
      show (G _).toFun i (t + 2 * Real.pi) + ε • (G _).framing i (t + 2 * Real.pi) = _
      rw [(G _).toLink.periodic i t, (G _).periodic_framing i t])
    (fun u s t heq => by
      have h0 := (hband _ (hσ u)).1 i i s t 0 ε (by simpa using hε₀.le)
        (by rw [abs_of_pos hε]; exact hεle) (by simpa using heq)
      exact hε.ne' h0.2.1.symm) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at key
  exact key

/-- A link in a horizontal plane with a horizontal field has linking integral `0` with its
push-offs: the two curves are coplanar. -/
theorem linkingIntegral_pushoff_eq_zero_of_flat (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (hK : ∀ t, K.toFun i t 2 = 0) (hv : ∀ t, K.framing i t 2 = 0) (ε : ℝ) :
    linkingIntegral (K.toFun i) (K.pushoff i ε) = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0) (fun s => by simpa [coords3_apply] using hK s)
    (fun t => by simp [coords3_apply, pushoff, hK t, hv t])

end FramedLink

/-! ### The plane circle with a field that turns once around it -/

/-- The unknot with the field `t ↦ (cos t cos t, cos t sin t, sin t)`: the unit vector that points
away from the centre at the parameter `0`, and turns once around the circle, in the plane spanned by
the radial and the vertical directions, while the point goes once along it. -/
def twistedUnknot : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := unknot
  framing _ t := !₂[Real.cos t * Real.cos t, Real.cos t * Real.sin t, Real.sin t]
  contDiff_framing' _ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact Real.contDiff_cos.mul Real.contDiff_cos
    · exact Real.contDiff_cos.mul Real.contDiff_sin
    · exact Real.contDiff_sin
  periodic_framing' _ t := by simp
  not_tangent' i t c := by
    have hd : deriv (unknot.toFun i) t = !₂[-Real.sin t, Real.cos t, 0] :=
      (hasDerivAt_unknotCurve t).deriv
    rw [hd]
    intro h
    have e0 : Real.cos t * Real.cos t = c * -Real.sin t := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
    have e2 : Real.sin t = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
    have := Real.sin_sq_add_cos_sq t
    rw [e2] at this e0
    nlinarith

@[simp] theorem twistedUnknot_toLink : twistedUnknot.toLink = unknot := rfl

/-- The field of the twisted unknot. -/
theorem twistedUnknot_framing (i : Fin 1) (t : ℝ) : twistedUnknot.framing i t =
    !₂[Real.cos t * Real.cos t, Real.cos t * Real.sin t, Real.sin t] := rfl

/-- The push-offs of the twisted unknot are the curves `twistedCurve ε`. -/
theorem pushoff_twistedUnknot (i : Fin 1) (ε : ℝ) :
    twistedUnknot.pushoff i ε = twistedCurve ε := by
  funext t
  show unknotCurve t + ε • (!₂[Real.cos t * Real.cos t, Real.cos t * Real.sin t, Real.sin t] :
    EuclideanSpace ℝ (Fin 3)) = twistedCurve ε t
  ext k
  fin_cases k
  · simp [unknotCurve, twistedCurve]
    ring
  · simp [unknotCurve, twistedCurve]
    ring
  · simp [unknotCurve, twistedCurve]

/-- The twisted unknot has negative linking integral with its push-off by `ε`, `0 < ε ≤ 1`. -/
theorem linkingIntegral_pushoff_twistedUnknot_neg (i : Fin 1) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    linkingIntegral (twistedUnknot.toFun i) (twistedUnknot.pushoff i ε) < 0 := by
  rw [pushoff_twistedUnknot]
  exact linkingIntegral_unknotCurve_twistedCurve_neg h0 h1

/-- **A framing that is not the flat one.**  The twisted unknot is not isotopic, as a framed knot,
to any framed knot in the plane `z = 0` with a horizontal field. -/
theorem not_isotopic_twistedUnknot_of_flat (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ t, K.toFun 0 t 2 = 0) (hv : ∀ t, K.framing 0 t 2 = 0) :
    ¬ twistedUnknot.IsotopicB K := by
  intro h
  obtain ⟨ε₀, hε₀, hε⟩ := h.exists_pos_forall_linkingIntegral_pushoff_eq
  have h1 := hε (min ε₀ 1) (lt_min hε₀ one_pos) (min_le_left _ _) 0
  rw [K.linkingIntegral_pushoff_eq_zero_of_flat 0 hK hv] at h1
  exact (linkingIntegral_pushoff_twistedUnknot_neg 0 (lt_min hε₀ one_pos) (min_le_right _ _)).ne h1

end Knot
