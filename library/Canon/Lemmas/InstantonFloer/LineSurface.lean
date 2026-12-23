/-
The flat strip over a line of `ℝ³` in `ℝ³ × ℝ`, seen in `ℝ × S³`.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Knot.Cobordism
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.Knot.Stereographic

/-!
# The surface over the first axis

The plane `{(x, t) : x₁ = x₂ = 0}` of `ℝ³ × ℝ`, oriented as the cylinder over the first axis run
backwards, is mapped by inverse stereographic projection to the cylinder over a great circle of the
3-sphere, whose velocity is a positive multiple of `q u₂`.

## Main results

* `SingularInstanton.isPositiveChart_lineSurface`: the standard chart of the plane is positive.
* `SingularInstanton.exists_velocities_lineSurface`: the velocities in the frame of `ℝ × S³` of
  every positive parametrization of the plane.
-/

open scoped Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

/-- The point `(2s, 0, 0, s² - 1) / (s² + 1)` of the great circle of the first axis. -/
def lineCircle (s : ℝ) : ℍ[ℝ] :=
  (2 * s / (s ^ 2 + 1)) • (1 : ℍ[ℝ]) + ((s ^ 2 - 1) / (s ^ 2 + 1)) • imUnit 2

/-- The point `s e₀` of the first axis goes to the point `lineCircle s` of the 3-sphere. -/
theorem toQuaternion_stereoInv_single (s : ℝ) :
    toQuaternion (Knot.stereoInv (s • EuclideanSpace.single 0 1)) = lineCircle s := by
  rw [Knot.stereoInv_apply]
  have hn : ‖s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = s ^ 2 := by
    rw [norm_smul]
    simp
  rw [hn]
  obtain ⟨e0, e1, e2, e3⟩ : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧
      (imUnit 2).imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [toQuaternion, lineCircle, e0, e1, e2, e3]

/-- The great circle of the first axis moves with a positive multiple of `q u₂`. -/
theorem hasDerivAt_lineCircle (s : ℝ) :
    HasDerivAt lineCircle ((2 / (s ^ 2 + 1)) • (lineCircle s * imUnit 2)) s := by
  have hd : (s ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have h₁ : HasDerivAt (fun s : ℝ => 2 * s / (s ^ 2 + 1))
      ((2 * (s ^ 2 + 1) - 2 * s * (2 * s)) / (s ^ 2 + 1) ^ 2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).fun_div ((hasDerivAt_pow 2 s).add_const 1) hd
  have h₂ : HasDerivAt (fun s : ℝ => (s ^ 2 - 1) / (s ^ 2 + 1))
      ((2 * s * (s ^ 2 + 1) - (s ^ 2 - 1) * (2 * s)) / (s ^ 2 + 1) ^ 2) s := by
    simpa using ((hasDerivAt_pow 2 s).sub_const 1).fun_div ((hasDerivAt_pow 2 s).add_const 1) hd
  have h := (h₁.smul_const (1 : ℍ[ℝ])).fun_add (h₂.smul_const (imUnit 2))
  refine h.congr_deriv ?_
  have e : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨e0, e1, e2, e3⟩ := e
  ext <;> simp [lineCircle, e0, e1, e2, e3] <;> field_simp <;> ring

/-- The plane `x₁ = x₂ = 0` of `ℝ³ × ℝ`. -/
def lineSurface : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | p.1 1 = 0 ∧ p.1 2 = 0}

/-- The coframe of the cylinder over the first axis run backwards. -/
def lineCoframe : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  fun _ => Knot.collarCoframe (-EuclideanSpace.single 0 1)

/-- The exterior product of the coframe on two vectors. -/
theorem wedge_lineCoframe (p u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    Knot.wedge (lineCoframe p) u w = u.2 * w.1 0 - u.1 0 * w.2 := by
  simp [Knot.wedge, lineCoframe, Knot.collarCoframe, EuclideanSpace.inner_single_left]
  ring

/-- The pair (height, first coordinate) is a positive chart of the plane. -/
theorem isPositiveChart_lineSurface :
    Knot.IsPositiveChart lineSurface lineCoframe Set.univ
      fun b : ℝ × ℝ => (b.2 • EuclideanSpace.single 0 1, b.1) := by
  refine ⟨isOpen_univ, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_snd.smul contDiff_const).prodMk contDiff_fst).contDiffOn
  · intro a _ b _ h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0) h
    exact Prod.ext (congrArg Prod.snd h) (by simpa using h2)
  · intro V hV hVo
    refine ⟨(fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.2, p.1 0)) ⁻¹' V,
      hVo.preimage (by fun_prop), ?_⟩
    ext p
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨by simp [lineSurface], by simpa using hb⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨(p.2, p.1 0), hp, Prod.ext ?_ rfl⟩
      ext k
      fin_cases k <;> simp [h1, h2]
  · intro a _
    have h : HasFDerivAt (fun b : ℝ × ℝ => (b.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), b.1))
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) a :=
      (hasFDerivAt_snd.smul_const _).prodMk hasFDerivAt_fst
    rw [h.fderiv, wedge_lineCoframe]
    simp

/-- The velocities of a positive parametrization of the plane, seen in the frame of `ℝ × S³`. -/
theorem exists_velocities_lineSurface {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (h : Knot.IsPositiveChart lineSurface lineCoframe V φ) {a : ℝ × ℝ} (ha : a ∈ V) :
    let Ψ : ℝ × ℝ → ℝ × ℍ[ℝ] × ℂ := fun b => ((φ b).2, toQuaternion (Knot.stereoInv (φ b).1), 0)
    let u := fderiv ℝ φ a (1, 0)
    let w := fderiv ℝ φ a (0, 1)
    0 < u.2 * w.1 0 - u.1 0 * w.2 ∧ ∃ k : ℝ, 0 < k ∧ ∀ r s : ℝ,
      fderiv ℝ Ψ a (r, s) = liftVector (Ψ a).2.1
        ![r * u.2 + s * w.2, 0, 0, k * (r * u.1 0 + s * w.1 0)] 0 := by
  intro Ψ u w
  obtain ⟨hVo, hd, -, himg, hpos⟩ := h
  obtain ⟨U, -, hU⟩ := himg V subset_rfl hVo
  have hmem : ∀ b ∈ V, φ b ∈ lineSurface := fun b hb =>
    (hU.subset (Set.mem_image_of_mem φ hb)).1
  refine ⟨by simpa [wedge_lineCoframe] using hpos a ha, 2 / ((φ a).1 0 ^ 2 + 1),
    by positivity, fun r s => ?_⟩
  have hφ : DifferentiableAt ℝ φ a :=
    (hd.contDiffAt (hVo.mem_nhds ha)).differentiableAt (by simp)
  have hT : HasFDerivAt (fun b => (φ b).2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ φ a)) a :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp a hφ.hasFDerivAt
  have hG : HasFDerivAt (fun b => (φ b).1 0)
      (((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp
        (fderiv ℝ φ a)) a :=
    ((EuclideanSpace.proj 0).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp a hφ.hasFDerivAt
  have hQ := (hasDerivAt_lineCircle ((φ a).1 0)).hasFDerivAt.comp a hG
  have heq : ∀ b ∈ V, toQuaternion (Knot.stereoInv (φ b).1) = lineCircle ((φ b).1 0) := by
    intro b hb
    rw [← toQuaternion_stereoInv_single]
    congr 3
    ext k
    fin_cases k <;> simp [(hmem b hb).1, (hmem b hb).2]
  have hQ' : HasFDerivAt (fun b => toQuaternion (Knot.stereoInv (φ b).1)) _ a :=
    hQ.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hVo.mem_nhds ha) heq)
  have hΨ : HasFDerivAt Ψ _ a := hT.prodMk (hQ'.prodMk (hasFDerivAt_const (0 : ℂ) a))
  have hrs : ((r, s) : ℝ × ℝ) = r • ((1 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hΨ.fderiv, hrs, map_add, map_smul, map_smul]
  simp [liftVector, Fin.sum_univ_three, Ψ, heq a ha, u, w]
  module

end SingularInstanton
