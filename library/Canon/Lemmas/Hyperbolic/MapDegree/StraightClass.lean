/-
The class of a straight tetrahedron over a point of a hyperbolic manifold.
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalDegreeOne
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Orientation
import Canon.Lemmas.Hyperbolic.MapDegree.Preimages
import Canon.Lemmas.FurtherNotions.IdealDegree.EdgeIdealization

/-!
# The class of a straight tetrahedron

Positive definite Hermitian matrices of trace one are the points of hyperbolic space in Klein's
ball, so a straight tetrahedron is an affine map in Klein coordinates. It keeps or reverses the
orientation as the determinant of its vertices is positive or negative. So over a point of a
hyperbolic manifold its class is the sign of this determinant times the number of points that go
there.

## Main results

* `Hyperbolic.carries_conePoint`: the local degree of a straight tetrahedron.
* `Hyperbolic.ofSimplex_projectedSimplex_conePoint`: its class over a point.
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations SingularSubdivision Finsupp
  Module Hyperbolic.SiteCells FurtherNotions.IdealDegree Matrix FiniteTypeFoundations.LocalDegree
open FiniteTypeFoundations.Whitehead (halfCoord carries_halfCoord)

namespace Hyperbolic

/-- The Klein coordinates of a Hermitian matrix of trace one. -/
def kleinVector (x : SiteCells.Space) : E3 := !₂[2 * x.2.2.re, 2 * x.2.2.im, x.1 - x.2.1]

/-- The point on the ray of a matrix of trace one in Klein coordinates. -/
theorem halfCoord_kleinVector {x : SiteCells.Space} (hx : x ∈ future) (h1 : diagonalSum x = 1) :
    kleinVector x ∈ Metric.ball (0 : E3) 1 ∧
      halfCoord (kleinVector x) = (conePoint x).coordinates := by
  have h1' : x.1 = 1 - x.2.1 := eq_sub_of_add_eq h1
  have hs : ∑ j, kleinVector x j ^ 2 = 1 - 4 * quad x := by
    simp [kleinVector, Fin.sum_univ_three, quad, Complex.normSq_apply, h1']
    ring
  have hc := Real.sqrt_pos.2 hx.2
  have ht := (conePoint x).t_pos
  refine ⟨?_, ?_⟩
  · rw [← FiniteTypeFoundations.Whitehead.ball_eq]
    show ∑ j, kleinVector x j ^ 2 < 1
    linarith [hx.2]
  · have e1 : √(quad x) / (conePoint x).t = x.2.1 := (mul_one_div _ _).symm.trans
      (congrArg (fun y => y.2.1) (smul_ofPoint_conePoint hx))
    have e2 : (√(quad x) : ℂ) * ((conePoint x).z / (conePoint x).t) = x.2.2 :=
      congrArg (fun y => y.2.2) (smul_ofPoint_conePoint hx)
    have ht' : (conePoint x).t = √(quad x) / x.2.1 := by
      rw [← e1]
      field_simp
    have hz : (conePoint x).z = x.2.2 / x.2.1 := by
      have h1 : ((conePoint x).t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have h2 : (√(quad x) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [← e2, ← e1]
      push_cast
      field_simp
    have h2 : 1 - kleinVector x 2 = 2 * x.2.1 := by
      simp [kleinVector, h1']
      ring
    have h4 : √(1 - ∑ j, kleinVector x j ^ 2) = 2 * √(quad x) := by
      rw [hs, sub_sub_cancel, show (4 : ℝ) * quad x = 2 ^ 2 * quad x by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ext i
    fin_cases i <;>
      simp [halfCoord, UpperHalfSpace.coordinates, h2, h4, ht', hz, Complex.div_ofReal_re,
        Complex.div_ofReal_im] <;>
      exact mul_div_mul_left _ _ two_ne_zero

/-- The determinant of four matrices of trace one in Klein coordinates. -/
theorem det_kleinVector {w : Fin 4 → SiteCells.Space} (h : ∀ i, diagonalSum (w i) = 1) :
    (Matrix.of fun i j : Fin 3 => kleinVector (w j.succ) i - kleinVector (w 0) i).det =
      8 * spaceFrame.det w := by
  have h' (i) : (w i).1 = 1 - (w i).2.1 := eq_sub_of_add_eq (h i)
  rw [Matrix.det_fin_three, Basis.det_apply, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Fin.sum_univ_four, Matrix.submatrix_apply, Basis.toMatrix_apply,
    spaceFrame, Basis.ofEquivFun_repr_apply, spaceEquiv, Matrix.of_apply, kleinVector]
  simp [Fin.succAbove, h']
  ring

/-- **A straight tetrahedron keeps or reverses the orientation** as the determinant of its vertices
is positive or negative. -/
theorem carries_conePoint {w : Fin 4 → SiteCells.Space} (hw : ∀ i, w i ∈ future)
    (h1 : ∀ i, diagonalSum (w i) = 1) (hdet : spaceFrame.det w ≠ 0) {u : E3}
    (hu : u ∈ openSimplex) :
    Carries stdClass ((SignType.sign (spaceFrame.det w) : ℤ) • stdClass)
      (fun u => (conePoint (∑ i, simplexRetract u i • w i)).coordinates) u := by
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => kleinVector (w j.succ) i - kleinVector (w 0) i with hM
  have hd : M.det = 8 * spaceFrame.det w := det_kleinVector h1
  have ha : Carries stdClass ((SignType.sign M.det : ℤ) • stdClass)
      ((kleinVector (w 0) + ·) ∘ toEuclideanCLM (𝕜 := ℝ) M) u := by
    simpa using carries_comp_degree (carries_toEuclideanCLM M (by simp [hd, hdet]) u) (b := 1)
      (by rw [one_smul]; exact carries_add_left (kleinVector (w 0)) _)
  rw [hd, sign_mul, sign_pos (by norm_num), one_mul] at ha
  have hb (v) (h : v ∈ openSimplex) := simplexRetract_apply fun j => (mem_openSimplex_iff.1 h j).le
  have hfut : ∀ v ∈ openSimplex, ∑ i, simplexRetract v i • w i ∈ future := fun v hv => by
    rw [Fin.sum_univ_succ]
    exact add_mem_future (smul_mem_future (hb v hv 0 ▸ mem_openSimplex_iff.1 hv 0) (hw 0))
      (Finset.sum_induction _ (· ∈ causal) (fun _ _ => add_mem_causal) (by simp [causal, quad])
        fun i _ => smul_mem_causal ((simplexRetract v).2.1 _) (future_subset_causal (hw _)))
  have htr (v) : diagonalSum (∑ i, simplexRetract v i • w i) = 1 := by simp [h1]
  have hk : ∀ v ∈ openSimplex, ((kleinVector (w 0) + ·) ∘ toEuclideanCLM (𝕜 := ℝ) M) v =
      kleinVector (∑ i, simplexRetract v i • w i) := fun v hv => by
    ext i
    simp only [hb v hv]
    fin_cases i <;>
      simp [kleinVector, hM, bary, Fin.sum_univ_succ, Matrix.mulVec, dotProduct] <;> ring
  refine (ha.comp (Carries.zsmul (carries_halfCoord ?_) _)).congr ?_
  · rw [hk u hu]
    exact (halfCoord_kleinVector (hfut u hu) (htr u)).1
  · filter_upwards [isOpen_openSimplex.mem_nhds hu] with v hv
    rw [Function.comp_apply, hk v hv]
    exact (halfCoord_kleinVector (hfut v hv) (htr v)).2

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **The class of a straight tetrahedron** over a point of a hyperbolic manifold that it takes at
finitely many points, all of them interior. -/
theorem ofSimplex_projectedSimplex_conePoint (hΓ : IsTorsionFreeKleinian Γ)
    {w : Fin 4 → SiteCells.Space} (hw : ∀ i, w i ∈ future) (h1 : ∀ i, diagonalSum (w i) = 1)
    {ψ : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)} (hψ : ∀ x, ψ x = conePoint (∑ i, x i • w i))
    {s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)} (hs : Function.Injective (projectedSimplex Γ s))
    {v : stdSimplex ℝ (Fin 4)} (hv : ∀ i, 0 < v i) {P : Finset (stdSimplex ℝ (Fin 4))}
    (hP : ∀ x, projectedSimplex Γ ψ x = projectedSimplex Γ s v ↔ x ∈ P)
    (hpos : ∀ x ∈ P, ∀ i, 0 < x i) (hdet : P.Nonempty → spaceFrame.det w ≠ 0) :
    relativeHomology.ofSimplex ℤ univ {projectedSimplex Γ s v}ᶜ (subset_univ _) 3
        (projectedSimplex Γ ψ) =
      (SignType.sign (spaceFrame.det w) * P.card : ℤ) • simplexSign (fun u => (s u).coordinates) •
        relativeHomology.ofSimplex ℤ univ {projectedSimplex Γ s v}ᶜ (subset_univ _) 3
          (projectedSimplex Γ s) := by
  classical
  let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, hΓ.free, hΓ.properlyDiscontinuous, .refl _⟩
  obtain ⟨c, -, hc⟩ := exists_simplexClass
  obtain ⟨ν, hν, -⟩ := AdmissibleData.exists_pointClass (S := S) hΓ.le_range
  obtain ⟨hsign, hσ⟩ := relativeClass_ofPoint_comp hc hν s (projectedSimplex Γ s) (fun _ => rfl)
    hs v hv
  have ho : ∀ x ∈ P, affineSimplex3 x ∈ openSimplex := fun x hx => mem_openSimplex_iff.2 fun k => by
    rw [show bary (affineSimplex3 x) = fun k => x k from bary_ofBary x.2.2]
    exact hpos x hx k
  have key := relativeClass_single_eq_sum (projectedSimplex Γ ψ) (y := projectedSimplex Γ s v)
    (P := P.image affineSimplex3) ?_ ?_ hc (a := fun _ => SignType.sign (spaceFrame.det w))
    (μ := ν) ?_
  · rw [← relativeClass_single, ← relativeClass_single, hσ, key, Finset.sum_const,
      Finset.card_image_of_injective _
        (Function.LeftInverse.injective simplexRetract_affineSimplex3)]
    rcases hsign with e | e <;> simp [e, smul_smul] <;> ring_nf
  · rintro _ hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    exact ho x hx
  · exact fun x hx => ⟨_, Finset.mem_image_of_mem _ ((hP x).1 hx), simplexRetract_affineSimplex3 x⟩
  · rintro _ hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    rw [simplexRetract_affineSimplex3]
    refine ⟨(hP x).2 hx, ((carries_conePoint hw h1 (hdet ⟨x, hx⟩) (ho x hx)).comp
      (Carries.zsmul (hν _) _)).congr (Filter.Eventually.of_forall fun u => ?_)⟩
    rw [Function.comp_apply, AdmissibleData.projCoord_apply, ← hψ]
    rfl

end Hyperbolic

end
