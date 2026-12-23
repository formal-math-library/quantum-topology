import Canon.Lemmas.Hyperbolic.SiteCells.GroupRep
import Canon.Published3.Hyperbolic.RayPoint

/-!
# The point of the upper half-space on a ray

The positive definite Hermitian matrices are the future vectors of Minkowski space of dimension
four. The ray of such a matrix and the ray of its vector give the same point of the upper
half-space.
-/

noncomputable section

open Hyperbolic.SiteCells

namespace Published3.Links.RayPoint

/-- The vector of Minkowski space of the Hermitian matrix with the entries `(α, w; conj w, β)`. -/
def vector : Space ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![(x.1 + x.2.1) / 2, x.2.2.re, x.2.2.im, (x.1 - x.2.1) / 2]
  invFun v := (v 0 + v 3, v 0 - v 3, ⟨v 1, v 2⟩)
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring_nf
  left_inv x := by ext <;> simp <;> ring
  right_inv v := by ext i; fin_cases i <;> simp

/-- The determinant is minus the form of Minkowski space. -/
theorem lorentzForm_vector (x : Space) : Hyperboloid.lorentzForm 3 (vector x) = -quad x := by
  simp [Hyperbolic.lorentzForm_eq, vector, Fin.sum_univ_three, quad, Complex.normSq_apply]
  ring

/-- The positive definite matrices are the future vectors. -/
theorem vector_mem_futureCone {x : Space} :
    vector x ∈ Hyperbolic.futureCone 3 ↔ x ∈ future := by
  have h : vector x 0 = (x.1 + x.2.1) / 2 := rfl
  change Hyperboloid.lorentzForm 3 _ < 0 ∧ _ ↔ _
  rw [lorentzForm_vector, neg_neg_iff_pos, h]
  constructor
  · rintro ⟨hq, hp⟩
    refine ⟨?_, hq⟩
    have := Complex.normSq_nonneg x.2.2
    rw [quad] at hq
    by_contra! h₀
    nlinarith
  · exact fun hx => ⟨hx.2, half_pos (add_pos hx.1 (snd_pos_of_mem_future hx))⟩

/-- **The point on a ray.** The ray of a positive definite matrix and the ray of its vector give the
same point of the upper half-space, with the coordinates `(re z, im z, t)`. -/
theorem rayPoint_vector {x : Space} (hx : x ∈ future) :
    (Hyperbolic.rayPoint ⟨vector x, vector_mem_futureCone.2 hx⟩).coe =
      !₂[(rayPoint x hx).z.re, (rayPoint x hx).z.im, (rayPoint x hx).t] := by
  have hs := Real.sqrt_pos.2 hx.2
  have ht := (rayPoint x hx).t_pos
  have h := smul_ofPoint_rayPoint hx
  have hb : √(quad x) * (1 / (rayPoint x hx).t) = x.2.1 := congrArg (fun y : Space => y.2.1) h
  have hw : (√(quad x) : ℂ) * ((rayPoint x hx).z / (rayPoint x hx).t) = x.2.2 := by
    simpa [ofPoint] using congrArg (fun y : Space => y.2.2) h
  have h₀ : vector x 0 - vector x (Fin.last 3) = √(quad x) * (1 / (rayPoint x hx).t) := by
    rw [hb]
    simp [vector]
    ring
  have h₁ : x.2.2.re = √(quad x) * ((rayPoint x hx).z.re / (rayPoint x hx).t) := by
    rw [← hw, Complex.re_ofReal_mul, Complex.div_ofReal_re]
  have h₂ : x.2.2.im = √(quad x) * ((rayPoint x hx).z.im / (rayPoint x hx).t) := by
    rw [← hw, Complex.im_ofReal_mul, Complex.div_ofReal_im]
  have h₃ : √(-Hyperboloid.lorentzForm (2 + 1) (vector x)) = √(quad x) := by
    rw [lorentzForm_vector, neg_neg]
  ext i
  simp only [Hyperbolic.rayPoint, h₀, h₃]
  fin_cases i
  · change _ * x.2.2.re = _
    rw [h₁]
    simp
    field_simp
  · change _ * x.2.2.im = _
    rw [h₂]
    simp
    field_simp
  · change _ * √(quad x) = _
    simp
    field_simp

end Published3.Links.RayPoint
